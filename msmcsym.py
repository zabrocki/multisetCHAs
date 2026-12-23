from sage.structure.parent import Parent
from sage.structure.unique_representation import UniqueRepresentation
from sage.misc.bindable_class import BindableClass

from sage.categories.hopf_algebras import HopfAlgebras
from sage.categories.realizations import Category_realization_of_parent
from sage.categories.graded_hopf_algebras_with_basis import (
    GradedHopfAlgebrasWithBasis
)
from sage.combinat.free_module import CombinatorialFreeModule
from sage.rings.integer_ring import ZZ

def _ordered_alphabet_merges(p, q):
    """
    Yield all order-preserving merges of two alphabets
    {1,...,p} and {1,...,q}.

    A letter from the first alphabet can be:
      - matched with a letter from the second alphabet;
      - inserted independently.

    Returns pairs of tuples describing the embeddings
    into the resulting packed alphabet.
    """
    a = [0] * p
    b = [0] * q

    def recurse(i, j, r):
        if i == p and j == q:
            yield tuple(a), tuple(b)
            return

        # Identify the next letters.
        if i < p and j < q:
            a[i] = r
            b[j] = r
            yield from recurse(i + 1, j + 1, r + 1)

        # Take the next letter from the first alphabet.
        if i < p:
            a[i] = r
            yield from recurse(i + 1, j, r + 1)

        # Take the next letter from the second alphabet.
        if j < q:
            b[j] = r
            yield from recurse(i, j + 1, r + 1)

    yield from recurse(0, 0, 1)

class MultisetMulticompositionFunctions(UniqueRepresentation, Parent):
    r"""
    The Hopf algebra of multiset multicompositions.

    The algebra is graded by the total number of entries in the
    indexing multiset multicomposition.
    """

    def __init__(self, R):
        category = HopfAlgebras(R).Graded().Connected()

        Parent.__init__(
            self,
            base=R,
            category=category.WithRealizations()
        )

    def _repr_(self):
        return "Multiset multicomposition functions over {}".format(
            self.base_ring()
        )

    def a_realization(self):
        return self.M()

    _shorthands = ('M', 'Q')

    # --------------------------------------------------------
    # Category of realizations
    # --------------------------------------------------------

    class Bases(Category_realization_of_parent):

        def super_categories(self):
            A = self.base()
            return [
                A.Realizations(),
                GradedHopfAlgebrasWithBasis(A.base_ring()).Connected()
            ]

    # --------------------------------------------------------
    # Abstract basis class
    # --------------------------------------------------------

    class Basis(CombinatorialFreeModule, BindableClass):

        def __init__(self, A):
            self._algebra = A

            def sorting_key(P):
                return (
                    P.size(),
                    tuple(tuple(B) for B in P)
                )

            CombinatorialFreeModule.__init__(
                self,
                A.base_ring(),
                MultisetMulticompositions(),
                category=A.Bases(),
                prefix=self._prefix,
                bracket='[]',
                sorting_key=sorting_key
            )

        def _repr_(self):
            return "{} in the {} basis".format(
                self._algebra, self._basis_name
            )

        def _repr_term(self, P):
            return self._prefix + repr(P)

        def __getitem__(self, P):
            P = MultisetMulticompositions()(P)
            return self.monomial(P)

        def _element_constructor_(self, x):
            if isinstance(x, (list, tuple, MultisetMulticomposition)):
                try:
                    P = MultisetMulticompositions()(x)
                    return self.monomial(P)
                except (TypeError, ValueError):
                    pass

            return super()._element_constructor_(x)

        def one_basis(self):
            return MultisetMulticompositions()([])

        def degree_on_basis(self, P):
            return P.size()

        def counit_on_basis(self, P):
            return (
                self.base_ring().one()
                if P == self.one_basis()
                else self.base_ring().zero()
            )

        def _an_element_(self):
            return (
                self.one()
                + self.monomial(
                    MultisetMulticompositions()([[1]])
                )
                + 2 * self.monomial(
                    MultisetMulticompositions()([[1], [2]])
                )
            )

        class Element(CombinatorialFreeModule.Element):

            def coefficient(self, m):
                K = self.parent().basis().keys()
                m = K(m)
                return super().coefficient(m)
    # --------------------------------------------------------
    # Monomial basis
    # --------------------------------------------------------

    class Monomial(Basis):

        _prefix = "M"
        _basis_name = "Monomial"

        def product_on_basis(self, P, Q):
            r"""
            Product of two monomial basis elements.

            The product is the overlapping shuffle product on
            multiset multicompositions.
            """
            result = P.product(Q)
            MM = MultisetMulticompositions()

            return self.sum_of_terms(
                (MM(R), self.base_ring()(c))
                for R, c in result.items()
            )

        def coproduct_on_basis(self, P):
            r"""
            Coproduct of a monomial basis element.

            The coproduct is the standardized deconcatenation
            coproduct on multiset multicompositions.
            """
            T = self.tensor_square()
            MM = MultisetMulticompositions()

            result = P.coproduct()

            return T.sum_of_terms(
                (
                    (MM(L), MM(R)),
                    self.base_ring()(c)
                )
                for (L, R), c in result.items()
            )

        def _convert_map_from_(self, R):
            """
            Explicit conversion from the Q basis to M.
            """
            if R is self._algebra.Q():
                return R.module_morphism(
                    on_basis=lambda Phi: self(
                        R.to_M_on_basis(Phi)
                    ),
                    codomain=self
                )

            return super()._convert_map_from_(R)

    M = Monomial


    # --------------------------------------------------------
    # Q basis
    # --------------------------------------------------------

    class QBasis(Basis):
        r"""
        The Q basis of MultisetMulticompositionFunctions.

        For a multiset multicomposition Phi,

            Q_Phi = sum_{Gamma >=_* Phi} M_Gamma,

        where >=_* is the transitive closure of the operation
        which merges adjacent blocks S1, S2 when

            max(S1) < min(S2).
        """

        _prefix = "Q"
        _basis_name = "Q"

        @staticmethod
        def star_coarsenings(Phi):
            r"""
            Return all Gamma >=_* Phi.

            A covering relation merges two adjacent blocks
            S1, S2 satisfying max(S1) < min(S2).
            """
            MM = MultisetMulticompositions()
            Phi = MM(Phi)

            seen = {Phi}
            pending = [Phi]

            while pending:
                P = pending.pop()
                blocks = list(P)

                for i in range(len(blocks) - 1):
                    S1 = blocks[i]
                    S2 = blocks[i + 1]

                    if max(S1) < min(S2):
                        merged = tuple(sorted(S1 + S2))

                        new_blocks = blocks[:i] + [merged] + blocks[i+2:]
                        Gamma = MM(new_blocks)

                        if Gamma not in seen:
                            seen.add(Gamma)
                            pending.append(Gamma)

            return seen

        def to_M_on_basis(self, Phi):
            r"""
            Express Q_Phi in the monomial basis.
            """
            M = self._algebra.M()

            return M.sum_of_terms(
                (Gamma, self.base_ring().one())
                for Gamma in self.star_coarsenings(Phi)
            )

        def from_M_on_basis(self, Phi):
            r"""
            Express M_Phi in the Q basis using Mobius inversion.

            M_Phi = sum_{Gamma >=_* Phi}
                        mu(Phi, Gamma) Q_Gamma.
            """
            Phi = MultisetMulticompositions()(Phi)
            coarsenings = self.star_coarsenings(Phi)

            # Cache the upper intervals.
            upper = {
                Sigma: self.star_coarsenings(Sigma)
                for Sigma in coarsenings
            }

            # Process finer elements before coarser elements.
            ordered = sorted(
                coarsenings,
                key=lambda P: -len(P)
            )

            mobius = {Phi: ZZ.one()}

            for Gamma in ordered:
                if Gamma == Phi:
                    continue

                mobius[Gamma] = -sum(
                    mobius[Sigma]
                    for Sigma in upper
                    if Sigma != Gamma
                    and Gamma in upper[Sigma]
                )

            return self.sum_of_terms(
                (Gamma, self.base_ring()(c))
                for Gamma, c in mobius.items()
                if c
            )

        def _coerce_map_from_(self, R):
            """
            Canonical coercion from the M basis to the Q basis.
            """
            if R is self._algebra.M():
                return R.module_morphism(
                    on_basis=self.from_M_on_basis,
                    codomain=self
                )

            return super()._coerce_map_from_(R)

        def product_on_basis(self, Phi, Psi):
            r"""
            Product in the Q basis, transported through M.
            """
            M = self._algebra.M()

            mPhi = M(self.monomial(Phi))
            mPsi = M(self.monomial(Psi))

            return self(mPhi * mPsi)

        def coproduct_on_basis(self, Phi):
            r"""
            Coproduct in the Q basis, transported through M.
            """
            M = self._algebra.M()
            T = self.tensor_square()

            mPhi = M(self.monomial(Phi))
            delta = mPhi.coproduct()

            result = {}

            for (L, R), c in delta:
                qL = self(M.monomial(L))
                qR = self(M.monomial(R))

                for L2, cL in qL:
                    for R2, cR in qR:
                        key = (L2, R2)
                        result[key] = (
                            result.get(
                                key, self.base_ring().zero()
                            ) + c * cL * cR
                        )

            return T.sum_of_terms(
                (key, c)
                for key, c in result.items()
                if c
            )

    Q = QBasis

class MultisetMulticompositionFunctions_dual(UniqueRepresentation, Parent):
    r"""
    The graded dual of MultisetMulticompositionFunctions.

    The homogeneous basis is dual to the monomial basis.
    """

    def __init__(self, R):
        category = HopfAlgebras(R).Graded().Connected()

        Parent.__init__(
            self,
            base=R,
            category=category.WithRealizations()
        )

    def _repr_(self):
        return (
            "Dual Hopf algebra of multiset multicomposition functions "
            "over {}".format(self.base_ring())
        )

    def a_realization(self):
        return self.H()

    _shorthands = ('H',)

    # --------------------------------------------------------
    # Category of realizations
    # --------------------------------------------------------

    class Bases(Category_realization_of_parent):

        def super_categories(self):
            A = self.base()
            return [
                A.Realizations(),
                GradedHopfAlgebrasWithBasis(A.base_ring()).Connected()
            ]

    # --------------------------------------------------------
    # Abstract basis class
    # --------------------------------------------------------

    class Basis(CombinatorialFreeModule, BindableClass):

        def __init__(self, A):
            self._algebra = A

            def sorting_key(P):
                return (
                    P.size(),
                    tuple(tuple(B) for B in P)
                )

            CombinatorialFreeModule.__init__(
                self,
                A.base_ring(),
                MultisetMulticompositions(),
                category=A.Bases(),
                sorting_key=sorting_key,
                prefix=self._prefix,
                bracket='[]'
            )

        def _repr_(self):
            return "{} in the {} basis".format(
                self._algebra, self._basis_name
            )

        def _repr_term(self, P):
            return self._prefix + repr(P)

        def __getitem__(self, P):
            P = MultisetMulticompositions()(P)
            return self.monomial(P)

        def _element_constructor_(self, x):
            if isinstance(x, (list, tuple, MultisetMulticomposition)):
                try:
                    P = MultisetMulticompositions()(x)
                    return self.monomial(P)
                except (TypeError, ValueError):
                    pass

            return super()._element_constructor_(x)

        def one_basis(self):
            return MultisetMulticompositions()([])

        def degree_on_basis(self, P):
            return P.size()

        def counit_on_basis(self, P):
            return (
                self.base_ring().one()
                if P == self.one_basis()
                else self.base_ring().zero()
            )

        def _an_element_(self):
            return (
                self.one()
                + self.monomial(
                    MultisetMulticompositions()([[1]])
                )
                + 2 * self.monomial(
                    MultisetMulticompositions()([[1], [2]])
                )
            )

    # --------------------------------------------------------
    # Homogeneous basis
    # --------------------------------------------------------

    class Homogeneous(Basis):

        _prefix = "H"
        _basis_name = "Homogeneous"

        def product_on_basis(self, P, Q):
            r"""
            The product is the sum over R which restricted to
            the first k1 parts is P and restricted to the
            remaining parts is Q.
            """
            Pp = _standardize_blocks(P)
            Qp = _standardize_blocks(Q)

            p = P.alphabet_size()
            q = Q.alphabet_size()

            MM = MultisetMulticompositions()
            one = self.base_ring().one()

            result = {}

            for a, b in _ordered_alphabet_merges(p, q):

                R = (
                    tuple(tuple(a[x-1] for x in B) for B in Pp)
                    +
                    tuple(tuple(b[x-1] for x in B) for B in Qp)
                )

                result[MM(R)] = one

            return self.sum_of_terms(result.items())

        def coproduct_on_basis(self, R):
            r"""
            The coproduct is the sum over R restricted to 1..i tensor
            with restricted to i+1..R.alphabet_size()
            """
            T = self.tensor_square()
            MM = MultisetMulticompositions()
            n = R.size()
            result = {}
            for i in range(R.alphabet_size()+1):
                left = [[a for a in B if a<=i] for B in R]
                right = [[a for a in B if a>i] for B in R]
                key = (MM(_standardize_blocks([B for B in left if B])),
                    MM(_standardize_blocks([B for B in right if B])))
                result[key] = self.base_ring().one()

            return T.sum_of_terms(
                (key, c)
                for key, c in result.items()
                if c
            )

    H = Homogeneous
