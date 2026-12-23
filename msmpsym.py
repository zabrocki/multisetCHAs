from sage.structure.parent import Parent
from sage.structure.unique_representation import UniqueRepresentation
from sage.misc.bindable_class import BindableClass
from sage.misc.cachefunc import cached_method

from sage.categories.hopf_algebras import HopfAlgebras
from sage.categories.modules import Modules
from sage.categories.realizations import Category_realization_of_parent
from sage.combinat.free_module import CombinatorialFreeModule
from sage.rings.integer_ring import ZZ
from sage.categories.graded_hopf_algebras_with_basis import (
    GradedHopfAlgebrasWithBasis
)
from sage.combinat.sf.sf import SymmetricFunctions

class MultisetMultipartitionFunctions(UniqueRepresentation, Parent):
    r"""
    The combinatorial Hopf algebra of multiset multipartitions.

    INPUT:

    - ``R`` -- the base ring

    The algebra is graded by the total number of entries
    in the indexing multiset multipartition.

    EXAMPLES::

        sage: A = MultisetMultipartitionFunctions(QQ)
        sage: A
        Multiset multipartition functions over Rational Field

        sage: M = A.M()
        sage: M
        Multiset multipartition functions over Rational Field
         in the Monomial basis

        sage: M[[]]==M.one()
        True

        sage: TestSuite(M).run()
        sage: (M[[]]+M[[[1]]]+2*M[[[1,1]]]+M[[[1],[1]]]+3*M[[[1],[2]]]).antipode()
        M{} - M{{1}} - M{{1}, {1}} + 5*M{{1}, {2}} - 2*M{{1, 1}} + 8*M{{1, 2}}

    """

    def __init__(self, R):
        """
        Initialize the algebra.
        """
        category = HopfAlgebras(R).Graded().Connected()

        Parent.__init__(
            self,
            base=R,
            category=category.WithRealizations()
        )

    def _repr_(self):
        return "Multiset multipartition functions over {}".format(
            self.base_ring()
        )

    def a_realization(self):
        """
        Return the default realization.
        """
        return self.M()

    _shorthands = ('M', 'Q')

    # --------------------------------------------------------
    # Category of realizations
    # --------------------------------------------------------

    class Bases(Category_realization_of_parent):
        """
        Category of bases of MultisetMultipartitionFunctions.
        """

        #def super_categories(self):
        #    A = self.base()
        #    return [
        #        A.Realizations(),
        #        HopfAlgebras(A.base_ring())
        #            .Graded().Connected()
        #            .Realizations().WithBasis()
        #    ]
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
        """
        Abstract basis of MultisetMultipartitionFunctions.
        """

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
                MultisetMultipartitions(),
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

        def one_basis(self):
            """
            Return the index of the multiplicative identity.
            """
            return MultisetMultipartitions()([])

        def degree_on_basis(self, P):
            """
            Return the degree of a basis element.
            """
            return P.size()

        def _an_element_(self):
            return (
                self.one()
                + self.monomial(MultisetMultipartitions()([[1]]))
                + 2 * self.monomial(
                    MultisetMultipartitions()([[1], [2]])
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
        r"""
        The monomial basis of MultisetMultipartitionFunctions.

        The basis is indexed by multiset multipartitions.
        """

        _prefix = "M"
        _basis_name = "Monomial"

        def __getitem__(self, x):
            P = MultisetMultipartitions()(x)
            return self.monomial(P)

        def _element_constructor_(self, x):
            if isinstance(x, (list, tuple)):
                x = MultisetMultipartitions()(x)
            return CombinatorialFreeModule._element_constructor_(self, x)
        
        def product_on_basis(self, x, y):
            r"""
            Product of two homogeneous basis elements.

            The product is determined by the partial matching
            product on multiset partitions.
            """
            result = x.product(y)

            return self.sum_of_terms(
                (P, self.base_ring()(c))
                for P, c in result.items()
            )

        def coproduct_on_basis(self, x):
            r"""
            Coproduct of a homogeneous basis element.

            The coproduct distributes blocks between the
            tensor factors and standardizes each factor.
            """
            T = self.tensor_square()

            result = x.coproduct()

            return T.sum_of_terms(
                ((P, Q), self.base_ring()(c))
                for (P, Q), c in result.items()
            )

        def _from_Q_on_basis(self, gamma):
            r"""
            Express M_gamma in the Q basis.
            """
            return self._algebra.Q().from_M_on_basis(gamma)

        def _convert_map_from_(self, R):
            """
            Conversion from the Q basis to the M basis.
            """
            if R is self._algebra.Q():
                return R.module_morphism(
                    on_basis=lambda gamma: self(
                        R.to_M_on_basis(gamma)
                    ),
                    codomain=self
                )

            return super()._convert_map_from_(R)

        class Element(CombinatorialFreeModule.Element):
            def to_symmetric_function(self):
                r"""
                Map an element of to the symmetric functions

                The element indexed by a multiset partition `pi`
                is sent to `ht(pi.to_partition())`.

                EXAMPLES::

                    sage: M = MultisetMultipartitionFunctions(QQ).M()

                    sage: M[[1],[2]].to_symmetric_function()
                    ht[1, 1]
                    sage: M[[1],[1]].to_symmetric_function()
                    ht[2]

                """
                ht = SymmetricFunctions(self.parent().base_ring()).ht()
                return ht.sum( c*ht(pi.to_partition()) for (pi, c) in self )


            def to_Q(self):
                r"""
                Convert an element of the M basis to the Q basis.
                """
                M = self.parent()
                Q = M._algebra.Q()

                return Q.sum_of_terms(
                    (pi, c * d)
                    for gamma, c in self
                    for pi, d in Q.from_M_on_basis(gamma)
                )

    # Alias for the monomial basis
    M = Monomial

    # --------------------------------------------------------
    # Q basis
    # --------------------------------------------------------

    class QBasis(Basis):
        r"""
        The Q basis of MultisetMultipartitionFunctions.

        For a multiset multipartition gamma,

            Q_gamma = sum_{pi >=_* gamma} M_pi,

        where >=_* is the transitive closure of the relation
        obtained by merging two blocks S1 and S2 satisfying

            max(S1) < min(S2).
        """

        _prefix = "Q"
        _basis_name = "Q"

        def __getitem__(self, x):
            P = MultisetMultipartitions()(x)
            return self.monomial(P)

        def _element_constructor_(self, x):
            if isinstance(x, (list, tuple)):
                x = MultisetMultipartitions()(x)
            return CombinatorialFreeModule._element_constructor_(self, x)

        @staticmethod
        def star_coarsenings(gamma):
            r"""
            Return all multiset multipartitions pi >=_* gamma.

            The order is the transitive closure of the operation
            which merges two blocks S1 and S2 when

                max(S1) < min(S2).

            The original multiset multipartition is included.
            """
            MP = MultisetMultipartitions()
            gamma = MP(gamma)

            seen = {gamma}
            pending = [gamma]

            while pending:
                P = pending.pop()

                blocks = list(P)
                k = len(blocks)

                for i in range(k):
                    for j in range(k):
                        if i == j:
                            continue

                        S1 = blocks[i]
                        S2 = blocks[j]

                        if max(S1) < min(S2):
                            # Merge S1 and S2.
                            merged = tuple(sorted(S1 + S2))

                            new_blocks = [
                                blocks[t]
                                for t in range(k)
                                if t != i and t != j
                            ]
                            new_blocks.append(merged)

                            Q = MP(new_blocks)

                            if Q not in seen:
                                seen.add(Q)
                                pending.append(Q)

            return seen

        def to_M_on_basis(self, gamma):
            r"""
            Express Q_gamma in the monomial basis.
            """
            M = self._algebra.M()

            return M.sum_of_terms(
                (pi, self.base_ring().one())
                for pi in self.star_coarsenings(gamma)
            )

        def from_M_on_basis(self, gamma):
            r"""
            Express M_gamma in the Q basis using Möbius inversion.

            If mu(gamma, pi) denotes the Möbius function of the
            star-coarsening poset, then

                M_gamma = sum_{pi >=_* gamma}
                            mu(gamma, pi) Q_pi.
            """
            gamma = MultisetMultipartitions()(gamma)

            coarsenings = self.star_coarsenings(gamma)

            # Process elements in decreasing number of blocks.
            # This ensures that all proper lower elements have
            # already had their Mobius values computed.
            ordered = sorted(
                coarsenings,
                key=lambda P: -len(P)
            )

            mobius = {gamma: ZZ.one()}

            for pi in ordered:
                if pi == gamma:
                    continue

                lower = [
                    sigma for sigma in coarsenings
                    if sigma != pi
                    and pi in self.star_coarsenings(sigma)
                ]

                mobius[pi] = -sum(
                    mobius[sigma] for sigma in lower
                )

            return self.sum_of_terms(
                (pi, self.base_ring()(c))
                for pi, c in mobius.items()
                if c
            )

        def _to_M_on_basis(self, gamma):
            r"""
            Express Q_gamma in the M basis.
            """
            M = self._algebra.M()

            return M.sum_of_terms(
                (pi, self.base_ring().one())
                for pi in self.star_coarsenings(gamma)
            )

        def _coerce_map_from_(self, R):
            """
            Coercion from the M basis to the Q basis.
            """
            if R is self._algebra.M():
                return R.module_morphism(
                    on_basis=self.from_M_on_basis,
                    codomain=self
                )

            return super()._coerce_map_from_(R)

        def product_on_basis(self, P, R):
            r"""
            Product in the Q basis, computed using M.
            """
            M = self._algebra.M()

            mP = M(self._to_M_on_basis(P))
            mR = M(self._to_M_on_basis(R))

            return self(mP * mR)

        def coproduct_on_basis(self, P):
            r"""
            Coproduct in the Q basis, computed using M.
            """
            M = self._algebra.M()
            T = self.tensor_square()

            mP = M(self._to_M_on_basis(P))
            delta = mP.coproduct()

            result = {}

            for (a, b), c in delta:
                qa = self(M.monomial(a))
                qb = self(M.monomial(b))

                for a2, ca in qa:
                    for b2, cb in qb:
                        key = (a2, b2)
                        result[key] = (
                            result.get(key, self.base_ring().zero())
                            + c * ca * cb
                        )

            return T.sum_of_terms(
                (key, c) for key, c in result.items() if c
            )

        class Element(CombinatorialFreeModule.Element):

            def to_M(self):
                r"""
                Convert an element of the Q basis to M.
                """
                Q = self.parent()
                M = Q._algebra.M()

                return M.sum_of_terms(
                    (pi, c * d)
                    for gamma, c in self
                    for pi, d in Q.to_M_on_basis(gamma)
                )

    # Alias for the Q basis
    Q = QBasis


class MultisetMultipartitionFunctions_dual(UniqueRepresentation, Parent):
    """
    The graded dual of MultisetMultipartitionFunctions.

    The Homogeneous basis is dual to the monomial basis.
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
            "Dual Hopf algebra of multiset partition functions "
            "over {}".format(self.base_ring())
        )

    def a_realization(self):
        return self.H()

    _shorthands = ('H',)

    class Bases(Category_realization_of_parent):

        def super_categories(self):
            A = self.base()
            R = A.base_ring()

            return [
                A.Realizations(),
                HopfAlgebras(R).Graded().Connected()
                    .Realizations().WithBasis()
            ]

    class Basis(CombinatorialFreeModule, BindableClass):

        def __init__(self, A):
            self._algebra = A

            def sorting_key(P):
                return (P.size(), tuple(tuple(B) for B in P))

            CombinatorialFreeModule.__init__(
                self,
                A.base_ring(),
                MultisetMultipartitions(),
                category=A.Bases(),
                sorting_key=sorting_key,
                prefix=self._prefix,
                bracket=''
            )

        def _repr_(self):
            return "{} in the {} basis".format(
                self._algebra, self._basis_name
            )

        def _repr_term(self, P):
            return self._prefix + repr(P)

        def __getitem__(self, P):
            P = MultisetMultipartitions()(P)
            return self.monomial(P)

        def _element_constructor_(self, x):
            if isinstance(x, (list, tuple, MultisetMultipartition)):
                try:
                    P = MultisetMultipartitions()(x)
                    return self.monomial(P)
                except (TypeError, ValueError):
                    pass

            return super()._element_constructor_(x)

        def one_basis(self):
            return MultisetMultipartitions()([])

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
                + self.monomial(MultisetMultipartitions()([[1]]))
                + 2 * self.monomial(
                    MultisetMultipartitions()([[1], [2]])
                )
            )

    class Homogeneous(Basis):

        _prefix = "H"
        _basis_name = "Homogeneous"

        def product_on_basis(self, P, Q):
            """
            Product dual to the monomial coproduct.

            [H_R](H_P * H_Q) = [M_P # M_Q] Delta(M_R).
            """
            n = P.size() + Q.size()
            result = {}

            for R in MultisetMultipartitions(n):
                c = R.coproduct().get((P, Q), 0)

                if c:
                    result[R] = self.base_ring()(c)

            return self.sum_of_terms(result.items())

        def coproduct_on_basis(self, R):
            """
            Coproduct dual to the monomial product.

            [H_P # H_Q] Delta(M_R) = [M_R](M_P * M_Q).
            """
            T = self.tensor_square()
            n = R.size()
            result = {}

            for i in range(n + 1):
                for P in MultisetMultipartitions(i):
                    for Q in MultisetMultipartitions(n - i):
                        c = P.product(Q).get(R, 0)

                        if c:
                            key = (P, Q)
                            result[key] = (
                                result.get(
                                    key, self.base_ring().zero()
                                )
                                + self.base_ring()(c)
                            )

            return T.sum_of_terms(
                (key, c)
                for key, c in result.items()
                if c
            )

    H = Homogeneous
