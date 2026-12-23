# -*- coding: utf-8 -*-
r"""Hopf algebra of multiset tableaux.

This module assumes the modules ``multisetmulticomposition_tableaux`` and
``msmcsym`` are on Sage's Python path.  The ambient multiset
multicomposition Hopf algebra is taken in its monomial (M) basis.

The tableau basis element is

    F_T = sum_{Gamma : Gamma.RSK()[0] == T} Q_Gamma,

where Q_Gamma is the adjacent-star-coarsening basis:

    Q_Gamma = sum_{Delta >=_* Gamma} M_Delta.

The product and coproduct are transported from the ambient M basis.  After
computing an operation, we convert its result to Q coordinates and verify
that the coefficients are constant on RSK fibers.  If closure fails, an
exception identifies the first failure instead of silently projecting.
"""

from collections import defaultdict

from sage.structure.parent import Parent
from sage.structure.unique_representation import UniqueRepresentation
from sage.misc.bindable_class import BindableClass
from sage.categories.hopf_algebras import HopfAlgebras
from sage.categories.realizations import Category_realization_of_parent
from sage.combinat.tableau import StandardTableaux
from sage.categories.graded_hopf_algebras_with_basis import (
    GradedHopfAlgebrasWithBasis,
)
from sage.combinat.free_module import CombinatorialFreeModule
from sage.rings.integer_ring import ZZ

#from multisetmulticomposition_tableaux import (
#    MultisetMulticomposition,
#    MultisetMulticompositions,
#    MultisetTableau,
#    MultisetTableaux,
#)
#from msmcsym_tableaux import MultisetMulticompositionFunctions


# ----------------------------------------------------------------------
# The adjacent-star order on multiset multicompositions
# ----------------------------------------------------------------------

def _mmc_key(P):
    return tuple(tuple(B) for B in P)


def _star_coarsenings(P):
    r"""Return all adjacent-star coarsenings of ``P``, including ``P``.

    Adjacent blocks A,B may be merged exactly when max(A) < min(B).
    The order of blocks is retained; the entries in a merged block are
    sorted.  The result is returned as a tuple of tuple representations.
    """
    P = _mmc_key(P)
    seen = {P}
    stack = [P]
    while stack:
        current = stack.pop()
        for i in range(len(current) - 1):
            A = current[i]
            B = current[i + 1]
            if max(A) < min(B):
                merged = tuple(sorted(A + B))
                nxt = current[:i] + (merged,) + current[i + 2:]
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
    return tuple(seen)


def _star_mobius_values(P):
    r"""Return ``{G: mu(P,G)}`` on the finite star-coarsening interval."""
    P = _mmc_key(P)
    interval = _star_coarsenings(P)
    upper = {S: set(_star_coarsenings(S)) for S in interval}

    # More blocks means lower in the coarsening order, so process those first.
    ordered = sorted(interval, key=lambda S: -len(S))
    mu = {P: ZZ.one()}
    for G in ordered:
        if G == P:
            continue
        mu[G] = -sum(
            mu[S] for S in interval
            if S != G and G in upper[S]
        )
    return mu

def _tableau_join(T):
    r"""
    Return all tableaux obtained by joining one pair of adjacent cells.

    The initial experimental rule is to join horizontally adjacent
    cells A, B in a row when max(A) < min(B).

    A merge is retained only if the resulting object is a valid
    MultisetTableau.

    This function is deliberately isolated so that the combinatorial
    merging rule can be changed independently of the Hopf algebra.
    """
    MT = MultisetTableaux()
    T = MT(T)
    result = set()

    for i, row in enumerate(T):
        for j in range(len(row) - 1):
            A = row[j]
            B = row[j + 1]

            if max(A) < min(B):
                merged = tuple(sorted(A + B))

                rows = [list(r) for r in T]
                rows[i] = (
                    rows[i][:j] + [merged] + rows[i][j+2:]
                )

                try:
                    S = MT(rows)
                except (ValueError, TypeError):
                    continue

                result.add(S)

    return tuple(result)


def _tableau_coarsenings(T):
    r"""
    Return all tableaux obtainable from T by repeated valid joins,
    including T itself.
    """
    T = MultisetTableaux()(T)
    seen = {T}
    stack = [T]

    while stack:
        S = stack.pop()
        for U in _tableau_join(S):
            if U not in seen:
                seen.add(U)
                stack.append(U)

    return tuple(seen)


def _tableau_mobius_values(T):
    r"""
    Return the Möbius function of the tableau joining order.

    The output is a dictionary {S: mu(T,S)} over all tableaux
    obtainable from T by repeated valid joins.
    """
    T = MultisetTableaux()(T)
    interval = _tableau_coarsenings(T)

    upper = {
        S: set(_tableau_coarsenings(S))
        for S in interval
    }

    # Process tableaux in decreasing order of their number of cells.
    ordered = sorted(
        interval,
        key=lambda S: -S.number_of_cells()
    )

    mu = {T: ZZ.one()}

    for S in ordered:
        if S == T:
            continue

        mu[S] = -sum(
            mu[U]
            for U in interval
            if U != S and S in upper[U]
        )

    return mu

class MultisetTableauxFunctions(UniqueRepresentation, Parent):
    r"""The graded connected Hopf algebra of multiset tableaux.

    Its distinguished basis is indexed by packed multiset tableaux.  The
    basis element ``F[T]`` is the sum of ``Q[Gamma]`` over all packed
    multiset multicompositions whose row-insertion tableau is ``T``.

    The Hopf operations are inherited from
    :class:`MultisetMulticompositionFunctions` through this embedding.
    """

    def __init__(self, R):
        self._ambient = MultisetMulticompositionFunctions(R)
        Parent.__init__(
            self,
            base=R,
            category=HopfAlgebras(R).Graded().Connected().WithRealizations(),
        )

    def _repr_(self):
        return "Hopf algebra of multiset tableaux over {}".format(
            self.base_ring()
        )

    def a_realization(self):
        return self.F()

    _shorthands = ('F', 'M')

    class Bases(Category_realization_of_parent):
        def super_categories(self):
            A = self.base()
            return [
                A.Realizations(),
                GradedHopfAlgebrasWithBasis(A.base_ring()).Connected(),
            ]

    class Basis(CombinatorialFreeModule, BindableClass):

        def __init__(self, A):
            self._algebra = A
            CombinatorialFreeModule.__init__(
                self,
                A.base_ring(),
                MultisetTableaux(),
                category=A.Bases(),
                prefix=self._prefix,
                bracket="[]",
                sorting_key=lambda T: (T.size(), T.shape(), repr(T)),
            )

        def _repr_(self):
            return "{} in the {} basis".format(
                self._algebra, self._basis_name
            )

        def _repr_term(self, T):
            return self._prefix + repr(T)

        def __getitem__(self, T):
            return self.monomial(MultisetTableaux()(T))

        def _element_constructor_(self, x):
            if isinstance(x, (list, tuple, MultisetTableau)):
                try:
                    return self.monomial(MultisetTableaux()(x))
                except (TypeError, ValueError):
                    pass
            return super()._element_constructor_(x)

        def one_basis(self):
            return MultisetTableaux()([])

        def degree_on_basis(self, T):
            return T.size()

        def counit_on_basis(self, T):
            return (self.base_ring().one() if T == self.one_basis()
                    else self.base_ring().zero())

        def _an_element_(self):
            MT = MultisetTableaux()
            return (self.one()
                    + self.monomial(MT([[[1]]]))
                    + 2 * self.monomial(MT([[[1]], [[2]]])))

        class Element(CombinatorialFreeModule.Element):

            def coefficient(self, m):
                K = self.parent().basis().keys()
                m = K(m)
                return super().coefficient(m)

    class Fundamental(Basis):

        _prefix = "F"
        _basis_name = "Fundamental"
        # ---- RSK fibers and basis changes -----------------------------

        def _coerce_map_from_(self, R):
            if R is self._algebra.M():
                return True
            return super()._coerce_map_from_(R)

        def _element_constructor_(self, x):
            if hasattr(x, 'parent') and x.parent() is self._algebra.M():
                return self._algebra.M()._to_F(x)
            return super()._element_constructor_(x)

        def _fiber(self, T):
            """All Gamma of degree T.size() with insertion tableau T."""
            """  THIS NEEDS TO BE MORE EFFICIENT """
            T = MultisetTableaux()(T)
            return tuple(T.RSK_inverse(S) for S in StandardTableaux(T.shape()))

        def _fibers(self, n):
            """Dictionary T -> RSK fiber in degree n."""
            return {T: self._fiber(T) for T in MultisetTableaux(n)}

        def _F_to_M_coefficients(self, T):
            r"""M-coordinate dictionary of F_T = sum_{Gamma in fiber} Q_Gamma."""
            MM = MultisetMulticompositions()
            result = defaultdict(ZZ.zero)
            for Gamma in self._fiber(T):
                for Delta_key in _star_coarsenings(Gamma):
                    result[MM([list(B) for B in Delta_key])] += 1
            return dict(result)

        def _M_to_Q_coefficients(self, m_coefficients):
            r"""Convert an M-coordinate dictionary to Q coordinates."""
            MM = MultisetMulticompositions()
            result = defaultdict(self.base_ring().zero)
            for P, coeff in m_coefficients.items():
                for G_key, mu in _star_mobius_values(P).items():
                    G = MM([list(B) for B in G_key])
                    result[G] += coeff * self.base_ring()(mu)
            return {G: c for G, c in result.items() if c}

        def _M_element_from_F(self, T):
            M = self._algebra._ambient.M()
            return M.sum_of_terms(self._F_to_M_coefficients(T).items())

        def _check_fiber_constancy(self, q_coefficients, degree):
            """Return tableau coefficients, raising if Q coefficients vary."""
            result = {}
            for T, fiber in self._fibers(degree).items():
                values = [q_coefficients.get(G, self.base_ring().zero())
                          for G in fiber]
                if not values:
                    continue
                if any(c != values[0] for c in values[1:]):
                    witness = next(
                        (fiber[i], values[i])
                        for i in range(1, len(fiber))
                        if values[i] != values[0]
                    )
                    raise ValueError(
                        "the proposed tableau span is not closed: Q-coefficients "
                        "are not constant on the RSK fiber of {}; witnesses "
                        "{} (coefficient {}) and {} (coefficient {})".format(
                            T, fiber[0], values[0], witness[0], witness[1]
                        )
                    )
                if values[0]:
                    result[T] = values[0]
            return result

        def _MCSym_elt_to_F( self, MCSym_elt ):
            # return the F-expansion of an element of MultisetMulticompositions
            # assertion fails if `MCSym_elt` is not in the subspace spanned
            # by the F_T
            Q = self._algebra._ambient.Q()
            MM = MultisetMulticompositions()
            elt = Q(MCSym_elt)
            out = self.zero()
            while elt:
                (pi, c) = elt.leading_item()
                T = pi.RSK()[0]
                assert(all(c==elt.coefficient(MM(ga)) for ga in self._fiber(T)))
                elt -= Q.sum_of_terms((ga,c) for ga in self._fiber(T))
                out += c*self(T)
            return out

        def _MCSym_elt_to_F(self, MCSym_elt):
            Q = self._algebra._ambient.Q()
            elt = Q(MCSym_elt)
            out = self.zero()

            MM = elt.parent().basis().keys()

            while elt:
                (pi, c) = elt.leading_item()
                T = pi.RSK()[0]
                print(" tab = ",T, " c = ", c)
                fiber = [MM(ga) for ga in self._fiber(T)]
                print([(ga, elt.coefficient(ga)) for ga in fiber])
                assert all(c == elt.coefficient(ga) for ga in fiber)

                elt -= Q.sum_of_terms((ga, c) for ga in fiber)
                out += c * self(T)

            return out

        # ---- Hopf operations inherited from the ambient M basis -------

        def product_on_basis(self, T, U):
            M = self._algebra._ambient.M()
            mT = self._F_to_M_coefficients(T)
            mU = self._F_to_M_coefficients(U)

            product = M.zero()
            for P, a in mT.items():
                for Q, b in mU.items():
                    product += (self.base_ring()(a) * self.base_ring()(b)
                                * M.product(M.monomial(P),M.monomial(Q)))

            q_coefficients = self._M_to_Q_coefficients(
                product.monomial_coefficients(copy=False)
            )
            tableau_coefficients = self._check_fiber_constancy(
                q_coefficients, T.size() + U.size()
            )
            return self.sum_of_terms(tableau_coefficients.items())

        def product_on_basis(self, T, U):
            M = self._algebra._ambient.M()
            mprod = self(T).to_multi_composition_function()*\
                        self(U).to_multi_composition_function()
            return self._MCSym_elt_to_F(mprod)

        def coproduct_on_basis(self, T):
            M = self._algebra._ambient.M()
            MT = M.tensor_square()
            delta = MT.zero()

            for P, coeff in self._F_to_M_coefficients(T).items():
                delta += self.base_ring()(coeff) * M.monomial(P).coproduct()

            q_tensor = defaultdict(self.base_ring().zero)
            for (P, Q), coeff in delta.monomial_coefficients(copy=False).items():
                for G_key, mu_P in _star_mobius_values(P).items():
                    G = MultisetMulticompositions()(
                        [list(B) for B in G_key]
                    )
                    for H_key, mu_Q in _star_mobius_values(Q).items():
                        H = MultisetMulticompositions()(
                            [list(B) for B in H_key]
                        )
                        q_tensor[(G, H)] += (
                            coeff * self.base_ring()(mu_P)
                            * self.base_ring()(mu_Q)
                        )

            q_tensor = {key: c for key, c in q_tensor.items() if c}
            n = T.size()
            tableau_coefficients = {}
            for i in range(n + 1):
                left_fibers = self._fibers(i)
                right_fibers = self._fibers(n - i)
                for S, left in left_fibers.items():
                    for U, right in right_fibers.items():
                        values = [
                            q_tensor.get((G, H), self.base_ring().zero())
                            for G in left for H in right
                        ]
                        if not values:
                            continue
                        if any(c != values[0] for c in values[1:]):
                            raise ValueError(
                                "the proposed tableau span is not a coideal: "
                                "Q-tensor coefficients are not constant on "
                                "the fiber pair ({}, {})".format(S, U)
                            )
                        if values[0]:
                            tableau_coefficients[(S, U)] = values[0]

            return self.tensor_square().sum_of_terms(
                tableau_coefficients.items()
            )
        
        class Element(CombinatorialFreeModule.Element):

            def to_multi_composition_function(self):
                F = self.parent()
                M = F._algebra._ambient.M()
                return M.sum(c*F._M_element_from_F(T) for (T, c) in self)

    class Monomial(Basis):

        _prefix = "M"
        _basis_name = "Monomial"

        def _coerce_map_from_(self, R):
            if R is self._algebra.F():
                return True
            return super()._coerce_map_from_(R)

        def _element_constructor_(self, x):
            if hasattr(x, 'parent') and x.parent() is self._algebra.F():
                return self._from_F(x)
            return super()._element_constructor_(x)

        def _F_to_M_on_basis(self, T):
            r"""
            Convert F[T] to the monomial basis.
            """
            return self.sum_of_terms(
                (S, self.base_ring().one())
                for S in _tableau_coarsenings(T)
            )

        def _M_to_F_on_basis(self, T):
            r"""
            Convert M[T] to the fundamental basis using Möbius inversion.
            """
            F = self._algebra.F()

            return F.sum_of_terms(
                (S, self.base_ring()(mu))
                for S, mu in _tableau_mobius_values(T).items()
            )

        def _to_F(self, x):
            r"""
            Convert an arbitrary monomial-basis element to F coordinates.
            """
            F = self._algebra.F()

            return F.sum(
                c * self._M_to_F_on_basis(T)
                for T, c in x
            )

        def _from_F(self, x):
            r"""
            Convert an arbitrary fundamental-basis element to M coordinates.
            """
            return self.sum(
                c * self._F_to_M_on_basis(T)
                for T, c in x
            )

        # --------------------------------------------------------------
        # Hopf operations transported through the fundamental basis
        # --------------------------------------------------------------

        def product_on_basis(self, T, U):
            F = self._algebra.F()

            product = (
                F(self._M_to_F_on_basis(T))
                * F(self._M_to_F_on_basis(U))
            )

            return self._from_F(product)

        def product_on_basis(self, T, U):
            product = (
                self._M_to_F_on_basis(T)
                * self._M_to_F_on_basis(U)
            )
            return self._from_F(product)

        def coproduct_on_basis(self, T):
            F = self._algebra.F()

            delta = F(self._M_to_F_on_basis(T)).coproduct()

            return self.tensor_square().sum_of_terms(
                (
                    (S, U),
                    self.base_ring()(c)
                )
                for (S, U), c in delta
            )

        def to_fundamental(self, x=None):
            """
            Convert a monomial-basis element to the fundamental basis.

            If x is None, convert self.
            """
            if x is None:
                x = self
            return self._to_F(x)

        def from_fundamental(self, x):
            """
            Convert a fundamental-basis element to the monomial basis.
            """
            return self._from_F(x)

        class Element(CombinatorialFreeModule.Element):

            def to_fundamental(self):
                return self.parent()._to_F(self)

    F = Fundamental
    M = Monomial