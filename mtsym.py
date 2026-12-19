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

    _shorthands = ('F',)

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

    class Fundamental(Basis):

        _prefix = "F"
        _basis_name = "Fundamental"
        # ---- RSK fibers and basis changes -----------------------------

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
            elt = Q(MCSym_elt)
            out = self.zero()
            while elt:
                (pi, c) = elt.leading_item()
                T = pi.RSK()[0]
                assert(all(c==elt.coefficient(ga) for ga in self._fiber(T)))
                elt -= Q.sum_of_terms((ga,c) for ga in self._fiber(T))
                out += c*self(T)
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

    F = Fundamental
