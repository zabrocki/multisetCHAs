from sage.misc.bindable_class import BindableClass
from sage.categories.hopf_algebras import HopfAlgebras
from sage.categories.realizations import Category_realization_of_parent
from sage.combinat.free_module import CombinatorialFreeModule
from sage.structure.parent import Parent
from sage.structure.unique_representation import UniqueRepresentation

class SetMultipartitionFunctions(UniqueRepresentation, Parent):

    def __init__(self, R):
        category = HopfAlgebras(R).Graded().Connected()
        Parent.__init__(
            self,
            base=R,
            category=category.WithRealizations()
        )

    def _repr_(self):
        return "Set multipartition functions over {}".format(
            self.base_ring()
        )

    def a_realization(self):
        return self.M()

    _shorthands = ('M',)

    class Bases(Category_realization_of_parent):

        def super_categories(self):
            R = self.base().base_ring()

            cat = HopfAlgebras(R).Graded().WithBasis()
            cat = cat.Graded().Connected()

            return [
                self.base().Realizations(),
                HopfAlgebras(R).Graded().Realizations(),
                cat
            ]

    class Basis(CombinatorialFreeModule, BindableClass):

        def __init__(self, A):
            self._algebra = A

            def sorting_key(P):
                return (P.size(), tuple(tuple(B) for B in P))

            CombinatorialFreeModule.__init__(
                self,
                A.base_ring(),
                SetMultipartitions(),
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
            """
            Interpret bracket notation as a set multipartition.

            For example: M[[[1,2], [1,2], [1,3]]].
            """
            return self.monomial(SetMultipartitions()(P))

        def _element_constructor_(self, x):
            """
            Allow M([[1,2], [1,2]]) as well as M[...].
            """
            if isinstance(x, (list, tuple, SetMultipartition)):
                try:
                    P = SetMultipartitions()(x)
                    return self.monomial(P)
                except (TypeError, ValueError):
                    pass

            return super()._element_constructor_(x)

        def one_basis(self):
            return SetMultipartitions()([])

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
                + self.monomial(SetMultipartitions()([[1]]))
                + 2 * self.monomial(
                    SetMultipartitions()([[1], [2]])
                )
            )

    class monomial(Basis):

        _prefix = "m"
        _basis_name = "monomial"

        def product_on_basis(self, P, Q):
            result = P.product(Q)
            return self.sum_of_terms(
                (R, self.base_ring()(c))
                for R, c in result.items()
            )

        def coproduct_on_basis(self, P):
            T = self.tensor_square()
            result = P.coproduct()

            return T.sum_of_terms(
                ((L, R), self.base_ring()(c))
                for (L, R), c in result.items()
            )

    m = monomial

class SetMultipartitionFunctions_dual(UniqueRepresentation, Parent):
    """
    Graded dual Hopf algebra of SetMultipartitionFunctions.

    The Complete basis is dual to the monomial basis.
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
            "Dual Hopf algebra of set multipartition functions "
            "over {}".format(self.base_ring())
        )

    def a_realization(self):
        return self.complete()

    _shorthands = ('c',)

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
                SetMultipartitions(),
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
            P = SetMultipartitions()(P)
            return self.monomial(P)

        def _element_constructor_(self, x):
            if isinstance(
                x, (list, tuple, SetMultipartition)
            ):
                try:
                    P = SetMultipartitions()(x)
                    return self.monomial(P)
                except (TypeError, ValueError):
                    pass

            return super()._element_constructor_(x)

        def one_basis(self):
            return SetMultipartitions()([])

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
                + self.monomial(SetMultipartitions()([[1]]))
                + 2 * self.monomial(
                    SetMultipartitions()([[1], [2]])
                )
            )

    class complete(Basis):

        _prefix = "c"
        _basis_name = "complete"

        def product_on_basis(self, P, Q):
            """
            Product dual to the monomial coproduct.

            [C_R](C_P * C_Q) = [M_P # M_Q] Delta(M_R).
            """
            n = P.size() + Q.size()
            result = {}

            for R in SetMultipartitions(n):
                c = R.coproduct().get((P, Q), 0)

                if c:
                    result[R] = self.base_ring()(c)

            return self.sum_of_terms(result.items())

        def coproduct_on_basis(self, R):
            """
            Coproduct dual to the monomial product.

            [C_P # C_Q] Delta(C_R) = [M_R](M_P * M_Q).
            """
            T = self.tensor_square()
            n = R.size()
            result = {}

            for i in range(n + 1):
                left_indices = SetMultipartitions(i)
                right_indices = SetMultipartitions(n - i)

                for P in left_indices:
                    for Q in right_indices:
                        c = P.product(Q).get(R, 0)

                        if c:
                            key = (P, Q)
                            result[key] = (
                                result.get(key, self.base_ring().zero())
                                + self.base_ring()(c)
                            )

            return T.sum_of_terms(
                (key, c) for key, c in result.items() if c
            )

    c = complete
