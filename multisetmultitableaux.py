from itertools import product as cartesian_product, count

from sage.structure.list_clone import ClonableList
from sage.structure.parent import Parent
from sage.structure.unique_representation import UniqueRepresentation
from sage.categories.sets_cat import Sets
from sage.rings.integer_ring import ZZ
from sage.combinat.combinat import stirling_number1, stirling_number2
from sage.categories.finite_enumerated_sets import FiniteEnumeratedSets
from sage.categories.infinite_enumerated_sets import InfiniteEnumeratedSets

# -------------------------------------------------------------------------
# Multiset tableaux
# -------------------------------------------------------------------------

class MultisetTableau(ClonableList):
    r"""
    A semistandard tableau whose entries are nonempty multisets of
    positive integers.

    An entry is represented by a weakly increasing tuple.  The alphabet
    of entries is ordered by ordinary lexicographic order on these tuples.
    Rows are weakly increasing and columns are strictly increasing.
    The row lengths form a partition, and the union of the integers
    appearing in all entries is packed.

    The size is the total number of integers inside the entries (with
    multiplicity), rather than the number of cells.
    """

    def __init__(self, parent, rows=None, check=True):
        if rows is None:
            rows = parent
            parent = MultisetTableaux()
        rows = [tuple(tuple(ZZ(a) for a in B) for B in row)
                for row in rows]
        ClonableList.__init__(self, parent, rows, check=check)

    def check(self):
        # Validate entries and weak increase along rows.
        for row in self:
            if not row:
                raise ValueError("tableau rows must be nonempty")
            for B in row:
                if not B:
                    raise ValueError("tableau entries must be nonempty multisets")
                if any(a <= 0 for a in B):
                    raise ValueError("tableau entries must be positive integers")
                if tuple(sorted(B)) != B:
                    raise ValueError("integers within each entry must be sorted")
            if any(row[j] > row[j + 1] for j in range(len(row) - 1)):
                raise ValueError("rows must be weakly increasing lexicographically")

        # The shape must be a partition.
        if any(len(self[i]) < len(self[i + 1])
               for i in range(len(self) - 1)):
            raise ValueError("row lengths must form a partition")

        # Strict increase down columns.
        for i in range(len(self) - 1):
            for j in range(len(self[i + 1])):
                if not self[i][j] < self[i + 1][j]:
                    raise ValueError("columns must be strictly increasing lexicographically")

        entries = [a for row in self for B in row for a in B]
        support = sorted(set(entries))
        if support != list(range(1, len(support) + 1)):
            raise ValueError("the union of the entries must have packed support")

        n = self.parent().n()
        if n is not None and len(entries) != n:
            raise ValueError("incorrect total size")

    def _repr_(self):
        return "[" + ", ".join(
            repr([list(B) for B in row]) for row in self
        ) + "]"

    def size(self):
        """Return the total number of integers in all cells."""
        return sum(len(B) for row in self for B in row)

    def number_of_cells(self):
        """Return the number of tableau cells."""
        return sum(len(row) for row in self)

    def shape(self):
        """Return the partition giving the row lengths."""
        return tuple(len(row) for row in self)

    def weight(self):
        """Return the multiplicity of each integer in the entries."""
        from collections import Counter
        return dict(Counter(a for row in self for B in row for a in B))

    def RSK_inverse(self, Q):
        r"""
        Return the multiset multicomposition obtained by inverse RSK.

        INPUT:

        - ``Q`` -- a standard tableau (either a Sage StandardTableau
          or a tuple of tuples representing its rows).

        The tableau ``self`` is the insertion tableau P. The standard
        tableau Q records the order in which the blocks were inserted.

        OUTPUT:

        A MultisetMulticomposition obtained by reverse row insertion.

        EXAMPLES::

            sage: MM = MultisetMulticompositions()
            sage: x = MM([(2,), (1,)])
            sage: P, Q = x.RSK()
            sage: MultisetTableaux()(P).RSK_inverse(Q) == x
            True

            sage: x = MM([(1,), (1,)])
            sage: P, Q = x.RSK()
            sage: MultisetTableaux()(P).RSK_inverse(Q) == x
            True

            sage: x = MM([(1,2,2), (2,)])
            sage: P, Q = x.RSK()
            sage: MultisetTableaux()(P).RSK_inverse(Q) == x
            True

        """
        # Convert Q to a mutable list of lists. This works both for
        # Sage StandardTableau elements and tuples of tuples.
        Q = [list(row) for row in Q]

        # Make a mutable copy of the insertion tableau.
        P = [[tuple(block) for block in row] for row in self]

        n = sum(len(row) for row in Q)
        word = [None] * n

        # Process the entries of Q in decreasing order.
        for i in range(n, 0, -1):

            # Find the cell containing i.
            found = False
            for r, row in enumerate(Q):
                for c, entry in enumerate(row):
                    if entry == i:
                        found = True
                        break
                if found:
                    break

            if not found:
                raise ValueError("Q must be a standard tableau")

            # Remove the corresponding entry from P and Q.
            x = P[r].pop(c)
            Q[r].pop(c)

            # Reverse bump through the rows above.
            for k in range(r - 1, -1, -1):

                # Find the rightmost entry strictly smaller than x.
                j = len(P[k]) - 1
                while j >= 0 and not (P[k][j] < x):
                    j -= 1

                if j < 0:
                    raise ValueError("P and Q are not a valid RSK pair")

                # Reverse the bump.
                P[k][j], x = x, P[k][j]

            # The block x was the i-th block of the original word.
            word[i - 1] = x

            # Remove an empty row, if necessary.
            if not P[r]:
                P.pop(r)
                Q.pop(r)

         return MultisetMulticompositions()(word)


class MultisetTableaux_all(UniqueRepresentation, Parent):
    """The infinite enumerated set of all packed multiset tableaux."""

    Element = MultisetTableau

    def __init__(self):
        Parent.__init__(self, category=InfiniteEnumeratedSets())

    def _repr_(self):
        return "Multiset tableaux"

    def n(self):
        return None

    def _element_constructor_(self, x):
        """
        Construct an element with this parent.
        """
        if isinstance(x, MultisetTableau):
            if x.parent() is self:
                return x
            x = [[list(B) for B in row] for row in x]
        return self.element_class(self, x)

    def _coerce_map_from_(self, R):
        """
        Allow coercion from finite-degree multiset multitableaux.
        """
        return isinstance(R, MultisetTableau_n)

    def __iter__(self):
        n = 0
        while True:
            yield from MultisetTableaux_n(n)
            n += 1


class MultisetTableaux_n(UniqueRepresentation, Parent):
    """The finite enumerated set of packed multiset tableaux of size n."""

    Element = MultisetTableau

    def __init__(self, n):
        self._n = ZZ(n)
        if self._n < 0:
            raise ValueError("n must be nonnegative")
        Parent.__init__(self, category=FiniteEnumeratedSets())

    def _repr_(self):
        return "Multiset tableaux of size {}".format(self._n)

    def n(self):
        return self._n

    def _element_constructor_(self, x):
        if isinstance(x, MultisetTableau):
            if x.parent() is self:
                return x
            x = [[list(B) for B in row] for row in x]
        return self.element_class(self, x)

    def __iter__(self):
        # RSK is a bijection between words in the totally ordered block
        # alphabet and pairs (P,Q).  Taking the image of all packed
        # multiset multicompositions of size n therefore enumerates every
        # insertion tableau of size n exactly once after deduplication.
        seen = set()
        for gamma in MultisetMulticompositions(self._n):
            P, _ = gamma.RSK()
            key = tuple(tuple(tuple(B) for B in row) for row in P)
            if key not in seen:
                seen.add(key)
                yield self.element_class(self, key)

    def cardinality(self):
        return sum(1 for _ in self)


class MultisetTableaux(UniqueRepresentation):
    r"""Factory for packed multiset tableaux.

    ``MultisetTableaux()`` is the infinite parent, while
    ``MultisetTableaux(n)`` is the finite parent of tableaux of size n.
    """

    @staticmethod
    def __classcall_private__(cls, n=None):
        if n is None:
            return MultisetTableaux_all()
        return MultisetTableaux_n(n)
