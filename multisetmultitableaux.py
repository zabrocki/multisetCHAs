from itertools import product as cartesian_product, count

from sage.structure.list_clone import ClonableList
from sage.structure.parent import Parent
from sage.structure.unique_representation import UniqueRepresentation
from sage.categories.sets_cat import Sets
from sage.rings.integer_ring import ZZ
from sage.combinat.combinat import stirling_number1, stirling_number2
from sage.categories.finite_enumerated_sets import FiniteEnumeratedSets
from sage.categories.infinite_enumerated_sets import InfiniteEnumeratedSets

def fubini(n):
    if n==0:
        return 1
    return sum(stirling_number2(n,k)*factorial(k) for k in range(n+1))

def _positive_compositions(n, k):
    """Yield compositions of n into k positive parts."""
    if k == 0:
        if n == 0:
            yield ()
        return

    if n < k:
        return

    if k == 1:
        yield (n,)
        return

    for a in range(1, n - k + 2):
        for rest in _positive_compositions(n - a, k - 1):
            yield (a,) + rest


def _weak_compositions(n, k):
    """Yield weak compositions of n into k nonnegative parts."""
    if k == 0:
        if n == 0:
            yield ()
        return

    if k == 1:
        yield (n,)
        return

    for a in range(n + 1):
        for rest in _weak_compositions(n - a, k - 1):
            yield (a,) + rest


def _multiset_multicompositions_of_size(n):
    """
    Generate all packed multiset multicompositions of total size n.

    Each object is represented internally as a tuple of tuples.
    """
    if n == 0:
        yield ()
        return

    # k is the size of the packed alphabet.
    for k in range(1, n + 1):

        # Multiplicity of each letter.
        for multiplicities in _positive_compositions(n, k):

            # r is the number of blocks.
            for r in range(1, n + 1):

                # Distribute the occurrences of each letter among
                # the r ordered blocks.
                distributions = [
                    list(_weak_compositions(m, r))
                    for m in multiplicities
                ]

                for columns in cartesian_product(*distributions):
                    blocks = []

                    for i in range(r):
                        block = []
                        for j in range(k):
                            block.extend(
                                [j + 1] * columns[j][i]
                            )

                        if block:
                            blocks.append(tuple(block))

                    if len(blocks) == r:
                        yield tuple(blocks)

def _multiset_multicompositions_of_size_and_length(n, length):
    """
    Generate all packed multiset multicompositions of total size n
    and length ``length``.
    """
    if n == 0:
        if length == 0:
            yield ()
        return

    if length == 0 or length > n:
        return

    # r is the size of the packed alphabet.
    for r in range(1, n + 1):

        # Multiplicity of each letter.
        for multiplicities in _positive_compositions(n, r):

            # Distribute the occurrences of each letter among
            # the fixed number of ordered blocks.
            distributions = [
                list(_weak_compositions(m, length))
                for m in multiplicities
            ]

            for columns in cartesian_product(*distributions):
                blocks = []

                for i in range(length):
                    block = []
                    for j in range(r):
                        block.extend([j + 1] * columns[j][i])

                    if block:
                        blocks.append(tuple(block))

                if len(blocks) == length:
                    yield tuple(blocks)

def _standardize_blocks(blocks):
    """
    Standardize a list of blocks by replacing its letters
    with 1, 2, ..., k in increasing order.
    """
    letters = sorted(set(
        a for block in blocks for a in block
    ))
    relabel = {a: i + 1 for i, a in enumerate(letters)}

    return [
        sorted(relabel[a] for a in block)
        for block in blocks
    ]

class MultisetMulticomposition(ClonableList):
    """
    A packed multiset multicomposition.

    This is an ordered sequence of nonempty multisets of positive
    integers. Entries in each block are sorted, repetitions are
    allowed, and the support is {1,...,k} for some k.
    """

    def __init__(self, parent, blocks=None, check=True):
        if blocks is None:
            # Direct construction: MultisetMulticomposition(blocks)
            blocks = parent
            parent = MultisetMulticompositions()
        blocks = [
            tuple(sorted(ZZ(a) for a in B))
            for B in blocks
        ]
        ClonableList.__init__(self, parent, blocks, check=check)

    def check(self):
        for B in self:
            if not isinstance(B, tuple) or not B:
                raise ValueError("blocks must be nonempty tuples")
            if tuple(sorted(B)) != B:
                raise ValueError("entries in each block must be sorted")
            if any(a <= 0 for a in B):
                raise ValueError("entries must be positive integers")

        entries = [a for B in self for a in B]
        support = sorted(set(entries))

        if support != list(range(1, len(support) + 1)):
            raise ValueError("the support must be packed")

        n = self.parent().n()
        if n is not None and len(entries) != n:
            raise ValueError("incorrect total size")

        k = self.parent().k()
        if k is not None and len(self) != k:
            raise ValueError("incorrect length")

    def _repr_(self):
        return repr([list(B) for B in self])

    def size(self):
        """Return the total number of entries, counting multiplicity."""
        return sum(len(B) for B in self)

    def alphabet_size(self):
        """Return the size of the packed alphabet."""
        return len(set(a for B in self for a in B))

    def length(self):
        """Return the length of the multicomposition."""
        return len(self)

    def standardize(self):
        """Return the standardization of this multiset multicomposition."""
        entries = sorted(set(a for B in self for a in B))
        rank = {a: i + 1 for i, a in enumerate(entries)}

        return MultisetMulticompositions()(
            [[rank[a] for a in B] for B in self]
        )

    def RSK(self):
        r"""
        Return the row-insertion RSK pair of this multiset multicomposition.

        Each block is treated as one letter, ordered by ordinary
        lexicographic order on its tuple of entries.  Row insertion bumps
        the first entry strictly larger than the incoming block.

        The insertion tableau is returned as a ``MultisetTableau``;
        the recording tableau is returned as an immutable tuple of rows.
        """
        P = []
        Q = []

        for i, block in enumerate(self, start=1):
            x = tuple(block)
            row = 0

            while True:
                if row == len(P):
                    P.append([x])
                    Q.append([i])
                    break

                j = 0
                while j < len(P[row]) and not (x < P[row][j]):
                    j += 1

                if j == len(P[row]):
                    P[row].append(x)
                    Q[row].append(i)
                    break

                P[row][j], x = x, P[row][j]
                row += 1

        insertion_tableau = MultisetTableaux()(P)
        recording_tableau = tuple(tuple(row) for row in Q)
        return insertion_tableau, recording_tableau

    rsk = RSK

    def product(self, other):
        r"""
        Return the overlapping shuffle product.

        The blocks of the second factor are shifted to make the
        alphabets disjoint. Blocks may be interleaved, or one block
        from each factor may be merged.
        """
        if not isinstance(other, MultisetMulticomposition):
            other = MultisetMulticompositions()(other)

        P = tuple(tuple(B) for B in self)
        shift = self.alphabet_size()
        Q = tuple(
            tuple(a + shift for a in B)
            for B in other
        )

        k = len(P)
        ell = len(Q)

        def recurse(i, j):
            if i == k and j == ell:
                return {()}

            result = set()

            if i < k:
                result.update(
                    (P[i],) + tail
                    for tail in recurse(i + 1, j)
                )

            if j < ell:
                result.update(
                    (Q[j],) + tail
                    for tail in recurse(i, j + 1)
                )

            if i < k and j < ell:
                merged = tuple(sorted(P[i] + Q[j]))
                result.update(
                    (merged,) + tail
                    for tail in recurse(i + 1, j + 1)
                )

            return result

        C = MultisetMulticompositions(self.size() + other.size())

        return {
            C([list(B) for B in S]): 1
            for S in recurse(0, 0)
        }

    def coproduct(self):
        """
        Return the deconcatenation coproduct, standardizing
        the two factors independently.
        """
        from collections import defaultdict

        result = defaultdict(int)
        MM = MultisetMulticompositions()

        for i in range(len(self) + 1):
            left = _standardize_blocks(list(self[:i]))
            right = _standardize_blocks(list(self[i:]))

            L = MM(left)
            R = MM(right)

            result[(L, R)] += 1

        return dict(result)

class MultisetMulticompositions_all(UniqueRepresentation, Parent):
    """
    The infinite parent of all packed multiset multicompositions.
    """

    Element = MultisetMulticomposition

    def __init__(self):
        Parent.__init__(
            self,
            category=InfiniteEnumeratedSets()
        )

    def _repr_(self):
        return "Multiset multicompositions"

    def n(self):
        return None

    def _element_constructor_(self, x):
        if isinstance(x, MultisetMulticomposition):
            if x.parent() is self:
                return x
            x = [list(B) for B in x]

        return self.element_class(self, x)

    def __iter__(self):
        n = 0
        while True:
            yield from MultisetMulticompositions_n(n)
            n += 1

    def k(self):
        return None

class MultisetMulticompositions_n(UniqueRepresentation, Parent):
    """
    The finite parent of packed multiset multicompositions of size n.
    """

    Element = MultisetMulticomposition

    def __init__(self, n):
        self._n = ZZ(n)
        if self._n < 0:
            raise ValueError("n must be nonnegative")

        Parent.__init__(
            self,
            category=FiniteEnumeratedSets()
        )

    def _repr_(self):
        return "Multiset multicompositions of size {}".format(self._n)

    def n(self):
        return self._n

    def _element_constructor_(self, x):
        if isinstance(x, MultisetMulticomposition):
            if x.parent() is self:
                return x
            x = [list(B) for B in x]

        return self.element_class(self, x)

    def __iter__(self):
        for P in _multiset_multicompositions_of_size(self._n):
            yield self.element_class(
                self, [list(B) for B in P]
            )

    def cardinality(self):
        if self._n==0:
            return 1
        return sum(stirling_number1(self._n,k)*fubini(k)**2\
            for k in range(self._n+1))//factorial(self._n)

    def k(self):
        return None

class MultisetMulticompositions_nk(UniqueRepresentation, Parent):
    """
    The finite parent of packed multiset multicompositions
    of size n and length k.
    """

    Element = MultisetMulticomposition

    def __init__(self, n, k):
        self._n = ZZ(n)
        self._k = ZZ(k)

        if self._n < 0:
            raise ValueError("n must be nonnegative")
        if self._k < 0:
            raise ValueError("k must be nonnegative")

        Parent.__init__(
            self,
            category=FiniteEnumeratedSets()
        )

    def _repr_(self):
        return ("Multiset multicompositions of size {} "
                "and length {}").format(self._n, self._k)

    def n(self):
        return self._n

    def k(self):
        return self._k

    def _element_constructor_(self, x):
        if isinstance(x, MultisetMulticomposition):
            if x.parent() is self:
                return x
            x = [list(B) for B in x]

        return self.element_class(self, x)

    def __iter__(self):
        for P in _multiset_multicompositions_of_size_and_length(
                self._n, self._k):
            yield self.element_class(
                self, [list(B) for B in P]
            )

    def cardinality(self):
        return sum(1 for _ in self)


class MultisetMulticompositions(UniqueRepresentation):
    """
    The parent constructor for multiset multicompositions.

    INPUT:

    - ``n`` -- optional nonnegative integer specifying total size.
    - ``k`` -- optional nonnegative integer specifying length.

    If neither is specified, return the infinite parent.
    If only n is specified, return the finite parent of size n.
    If both are specified, return the finite parent of size n
    and length k.
    """

    @staticmethod
    def __classcall_private__(cls, n=None, k=None):
        if n is None:
            if k is not None:
                raise ValueError("k cannot be specified without n")
            return MultisetMulticompositions_all()

        if k is None:
            return MultisetMulticompositions_n(n)

        return MultisetMulticompositions_nk(n, k)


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
        if isinstance(x, MultisetTableau):
            if x.parent() is self:
                return x
            x = [[list(B) for B in row] for row in x]
        return self.element_class(self, x)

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
