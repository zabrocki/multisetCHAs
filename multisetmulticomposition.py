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
        Return the RSK pair obtained by row-inserting the blocks.

        Each block is regarded as a single letter.  The alphabet of
        blocks is ordered by length-lexicographic order: ``B < C`` if
        ``len(B) < len(C)``, or if they have the same length and
        ``B`` is lexicographically smaller than ``C``.

        Ordinary row insertion is used, bumping the first entry in a
        row that is strictly larger than the incoming block.  Thus
        the rows of the insertion tableau are weakly increasing and
        its columns are strictly increasing.

        OUTPUT:

        A pair ``(P, Q)`` of immutable tableaux, each represented as
        a tuple of rows, with each row itself a tuple.  The entries
        of ``P`` are the original block-tuples; the entries of ``Q``
        are the integers recording the positions of the blocks in
        the original multiset multicomposition.

        The immutable representation makes ``P`` suitable for use
        as a dictionary key when grouping elements into RSK fibers.

        EXAMPLES::

            sage: MM = MultisetMulticompositions()
            sage: MM([(2,), (1,)]).RSK()
            ((((1,),), ((2,),)), ((1,), (2,)))
            sage: MM([(1,), (1,)]).RSK()
            ((((1,), (1,)),), ((1, 2),))

        """
        P = []
        Q = []

        for i, block in enumerate(self, start=1):
            x = tuple(block)
            x_key = (len(x), x)
            row = 0

            # Insert x into the first row, bumping the first entry
            # strictly greater than x.  Continue with the bumped
            # entry in the next row.
            while True:
                if row == len(P):
                    P.append([x])
                    Q.append([i])
                    break

                j = 0
                while (j < len(P[row])
                       and not (x_key < (len(P[row][j]), P[row][j]))):
                    j += 1

                if j == len(P[row]):
                    P[row].append(x)
                    Q[row].append(i)
                    break

                P[row][j], x = x, P[row][j]
                x_key = (len(x), x)
                row += 1

        return (tuple(tuple(row) for row in P),
                tuple(tuple(row) for row in Q))

    def RSK(self):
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

        return (tuple(tuple(row) for row in P),
                tuple(tuple(row) for row in Q))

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
#    def coproduct(self):
#        r"""
#        Return the deconcatenation coproduct.

#        Every cut is standardized independently. Contributions from
#        different cuts giving the same tensor pair are added.
#        """
#        result = {}

#        for i in range(len(self) + 1):
#            left = MultisetMulticompositions()(
#                self[:i]
#            ).standardize()

#            right = MultisetMulticompositions()(
#                self[i:]
#            ).standardize()

#            key = (left, right)
#            result[key] = result.get(key, 0) + 1

#        return result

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
