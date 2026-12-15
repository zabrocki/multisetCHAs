from sage.combinat.combinat import CombinatorialElement
from sage.categories.enumerated_sets import EnumeratedSets
from sage.structure.parent import Parent
from sage.structure.unique_representation import UniqueRepresentation
from sage.rings.integer import Integer
from sage.combinat.partition import Partition
from sage.sets.set import Set

"""
An Multipartition is a data structure of a multiset whose elements
are either sets or multisets.  The choice of name is to distinguish this
data structure from a SetPartition where the entries must be sets and
the sets are not allowed to repeat.

This data structure will come in two flavors SetMultipartitions
(multipartitions whose elements are sets) and MultisetMultipartitions
(multipartitions whose elements are multisets).

This file contains the description of the class of MultisetMultipartitions.
"""

# ============================================================
# Helper functions
# ============================================================

def _canonical_multiset_multipartition(P):
    """
    Return the canonical tuple representation of a multiset
    partition.

    Blocks are sorted, and the blocks themselves are sorted.
    """
    return tuple(sorted(tuple(sorted(B)) for B in P))


def _positive_compositions(n, d):
    """
    Generate positive integer compositions of n with d parts.
    """
    if d == 0:
        if n == 0:
            yield ()
        return

    if d == 1:
        if n >= 1:
            yield (n,)
        return

    for i in range(1, n - d + 2):
        for tail in _positive_compositions(n - i, d - 1):
            yield (i,) + tail


def _set_partition_indices(n):
    """
    Generate all set partitions of {0,...,n-1}.

    A recursive restricted-growth construction is used.
    Each set partition is generated exactly once.
    """
    blocks = []

    def recurse(i):
        if i == n:
            yield tuple(tuple(B) for B in blocks)
            return

        # Insert i into an existing block.
        for j in range(len(blocks)):
            blocks[j].append(i)
            yield from recurse(i + 1)
            blocks[j].pop()

        # Create a new block.
        blocks.append([i])
        yield from recurse(i + 1)
        blocks.pop()

    yield from recurse(0)


def multiset_multipartition_iterator(n):
    """
    Generate all multiset multipartitions with exactly n entries.

    The entries are positive integers, and the distinct
    entries are {1,...,d} for some 0 <= d <= n.

    Each multiset multipartition is represented as a canonical
    tuple of tuples.
    """
    if n < 0:
        return

    if n == 0:
        yield ()
        return

    result = set()

    # Enumerate all possible contents.
    for d in range(1, n + 1):
        for content in _positive_compositions(n, d):

            # Construct the underlying multiset.
            values = tuple(
                i
                for i, multiplicity in enumerate(content, start=1)
                for _ in range(multiplicity)
            )

            # Partition the labeled occurrences and then
            # forget the labels of equal entries.
            for blocks in _set_partition_indices(n):
                P = tuple(
                    tuple(sorted(values[i] for i in B))
                    for B in blocks
                )
                result.add(_canonical_multiset_multipartition(P))

    yield from sorted(result)


def _is_valid_multiset_multipartition(P):
    """
    Test whether P is a canonicalizable multiset multipartition
    with alphabet {1,...,d} for some d.
    """
    try:
        P = list(P)

        if any(not isinstance(B, (list, tuple)) for B in P):
            return False

        if any(len(B) == 0 for B in P):
            return False

        values = []
        for B in P:
            for x in B:
                if x not in ZZ:
                    return False
                if x <= 0:
                    return False
                values.append(Integer(x))

        if not values:
            return len(P) == 0

        d = max(values)
        return set(values) == set(range(1, d + 1))

    except (TypeError, ValueError):
        return False


# ============================================================
# Element class
# ============================================================

class MultisetMultipartition(CombinatorialElement):
    r"""
    A multiset multipartition.

    A multiset multipartition is a collection of nonempty multisets,
    represented by a tuple of sorted tuples.

    The entries must be positive integers, and the distinct
    entries must be exactly {1,...,d} for some d.

    EXAMPLES::

        sage: MultisetMultipartition([[1,1], [2]])
        {{1, 1}, {2}}

        sage: MultisetMultipartition([[2,1], [1,2]])
        {{1, 2}, {1, 2}}

        sage: MultisetMultipartition([[1,1,2]])
        {{1, 1, 2}}
    """

    @staticmethod
    def __classcall_private__(cls, P):
        """
        Construct a multiset multipartition using the appropriate parent.
        """
        if isinstance(P, MultisetMultipartition):
            return P
        return MultisetMultipartitions()(P)

    def __init__(self, parent, P):
        """
        Initialize the multiset multipartition.
        """
        P = _canonical_multiset_multipartition(P)
        CombinatorialElement.__init__(
            self, parent, [list(B) for B in P]
        )

    def _repr_(self):
        """
        String representation.
        """
        blocks = [
            "{" + ", ".join(str(x) for x in B) + "}"
            for B in self
        ]
        return "{" + ", ".join(blocks) + "}"

    def __hash__(self):
        """
        Hash based on the canonical tuple representation.
        """
        return hash(tuple(tuple(B) for B in self))

    def size(self):
        """
        Return the total number of entries.

        EXAMPLES::

            sage: MultisetMultipartition([[1,1], [2]]).size()
            3
        """
        return sum(len(B) for B in self)

    def content(self):
        """
        Return the content as a tuple of multiplicities.

        EXAMPLES::

            sage: MultisetMultipartition([[1,1], [2]]).content()
            (2, 1)
        """
        d = self.alphabet_size()
        return tuple(
            sum(x == i for B in self for x in B)
            for i in range(1, d + 1)
        )

    def alphabet_size(self):
        """
        Return the number of distinct entries.

        EXAMPLES::

            sage: MultisetMultipartition([[1,1], [2]]).alphabet_size()
            2
        """
        if not self:
            return 0
        return max(x for B in self for x in B)

    def number_of_blocks(self):
        """
        Return the number of blocks.
        """
        return len(self)

    def product(self, other):
        r"""
        Return the product of two multiset multipartitions.

        The entries of ``other`` are shifted by the alphabet
        size of ``self`` before the blocks are combined.

        The product is defined by partial matchings between
        the blocks of the two multiset multipartitions.

        OUTPUT:

        A dictionary mapping multiset multipartitions to integer
        coefficients.

        EXAMPLES::

            sage: P = MultisetMultipartition([[1], [2]])
            sage: P.product(P)
            {{{1}, {2}, {3}, {4}}: 1,
             {{1}, {2, 3}, {4}}: 1,
             {{1}, {2, 4}, {3}}: 1,
             {{1, 3}, {2}, {4}}: 1,
             {{1, 3}, {2, 4}}: 1,
             {{1, 4}, {2}, {3}}: 1,
             {{1, 4}, {2, 3}}: 1}
        """
        if not isinstance(other, MultisetMultipartition):
            other = MultisetMultipartitions()(other)

        r = self.alphabet_size()

        # Shift the entries of the second factor.
        Q = tuple(
            tuple(x + r for x in B)
            for B in other
        )

        P = tuple(tuple(B) for B in self)

        n = len(P)
        m = len(Q)

        result = {}

        def recurse(i, used, blocks):
            if i == n:
                remaining = [
                    Q[j] for j in range(m)
                    if j not in used
                ]

                R = _canonical_multiset_multipartition(
                    blocks + remaining
                )

                result[R] = result.get(R, 0) + 1
                return

            # Leave the current block unmatched.
            recurse(i + 1, used, blocks + [P[i]])

            # Match the current block with an unused block
            # of the second factor.
            for j in range(m):
                if j not in used:
                    B = tuple(sorted(P[i] + Q[j]))

                    recurse(
                        i + 1,
                        used | {j},
                        blocks + [B]
                    )

        recurse(0, set(), [])

        return {
            MultisetMultipartitions()(P): 1
            for P, c in result.items()
        }

    def coproduct(self):
        r"""
        Return the coproduct of a multiset multipartition.

        The blocks are distributed between the two tensor
        factors, and each factor is standardized independently.

        OUTPUT:

        A dictionary mapping pairs of multiset multipartitions
        to integer coefficients.

        EXAMPLES::

            sage: P = MultisetMultipartition([[1, 2], [2, 3]])
            sage: P.coproduct()
            {({}, {{1, 2}, {2, 3}}): 1, ({{1, 2}}, {{1, 2}}): 2, ({{1, 2}, {2, 3}}, {}): 1}
            sage: P = MultisetMultipartition([[1, 2], [1, 2]])
            sage: P.coproduct()
            {({}, {{1, 2}, {1, 2}}): 1, ({{1, 2}}, {{1, 2}}): 1, ({{1, 2}, {1, 2}}, {}): 1}
        """
        from collections import Counter

        P = tuple(tuple(B) for B in self)
        block_counts = Counter(P)

        block_types = list(block_counts)
        multiplicities = [block_counts[B] for B in block_types]

        result = {}

        def recurse(i, left, right):
            if i == len(block_types):
                L = MultisetMultipartitions()(
                    self._standardize_multipartition(left)
                )
                R = MultisetMultipartitions()(
                    self._standardize_multipartition(right)
                )

                key = (L, R)
                result[key] = result.get(key, 0) + 1
                return

            B = block_types[i]
            m = multiplicities[i]

            # Choose how many copies of this block type go left.
            for k in range(m + 1):
                recurse(
                    i + 1,
                    left + [B] * k,
                    right + [B] * (m - k)
                )

        recurse(0, [], [])

        return result

    def to_partition(self):
        """
        The vector of multiplicities of sets appearing in am multipartition
        """
        PPP = [tuple(S) for S in list(self)]
        return Partition(sorted([PPP.count(S) for S in Set(PPP)],reverse=True))

    @staticmethod
    def _standardize_multipartition(P):
        """
        Standardize a multiset partition by replacing its
        distinct entries by 1,2,...,d in increasing order.
        """
        values = sorted(set(
            x for B in P for x in B
        ))

        relabel = {
            x: i + 1 for i, x in enumerate(values)
        }

        return tuple(
            tuple(relabel[x] for x in B)
            for B in P
        )

# ============================================================
# Parent class
# ============================================================

class MultisetMultipartitions(UniqueRepresentation, Parent):
    r"""
    The parent class for multiset multipartitions.

    MultisetMultipartitions(n) returns the finite set of multiset
    multipartitions with n entries.

    MultisetMultipartitions() returns the infinite set of all
    multiset multipartitions.

    EXAMPLES::

        sage: MultisetMultipartitions(3)
        Multiset multipartitions of size 3

        sage: MultisetMultipartitions()
        Multiset multipartitions

        sage: len(MultisetMultipartitions(2))
        4
    """

    Element = MultisetMultipartition

    @staticmethod
    def __classcall_private__(cls, n=None):
        """
        Return the appropriate parent.
        """
        if n is None:
            return MultisetMultipartitions_all()

        return MultisetMultipartitions_n(Integer(n))

    def __init__(self, n=None, is_infinite=False):
        """
        Initialize the parent.
        """
        self.n = n

        if is_infinite:
            Parent.__init__(
                self, category=EnumeratedSets().Infinite()
            )
        else:
            Parent.__init__(
                self, category=EnumeratedSets().Finite()
            )

    def _element_constructor_(self, P):
        """
        Construct a multiset multipartition with this parent.
        """
        if isinstance(P, MultisetMultipartition):
            P = [list(B) for B in P]

        P = list(P)

        if not _is_valid_multiset_multipartition(P):
            raise ValueError("not a multiset multipartition")

        P = _canonical_multiset_multipartition(P)

        elt = self.element_class(
            self, [list(B) for B in P]
        )

        if elt not in self:
            raise ValueError("%s is not in %s" % (elt, self))

        return elt

    def __contains__(self, P):
        """
        Test whether P belongs to this parent.
        """
        if isinstance(P, MultisetMultipartition):
            P = [list(B) for B in P]

        if not _is_valid_multiset_multipartition(P):
            return False

        if self.n is not None:
            return sum(len(B) for B in P) == self.n

        return True


# ============================================================
# Infinite parent
# ============================================================

class MultisetMultipartitions_all(MultisetMultipartitions):
    r"""
    The infinite set of all multiset multipartitions.

    EXAMPLES::

        sage: P = MultisetMultipartitions()
        sage: P
        Multiset multipartitions

        sage: P.first()
        {}

        sage: out = [P.first()]
        sage: for i in range(4):
        ....:    out.append(P.next(out[-1]))
        sage: out
        [{}, {{1}}, {{1}, {1}}, {{1}, {2}}, {{1, 1}}]
    """

    def __init__(self):
        MultisetMultipartitions.__init__(
            self, is_infinite=True
        )

    def _repr_(self):
        return "Multiset multipartitions"

    def __iter__(self):
        """
        Iterate over all multiset multipartitions, ordered by size.
        """
        n = 0

        while True:
            for P in multiset_multipartition_iterator(n):
                yield self.element_class(self, P)
            n += 1

    def _an_element_(self):
        return self.element_class(self, ())

    def subset(self, size=None):
        """
        Return the multiset multipartitions of a specified size.
        """
        if size is None:
            return self
        return MultisetMultipartitions(size)


# ============================================================
# Finite parent
# ============================================================

class MultisetMultipartitions_n(MultisetMultipartitions):
    r"""
    The set of multiset multipartitions with exactly n entries.

    EXAMPLES::

        sage: P = MultisetMultipartitions(3)
        sage: P.cardinality()
        16

        sage: P.list()[:5]
        [{{1}, {1}, {1}},
         {{1}, {1}, {2}},
         {{1}, {1, 1}},
         {{1}, {1, 2}},
         {{1}, {2}, {2}}]
    """

    @staticmethod
    def __classcall_private__(cls, n):
        """
        Standardize the input to ensure unique representation.
        """
        n = Integer(n)

        if n < 0:
            raise ValueError("n must be nonnegative")

        return super().__classcall__(cls, n)

    def __init__(self, n):
        self.n = n
        MultisetMultipartitions.__init__(self, n=n)

    def _repr_(self):
        return "Multiset multipartitions of size %s" % self.n

    def __iter__(self):
        """
        Iterate over all multiset multipartitions of size n.
        """
        for P in multiset_multipartition_iterator(self.n):
            yield self.element_class(self, P)

    def cardinality(self):
        """
        Return the number of multiset multipartitions of size n.
        """
        return Integer(sum(1 for _ in self))

    def first(self):
        """
        Return the first multiset multipartition.
        """
        return next(iter(self))

    def random_element(self):
        """
        Return a random multiset multipartition of size n.
        """
        from sage.misc.prandom import choice
        return choice(self.list())

# this version has a the changed product and coproduct
# M[[[1],[1]]]*M[[[1]]]
# m{{1}, {1}, {2}} + m{{1}, {1, 2}}
#instead of 2*m{{1}, {1, 2}}
# M[[[1],[1]]].coproduct()
# m{} # m{{1}, {1}} + m{{1}} # m{{1}} + m{{1}, {1}} # m{}
#instead of 2*m{{1}} # m{{1}}
