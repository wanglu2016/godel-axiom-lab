"""LP with material implication, two mutually accessible worlds and one entity."""
from itertools import product
from functools import lru_cache

# F < B < T gives the LP conjunction (min) and disjunction (max).
F, B, T = range(3)
VALUES = (F, B, T)
PROPS = tuple(product(VALUES, repeat=2))


def neg(a):
    return T - a


def conditional(a, b):
    return max(neg(a), b)


def iff(a, b):
    return min(conditional(a, b), conditional(b, a))


@lru_cache(None)
def inclusion(p, q):
    return min(conditional(x, y) for x, y in zip(p, q))


@lru_cache(None)
def ess(p, w):
    properties = product(VALUES, repeat=len(p))
    return min(conditional(q[w], inclusion(p, q)) for q in properties)


@lru_cache(None)
def necessary_existence(worlds):
    props = tuple(product(VALUES, repeat=worlds))
    return tuple(min(conditional(ess(p, w), min(p)) for p in props) for w in range(worlds))


NE = necessary_existence(2)


def evaluate(positive):
    """Tabulate a rigid but potentially glutty positivity predicate."""
    props = tuple(positive)
    worlds = len(props[0])
    god = tuple(min(conditional(positive[p], p[w]) for p in props) for w in range(worlds))
    axioms = {
        "A1": min(iff(positive[tuple(map(neg, p))], neg(positive[p])) for p in props),
        "A2": min(conditional(min(positive[p], inclusion(p, q)), positive[q])
                  for p in props for q in props),
        "A3": positive[god],
        "A4": min(conditional(v, v) for v in positive.values()),
        "A5": positive[necessary_existence(worlds)],
    }
    return axioms, god


def optimal_table(worlds):
    """A matching witness for the lower bound with n >= 1 and G = B everywhere."""
    table = {}
    for p in product(VALUES, repeat=worlds):
        if all(v == F for v in p) or all(v == B for v in p):
            table[p] = B
        elif F not in p:
            table[p] = T
        elif T not in p:
            table[p] = F
        else:
            # Exactly one of the two complement properties gets B.
            table[p] = B if p > tuple(map(neg, p)) else F
    return table


def minimum_formula(n):
    return 2 + (3**n - 2 * 2**n + 1) // 2


def verify():
    axioms, god = evaluate(dict.fromkeys(PROPS, B))
    assert min(axioms.values()) >= B and god == (B, B) and NE == (F, F)
    assert all(ess((F, F), w) == T for w in range(2))
    assert conditional(T, min(T, F)) == F and conditional(B, F) == B
    # Exhaust every rigid table of nonclassical positivity, finding the least
    # number of B entries compatible with all axioms and G = (B, B).
    minimum = len(PROPS)
    witness = dict.fromkeys(PROPS, B)
    for values in product(VALUES, repeat=len(PROPS)):
        gluts = values.count(B)
        if gluts >= minimum:
            continue
        table = dict(zip(PROPS, values))
        axioms, god = evaluate(table)
        if min(axioms.values()) >= B and god == (B, B):
            minimum, witness = gluts, table
    for n in range(1, 5):
        table = optimal_table(n)
        axioms, god = evaluate(table)
        assert min(axioms.values()) >= B and god == (B,) * n
        assert sum(v == B for v in table.values()) == minimum_formula(n)
    return minimum, witness


if __name__ == "__main__":
    minimum, witness = verify()
    print("Minimum B entries in P for G=(B,B):", minimum)
    for prop, val in witness.items():
        print("".join("FBT"[i] for i in prop), "FBT"[val])
    print("A1..A5:", {a: "FBT"[v] for a, v in evaluate(witness)[0].items()})

    print("Matching constructions, n = 1..4:", [minimum_formula(n) for n in range(1, 5)])
