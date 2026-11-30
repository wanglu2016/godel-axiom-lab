"""Classical full-property semantics on a single, constant-domain S5 cluster."""
from itertools import product


class Frame:
    def __init__(self, worlds, entities):
        self.worlds = range(worlds)
        self.entities = range(entities)
        self.points = range(worlds * entities)
        self.top = (1 << len(self.points)) - 1
        self.props = range(self.top + 1)

    def world_of(self, point):
        return point // len(self.entities)

    @staticmethod
    def holds(prop, point):
        return bool(prop & (1 << point))

    def necessarily_instantiated(self, prop):
        worlds = {self.world_of(i) for i in self.points if self.holds(prop, i)}
        return len(worlds) == len(self.worlds)

    def implies(self, left, right, inclusion):
        if inclusion == "guarded" and left == 0:
            return False
        return left & right == left

    def essence(self, prop, point, mode, inclusion):
        if mode == "scott" and not self.holds(prop, point):
            return False
        return all(self.implies(prop, other, inclusion) for other in self.props
                   if self.holds(other, point))

    def necessary_existence(self, mode, inclusion):
        return sum(1 << i for i in self.points if all(
            self.necessarily_instantiated(p) for p in self.props
            if self.essence(p, i, mode, inclusion) and (mode != "filtered" or p != 0)
        ))

    def evaluate(self, positive, mode="original", inclusion="usual"):
        """positive[w] is the set of properties declared positive at w."""
        god = sum(1 << i for i in self.points if
                  all(self.holds(p, i) for p in positive[self.world_of(i)]))
        ne = self.necessary_existence(mode, inclusion)
        axioms = {
            "A1": all((p in family) != ((self.top ^ p) in family)
                      for family in positive for p in self.props),
            "A2": all(q in family for family in positive for p in family
                      for q in self.props if self.implies(p, q, inclusion)),
            "A3": all(god in family for family in positive),
            "A4": all(family == positive[0] for family in positive),
            "A5": all(ne in family for family in positive),
        }
        return axioms, god, ne

    def interpretations(self):
        families = [frozenset(p for p in self.props if self.holds(mask, p))
                    for mask in range(1 << len(self.props))]
        yield from product(families, repeat=len(self.worlds))


def point_model(frame, at):
    family = {p for p in frame.props if frame.holds(p, at)}
    return [family for _ in frame.worlds]


def verify():
    frame = Frame(2, 2)
    pos = point_model(frame, 0)
    axioms, god, ne = frame.evaluate(pos)
    assert [a for a in axioms if not axioms[a]] == ["A5"]
    assert god == 1 and ne == 0 and not frame.necessarily_instantiated(god)
    assert all(frame.top ^ ne in family for family in pos)
    assert all(frame.essence(0, i, "original", "usual") for i in frame.points)
    axioms, god, ne = frame.evaluate([set(frame.props) for _ in frame.worlds])
    assert [a for a in axioms if not axioms[a]] == ["A1"]
    assert god == ne == 0
    for shape in [(1, 1), (1, 2), (2, 1), (2, 2)]:
        frame = Frame(*shape)
        for p, i in product(frame.props, frame.points):
            assert (p != 0 and frame.essence(p, i, "original", "usual")) == frame.essence(p, i, "scott", "usual")
        assert frame.necessary_existence("filtered", "usual") == frame.necessary_existence("scott", "usual")
    frame = Frame(1, 2)
    for mode, inclusion in [("scott", "usual"), ("filtered", "usual"), ("original", "guarded")]:
        axioms, god, ne = frame.evaluate(point_model(frame, 0), mode, inclusion)
        assert all(axioms.values()) and god == 1 and ne == frame.top
    # A3 alone does not recover possible G with guarded inclusion.
    frame = Frame(1, 1)
    axioms, god, _ = frame.evaluate([{0}], "original", "guarded")
    assert axioms["A1"] and axioms["A2"] and axioms["A3"] and not god
    # In fact NE is top here, so this is not a countermodel to all five.
    assert not axioms["A5"]


if __name__ == "__main__":
    verify()
    print("Classical witnesses and definitions verified.")
