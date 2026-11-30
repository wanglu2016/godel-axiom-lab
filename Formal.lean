import Std

/- One nonempty S5 accessibility class, constant individual domain, full
   intensional properties. All propositions below are local to this class.
   Theorems quantify over W and D; no finite cardinality assumption. -/
namespace AxiomLab
variable {W D : Type}
abbrev Property (W D : Type) := W → D → Prop
abbrev Positivity (W D : Type) := W → Property W D → Prop
def compl (p : Property W D) : Property W D := fun w x => ¬ p w x
def emptyP : Property W D := fun _ _ => False
def incl (p q : Property W D) := ∀ w x, p w x → q w x
def poss (p : Property W D) := ∃ w x, p w x
def everywhere (p : Property W D) := ∀ w, ∃ x, p w x
def ess (p : Property W D) (w : W) (x : D) :=
  ∀ q : Property W D, q w x → incl p q
def scottEss (p : Property W D) (w : W) (x : D) := p w x ∧ ess p w x
def ne : Property W D := fun w x => ∀ p, ess p w x → everywhere p
def god (P : Positivity W D) : Property W D := fun w x => ∀ p, P w p → p w x
def A1 (P : Positivity W D) := ∀ w p, P w (compl p) ↔ ¬ P w p
def A2 (P : Positivity W D) := ∀ w p q, P w p → incl p q → P w q
def A4 (P : Positivity W D) := ∀ w v p, P w p → P v p
variable {P : Positivity W D}

theorem empty_essence (w : W) (x : D) : ess emptyP w x := by
  intro q _ v y h
  exact False.elim h

theorem no_ne (w : W) (x : D) : ¬ ne w x := by
  intro h
  obtain ⟨_, hf⟩ := h emptyP (empty_essence w x) w
  exact hf

theorem positive_possible (a1 : A1 P) (a2 : A2 P) {w p} (hp : P w p) : poss p := by
  apply Classical.byContradiction
  intro hn
  have h : incl p (compl p) := by
    intro v y hy _
    exact hn ⟨v, y, hy⟩
  exact ((a1 w p).1 (a2 w p (compl p) hp h)) hp

theorem complement_ne_positive (a1 : A1 P) (a2 : A2 P) (w : W) :
    P w (compl ne) := by
  apply (a1 w ne).2
  intro hp
  obtain ⟨v, y, hy⟩ := positive_possible a1 a2 hp
  exact no_ne v y hy

theorem inconsistent (a1 : A1 P) (a2 : A2 P) (w : W) (a5 : P w ne) : False :=
  (a1 w ne).1 (complement_ne_positive a1 a2 w) a5

theorem possible_god (a1 : A1 P) (a2 : A2 P) (w : W) (a3 : P w (god P)) :
    poss (god P) := positive_possible a1 a2 a3

theorem all_positive (a2 : A2 P) (w : W) (a5 : P w ne) (p : Property W D) :
    P w p := by
  apply a2 w ne p a5
  intro v y h
  exact (no_ne v y h).elim

theorem no_god (a2 : A2 P) (w : W) (a5 : P w ne) (x : D) : ¬ god P w x := by
  intro hg
  exact hg emptyP (all_positive a2 w a5 emptyP)

theorem god_profile (a1 : A1 P) {w x} (hg : god P w x) (p : Property W D) :
    p w x ↔ P w p := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact hg (compl p) ((a1 w p).2 hn) h
  · exact hg p

theorem transfer (a1 : A1 P) (a4 : A4 P) {w v x y}
    (hw : god P w x) (hv : god P v y) (p : Property W D) (h : p w x) : p v y :=
  hv p (a4 w v p ((god_profile a1 hw p).1 h))

theorem unique_point (a1 : A1 P) (a4 : A4 P) {w v x y}
    (hw : god P w x) (hv : god P v y) : w = v ∧ x = y := by
  exact ⟨transfer a1 a4 hw hv (fun s _ => w = s) rfl,
         transfer a1 a4 hw hv (fun _ z => x = z) rfl⟩

theorem collapse (a1 : A1 P) (a4 : A4 P) (hG : everywhere (god P))
    (Q : W → Prop) (w v : W) (hw : Q w) : Q v := by
  obtain ⟨x, hx⟩ := hG w
  obtain ⟨y, hy⟩ := hG v
  exact transfer a1 a4 hx hy (fun s _ => Q s) hw

theorem filtered_iff_scott (p : Property W D) (w : W) (x : D) :
    (poss p ∧ ess p w x) ↔ scottEss p w x := by
  constructor
  · rintro ⟨⟨v, y, hy⟩, he⟩
    refine ⟨?_, he⟩
    apply Classical.byContradiction
    intro hn
    exact he (compl p) hn v y hy hy
  · rintro ⟨hp, he⟩
    exact ⟨⟨w, x, hp⟩, he⟩

def scottNE : Property W D := fun w x => ∀ p, scottEss p w x → everywhere p
def filteredNE : Property W D := fun w x => ∀ p, (poss p ∧ ess p w x) → everywhere p

theorem same_ne (w : W) (x : D) : filteredNE w x ↔ scottNE w x := by
  constructor
  · intro h p hp
    exact h p ((filtered_iff_scott p w x).2 hp)
  · intro h p hp
    exact h p ((filtered_iff_scott p w x).1 hp)

theorem scott_necessity (a1 : A1 P) (a2 : A2 P) (a4 : A4 P)
    (w : W) (a3 : P w (god P)) (a5 : ∀ v, P v scottNE) : everywhere (god P) := by
  obtain ⟨v, x, hg⟩ := possible_god a1 a2 w a3
  have he : scottEss (god P) v x := by
    refine ⟨hg, ?_⟩
    intro q hq s y hs
    exact transfer a1 a4 hg hs q hq
  exact hg scottNE (a5 v) (god P) he

end AxiomLab
