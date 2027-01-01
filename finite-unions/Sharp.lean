import Std

/-!
# A four-coloring avoiding low-cost Schur triples at 61

Read the sixty entries of the following word from left to right at
positive indices. The packed integer stores each digit minus one
in two bits, low pair first.

122134422133323144221412244134233133243141221412243121341212

The witness also contains a triple at cost 62. The complementary
universal upper bound is proved separately in WeightedSchur.lean.
-/

namespace OneSpare

def word (j : Nat) : Fin 4 :=
  ⟨(357643317429920142197515914095722004 >>> (2*(j-1))) % 4, Nat.mod_lt _ (by decide)⟩

def Avoid (g : Nat → Fin 4) (d : Nat) : Prop :=
  ∀ x y, 1 ≤ x → 1 ≤ y → x+y+min x y ≤ d → g x = g y → g (x+y) ≠ g x

def test (x y : Nat) : Bool :=
  decide (1 ≤ x → 1 ≤ y → x+y+min x y ≤ 61 →
    word x = word y → word (x+y) ≠ word x)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem checked :
    ((List.range 61).all fun x => (List.range 61).all fun y => test x y) = true := by
  decide +kernel

theorem lower : Avoid word 61 := by
  intro x y hx hy hxy
  have h := List.all_eq_true.mp checked x (List.mem_range.mpr (show x < 61 by omega))
  have q := List.all_eq_true.mp h y (List.mem_range.mpr (show y < 61 by omega))
  unfold test at q
  exact of_decide_eq_true q hx hy hxy

theorem obstruction : ¬ Avoid word 62 := by
  intro h
  exact h 2 58 (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms lower
#print axioms obstruction

end OneSpare
