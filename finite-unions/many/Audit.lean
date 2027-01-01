import FiniteUnionsMany

open LeapsInBounds TwoEnds LeapsInBounds.Proofs.MulticolorRamseyRecurrence

#print axioms TwoEnds.Word.total
#print axioms TwoEnds.Layer.simultaneous
#print axioms TwoEnds.Budget.cost
#print axioms TwoEnds.finite_unions_many
#print axioms TwoEnds.finite_unions_by_colors
#check @TwoEnds.finite_unions_many
#check @TwoEnds.Layer.simultaneous
#check @TwoEnds.finite_unions_by_colors

example : FiniteUnions.UpperBound 2 5 324 :=
  finite_unions_by_colors (K:=5) (d:=32) (by decide) upper_4_66

example (h : MulticolorRamsey.UpperBound 4 60) : FiniteUnions.UpperBound 2 5 294 :=
  finite_unions_by_colors (K:=5) (d:=29) (by decide) h

example : FiniteUnions.UpperBound 2 9 986406 :=
  finite_unions_by_colors (K:=9) (d:=54800) (by decide) upper_8_109602

namespace Checks

/-- A nonconsecutive choice of layers and a rule independent of Ramsey colors. -/
def point (A : Finset (Pt 6)) : ℕ := if h : A.Nonempty then (A.min' h).val else 0

def sample (q : ℕ) (h : q ≤ 2) : Layer 6 where
  q := q
  small := by omega
  label := point
  apart := by
    intro A B ha hb hd he
    have a := Finset.card_pos.mp (show 0 < A.card by omega)
    have b := Finset.card_pos.mp (show 0 < B.card by omega)
    simp only [point,dite_eq_left a,dite_eq_left b] at he
    have eq : A.min' a = B.min' b := Fin.ext he
    have m := Finset.min'_mem A a
    rw [eq] at m
    exact Finset.disjoint_left.mp hd m (Finset.min'_mem B b)

/-- Sizes 1 and 3, each followed by a one-element extension, on eight points. -/
theorem spaced : ∃ w : Word 6,
    (sample 2 le_rfl).differs w ∧ (sample 2 le_rfl).differs w.rev ∧
    (sample 0 (by decide)).differs w ∧ (sample 0 (by decide)).differs w.rev := by
  let a := sample 2 le_rfl
  let b := sample 0 (by decide)
  obtain ⟨w,h⟩ := Layer.simultaneous [a,b] (by
    rw [List.pairwise_cons]
    exact ⟨fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact (by decide : 0 < 2),List.pairwise_singleton ..⟩)
  obtain ⟨x,y⟩ := h a (by simp)
  exact ⟨w,x,y,h b (by simp)⟩

/-- One point below the width requirement. On a singleton use its name,
on a pair use the winner in a directed three-cycle. -/
def winner (x y : Fin 3) : Fin 3 := if y = x+1 then x else y

theorem cyclic_disjoint : ∀ x y z : Fin 3, x ≠ y → y ≠ z → z ≠ x →
    winner x y = winner y x ∧ winner x y ≠ z := by decide

theorem cyclic_failure : ∀ x y z : Fin 3, x ≠ y → y ≠ z → z ≠ x →
    ¬ (x ≠ winner x y ∧ z ≠ winner z y) := by decide

/-- The first test is deliberately outside the allowed saving range.
The second would require more ground-set width than is available. -/
example : ¬ ((4 : ℕ) < 2*2 ∧ 4+2*2+2 ≤ 10) := by decide
example : ¬ ((3 : ℕ) < 2*2 ∧ 3+2*2+2 ≤ 8) := by decide

#print axioms Checks.spaced
#print axioms Checks.cyclic_failure

end Checks
