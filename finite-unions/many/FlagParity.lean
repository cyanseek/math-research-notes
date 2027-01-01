import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Counting maximal flags up to reversal

A function on lists is used as a cochain. This avoids casts between
different dimensions. All cancellations are over the field with two elements.
-/

namespace TwoEnds
open Finset
abbrev Bit := ZMod 2
abbrev C (V : Type) := List V → Bit

variable {V : Type}

def cob (f : C V) (l : List V) : Bit :=
  ∑ i ∈ range l.length, f (l.eraseIdx i)

theorem cob_cons (f : C V) (x : V) (l : List V) :
    cob f (x :: l) = f l + cob (fun w => f (x :: w)) l := by
  simp only [cob, List.length_cons, sum_range_succ', List.eraseIdx_cons_succ,
    List.eraseIdx_cons_zero]
  rw [add_comm]

theorem cob_add (f g : C V) : cob (f + g) = cob f + cob g := by
  funext l
  simp only [cob, Pi.add_apply, sum_add_distrib]

theorem cob_twice (f : C V) : cob (cob f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => simp [cob]
  | cons x l ih =>
    rw [cob_cons]
    have h : (fun w => cob f (x :: w)) = f + cob (fun w => f (x::w)) := by
      funext w
      exact cob_cons ..
    rw [h, cob_add, Pi.add_apply, ih]
    simp [CharTwo.add_self_eq_zero]

def invC (t : V → V) (f : C V) : C V := fun l => f (l.map t)

theorem cob_inv (t : V → V) (f : C V) : invC t (cob f) = cob (invC t f) := by
  funext l
  simp [cob, invC, List.eraseIdx_map]

def turn (u : V → Bit) (f : C V) : C V
  | [] => 0
  | v :: vs => u v * f (v :: vs)

def step (u : V → Bit) (f : C V) := cob (turn u f)

def Stable (t : V → V) (f : C V) : Prop := invC t f = f
def Flips (t : V → V) (u : V → Bit) : Prop := ∀ x, u (t x) = u x + 1

theorem turn_flip {u : V → Bit} {t : V → V} (hu : Flips t u)
    {f : C V} (hf : Stable t f) (hz : f [] = 0) :
    invC t (turn u f) = turn u f + f := by
  funext l
  have hi := congrFun hf l
  cases l with
  | nil => simp [invC, turn, hz]
  | cons v w =>
    simp only [invC, List.map_cons] at hi ⊢
    simp [turn, hu v, hi, add_mul]

def good (t : V → V) (f : C V) : Prop :=
  Stable t f ∧ cob f = 0 ∧ f [] = 0

theorem step_good {u : V → Bit} {t : V → V} (hu : Flips t u)
    {f : C V} (hf : good t f) : good t (step u f) := by
  refine ⟨?_, cob_twice _, ?_⟩
  · unfold Stable step
    rw [cob_inv, turn_flip hu hf.1 hf.2.2, cob_add, hf.2.1, add_zero]
  · simp [step, cob]

theorem step_cons (u : V → Bit) {f : C V} (hf : cob f = 0)
    (x y : V) (l : List V) :
    step u f (x :: y :: l) = (u x + u y) * f (y :: l) := by
  have h := congrFun hf (x :: y :: l)
  rw [cob_cons] at h
  have hh : cob (fun w => f (x :: w)) (y :: l) = f (y :: l) := by
    exact add_left_cancel (h.trans (CharTwo.add_self_eq_zero (f (y :: l))).symm)
  unfold step
  rw [cob_cons]
  change u y * f (y :: l) + (∑ i ∈ range (y :: l).length,
            u x * f (x :: (y :: l).eraseIdx i)) = _
  rw [← mul_sum]
  change u y * _ + u x * cob (fun w => f (x :: w)) (y :: l) = _
  rw [hh, add_mul, add_comm]

def base : C V
  | [_] => 1
  | _ => 0

theorem base_good (t : V → V) : good t base := by
  refine ⟨?_,?_,rfl⟩
  · funext l
    cases l with
    | nil => rfl
    | cons x l => cases l <;> rfl
  · funext l
    have hb (w : List V) : base w = if w.length = 1 then 1 else 0 := by
      cases w with
      | nil => simp [base]
      | cons x w => cases w <;> simp [base]
    by_cases h : l.length = 2
    · unfold cob
      rw [h, sum_range_succ, sum_range_succ, sum_range_zero,zero_add]
      rw [hb,hb,List.length_eraseIdx_of_lt (by omega),List.length_eraseIdx_of_lt (by omega)]
      simp [CharTwo.add_self_eq_zero]
    · apply sum_eq_zero
      intro i hi
      rw [hb, List.length_eraseIdx_of_lt (mem_range.mp hi)]
      have := mem_range.mp hi
      simp [show l.length - 1 ≠ 1 by omega]

theorem double_zero (f : C V) : f + f = 0 := by
  funext l
  exact CharTwo.add_self_eq_zero _

def Same (t : V → V) (f g : C V) : Prop :=
  ∃ a, Stable t a ∧ a [] = 0 ∧ f = g + cob a

theorem same_refl (t : V → V) (f : C V) : Same t f f := by
  refine ⟨0, rfl, rfl, ?_⟩
  funext l
  simp [cob]

theorem inv_add (t : V → V) (f g : C V) :
    invC t (f + g) = invC t f + invC t g := rfl

theorem same_trans {t : V → V} {f g h : C V} (p : Same t f g) (q : Same t g h) :
    Same t f h := by
  obtain ⟨a, ha, za, ea⟩ := p
  obtain ⟨b, hb, zb, eb⟩ := q
  refine ⟨b + a, ?_, ?_, ?_⟩
  · unfold Stable at *
    rw [inv_add, hb, ha]
  · simp [za, zb]
  · rw [ea, eb, cob_add, add_assoc]

theorem step_same {t : V → V} {u s : V → Bit} (hu : Flips t u) (hs : Flips t s)
    {f g : C V} (hf : good t f) (hg : good t g) (h : Same t f g) :
    Same t (step u f) (step s g) := by
  obtain ⟨a, ha, za, ea⟩ := h
  refine ⟨turn u f + turn s g + step s a, ?_, ?_, ?_⟩
  · unfold Stable step
    rw [inv_add, inv_add, cob_inv, turn_flip hu hf.1 hf.2.2, turn_flip hs hg.1 hg.2.2,
      turn_flip hs ha za, cob_add]
    have hz : f + g + cob a = 0 := by
      rw [ea, add_assoc, double_zero]
    calc
      _ = turn u f + turn s g + cob (turn s a) + (f + g + cob a) := by ac_rfl
      _ = _ := by rw [hz, add_zero]
  · simp [step, turn, cob]
  · unfold step
    rw [cob_add, cob_add, cob_twice, add_zero, add_comm, add_assoc,
      double_zero, add_zero]

end TwoEnds
