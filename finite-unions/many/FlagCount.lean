import FlagBuild

/-!
# The parity count

One word contributes to the oriented all-single-steps sum. The same parity
then gives the existence of a word activating any prescribed list of
two-step detectors, preceded by filler steps.
-/

namespace TwoEnds
open Finset
variable {V : Type} {t : V → V} {u : V → Bit}

theorem bit_product {x y : Bit} : x*y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0 := by revert x y; decide

theorem edge_ne {x y : Bit} : x+y ≠ 0 ↔ x ≠ y := by
  exact not_congr ⟨bit_cancel,fun e => e ▸ CharTwo.add_self_eq_zero _⟩

theorem ladder_test (hu : Flips t u) (f : ℕ → V) (a k : ℕ) :
    ladder u base k (seq f a (k+1)) ≠ 0 ↔
    ∀ i, a ≤ i → i < a+k → u (f i) ≠ u (f (i+1)) := by
  induction k generalizing a with
  | zero =>
    rw [ladder,seq_succ]
    change (1 : Bit) ≠ 0 ↔ _
    exact iff_of_true one_ne_zero (fun _ _ _ => by omega)
  | succ k ih =>
    rw [ladder,seq_succ,seq_succ,step_cons _ (ladder_good hu (base_good t) k).2.1,
      ← seq_succ,bit_product,edge_ne,ih]
    constructor
    · rintro ⟨h1,h2⟩ i ai ik
      by_cases e : i = a
      · exact e.symm ▸ h1
      · exact h2 i (by omega) (by omega)
    · exact fun h => ⟨h a le_rfl (by omega),fun i ai ik => h i (by omega) (by omega)⟩

theorem skip (hu : Flips t u) (f : ℕ → V) {c : C V} (hc : good t c)
    (a k b : ℕ) (he : ladder u c k (seq f a (k+b+1)) ≠ 0) :
    c (seq f (a+k) (b+1)) ≠ 0 := by
  induction k generalizing a with
  | zero => simpa only [ladder,zero_add,add_zero] using he
  | succ k ih =>
    rw [Nat.succ_add,ladder,seq_succ,seq_succ,
      step_cons _ (ladder_good hu hc k).2.1,← seq_succ] at he
    rw [show a+(k+1) = a+1+k by omega]
    exact ih (a+1) (right_ne_zero_of_mul he)

namespace Word
open Face
variable {n : ℕ}

noncomputable def term (w : Word n) :=
  (w.view 0).orient * ladder orient base n (seq w.view 0 (n+1))

theorem term_iff (w : Word n) : w.term ≠ 0 ↔ w.pattern := by
  rw [term,bit_product,ladder_test (Face.flips n)]
  constructor
  · rintro ⟨hz,hs⟩ i hi
    induction i with
    | zero => exact (bit_dichotomy _).resolve_left hz
    | succ i ih =>
      have d := hs i (by omega) (by omega)
      rw [ih (by omega)] at d
      have hj (x y : Bit) : x ≠ y → y = x + 1 := by revert x y; decide
      exact hj _ _ d
  · intro h
    refine ⟨by rw [h 0 (by omega),zig]; exact one_ne_zero,?_⟩
    intro i _ hi
    rw [h i (by omega),h (i+1) (by omega),zig]
    exact (bit_free _).symm

theorem total (n : ℕ) :
    (family n).value orient (ladder orient base n) = 1 := by
  classical
  change ∑ w : Word n, w.term = 1
  rw [sum_eq_single (build n zig)]
  · exact (bit_dichotomy _).resolve_left ((term_iff _).2 (build_pattern n))
  · intro w _ ne
    by_contra h
    exact ne (unique ((term_iff _).1 h) (build_pattern n))
  · simp

theorem detects (l : List (Ends (Face.rev (n:=n)))) (hn : 0 < n)
    (hl : l.length*2 ≤ n) :
    ∃ w : Word n, blocks l (seq w.view (n-l.length*2) (l.length*2+1)) ≠ 0 := by
  classical
  let b := l.length*2
  let k := n-b
  have eq : b+k = n := by unfold k b; omega
  have hs := Face.flips n
  have h := (family n).replace hs hn
    (ladder_same hs (blocks_good l) (ladder_good hs (base_good _) b) (blocks_same hs l) k)
  rw [← ladder_add,eq,total] at h
  have hv : ∃ w : Word n, ladder orient (blocks l) k (seq w.view 0 (n+1)) ≠ 0 := by
    by_contra! h0
    have v0 : (family n).value orient (ladder orient (blocks l) k) = 0 := by
      apply sum_eq_zero
      intro w _
      exact mul_eq_zero_of_right _ (h0 w)
    exact zero_ne_one (v0.symm.trans h)
  obtain ⟨w,hw⟩ := hv
  have hw' : ladder orient (blocks l) k (seq w.view 0 (k+b+1)) ≠ 0 := by
    rw [Nat.add_comm k b,eq]
    exact hw
  exact ⟨w,by simpa only [Nat.zero_add] using skip hs w.view (blocks_good l) 0 k b hw'⟩

end Word
end TwoEnds
