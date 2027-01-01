import FlagOrient

/-!
# Alternating words and their uniqueness

Every change in the orientation bit strictly decreases the least label
separated from zero. Hence a fully alternating word successively splits off
the labels n+1, n, ..., 1. This determines both the permutation and the
insertion times. We also construct a word with any prescribed sequence of
splitting sides, then specialize to the alternating sequence.
-/

namespace TwoEnds
open Finset
variable {n : ℕ}

def zig : ℕ → Bit
  | 0 => 1
  | i+1 => zig i + 1

namespace Word
open Face
def pattern (w : Word n) : Prop := ∀ i, i ≤ n → (w.view i).orient = zig i

theorem drop_first {w : Word n} (h : w.pattern) (i : ℕ) (hi : i < n) :
    (w.view (i+1)).first.val < (w.view i).first.val := by
  have le := (w.view (i+1)).first_le (seen_mono w (Nat.le_succ i) (w.view i).first_seen)
  change (w.view (i+1)).first.val ≤ (w.view i).first.val at le
  apply lt_of_le_of_ne le
  intro e
  have ee : (w.view (i+1)).first = (w.view i).first := Fin.ext e
  have a := h (i+1) hi
  have b := h i hi.le
  rw [orient_view,ee,← orient_view,b,zig] at a
  exact bit_free _ a.symm

theorem forced_first {w : Word n} (h : w.pattern) {i : ℕ} (hi : i ≤ n) :
    (w.view i).first.val + i = n+1 := by
  let f (j : ℕ) := (w.view j).first.val+j
  have m (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) : f b ≤ f a := by
    induction b,hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      have d := drop_first h b hb
      have z := ih (by omega)
      unfold f at *
      omega
  have u := m 0 i (by omega) hi
  have l := m i n hi le_rfl
  have hp := (w.view n).first_pos
  unfold f at u l
  omega

theorem first_at_cut {w : Word n} (h : w.pattern) (g : Gap n) :
    separates w g (w.view (w.time g).val).first := by
  let i := (w.time g).val
  have hi : i ≤ n := by unfold i; omega
  obtain ⟨a,t,e⟩ := (seen_view w i _).1 (w.view i).first_seen
  have eq : (w.time a).val = i := by
    by_contra hn
    have l := (w.view (w.time a).val).first_le
      ((seen_view w _ _).2 ⟨a,le_rfl,e⟩)
    have b := forced_first h (i:=i) hi
    have c := forced_first h (i:=(w.time a).val) (by omega)
    change (w.view (w.time a).val).first.val ≤ (w.view i).first.val at l
    omega
  have ag : a = g := w.time.injective (Fin.ext eq)
  rw [ag] at e
  exact e

theorem places {w : Word n} (h : w.pattern) {x y : Pt n} (hy : y.val < x.val) :
    (w.pos y).val < (w.pos x).val ↔ zig (n+1-x.val) = 1 := by
  let i := n+1-x.val
  have hi : i ≤ n := by unfold i; omega
  have hx : (w.view i).first = x := by
    have eq := forced_first h hi
    apply Fin.ext
    unfold i at *
    omega
  have hy' : ¬ (w.view i).seen y := by
    intro k
    have p := (w.view i).first_le k
    rw [hx] at p
    exact (not_le.mpr hy) p
  obtain ⟨g,t,e⟩ := (seen_view w i x).1 (hx ▸ (w.view i).first_seen)
  have no : ¬ separates w g y := fun p => hy' ((seen_view w i y).2 ⟨g,t,p⟩)
  change _ ↔ zig i = 1
  rw [← h i hi,orient_view,hx]
  unfold separates at e no
  split
  · simp only [iff_true]; omega
  · simp only [zero_ne_one,iff_false]; omega

theorem position_unique {w v : Word n} (hw : w.pattern) (hv : v.pattern) :
    w.pos = v.pos := by
  have iff (y x : Pt n) : (w.pos y).val < (w.pos x).val ↔ (v.pos y).val < (v.pos x).val := by
    rcases lt_trichotomy y.val x.val with h|h|h
    · rw [places hw h,places hv h]
    · simp [show y = x from Fin.ext h]
    · have a := (places hw h).trans (places hv h).symm
      have b : (w.pos y).val ≠ (w.pos x).val := by
        intro e
        exact (ne_of_lt h) (congrArg Fin.val (w.pos.injective (Fin.ext e)).symm)
      have c : (v.pos y).val ≠ (v.pos x).val := by
        intro e
        exact (ne_of_lt h) (congrArg Fin.val (v.pos.injective (Fin.ext e)).symm)
      omega
  have rank (u : Word n) (x : Pt n) :
      (univ.filter (fun y => (u.pos y).val < (u.pos x).val)).card = (u.pos x).val := by
    have e : (univ.filter (fun y => (u.pos y).val < (u.pos x).val)).image u.pos =
        Iio (u.pos x) := by
      ext p
      obtain ⟨y,rfl⟩ := u.pos.surjective p
      simp only [mem_image,Equiv.apply_eq_iff_eq,exists_eq_right,mem_filter,mem_univ,
        true_and,mem_Iio]
      rfl
    simpa [card_image_of_injective _ u.pos.injective] using congrArg card e
  apply Equiv.ext
  intro x
  apply Fin.ext
  rw [← rank w x,← rank v x]
  congr 1
  exact filter_congr (fun y _ => iff y x)

theorem time_ge {w v : Word n} (hw : w.pattern) (hv : v.pattern)
    (he : w.pos = v.pos) (g : Gap n) : (w.time g).val ≤ (v.time g).val := by
  have sep := first_at_cut hw g
  unfold separates at sep
  rw [he] at sep
  have h := (v.view (v.time g).val).first_le
    ((seen_view v _ (w.view (w.time g).val).first).2 ⟨g,le_rfl,sep⟩)
  have a := forced_first hw (i:=(w.time g).val) (by omega)
  have b := forced_first hv (i:=(v.time g).val) (by omega)
  change (v.view (v.time g).val).first.val ≤ (w.view (w.time g).val).first.val at h
  omega

theorem unique {w v : Word n} (hw : w.pattern) (hv : v.pattern) : w = v := by
  have he := position_unique hw hv
  exact Prod.ext he (Equiv.ext (fun g =>
    Fin.ext (le_antisymm (time_ge hw hv he g) (time_ge hv hw he.symm g))))

end Word
end TwoEnds
