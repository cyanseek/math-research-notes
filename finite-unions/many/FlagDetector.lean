import FlagParity

/-!
# Detecting a change at both ends of a chain of three faces
-/

namespace TwoEnds
open Finset

variable {V : Type} {t : V → V}

structure Ends (t : V → V) where
  left : V → ℕ
  right : V → ℕ
  distinct : ∀ x, left x ≠ right x
  revLeft : ∀ x, left (t x) = right x
  revRight : ∀ x, right (t x) = left x

namespace Ends

variable (a : Ends t)

def winner (v : V) : Bit := if a.left v > a.right v then 1 else 0

theorem flips : Flips t a.winner := by
  intro v
  unfold winner
  rw [a.revLeft, a.revRight]
  have := a.distinct v
  split <;> split <;> first | omega | decide

def aux (v w : V) : Bit :=
  if a.left v = a.left w then a.winner v * (a.winner v + a.winner w)
  else if a.right v = a.right w then (a.winner v + 1) * (a.winner v + a.winner w)
  else 0

theorem congr_winner {x y : V} (hl : a.left x = a.left y) (hr : a.right x = a.right y) :
    a.winner x = a.winner y := by
  simp only [winner, hl, hr]

theorem aux_left {x y : V} (h : a.left x = a.left y) :
    a.aux x y = (a.winner x + 0) * (a.winner x + a.winner y) := by
  simp [aux, h]

theorem aux_right {x y : V} (h : a.right x = a.right y) :
    a.aux x y = (a.winner x + 1) * (a.winner x + a.winner y) := by
  by_cases hl : a.left x = a.left y
  · rw [aux_left _ hl, a.congr_winner hl h, CharTwo.add_self_eq_zero, mul_zero, mul_zero]
  · simp [aux, h, hl]

theorem aux_flip (x y : V) : a.aux (t x) (t y) = a.aux x y := by
  have h := a.flips
  by_cases hl : a.left x = a.left y
  · rw [a.aux_right (by rw [a.revRight, a.revRight,hl]), a.aux_left hl, h, h]
    generalize a.winner x = i
    generalize a.winner y = j
    revert i j
    decide
  by_cases hr : a.right x = a.right y
  · rw [a.aux_left (by rw [a.revLeft, a.revLeft, hr]), a.aux_right hr, h, h]
    generalize a.winner x = i
    generalize a.winner y = j
    revert i j
    decide
  simp [aux, a.revLeft, a.revRight, hl, hr]

def b (x y z : V) : Bit :=
  (a.winner x + a.winner y) * (a.winner y + a.winner z) +
    (a.aux x y + a.aux x z + a.aux y z)

def changes (l : V → ℕ) (x y z : V) : Prop := l x ≠ l y ∨ l y ≠ l z

theorem local_identity (i j k e : Bit) :
    (i + j) * (j + k) + ((i + e) * (i + j) + (i + e) * (i + k) +
      (j + e) * (j + k)) = 0 := by
  revert i j k e
  decide

theorem both {x y z : V} (hb : a.b x y z ≠ 0) :
    changes a.left x y z ∧ changes a.right x y z := by
  constructor
  · unfold changes
    by_contra! h
    apply hb
    rw [b,a.aux_left h.1,a.aux_left (h.1.trans h.2),a.aux_left h.2]
    apply local_identity
  · unfold changes
    by_contra! h
    apply hb
    rw [b,a.aux_right h.1,a.aux_right (h.1.trans h.2),a.aux_right h.2]
    apply local_identity

def pre (f : C V) : C V
  | x :: y :: l => a.aux x y * f (y :: l)
  | _ => 0

def block (f : C V) := step a.winner (step a.winner f) + cob (a.pre f)

theorem pre_inv {f : C V} (hf : Stable t f) : Stable t (a.pre f) := by
  funext l
  match l with
  | [] | [_] => rfl
  | x :: y :: l =>
    have h := congrFun hf (y::l)
    simp only [invC, List.map_cons, pre, a.aux_flip] at h ⊢
    rw [h]

theorem block_good {f : C V} (hf : good t f) : good t (a.block f) := by
  have hg := step_good a.flips (step_good a.flips hf)
  refine ⟨?_, ?_, ?_⟩
  · unfold Stable block
    rw [inv_add, hg.1, cob_inv, a.pre_inv hf.1]
  · rw [block, cob_add, cob_twice, hg.2.1, add_zero]
  · rw [block, Pi.add_apply,hg.2.2]
    simp [cob]

theorem block_same {f g : C V} {s : V → Bit} (hs : Flips t s)
    (hf : good t f) (hg : good t g) (h : Same t f g) :
    Same t (a.block f) (step s (step s g)) := by
  have eq := step_same a.flips hs (step_good a.flips hf) (step_good hs hg)
    (step_same a.flips hs hf hg h)
  refine same_trans ?_ eq
  exact ⟨a.pre f, a.pre_inv hf.1,rfl,rfl⟩

theorem pre_cob {f : C V} (hf : cob f = 0) (x y z : V) (l : List V) :
    cob (a.pre f) (x :: y :: z :: l) =
      (a.aux x y + a.aux x z + a.aux y z) * f (z :: l) := by
  have h := congrFun hf (y :: z :: l)
  rw [cob_cons] at h
  have hh : cob (fun w => f (y :: w)) (z :: l) = f (z :: l) :=
    add_left_cancel (h.trans (CharTwo.add_self_eq_zero (f (z :: l))).symm)
  rw [cob_cons, cob_cons]
  change a.aux y z * f (z :: l) + (a.aux x z * f (z :: l) +
    ∑ i ∈ range (z :: l).length, a.aux x y * f (y :: (z :: l).eraseIdx i)) = _
  rw [← mul_sum]
  change _ + (_ + a.aux x y * cob (fun w => f (y :: w)) (z :: l)) = _
  rw [hh]
  ring

theorem block_cons {f : C V} (hf : good t f) (x y z : V) (l : List V) :
    a.block f (x :: y :: z :: l) = a.b x y z * f (z :: l) := by
  rw [block, Pi.add_apply, step_cons _ (step_good a.flips hf).2.1, step_cons _ hf.2.1,
    pre_cob _ hf.2.1,b]
  ring

end Ends

def ladder (s : V → Bit) (f : C V) : ℕ → C V
  | 0 => f
  | n+1 => step s (ladder s f n)

theorem ladder_good {s : V → Bit} (hs : Flips t s) {f : C V} (hf : good t f) (n : ℕ) :
    good t (ladder s f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact step_good hs ih

theorem ladder_same {s : V → Bit} (hs : Flips t s) {f g : C V} (hf : good t f)
    (hg : good t g) (h : Same t f g) (n : ℕ) :
    Same t (ladder s f n) (ladder s g n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_same hs hs (ladder_good hs hf n) (ladder_good hs hg n) ih

theorem ladder_add (s : V → Bit) (f : C V) (m n : ℕ) :
    ladder s f (m+n) = ladder s (ladder s f m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (step s) ih

def blocks : List (Ends t) → C V
  | [] => base
  | a :: as => a.block (blocks as)

theorem blocks_good (l : List (Ends t)) : good t (blocks l) := by
  induction l with
  | nil => exact base_good t
  | cons a as ih => exact a.block_good ih

theorem blocks_same {s : V → Bit} (hs : Flips t s) (l : List (Ends t)) :
    Same t (blocks l) (ladder s base (l.length * 2)) := by
  induction l with
  | nil => exact same_refl ..
  | cons a as ih =>
    rw [List.length_cons, Nat.succ_mul]
    exact a.block_same hs (blocks_good as) (ladder_good hs (base_good _) _) ih

end TwoEnds
