import FlagCount

/-!
# Reading the labels on one pair of adjacent layers

A layer with parameter q labels sets of sizes q+1 and q+2. Only labels
in this same layer are compared. A cut is numbered from zero, so cut q
after the first q+1 positions exposes the smaller set.
-/

namespace TwoEnds
open Finset

structure Layer (n : ℕ) where
  q : ℕ
  small : 2 * (q+1) ≤ n
  label : Finset (Pt n) → ℕ
  apart : ∀ A B : Finset (Pt n),
    q+1 ≤ A.card ∧ A.card ≤ q+2 → q+1 ≤ B.card ∧ B.card ≤ q+2 →
    Disjoint A B → label A ≠ label B

namespace Layer
variable {n : ℕ}
variable (a : Layer n)

def lo : Gap n := ⟨a.q,by have := a.small; omega⟩
def hi : Gap n := ⟨a.q+1,by have := a.small; omega⟩

noncomputable def read (v : Face n) : ℕ :=
  match v.front a.lo with
  | some A => a.label A + 2
  | none => match v.front a.hi with
    | some B => a.label B + 2
    | none => v.orient.val

theorem read_view (w : Word n) (i : ℕ) :
    a.read (w.view i) =
    if (w.time a.lo).val ≤ i then a.label (w.part a.lo)+2
    else if (w.time a.hi).val ≤ i then a.label (w.part a.hi)+2
    else (w.view i).orient.val := by
  by_cases h : (w.time a.lo).val ≤ i
  · simp [read,Word.view,Word.read,h]
  · by_cases k : (w.time a.hi).val ≤ i <;> simp [read,Word.view,Word.read,h,k]

theorem allowed (w : Word n) (i : ℕ) :
    a.read (w.view i) = (w.view i).orient.val ∨
    ∃ g : Gap n, a.q ≤ g.val ∧ g.val ≤ a.q+1 ∧
      a.read (w.view i) = a.label (w.part g)+2 := by
  rw [read_view]
  split
  · exact Or.inr ⟨a.lo,le_rfl,Nat.le_succ _,rfl⟩
  · split
    · exact Or.inr ⟨a.hi,Nat.le_succ _,le_rfl,rfl⟩
    · exact Or.inl rfl

theorem tiny (v : Face n) : v.orient.val < 2 := by
  rcases Word.bit_dichotomy v.orient with h|h <;> rw [h] <;> decide

theorem distinct (v : Face n) : a.read v ≠ a.read v.rev := by
  obtain ⟨w,i,rfl⟩ := v.realize
  rw [← Word.rev_view]
  rcases a.allowed w i with h|⟨g,hg,kg,h⟩ <;>
    rcases a.allowed w.rev i with k|⟨u,hu,ku,k⟩
  · rw [h,k,Word.rev_view,Face.flips n]
    rcases Word.bit_dichotomy (w.view i).orient with e|e <;> rw [e] <;> decide
  · have := tiny (w.view i)
    omega
  · have := tiny (w.rev.view i)
    omega
  · have := a.small
    have ne := a.apart (w.part g) (w.rev.part u)
      (by rw [Word.part_card]; omega) (by rw [Word.part_card]; omega)
      (w.disj g u (by omega))
    omega

noncomputable def ends : Ends (Face.rev (n:=n)) where
  left := a.read
  right := fun v => a.read v.rev
  distinct := a.distinct
  revLeft := fun _ => rfl
  revRight := fun _ => rfl

def differs (w : Word n) : Prop := a.label (w.part a.lo) ≠ a.label (w.part a.hi)

theorem from_lo (w : Word n) {i : ℕ} (ht : (w.time a.lo).val ≤ i) :
    a.read (w.view i) = a.label (w.part a.lo)+2 := by
  rw [read_view,ite_eq_left ht]

theorem late {w : Word n} {i : ℕ}
    (c : Ends.changes a.read (w.view i) (w.view (i+1)) (w.view (i+2))) :
    i < (w.time a.lo).val := by
  by_contra! h
  unfold Ends.changes at c
  rw [a.from_lo w h,a.from_lo w (i:=i+1) (by omega),a.from_lo w (i:=i+2) (by omega)] at c
  simp at c

theorem diff {w : Word n} {i : ℕ}
    (c : Ends.changes a.read (w.view i) (w.view (i+1)) (w.view (i+2)))
    (early : (w.time a.hi).val ≤ i) : a.differs w := by
  unfold differs
  intro e
  have k (j : ℕ) (h : i ≤ j) : a.read (w.view j) = a.label (w.part a.hi)+2 := by
    rw [read_view,e,ite_eq_left (early.trans h)]
    simp
  unfold Ends.changes at c
  rw [k i le_rfl,k (i+1) (by omega),k (i+2) (by omega)] at c
  simp at c

theorem paired {w : Word n} {i : ℕ}
    (h : a.ends.b (w.view i) (w.view (i+1)) (w.view (i+2)) ≠ 0) :
    Ends.changes a.read (w.view i) (w.view (i+1)) (w.view (i+2)) ∧
    Ends.changes a.read (w.rev.view i) (w.rev.view (i+1)) (w.rev.view (i+2)) := by
  simp only [Word.rev_view]
  exact a.ends.both h

end Layer
end TwoEnds
