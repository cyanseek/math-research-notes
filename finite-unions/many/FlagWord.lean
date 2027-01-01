import FlagSum
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Fin

/-!
# Ordered partitions as successive cuts

There are n+2 named points and n+1 cuts, numbered from zero. A word stores
the position of each point and the time of insertion of each cut.
-/

namespace TwoEnds
open Finset
abbrev Pt (n : ℕ) := Fin (n+2)
abbrev Gap (n : ℕ) := Fin (n+1)
abbrev Word (n : ℕ) := Equiv.Perm (Pt n) × Equiv.Perm (Gap n)
abbrev Read (n : ℕ) := Gap n → Option (Finset (Pt n))
variable {n : ℕ}

namespace Word
abbrev pos (w : Word n) := w.1
abbrev time (w : Word n) := w.2

def rev (w : Word n) : Word n :=
  (w.pos.trans Fin.revPerm, Fin.revPerm.trans w.time)

@[simp] theorem rev_pos (w : Word n) (x : Pt n) : w.rev.pos x = (w.pos x).rev := rfl
@[simp] theorem rev_time (w : Word n) (g : Gap n) : w.rev.time g = w.time g.rev := rfl

@[simp] theorem rev_rev (w : Word n) : w.rev.rev = w := by
  apply Prod.ext <;> apply Equiv.ext
  · intro x
    change w.rev.rev.pos x = w.pos x
    simp
  · intro g
    change w.rev.rev.time g = w.time g
    simp

def part (w : Word n) (g : Gap n) := univ.filter (fun x => (w.pos x).val ≤ g.val)

@[simp] theorem mem_part (w : Word n) (g : Gap n) (x : Pt n) :
    x ∈ w.part g ↔ (w.pos x).val ≤ g.val := by simp [part]

def read (w : Word n) (i : ℕ) : Read n :=
  fun g => if (w.time g).val ≤ i then some (w.part g) else none

theorem part_card (w : Word n) (g : Gap n) : (w.part g).card = g.val + 1 := by
  have h : (w.part g).image w.pos = Iic g.castSucc := by
    ext x
    obtain ⟨y,rfl⟩ := w.pos.surjective x
    simp only [mem_image, Equiv.apply_eq_iff_eq, exists_eq_right, mem_part, mem_Iic]
    rfl
  simpa [card_image_of_injective _ w.pos.injective] using congrArg card h

theorem nested (w : Word n) {g h : Gap n} (le : g.val ≤ h.val) :
    w.part g ⊆ w.part h := by
  intro x hx
  exact (w.mem_part h x).2 (((w.mem_part g x).1 hx).trans le)

theorem disj (w : Word n) (g h : Gap n) (le : g.val + h.val ≤ n) :
    Disjoint (w.part g) (w.rev.part h) := by
  apply disjoint_left.mpr
  intro x h1 h2
  simp only [mem_part, rev_pos, Fin.val_rev] at h1 h2
  omega

theorem symPart (w : Word n) (g : Gap n) :
    w.rev.part g = (w.part g.rev)ᶜ := by
  ext x
  simp only [mem_compl, mem_part, rev_pos, Fin.val_rev]
  omega

theorem reverse_read (w : Word n) (i : ℕ) (g : Gap n) :
    w.rev.read i g = (w.read i g.rev).map (fun s => sᶜ) := by
  simp only [read, rev_time, symPart]
  split <;> rfl

end Word

structure Face (n : ℕ) where
  front : Read n
  back : Read n
  real : ∃ (w : Word n) (i : ℕ), front = w.read i ∧ back = w.rev.read i

def Word.view (w : Word n) (i : ℕ) : Face n :=
  ⟨w.read i,w.rev.read i,w,i,rfl,rfl⟩

def Face.rev (v : Face n) : Face n :=
  ⟨v.back,v.front,by
    obtain ⟨w,i,h,k⟩ := v.real
    exact ⟨w.rev,i,k,by rw [Word.rev_rev,h]⟩⟩

@[simp] theorem Face.rev_rev (v : Face n) : v.rev.rev = v := rfl

theorem Face.ext {x y : Face n} (h : x.front = y.front) : x = y := by
  have e (v : Face n) (g : Gap n) :
      v.back g = (v.front g.rev).map (fun s => sᶜ) := by
    obtain ⟨w,i,f,b⟩ := v.real
    rw [f,b,Word.reverse_read]
  have he : x.back = y.back := by
    funext g
    rw [e x,e y,h]
  cases x
  cases y
  simp only at h he
  congr

@[simp] theorem Word.rev_view (w : Word n) (i : ℕ) :
    w.rev.view i = (w.view i).rev := Face.ext rfl

theorem Face.realize (v : Face n) : ∃ (w : Word n) (i : ℕ), v = w.view i := by
  obtain ⟨w,i,h,_⟩ := v.real
  exact ⟨w,i,Face.ext h⟩


namespace Word

/-- At an intermediate rank exchange two consecutive insertion times.
At the top rank exchange the points on either side of the last cut. -/
def mate (i : ℕ) (w : Word n) : Word n :=
  if h : i < n then
    (w.pos, w.time.trans (Equiv.swap ⟨i,by omega⟩ ⟨i+1,by omega⟩))
  else
    let g := w.time.symm (Fin.last n)
    (w.pos.trans (Equiv.swap g.castSucc g.succ), w.time)

theorem mate_inv (i : ℕ) : Function.Involutive (mate (n:=n) i) := by
  intro w
  by_cases hi : i < n
  · simp [mate,hi,pos,time]
    exact Prod.ext rfl (Equiv.ext (fun x => by simp))
  · simp [mate,hi,pos,time]
    exact Prod.ext (Equiv.ext (fun x => by simp)) rfl

theorem mate_ne (i : ℕ) (w : Word n) : mate i w ≠ w := by
  intro e
  by_cases hi : i < n
  · let a : Gap n := ⟨i,by omega⟩
    have h := congrArg (fun u : Word n => (u.time (w.time.symm a)).val) e
    simp [mate,hi,time,a] at h
  · let g := w.time.symm (Fin.last n)
    have h := congrArg (fun u : Word n => (u.pos (w.pos.symm g.castSucc)).val) e
    simp [mate,hi,pos,g,time] at h

theorem swap_lt_cut {m : ℕ} (a b x : Fin m) (e : b.val = a.val+1) (j : ℕ)
    (hj : j ≠ a.val) :
    (Equiv.swap a b x).val ≤ j ↔ x.val ≤ j := by
  by_cases h : x = a
  · rw [h,Equiv.swap_apply_left]
    omega
  by_cases k : x = b
  · rw [k,Equiv.swap_apply_right]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne h k]

theorem mate_at (i : ℕ) (w : Word n) (j : ℕ) (hj : j ≤ n) (ne : j ≠ i)
    (hi : i ≤ n) : (mate i w).view j = w.view j := by
  apply Face.ext
  change (mate i w).read j = w.read j
  funext g
  by_cases hn : i < n
  · let a : Gap n := ⟨i,by omega⟩
    let b : Gap n := ⟨i+1,by omega⟩
    rw [mate,dite_eq_left hn]
    change (if (Equiv.swap a b (w.time g)).val ≤ j then some (w.part g) else none) = _
    simp only [swap_lt_cut a b _ rfl j ne,read]
  · let a := w.time.symm (Fin.last n)
    rw [mate,dite_eq_right hn]
    simp only [read]
    split
    next h =>
      have ht : (w.time g).val ≤ j := h
      have hne : g.val ≠ a.val := by
        intro he
        have haa : w.time a = Fin.last n := Equiv.apply_symm_apply _ _
        rw [Fin.ext he,haa,Fin.val_last] at ht
        omega
      congr 1
      ext x
      rw [mem_part,mem_part]
      exact swap_lt_cut a.castSucc a.succ _ rfl g.val hne
    next => rfl

def family (n : ℕ) : Family (Face n) (Word n) Face.rev n where
  atRank := view
  rev := rev
  inv := rev_rev
  rev_at := fun w i _ => rev_view w i
  pair := mate
  pair_inv := fun i _ => mate_inv i
  pair_ne := fun i _ => mate_ne i
  pair_at := fun i hi w j hj ne => mate_at i w j hj ne hi

end Word

end TwoEnds
