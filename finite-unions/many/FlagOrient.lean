import FlagWord

/-!
# A reversing bit on ordered partitions

Use the least name not in the block of zero and record on which side
of zero that name lies. The test only queries the cuts already present.
-/

namespace TwoEnds
open Finset
variable {n : ℕ}

namespace Face
def mark (f : Read n) (x : Pt n) : Prop := ∃ g S, f g = some S ∧ x ∈ S ∧ (0 : Pt n) ∉ S
def seen (v : Face n) (x : Pt n) : Prop := mark v.front x ∨ mark v.back x

theorem mark_read (w : Word n) (i : ℕ) (x : Pt n) :
    mark (w.read i) x ↔ ∃ g, (w.time g).val ≤ i ∧
      (w.pos x).val ≤ g.val ∧ g.val < (w.pos 0).val := by
  constructor
  · rintro ⟨g,S,e,xs,hs⟩
    unfold Word.read at e
    split at e
    next ht =>
      obtain rfl := Option.some.inj e
      rw [Word.mem_part] at xs hs
      exact ⟨g,ht,xs,by omega⟩
    next => contradiction
  · rintro ⟨g,t,p,q⟩
    exact ⟨g,w.part g,by simp [Word.read,t],(w.mem_part _ _).2 p,by simp [q]⟩

theorem mark_rev (w : Word n) (i : ℕ) (x : Pt n) :
    mark (w.rev.read i) x ↔ ∃ g, (w.time g).val ≤ i ∧
      (w.pos 0).val ≤ g.val ∧ g.val < (w.pos x).val := by
  rw [mark_read]
  simp only [Word.rev_time,Word.rev_pos,Fin.val_rev]
  constructor
  · rintro ⟨g,t,p,q⟩
    exact ⟨g.rev,t,by rw [Fin.val_rev]; omega,by rw [Fin.val_rev]; omega⟩
  · rintro ⟨g,t,p,q⟩
    exact ⟨g.rev,by simpa using t,by rw [Fin.val_rev]; omega,by rw [Fin.val_rev]; omega⟩

def separates (w : Word n) (g : Gap n) (x : Pt n) : Prop :=
  ((w.pos x).val ≤ g.val ∧ g.val < (w.pos 0).val) ∨
  ((w.pos 0).val ≤ g.val ∧ g.val < (w.pos x).val)

theorem seen_view (w : Word n) (i : ℕ) (x : Pt n) :
    (w.view i).seen x ↔ ∃ g, (w.time g).val ≤ i ∧ separates w g x := by
  change mark (w.read i) x ∨ mark (w.rev.read i) x ↔ _
  rw [mark_read,mark_rev]
  simp only [separates,and_or_left,exists_or]

theorem seen_mono (w : Word n) {i j : ℕ} (h : i ≤ j) {x : Pt n}
    (hx : (w.view i).seen x) : (w.view j).seen x := by
  obtain ⟨g,t,e⟩ := (seen_view w i x).1 hx
  exact (seen_view w j x).2 ⟨g,t.trans h,e⟩

theorem seen_some (v : Face n) : ∃ x, v.seen x := by
  obtain ⟨w,i,rfl⟩ := v.realize
  let g := w.time.symm 0
  have t : (w.time g).val ≤ i := by simp [g]
  by_cases h : g.val < (w.pos 0).val
  · obtain ⟨x,p⟩ := w.pos.surjective 0
    exact ⟨x,(seen_view w i x).2 ⟨g,t,Or.inl ⟨by simp [p],h⟩⟩⟩
  · obtain ⟨x,p⟩ := w.pos.surjective (Fin.last (n+1))
    exact ⟨x,(seen_view w i x).2 ⟨g,t,Or.inr ⟨by omega,by rw [p,Fin.val_last]; omega⟩⟩⟩

theorem exists_first (v : Face n) : ∃ a, v.seen a ∧ ∀ x, v.seen x → a ≤ x := by
  classical
  let u := univ.filter (seen v)
  have mem (x : Pt n) : x ∈ u ↔ v.seen x := by simp [u]
  obtain ⟨x,hx⟩ := v.seen_some
  have ne : u.Nonempty := ⟨x,(mem x).2 hx⟩
  exact ⟨u.min' ne,(mem _).1 (min'_mem u ne),fun y hy => min'_le u y ((mem y).2 hy)⟩

noncomputable def first (v : Face n) := v.exists_first.choose

theorem first_seen (v : Face n) : v.seen v.first := v.exists_first.choose_spec.1

theorem first_le (v : Face n) {x : Pt n} (h : v.seen x) : v.first ≤ x :=
  v.exists_first.choose_spec.2 x h

theorem first_pos (v : Face n) : 0 < v.first.val := by
  have ne : v.first ≠ 0 := by
    intro h
    have k := v.first_seen
    rw [h] at k
    rcases k with ⟨_,_,_,m,l⟩ | ⟨_,_,_,m,l⟩ <;> exact l m
  exact Nat.pos_of_ne_zero (fun e => ne (Fin.ext e))

@[simp] theorem first_rev (v : Face n) : v.rev.first = v.first := by
  have flip (x : Pt n) : v.rev.seen x ↔ v.seen x := or_comm
  exact le_antisymm (v.rev.first_le ((flip _).2 v.first_seen))
    (v.first_le ((flip _).1 v.rev.first_seen))

open Classical in
noncomputable def orient (v : Face n) : Bit := if mark v.back v.first then 1 else 0

theorem orient_view (w : Word n) (i : ℕ) :
    (w.view i).orient =
      if (w.pos 0).val < (w.pos (w.view i).first).val then 1 else 0 := by
  have eq : mark (w.view i).back (w.view i).first ↔
      (w.pos 0).val < (w.pos (w.view i).first).val := by
    change mark (w.rev.read i) _ ↔ _
    rw [mark_rev]
    constructor
    · rintro ⟨_,_,p,q⟩
      omega
    · intro h
      obtain ⟨g,t,e⟩ := (seen_view w i _).1 (w.view i).first_seen
      exact ⟨g,t,by unfold separates at e; omega⟩
  simp only [orient,eq]

theorem flips (n : ℕ) : Flips (Face.rev (n:=n)) orient := by
  intro v
  obtain ⟨w,i,rfl⟩ := v.realize
  rw [← Word.rev_view,orient_view,orient_view]
  have h := (w.view i).first_pos
  have ne : (w.pos 0).val ≠ (w.pos (w.view i).first).val := by
    intro e
    have he := w.pos.injective (Fin.ext e)
    rw [← he,Fin.val_zero] at h
    omega
  simp only [Word.rev_view,first_rev,Word.rev_pos,Fin.val_rev]
  split <;> split <;> first | omega | decide

end Face
end TwoEnds
