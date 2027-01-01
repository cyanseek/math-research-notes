import FlagSplit

/-!
# Existence of a splitting word

Put label x at signed coordinate ±x, using the side prescribed at time
n+1-x. Sort the coordinates. Insert the gap immediately inward of each
nonzero label, in decreasing order of labels.
-/

namespace TwoEnds
open Finset
variable {n : ℕ}

namespace Word
open Face

def key (z : ℕ → Bit) (x : Pt n) : ℤ :=
  if z (n+1-x.val) = 1 then x.val else -(x.val : ℤ)

theorem key_inj (z : ℕ → Bit) : Function.Injective (key (n:=n) z) := by
  intro x y e
  apply Fin.ext
  unfold key at e
  split at e <;> split at e <;> omega

def before (z : ℕ → Bit) (x : Pt n) := univ.filter (fun y : Pt n => key z y < key z x)

def rank (z : ℕ → Bit) (x : Pt n) : Pt n :=
  ⟨(before z x).card,by
    have hx : x ∉ before z x := by simp [before]
    simpa [Pt] using card_lt_univ_of_notMem hx⟩

theorem rank_lt (z : ℕ → Bit) {x y : Pt n} (h : key z y < key z x) :
    (rank z y).val < (rank z x).val := by
  have sub : before z y ⊆ before z x := by
    intro a ha
    simp only [before,mem_filter,mem_univ,true_and] at ha ⊢
    exact lt_trans ha h
  exact card_lt_card ((ssubset_iff_of_subset sub).2 ⟨y,by simp [before,h],by simp [before]⟩)

theorem rank_inj (z : ℕ → Bit) : Function.Injective (rank (n:=n) z) := by
  intro x y h
  rcases lt_trichotomy (key z x) (key z y) with k|k|k
  · exact absurd (congrArg Fin.val h) (ne_of_lt (rank_lt z k))
  · exact key_inj z k
  · exact absurd (congrArg Fin.val h.symm) (ne_of_lt (rank_lt z k))

noncomputable def layout (n : ℕ) (z : ℕ → Bit) : Equiv.Perm (Pt n) :=
  Equiv.ofBijective (rank z) (Finite.injective_iff_bijective.mp (rank_inj z))

theorem layout_lt (z : ℕ → Bit) {x y : Pt n} (h : y.val < x.val) :
    (layout n z y).val < (layout n z x).val ↔ z (n+1-x.val) = 1 := by
  change (rank z y).val < (rank z x).val ↔ _
  by_cases k : z (n+1-x.val) = 1
  · have u : key z y < key z x := by
      unfold key
      rw [ite_eq_left k]
      split <;> omega
    exact iff_of_true (rank_lt z u) k
  · have u : key z x < key z y := by
      unfold key
      rw [ite_eq_right k]
      split <;> omega
    exact iff_of_false (not_lt.mpr (rank_lt z u).le) k

def who (i : Gap n) : Pt n := i.rev.succ

theorem who_val (i : Gap n) : (who i).val + i.val = n+1 := by
  simp only [who,Fin.val_succ,Fin.val_rev]
  omega

theorem who_pos (i : Gap n) : 0 < (who i).val := Nat.succ_pos _

theorem apart (p : Equiv.Perm (Pt n)) (i : Gap n) : (p (who i)).val ≠ (p 0).val := by
  intro e
  have a := p.injective (Fin.ext e)
  have h := who_pos i
  rw [a,Fin.val_zero] at h
  omega

def slot (p : Equiv.Perm (Pt n)) (i : Gap n) : Gap n :=
  ⟨if (p 0).val < (p (who i)).val then (p (who i)).val-1 else (p (who i)).val,by
    have ne := apart p i
    split <;> omega⟩

theorem slot_inj (p : Equiv.Perm (Pt n)) : Function.Injective (slot p) := by
  intro i j he
  have v := congrArg Fin.val he
  have a := apart p i
  have b := apart p j
  have same : (p (who i)).val = (p (who j)).val := by
    simp only [slot] at v
    split at v <;> split at v <;> omega
  exact Fin.rev_injective (Fin.succ_injective _ (p.injective (Fin.ext same)))

noncomputable def cuts (p : Equiv.Perm (Pt n)) : Equiv.Perm (Gap n) :=
  Equiv.ofBijective (slot p) (Finite.injective_iff_bijective.mp (slot_inj p))

noncomputable def build (n : ℕ) (z : ℕ → Bit) : Word n :=
  (layout n z,(cuts (layout n z)).symm)

theorem split_slot (p : Equiv.Perm (Pt n)) (i : Gap n)
    (q : Equiv.Perm (Gap n)) : separates (p,q) (slot p i) (who i) := by
  have a := apart p i
  simp only [separates,pos,slot]
  split <;> omega

theorem slot_min (z : ℕ → Bit) (i : Gap n) (x : Pt n)
    (h : separates (build n z) (slot (layout n z) i) x) :
    who i ≤ x := by
  by_contra! hlt
  have h1 := layout_lt z (x:=who i) (y:=0) (who_pos i)
  have h2 := layout_lt z (x:=who i) (y:=x) hlt
  have hf := h1.trans h2.symm
  have ne : (layout n z x).val ≠ (layout n z (who i)).val := by
    intro e
    exact (ne_of_lt hlt) ((layout n z).injective (Fin.ext e))
  have a := apart (layout n z) i
  simp only [separates,build,pos,slot] at h
  split at h <;> omega

theorem first_build (z : ℕ → Bit) (i : Gap n) :
    ((build n z).view i.val).first = who i := by
  apply le_antisymm
  · apply Face.first_le
    apply (seen_view _ _ _).2
    refine ⟨slot (layout n z) i,?_,split_slot _ _ _⟩
    change (((cuts (layout n z)).symm (cuts (layout n z) i)).val ≤ _)
    simp
  · obtain ⟨g,t,e⟩ := (seen_view _ _ _).1 ((build n z).view i.val).first_seen
    let j := (build n z).time g
    have hg : slot (layout n z) j = g := (cuts (layout n z)).apply_symm_apply g
    rw [← hg] at e
    have hi := who_val i
    have hj := who_val j
    change j.val ≤ i.val at t
    exact le_trans (show who i ≤ who j from Fin.le_def.mpr (by omega)) (slot_min z j _ e)

theorem bit_dichotomy (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide

theorem build_sides (z : ℕ → Bit) {i : ℕ} (hi : i ≤ n) :
    ((build n z).view i).orient = z i := by
  let j : Gap n := ⟨i,by omega⟩
  rw [orient_view,show ((build n z).view i).first = who j from first_build z j]
  have h := layout_lt z (x:=who j) (y:=0) (who_pos j)
  have idx : n+1-(who j).val = i := by
    have v := who_val j
    change (who j).val + i = n+1 at v
    omega
  rw [idx] at h
  simp only [build,pos,h]
  rcases bit_dichotomy (z i) with e|e <;> simp [e]

theorem build_pattern (n : ℕ) : (build n zig).pattern := fun _ h => build_sides _ h

end Word
end TwoEnds
