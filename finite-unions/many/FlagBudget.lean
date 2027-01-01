import LeapsInBounds.Statements.FiniteUnions
import LeapsInBounds.Proofs.MulticolorRamseyRecurrence
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# The two-flag inequality for an arbitrary number of colors

This file generalizes the flag and neighbor argument of
LeapsInBounds.Proofs.FiniteUnionsTwoChains (see LICENSE-upstream).
Here k is the number of colors remaining after one color is dropped.
-/

namespace TwoEnds.Budget
open LeapsInBounds LeapsInBounds.Proofs Finset
variable {n k : ℕ}

abbrev Subsets (n : ℕ) := Finset (Fin n)
abbrev Coloring (n k : ℕ) := Subsets n → Fin (k+1)

variable {c : Coloring n k} {A B X Y Z : Subsets n}

theorem noPair (hc : ¬ FiniteUnions.HasMonoUnions 2 (k+1) n c)
    (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Disjoint X Y)
    (h : c X = c Y) (h' : c X = c (X ∪ Y)) : False := by
  apply hc
  refine ⟨![X, Y], ?_, ?_, c X, ?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact hd
    · exact hd.symm
  · intro I hI
    have hI' : I = {0} ∨ I = {1} ∨ I = {0, 1} := by revert I; decide
    rcases hI' with rfl | rfl | rfl
    · simp
    · simpa using h.symm
    · simpa using h'.symm

theorem noTriangle (hc : ¬ FiniteUnions.HasMonoUnions 2 (k+1) n c)
    (hx : X ⊂ Y) (hy : Y ⊂ Z)
    (h : c (Y \ X) = c (Z \ X)) (h' : c (Y \ X) = c (Z \ Y)) : False := by
  have hu : (Y \ X) ∪ (Z \ Y) = Z \ X := by
    ext z
    simp only [mem_union, mem_sdiff]
    have hxy : z ∈ X → z ∈ Y := fun hz => hx.1 hz
    have hyz : z ∈ Y → z ∈ Z := fun hz => hy.1 hz
    tauto
  exact noPair hc (sdiff_nonempty.mpr hx.2) (sdiff_nonempty.mpr hy.2)
    (disjoint_left.mpr fun _ hu' hv => (mem_sdiff.mp hv).2 (mem_sdiff.mp hu').1)
    h' (hu.symm ▸ h : c (Y \ X) = c ((Y \ X) ∪ (Z \ Y)))

/-- A flag visits every nonempty rank once, starting with rank one. -/
def Flag (A : Subsets n) (p : ℕ → Subsets n) : Prop :=
  (∀ j < A.card, p j ⊆ A ∧ (p j).card = j + 1) ∧
  (∀ i j, i < j → j < A.card → p i ⊂ p j)

variable {p q : ℕ → Subsets n}

def hits (c : Coloring n k) (A : Subsets n) (p : ℕ → Subsets n) (i : Fin (k+1)) :=
  (range A.card).filter fun j => c (p j) = i

def count (c : Coloring n k) (A : Subsets n) (p : ℕ → Subsets n) (i : Fin (k+1)) :=
  (hits c A p i).card

theorem total (c : Coloring n k) (A : Subsets n) (p : ℕ → Subsets n) :
    ∑ i, count c A p i = A.card := by
  simp only [count, hits, card_filter]
  rw [sum_comm]
  simp

theorem left_chain {i : ℕ} (hp : Flag A p) (hi : i < A.card) :
    A \ p i ⊂ A ∧ A \ (A \ p i) = p i := by
  obtain ⟨h, h'⟩ := hp.1 i hi
  constructor
  · refine ⟨sdiff_subset, ?_⟩
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (p i).card)
    exact fun hh => (mem_sdiff.mp (hh (h hx))).2 hx
  · ext x
    simp only [mem_sdiff]
    have hx : x ∈ p i → x ∈ A := fun h' => h h'
    tauto

theorem right_chain {i : ℕ} (hd : Disjoint A B) (hq : Flag B q) (hi : i < B.card) :
    A ⊂ A ∪ q i ∧ (A ∪ q i) \ A = q i := by
  obtain ⟨h, h'⟩ := hq.1 i hi
  constructor
  · refine ⟨subset_union_left, ?_⟩
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (q i).card)
    exact fun hh => disjoint_left.mp hd (hh (mem_union_right A hx)) (h hx)
  · ext x
    simp only [mem_sdiff, mem_union]
    have hx : x ∈ A → x ∈ q i → False := fun ha hq' => disjoint_left.mp hd ha (h hq')
    tauto

/-- Each neighbor of the middle set is represented by a signed index. -/
def flank (A : Subsets n) (p q : ℕ → Subsets n) (x : ℤ) :=
  if x < 0 then A \ p (-x-1).toNat else A ∪ q (x-1).toNat

def neighbors (c : Coloring n k) (A B : Subsets n) (p q : ℕ → Subsets n) (i : Fin (k+1)) :=
  ((hits c A p i).image fun j : ℕ => -((j : ℤ)+1)) ∪
  ((hits c B q i).image fun j : ℕ => (j : ℤ)+1)

theorem neighbors_card (c : Coloring n k) (A B : Subsets n) (p q : ℕ → Subsets n) (i : Fin (k+1)) :
    (neighbors c A B p q i).card = count c A p i + count c B q i := by
  unfold neighbors count
  rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective]
  · intro j k h
    dsimp at h
    omega
  · intro j k h
    dsimp at h
    omega
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, _, hj⟩ := mem_image.mp hx
    obtain ⟨k, _, hk⟩ := mem_image.mp hy
    omega

variable {i : Fin (k+1)} {x y : ℤ}

theorem neighbor_spec (hx : x ∈ neighbors c A B p q i) :
    (x < 0 ∧ (-x-1).toNat < A.card ∧ c (p (-x-1).toNat) = i) ∨
    (0 < x ∧ (x-1).toNat < B.card ∧ c (q (x-1).toNat) = i) := by
  rcases mem_union.mp hx with h | h
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hj
    left
    rw [show (- -((j:ℤ)+1)-1).toNat = j by omega]
    exact ⟨by omega, mem_range.mp h₁, h₂⟩
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hj
    exact Or.inr ⟨by omega, by simpa using mem_range.mp h₁, by simpa using h₂⟩

theorem left_mono (hp : Flag A p) {j k : ℕ} (hl : j < k) (hk : k < A.card) :
    A \ p k ⊂ A \ p j := by
  have h := hp.2 j k hl hk
  have hs := (hp.1 k hk).1
  refine ⟨fun z hz => ?_, fun h' => h.2 ?_⟩
  · obtain ⟨ha, hn⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨ha, fun hj => hn (h.1 hj)⟩
  · intro z hz
    by_contra hn
    exact (mem_sdiff.mp (h' (mem_sdiff.mpr ⟨hs hz, hn⟩))).2 hz

theorem right_mono (hd : Disjoint A B) (hq : Flag B q)
    {j k : ℕ} (hl : j < k) (hk : k < B.card) : A ∪ q j ⊂ A ∪ q k := by
  have h := hq.2 j k hl hk
  have hs := (hq.1 k hk).1
  refine ⟨union_subset_union (Subset.refl A) h.1, fun h' => h.2 ?_⟩
  intro z hz
  rcases mem_union.mp (h' (mem_union_right A hz)) with ha | hj
  · exact False.elim (disjoint_left.mp hd ha (hs hz))
  · exact hj

theorem flank_mono (hd : Disjoint A B) (hp : Flag A p) (hq : Flag B q)
    (hx : x ∈ neighbors c A B p q i) (hy : y ∈ neighbors c A B p q i)
    (h : x < y) : flank A p q x ⊂ flank A p q y := by
  unfold flank
  rcases neighbor_spec hx with ⟨hx, hx', _⟩ | ⟨hx, hx', _⟩ <;>
    rcases neighbor_spec hy with ⟨hy, hy', _⟩ | ⟨hy, hy', _⟩
  · rw [ite_eq_left hx, ite_eq_left hy]
    exact left_mono hp (by omega) hx'
  · rw [ite_eq_left hx, ite_eq_right (not_lt.mpr hy.le)]
    exact ((left_chain hp hx').1).trans (right_chain hd hq hy').1
  · omega
  · rw [ite_eq_right (not_lt.mpr hx.le), ite_eq_right (not_lt.mpr hy.le)]
    exact right_mono hd hq (by omega) hy'

theorem incident (hd : Disjoint A B) (hp : Flag A p) (hq : Flag B q)
    (hx : x ∈ neighbors c A B p q i) :
    (flank A p q x ⊂ A ∧ c (A \ flank A p q x) = i) ∨
    (A ⊂ flank A p q x ∧ c (flank A p q x \ A) = i) := by
  unfold flank
  rcases neighbor_spec hx with ⟨hx, hx', he⟩ | ⟨hx, hx', he⟩
  · rw [ite_eq_left hx]
    obtain ⟨hl, hl'⟩ := left_chain hp hx'
    exact Or.inl ⟨hl, by rwa [hl']⟩
  · rw [ite_eq_right (not_lt.mpr hx.le)]
    obtain ⟨hl, hl'⟩ := right_chain hd hq hx'
    exact Or.inr ⟨hl, by rwa [hl']⟩

/-- In the chain of differences through the middle vertex A, the induced
coloring on its i-neighbors avoids i. -/
theorem cap {m : ℕ} (hk : 1 ≤ k) (hr : MulticolorRamsey.UpperBound k (m+1))
    (hc : ¬ FiniteUnions.HasMonoUnions 2 (k+1) n c)
    (hd : Disjoint A B) (hp : Flag A p) (hq : Flag B q) (i : Fin (k+1)) :
    count c A p i + count c B q i ≤ m := by
  rw [← neighbors_card]
  by_contra! hn
  let col (x y : ℤ) := c (flank A p q y \ flank A p q x)
  have havoid : ∀ x ∈ neighbors c A B p q i, ∀ y ∈ neighbors c A B p q i,
      x < y → col x y ≠ i := by
    intro x hx y hy h e
    have hxy := flank_mono hd hp hq hx hy h
    unfold col at e
    rcases incident hd hp hq hx with ⟨hl, hl'⟩ | ⟨hl, hl'⟩ <;>
      rcases incident hd hp hq hy with ⟨hr, hr'⟩ | ⟨hr, hr'⟩
    · exact noTriangle hc hxy hr (e.trans hl'.symm) (e.trans hr'.symm)
    · exact noTriangle hc hl hr (hl'.trans e.symm) (hl'.trans hr'.symm)
    · exact hr.2 ((hl.trans hxy).1)
    · exact noTriangle hc hl hxy (hl'.trans hr'.symm) (hl'.trans e.symm)
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, h₁, h₂⟩ :=
    MulticolorRamseyRecurrence.exists_triangle_of_avoid hk hr _ hn col i havoid
  exact noTriangle hc (flank_mono hd hp hq hx hy hxy) (flank_mono hd hp hq hy hz hyz) h₁ h₂

def extend (X A : Subsets n) (p : ℕ → Subsets n) (j : ℕ) :=
  if j < X.card then p j else A

theorem flag_extend (ha : X ⊆ A) (he : X.card + 1 = A.card) (hp : Flag X p) :
    Flag A (extend X A p) := by
  constructor
  · intro j hj
    unfold extend
    split
    · rename_i h
      exact ⟨(hp.1 j h).1.trans ha, (hp.1 j h).2⟩
    · exact ⟨Subset.refl A, by omega⟩
  · intro j k hj hk
    have h : j < X.card := by omega
    unfold extend
    rw [ite_eq_left h]
    split
    · exact hp.2 _ _ hj (by assumption)
    · obtain ⟨hjx, hjc⟩ := hp.1 j h
      exact ⟨hjx.trans ha, fun hh => by have := card_le_card hh; omega⟩

theorem flag_exists (A : Subsets n) : ∃ p, Flag A p := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp [Flag]⟩
  | @insert a A ha ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨_, flag_extend (subset_insert a A) (card_insert_of_notMem ha).symm hp⟩

theorem count_extend (c : Coloring n k) (he : X.card + 1 = A.card)
    (p : ℕ → Subsets n) (i : Fin (k+1)) :
    count c A (extend X A p) i = count c X p i + if c A = i then 1 else 0 := by
  simp only [count, hits, card_filter, ← he, sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [extend, ite_eq_left (mem_range.mp hj)]
  · simp [extend]

end TwoEnds.Budget
