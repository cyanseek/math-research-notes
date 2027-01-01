import FlagBudget
import Mathlib.Data.Finset.Max

/-!
# Maximum prefix counts and the cost of a change

The maximizing flag may be chosen separately for every set and every
color. No single flag realizing all the maxima is required.
-/

namespace TwoEnds.Budget
open LeapsInBounds Finset
variable {n k d : ℕ} {A B : Subsets n} {p : ℕ → Subsets n}
variable (c : Coloring n k)

def reaches (A : Subsets n) (i : Fin (k+1)) (j : ℕ) : Prop :=
  ∃ p, Flag A p ∧ count c A p i = j

open Classical in
noncomputable def peak (A : Subsets n) (i : Fin (k+1)) : ℕ :=
  Nat.findGreatest (reaches c A i) A.card

theorem count_bound (A : Subsets n) (p : ℕ → Subsets n) (i : Fin (k+1)) :
    count c A p i ≤ A.card := by
  unfold count hits
  exact (card_filter_le _ _).trans (le_of_eq (card_range _))

theorem peak_attained (A : Subsets n) (i : Fin (k+1)) :
    ∃ p, Flag A p ∧ count c A p i = peak c A i := by
  classical
  obtain ⟨p,h⟩ := flag_exists A
  exact Nat.findGreatest_spec (P:=reaches c A i) (count_bound c A p i) ⟨p,h,rfl⟩

theorem count_le (hp : Flag A p) (i : Fin (k+1)) : count c A p i ≤ peak c A i := by
  classical
  exact Nat.le_findGreatest (P:=reaches c A i) (count_bound c A p i) ⟨p,hp,rfl⟩

theorem peak_total (A : Subsets n) : A.card ≤ ∑ i, peak c A i := by
  obtain ⟨p,h⟩ := flag_exists A
  exact (total c A p).symm.le.trans (sum_le_sum fun i _ => count_le c h i)

noncomputable def excess (A : Subsets n) := (∑ i, peak c A i) - A.card

theorem excess_eq (A : Subsets n) : (∑ i, peak c A i) = A.card + excess c A := by
  have := peak_total c A
  unfold excess
  omega

theorem peak_cap (hk : 1 ≤ k) (hr : MulticolorRamsey.UpperBound k (2*d+2))
    (hc : ¬ FiniteUnions.HasMonoUnions 2 (k+1) n c)
    (hd : Disjoint A B) (i : Fin (k+1)) : peak c A i + peak c B i ≤ 2*d+1 := by
  obtain ⟨p,hp,ep⟩ := peak_attained c A i
  obtain ⟨q,hq,eq⟩ := peak_attained c B i
  rw [← ep,← eq]
  exact cap hk hr hc hd hp hq i

def finalHit (B : Subsets n) (i : Fin (k+1)) : ℕ := if c B = i then 1 else 0

theorem sum_final (B : Subsets n) : ∑ i, finalHit c B i = 1 := by
  simp [finalHit]

noncomputable def prior (B : Subsets n) (i : Fin (k+1)) :=
  peak c B i - finalHit c B i

theorem add_final (ha : A ⊆ B) (he : A.card+1 = B.card) (i : Fin (k+1)) :
    peak c A i + finalHit c B i ≤ peak c B i := by
  obtain ⟨p,h,e⟩ := peak_attained c A i
  rw [← e,finalHit,← count_extend c he]
  exact count_le c (flag_extend ha he h) i

theorem growth (ha : A ⊆ B) (he : A.card+1 = B.card) :
    excess c A ≤ excess c B ∧ (excess c A = excess c B → peak c A = prior c B) := by
  have f (i : Fin (k+1)) (_ : i ∈ univ) := add_final c ha he i
  have l := sum_le_sum f
  rw [sum_add_distrib,sum_final,excess_eq,excess_eq] at l
  refine ⟨by omega,?_⟩
  intro same
  have h : ∑ i, (peak c A i + finalHit c B i) = ∑ i, peak c B i := by
    rw [sum_add_distrib,sum_final,excess_eq,excess_eq]
    omega
  funext i
  have hi := (sum_eq_sum_iff_of_le f).1 h i (mem_univ _)
  unfold prior
  omega

theorem excess_mono (ha : A ⊆ B) : excess c A ≤ excess c B := by
  have grow (D : Subsets n) : excess c A ≤ excess c (A ∪ D) := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert x D _ ih =>
      rw [union_insert]
      by_cases h : x ∈ A ∪ D
      · rwa [insert_eq_of_mem h]
      · exact ih.trans (growth c (subset_insert x _) (card_insert_of_notMem h).symm).1
  simpa only [union_eq_right.mpr ha] using grow B

theorem excess_bound (hk : 1 ≤ k) (hr : MulticolorRamsey.UpperBound k (2*d+2))
    (hc : ¬ FiniteUnions.HasMonoUnions 2 (k+1) n c) (hd : Disjoint A B) :
    n + excess c A + excess c B ≤ (k+1)*(2*d+1) := by
  have sub : B ⊆ Aᶜ := by
    intro x hx
    exact mem_compl.mpr (fun h => disjoint_left.mp hd h hx)
  have m := excess_mono c sub
  have h := sum_le_sum (s:=univ) (fun i _ => peak_cap c hk hr hc (disjoint_compl_right (a:=A)) i)
  rw [sum_add_distrib,excess_eq,excess_eq,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] at h
  have card : A.card + Aᶜ.card = n := by simp
  omega

theorem prior_total (A : Subsets n) : A.card ≤ (∑ i, prior c A i)+1 := by
  have h (i : Fin (k+1)) : peak c A i ≤ prior c A i + finalHit c A i := by
    unfold prior
    omega
  have l := (peak_total c A).trans (sum_le_sum fun i _ => h i)
  rwa [sum_add_distrib,sum_final] at l

/-- The same tie-breaking rule for both vectors at a change of rank. -/
def pick (d : ℕ) (f : Fin (k+1) → ℕ) : Fin (k+1) :=
  let u := univ.filter (fun i => d < f i)
  if h : u.Nonempty then u.min' h else 0

theorem high (f : Fin (k+1) → ℕ) (h : (k+1)*d < ∑ i, f i) :
    d < f (pick d f) := by
  have e : (univ.filter (fun i => d < f i)).Nonempty := by
    by_contra he
    have b (i : Fin (k+1)) : f i ≤ d := not_lt.mp
      (fun k => he ⟨i,mem_filter.mpr ⟨mem_univ _,k⟩⟩)
    have l := sum_le_sum (s:=univ) (fun i _ => b i)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at l
    exact (not_lt.mpr l) h
  unfold pick
  dsimp only
  rw [dite_eq_left e]
  exact (mem_filter.mp (min'_mem _ e)).2

noncomputable def vector (q : ℕ) (A : Subsets n) : Fin (k+1) → ℕ :=
  if A.card = q+1 then peak c A else prior c A

noncomputable def name (d q : ℕ) (A : Subsets n) := (pick d (vector c q A)).val

theorem name_high {q : ℕ} (hq : (k+1)*d ≤ q) (h : q+1 ≤ A.card ∧ A.card ≤ q+2) :
    d < peak c A (pick d (vector c q A)) := by
  have h' : (k+1)*d < ∑ i, vector c q A i := by
    unfold vector
    split
    · have := peak_total c A
      omega
    · have := prior_total c A
      omega
  have le (i : Fin (k+1)) : vector c q A i ≤ peak c A i := by
    unfold vector prior
    split <;> simp
  exact lt_of_lt_of_le (high _ h') (le _)

theorem name_apart (hk : 1 ≤ k) (hr : MulticolorRamsey.UpperBound k (2*d+2))
    (hc : ¬ FiniteUnions.HasMonoUnions 2 (k+1) n c)
    {q : ℕ} (hq : (k+1)*d ≤ q) (hA : q+1 ≤ A.card ∧ A.card ≤ q+2)
    (hB : q+1 ≤ B.card ∧ B.card ≤ q+2) (hd : Disjoint A B) : name c d q A ≠ name c d q B := by
  intro e
  have eq : pick d (vector c q A) = pick d (vector c q B) := Fin.ext e
  have a := name_high c hq hA
  have b := name_high c hq hB
  have cp := peak_cap c hk hr hc hd (pick d (vector c q B))
  rw [eq] at a
  omega

theorem change_cost {q : ℕ} (ha : A ⊆ B) (hA : A.card = q+1) (hB : B.card = q+2)
    (e : name c d q A ≠ name c d q B) : excess c A + 1 ≤ excess c B := by
  have g := growth c ha (by omega)
  by_contra! l
  have eq := g.2 (by omega)
  apply e
  simp only [name,vector,ite_eq_left hA,ite_eq_right (show B.card ≠ q+1 by omega),eq]

end TwoEnds.Budget
