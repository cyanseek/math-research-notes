import FlagChange
import FlagMaximum

/-!
# Saving several units in the finite unions recurrence

In the intermediate results k+1 denotes the total number of colors.
The final theorem uses K for the total number of colors and assumes
an explicit upper bound for the triangle Ramsey number on K-1 colors.
-/

namespace TwoEnds
open LeapsInBounds Finset
namespace Budget

variable {n k d r : ℕ}
variable (c : Coloring (n+2) k)

theorem layers (hk : 1 ≤ k) (hr : MulticolorRamsey.UpperBound k (2*d+2))
    (hc : ¬ FiniteUnions.HasMonoUnions 2 (k+1) (n+2) c)
    (size : 2*((k+1)*d + r) ≤ n) :
    ∃ l : List (Layer n), l.Pairwise Layer.lower ∧
      (∀ a ∈ l, a.q < (k+1)*d + r) ∧
      ∀ j < r, ∃ a ∈ l, a.q = (k+1)*d + j ∧ a.label = name c d a.q := by
  induction r with
  | zero => exact ⟨[],by simp⟩
  | succ r ih =>
    obtain ⟨l,h,ht,he⟩ := ih (by omega)
    let a : Layer n := {
      q := (k+1)*d + r
      small := by omega
      label := name c d ((k+1)*d+r)
      apart := fun _ _ ha hb hd => name_apart c hk hr hc (by omega) ha hb hd
    }
    have eq : a.q = (k+1)*d+r := rfl
    refine ⟨a :: l,List.pairwise_cons.mpr ⟨ht,h⟩,?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with e|e
      · rw [e]; omega
      · have := ht b e
        omega
    · intro j hj
      by_cases u : j = r
      · exact ⟨a,List.mem_cons_self,by rw [u],rfl⟩
      obtain ⟨b,bm,bq,bl⟩ := he j (by omega)
      exact ⟨b,List.mem_cons_of_mem _ bm,bq,bl⟩

theorem accumulate (w : Word n) (fit : (k+1)*d + r ≤ n)
    (h : ∀ j < r, ∃ a : Layer n,
      a.q = (k+1)*d + j ∧ a.label = name c d a.q ∧ a.differs w) :
    r ≤ excess c (w.part ⟨(k+1)*d+r,by omega⟩) := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have p := ih (by omega) (fun j hj => h j (by omega))
    obtain ⟨a,e,f,t⟩ := h r (by omega)
    unfold Layer.differs at t
    rw [f] at t
    have l := change_cost c (w.nested (g:=a.lo) (h:=a.hi) (Nat.le_succ a.q))
      (w.part_card a.lo) (w.part_card a.hi) t
    simp only [Layer.lo,Layer.hi,e] at l
    exact (Nat.succ_le_succ p).trans l

theorem cost (hk : 1 ≤ k) (hr : MulticolorRamsey.UpperBound k (2*d+2))
    (hc : ¬ FiniteUnions.HasMonoUnions 2 (k+1) (n+2) c)
    (size : 2*((k+1)*d + r) ≤ n) :
    n+2+2*r ≤ (k+1)*(2*d+1) := by
  obtain ⟨l,ord,_,cover⟩ := layers c hk hr hc size
  obtain ⟨w,p⟩ := Layer.simultaneous l ord
  let q : Gap n := ⟨(k+1)*d+r,by omega⟩
  have a : r ≤ excess c (w.part q) := by
    apply accumulate c w (d:=d) (by omega)
    intro j hj
    obtain ⟨a,m,e,f⟩ := cover j hj
    exact ⟨a,e,f,(p a m).1⟩
  have b : r ≤ excess c (w.rev.part q) := by
    apply accumulate c w.rev (d:=d) (by omega)
    intro j hj
    obtain ⟨a,m,e,f⟩ := cover j hj
    exact ⟨a,e,f,(p a m).2⟩
  have v := excess_bound c hk hr hc (w.disj q q (by change (k+1)*d+r+((k+1)*d+r) ≤ n; omega))
  omega

end Budget

/-- The general bound. All natural-number subtractions in its conclusion
are exact under the hypotheses, as shown in the proof. -/
theorem finite_unions_many {K d r s : ℕ}
    (hr : MulticolorRamsey.UpperBound (K-1) (2*d+2))
    (hs : s < 2*r) (hk : s+2*r+2 ≤ K) :
    FiniteUnions.UpperBound 2 K (K*(2*d+1)-s) := by
  obtain ⟨k,rfl⟩ : ∃ k, K = k+1 := ⟨K-1,by omega⟩
  let n := (k+1)*(2*d+1)-s-2
  have eq : (k+1)*(2*d+1) = 2*((k+1)*d)+(k+1) := by ring
  have fit : 2*((k+1)*d+r) ≤ n := by unfold n; omega
  have card : (k+1)*(2*d+1)-s = n+2 := by unfold n; omega
  rw [card]
  intro c
  by_contra hc
  have := Budget.cost c (by omega) (k:=k) (d:=d) hr hc fit
  omega

/-- An explicit choice of the two integer parameters as functions of K. -/
theorem finite_unions_by_colors {K d : ℕ} (hk : 5 ≤ K)
    (hr : MulticolorRamsey.UpperBound (K-1) (2*d+2)) :
    FiniteUnions.UpperBound 2 K
      (K*(2*d+1) - min (2*(K/4)-1) (K-2*(K/4)-2)) := by
  exact finite_unions_many (r:=K/4) hr (by omega) (by omega)

end TwoEnds
