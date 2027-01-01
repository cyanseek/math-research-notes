import FlagDetector

/-!
# Sum over flags modulo reversal
An abstract family only needs one reversal and one fixed-point-free pairing
for each omitted rank. The two ways of filling a gap may yield different
values at its rank and must agree everywhere else.
-/

namespace TwoEnds
open Finset

variable {V W : Type} {t : V → V} {n : ℕ}

def seq (f : ℕ → V) (a k : ℕ) : List V := (List.range k).map (fun i => f (a+i))

theorem seq_length (f : ℕ → V) (a k : ℕ) : (seq f a k).length = k := by
  simp [seq]

theorem seq_succ (f : ℕ → V) (a k : ℕ) : seq f a (k+1) = f a :: seq f (a+1) k := by
  unfold seq
  rw [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
  congr 2
  funext i
  simp [show a + (i+1) = a+1+i by omega]

structure Family (V W : Type) (t : V → V) (n : ℕ) where
  atRank : W → ℕ → V
  rev : W → W
  inv : Function.Involutive rev
  rev_at : ∀ w i, i ≤ n → atRank (rev w) i = t (atRank w i)
  pair : ℕ → W → W
  pair_inv : ∀ i, i ≤ n → Function.Involutive (pair i)
  pair_ne : ∀ i, i ≤ n → ∀ w, pair i w ≠ w
  pair_at : ∀ i, i ≤ n → ∀ w j, j ≤ n → j ≠ i → atRank (pair i w) j = atRank w j

theorem bit_cancel {a b : Bit} (h : a + b = 0) : a = b := by
  exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero b).symm)

theorem bit_free (a : Bit) : a + 1 ≠ a := by revert a; decide

theorem cancel [Fintype W] (f : W → Bit) (m : W → W) (hi : Function.Involutive m)
    (hn : ∀ w, m w ≠ w) (he : ∀ w, f (m w) = f w) : ∑ w, f w = 0 := by
  apply sum_involution (fun w _ => m w)
  · intro w _
    rw [he w, CharTwo.add_self_eq_zero]
  · exact fun w _ _ => hn w
  · exact fun _ _ => mem_univ _
  · exact fun w _ => hi w

namespace Family
variable (A : Family V W t n)

def flag (w : W) := seq (A.atRank w) 0 (n+1)

theorem flag_rev (w : W) : A.flag (A.rev w) = (A.flag w).map t := by
  unfold flag seq
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact A.rev_at _ _ (by have := List.mem_range.mp hi; omega)

theorem flag_pair {i : ℕ} (hi : i ≤ n) (w : W) :
    (A.flag (A.pair i w)).eraseIdx i = (A.flag w).eraseIdx i := by
  unfold flag seq
  rw [List.eraseIdx_map,List.eraseIdx_map]
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp (List.mem_of_mem_eraseIdx hj)
  have hn : j ≠ i := by
    obtain ⟨k,hk,hne,e⟩ := List.mem_eraseIdx_iff_getElem.mp hj
    rw [List.getElem_range hk] at e
    exact e ▸ hne
  exact A.pair_at i hi _ _ (by omega) (by omega)

variable [Fintype W]

def value (s : V → Bit) (f : C V) := ∑ w, s (A.atRank w 0) * f (A.flag w)

theorem vanish_term {s : V → Bit} (hs : Flips t s) (hn : 0 < n)
    {p : C V} (hp : Stable t p) (i : ℕ) (hi : i ≤ n) :
    ∑ w, s (A.atRank w 0) * p ((A.flag w).eraseIdx i) = 0 := by
  let j := if i = 0 then 1 else 0
  have hj : j ≤ n := by unfold j; split <;> omega
  have hji : j ≠ i := by unfold j; split <;> omega
  let g : W → Bit := fun w => p ((A.flag w).eraseIdx i)
  have z : ∑ w, s (A.atRank w j) * g w = 0 := by
    apply cancel _ (A.pair i) (A.pair_inv i hi) (A.pair_ne i hi)
    intro w
    simp only [g, A.pair_at i hi w j hj hji,A.flag_pair hi]
  have hr : ∀ w, A.rev w ≠ w := by
    intro w he
    have e := congrArg s (A.rev_at w 0 (Nat.zero_le _))
    rw [he,hs] at e
    exact bit_free _ e.symm
  have hg (w : W) : g (A.rev w) = g w := by
    unfold g
    rw [A.flag_rev,List.eraseIdx_map]
    exact congrFun hp _
  have sum : ∑ w, (s (A.atRank w 0) + s (A.atRank w j)) * g w = 0 := by
    apply cancel _ A.rev A.inv hr
    intro w
    rw [hg, A.rev_at _ _ hj,A.rev_at _ _ (Nat.zero_le _), hs,hs]
    have eq (x y : Bit) : x + 1 + (y + 1) = x + y := by revert x y; decide
    rw [eq]
  simp only [add_mul,sum_add_distrib,z,add_zero] at sum
  exact sum

theorem vanish {s : V → Bit} (hs : Flips t s) (hn : 0 < n)
    {p : C V} (hp : Stable t p) : A.value s (cob p) = 0 := by
  unfold value cob
  simp only [flag,seq_length,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  exact A.vanish_term hs hn hp i (by have := mem_range.mp hi; omega)

theorem replace {s : V → Bit} (hs : Flips t s) (hn : 0 < n)
    {f g : C V} (h : Same t f g) : A.value s f = A.value s g := by
  obtain ⟨p,hp,_,rfl⟩ := h
  have he : A.value s (g + cob p) = A.value s g + A.value s (cob p) := by
    simp only [value, Pi.add_apply, mul_add, sum_add_distrib]
  rw [he,A.vanish hs hn hp,add_zero]

end Family
end TwoEnds
