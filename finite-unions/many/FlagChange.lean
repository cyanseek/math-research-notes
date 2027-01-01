import FlagLayer

/-!
# Simultaneous changes on both ends

On a contributing word, determine the pairs of cuts backwards, starting at
the end of the flag. For a layer with parameter q, all smaller designated
cuts belong to the later pairs. Thus the cuts at depth q consume the two
available steps, and the cuts at depth q+1 must already have been present.
-/

namespace TwoEnds
open Finset
variable {n : ℕ}
namespace Layer

def lower (a b : Layer n) : Prop := b.q < a.q

theorem fit {l : List (Layer n)} (h : l.Pairwise lower) (u : ℕ)
    (hu : ∀ a ∈ l, a.q < u) : l.length ≤ u := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    have p := ih h.2 a.q h.1
    have q := hu a List.mem_cons_self
    rw [List.length_cons]
    omega

def requested (l : List (Layer n)) (g : Gap n) : Prop :=
  ∃ a ∈ l, g = a.lo ∨ g = a.lo.rev

theorem outside {l : List (Layer n)} {a : Layer n} (h : ∀ b ∈ l, lower a b)
    (g : Gap n) (h1 : a.q ≤ g.val) (h2 : a.q + g.val ≤ n) :
    ¬ requested l g := by
  rintro ⟨b,hb,e⟩
  have hq : b.q < a.q := h b hb
  rcases e with rfl|rfl
  · change a.q ≤ b.q at h1
    omega
  · simp only [lo,Fin.val_rev] at h2
    have := b.small
    omega

theorem pair_slots (t : Equiv.Perm (Gap n)) (x y : Gap n) (ne : x ≠ y)
    (i : ℕ) (hx : i < (t x).val) (hy : i < (t y).val)
    (ux : (t x).val ≤ i+2) (uy : (t y).val ≤ i+2) (g : Gap n) :
    i < (t g).val ↔ (g = x ∨ g = y) ∨ i+2 < (t g).val := by
  have inj {p q : Gap n} (e : p ≠ q) : (t p).val ≠ (t q).val :=
    fun k => e (t.injective (Fin.ext k))
  have d := inj ne
  constructor
  · intro h
    by_cases e : g = x
    · exact Or.inl (Or.inl e)
    by_cases f : g = y
    · exact Or.inl (Or.inr f)
    have p := inj e
    have q := inj f
    right
    omega
  · rintro ((rfl|rfl)|h) <;> omega

theorem bounds (a : Layer n) : a.lo ≠ a.lo.rev ∧ a.hi ≠ a.lo ∧ a.hi ≠ a.lo.rev ∧
    a.hi.rev ≠ a.lo ∧ a.hi.rev ≠ a.lo.rev := by
  have := a.small
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro e <;> have v := congrArg Fin.val e <;>
    simp only [lo,hi,Fin.val_rev] at v <;> omega

theorem inner (a : Layer n) {l : List (Layer n)} (h : ∀ b ∈ l, lower a b) :
    ¬ requested l a.lo ∧ ¬ requested l a.lo.rev ∧
    ¬ requested l a.hi ∧ ¬ requested l a.hi.rev := by
  have := a.small
  refine ⟨outside h _ ?_ ?_,outside h _ ?_ ?_,outside h _ ?_ ?_,outside h _ ?_ ?_⟩ <;>
    simp only [lo,hi,Fin.val_rev] <;> omega

theorem next_pair (a : Layer n) {l : List (Layer n)} (h : ∀ b ∈ l, lower a b)
    {i : ℕ} {w : Word n}
    (late : i < (w.time a.lo).val) (late' : i < (w.rev.time a.lo).val)
    (tail : ∀ g, i+2 < (w.time g).val ↔ requested l g) :
    (∀ g, i < (w.time g).val ↔ requested (a :: l) g) ∧
    (w.time a.hi).val ≤ i ∧ (w.rev.time a.hi).val ≤ i := by
  obtain ⟨p,q,r,s⟩ := a.inner h
  obtain ⟨ne,ha,hb,hc,hd⟩ := a.bounds
  have z := pair_slots w.time a.lo a.lo.rev ne i late late'
    (not_lt.mp (mt (tail _).mp p)) (not_lt.mp (mt (tail _).mp q))
  refine ⟨?_,?_,?_⟩
  · intro g
    rw [z,tail]
    simp [requested]
  · rw [← not_lt,z,tail]
    simp [ha,hb,r]
  · rw [Word.rev_time,← not_lt,z,tail]
    simp [hc,hd,s]

theorem peel {w : Word n} (l : List (Layer n)) (h : l.Pairwise lower)
    (i : ℕ) (size : i+l.length*2 = n)
    (e : blocks (l.map ends) (seq w.view i (l.length*2+1)) ≠ 0) :
    (∀ g, i < (w.time g).val ↔ requested l g) ∧
    ∀ a ∈ l, a.differs w ∧ a.differs w.rev := by
  induction l generalizing i with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero] at size
    refine ⟨fun g => iff_of_false (by omega) (by simp [requested]),by simp⟩
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [List.length_cons,Nat.succ_mul] at size e
    rw [List.map_cons,blocks,seq_succ,seq_succ,seq_succ,
      Ends.block_cons _ (blocks_good _),← seq_succ,bit_product] at e
    obtain ⟨p,q⟩ := a.paired e.1
    obtain ⟨tail,done⟩ := ih h.2 (i+2) (by omega) e.2
    obtain ⟨m,k,r⟩ := a.next_pair h.1 (a.late p) (a.late q) tail
    refine ⟨m,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨b.diff p k,b.diff q r⟩
    · exact done b hb

/-- For any decreasing list of layer indices, one ordering changes label
from each prescribed size to the next, at both ends at once. -/
theorem simultaneous (l : List (Layer n)) (h : l.Pairwise lower) :
    ∃ w : Word n, ∀ a ∈ l, a.differs w ∧ a.differs w.rev := by
  cases l with
  | nil => exact ⟨Word.build n zig,by simp⟩
  | cons a l =>
    have q := a.small
    have len := fit (List.pairwise_cons.mp h).2 a.q (List.pairwise_cons.mp h).1
    have bound : (a :: l).length * 2 ≤ n := by rw [List.length_cons]; omega
    obtain ⟨w,hw⟩ := Word.detects ((a :: l).map ends) (by omega) (by simpa using bound)
    rw [List.length_map] at hw
    exact ⟨w,(peel (a :: l) h _ (Nat.sub_add_cancel bound) hw).2⟩

end Layer
end TwoEnds
