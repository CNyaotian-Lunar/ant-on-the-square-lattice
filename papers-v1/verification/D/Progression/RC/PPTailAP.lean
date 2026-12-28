import CPComposite
noncomputable section
namespace AntPole.Progressions
open Modulus
variable {K : Type*} [Field K] [DecidableEq K]
def index (h : ℕ) (s : ℤ) (k : ℕ) := ((h:ℤ)*k+s).toNat
lemma shift (h : ℕ) (hh : 0 < h) (s : ℤ) :
    ∃ d o : ℕ, ∀ k, index h s (k+d) = o+h*k := by
  let d := (-s).toNat
  have hd := Nat.le_mul_of_pos_left d hh
  refine ⟨d,index h s d,fun k => ?_⟩
  simp only [index,Nat.cast_add,mul_add,← Nat.cast_mul]
  unfold d at *
  omega
lemma tail (F : ℕ → Rat K) (t : Finset K) :
    ∃ N, ∀ n ≥ N, ∀ x ∈ allNew F n, x ∉ t := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a t _ ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ m, New F m a
    · obtain ⟨m,hm⟩ := h
      refine ⟨max N (m+1),?_⟩
      intro n hn x hx hey
      rcases Finset.mem_insert.mp hey with rfl|ht
      · exact hm.1 (((allNew_iff _ _ _).mp hx).2 m (by omega))
      exact hN n (by omega) x hx ht
    · refine ⟨N,?_⟩
      intro n hn x hx hey
      rcases Finset.mem_insert.mp hey with rfl|ht
      · exact h ⟨n,(allNew_iff _ _ _).mp hx⟩
      exact hN n hn x hx ht

def Growth (F : ℕ → Rat K) (h : ℕ) (s : ℤ) :=
  ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (allNew F (index h s k)).card

theorem robust (F : ℕ → Rat K) (h : ℕ) (hh : 0 < h) (s : ℤ)
    (t : Finset K) (bad : Finset ℕ) :
    Growth F h s ↔ ∀ M : ℕ, ∃ N, ∀ k ≥ N, k ∉ bad →
      M < (allNew F (index h s k) \ t).card := by
  obtain ⟨d,o,eq⟩ := shift h hh s
  obtain ⟨A,hA⟩ := tail F t
  constructor
  · intro g M
    obtain ⟨N,hN⟩ := g M
    refine ⟨N+A+d,?_⟩
    intro k hk _
    have hl : A ≤ index h s k := by
      have e := eq (k-d)
      rw [Nat.sub_add_cancel (by omega)] at e
      have := Nat.le_mul_of_pos_left (k-d) hh
      omega
    exact lt_of_lt_of_le (hN k (by omega)) (Finset.card_le_card (fun x hx =>
      Finset.mem_sdiff.mpr ⟨hx,hA _ hl x hx⟩))
  · intro g M
    obtain ⟨N,hN⟩ := g M
    refine ⟨N+bad.sup id+1,?_⟩
    intro k hk
    have hn : k ∉ bad := fun h => by
      have : k ≤ bad.sup id := Finset.le_sup (f:=id) h
      omega
    exact lt_of_lt_of_le (hN k (by omega) hn) (Finset.card_le_card Finset.sdiff_subset)
end AntPole.Progressions
#print axioms AntPole.Progressions.robust
