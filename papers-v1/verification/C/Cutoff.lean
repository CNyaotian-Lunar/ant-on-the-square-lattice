import Window

open Finset
noncomputable section
namespace Site
variable {α : Type*} [DecidableEq α] {p : ℝ}

/-- Conditional mean square of one direction on the canonical free window. -/
def mse (p : ℝ) (D : Finset α) (x : α) (e : α ≃ α) (t : ℝ) (a : Finset α → ℝ) :=
  let W := window D x e
  ∑ η, law p η * (t + (cylinder p D a (extendOpen (labels W) η ∘ e)
                         - cylinder p D a (extendOpen (labels W) η))) ^ 2

/-- Ordinary unweighted squared coefficient norm in a single output degree. -/
def cost (D : Finset α) (x : α) (e : α ≃ α) (t : ℝ) (a : Finset α → ℝ) (j : ℕ) :=
  ∑ S ∈ powersetCard j (window D x e), residual t x e (pad D a) S ^ 2

theorem pad_trunc (N : ℕ) (D : Finset α) (a : Finset α → ℝ) :
    pad D (truncate N a) = truncate N (pad D a) := by
  funext S
  by_cases h : S ⊆ D <;> simp [pad, truncate, h]

theorem free {D : Finset α} {x : α} {e : α ≃ α} {j : ℕ} {S : Finset α}
    (hS : S ∈ powersetCard j (window D x e)) : x ∉ S ∧ e x ∉ S ∧ S.card = j := by
  obtain ⟨hs, hj⟩ := mem_powersetCard.mp hS
  exact ⟨fun h => (mem_erase.mp (mem_erase.mp (hs h)).2).1 rfl,
    fun h => (mem_erase.mp (hs h)).1 rfl, hj⟩

theorem cost_low (D : Finset α) (x : α) (e : α ≃ α) (t : ℝ) (a : Finset α → ℝ)
    {j N : ℕ} (hj : j < N) :
    cost D x e t (truncate N a) j = cost D x e t a j := by
  unfold cost
  rw [pad_trunc]
  apply sum_congr rfl
  intro S hS
  obtain ⟨hx, hy, hs⟩ := free hS
  rw [low_unchanged x e _ t hx hy (hs.trans_lt hj)]

theorem cost_high (D : Finset α) (x : α) (e : α ≃ α) (t : ℝ) (a : Finset α → ℝ)
    {j N : ℕ} (hj : N < j) :
    cost D x e t (truncate N a) j = 0 := by
  unfold cost
  rw [pad_trunc]
  apply sum_eq_zero
  intro S hS
  obtain ⟨hx, hy, hs⟩ := free hS
  rw [high_zero x e _ t hx hy (hj.trans_eq hs.symm), zero_pow (by decide : 2 ≠ 0)]

theorem cost_top (D : Finset α) (x : α) (e : α ≃ α) (t : ℝ) (a : Finset α → ℝ)
    {N : ℕ} (hn : 0 < N) :
    cost D x e t (truncate N a) N ≤ 4 * ∑ S ∈ powersetCard N D, a S ^ 2 := by
  have hv : vertexBound x N (pad D a) (∑ S ∈ powersetCard N D, a S ^ 2) := by
    intro U hU
    calc
      _ = ∑ S ∈ U with S ⊆ D, a S ^ 2 := by
        rw [sum_filter]
        apply sum_congr rfl
        intro S _
        by_cases h : S ⊆ D <;> simp [pad, h]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro S hS
          obtain ⟨hu, hd⟩ := mem_filter.mp hS
          exact mem_powersetCard.mpr ⟨hd, (hU S hu).2⟩
        · intro S _ _
          exact sq_nonneg _
  unfold cost
  rw [pad_trunc]
  refine le_trans ?_ (keep_bound e hv (powersetCard N (window D x e)) (fun _ hS => free hS))
  apply le_of_eq
  apply sum_congr rfl
  intro S hS
  obtain ⟨hx, hy, hs⟩ := free hS
  rw [top_layer x e _ t hn hx hy hs]

theorem by_degree (h0 : 0 < p) (hp : p < 1) {D : Finset α} {x : α}
    (e : α ≃ α) (hr : x ∉ D) (a : Finset α → ℝ) (t : ℝ) :
    mse p D x e t a =
    ∑ j ∈ range ((window D x e).card+1), odds p ^ j * cost D x e t a j := by
  unfold mse
  rw [canonical_energy h0 hp e hr a t]
  apply sum_congr rfl
  intro j _
  unfold cost
  congr 1
  apply sum_congr rfl
  intro S hS
  obtain ⟨hx, hy, hs⟩ := free hS
  have hc : S = ∅ ↔ j = 0 := by rw [← hs, card_eq_zero]
  rw [residual, levels x e _ j hs hx hy, if_congr hc rfl rfl]

theorem p1_energy (h0 : 0 < p) (hp : p < 1) {D : Finset α} {x : α}
    (e : α ≃ α) (hr : x ∉ D) (a : Finset α → ℝ) (t : ℝ) (N : ℕ) :
    mse p D x e t (truncate N a) =
    ∑ j ∈ range (N+1), odds p ^ j * cost D x e t (truncate N a) j := by
  rw [by_degree h0 hp e hr]
  rcases le_total (window D x e).card N with h | h
  · apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro j _ hj
    have hlt := Nat.le_of_not_lt (mt mem_range.mpr hj)
    unfold cost
    rw [sum_eq_zero, mul_zero]
    intro S hS
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hS
    exact False.elim ((Nat.not_le_of_lt hlt) (hc ▸ card_le_card hs))
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro j _ hj
    rw [cost_high D x e t a (Nat.le_of_not_lt (mt mem_range.mpr hj)), mul_zero]

end Site

