import Energy

open Finset
noncomputable section
namespace Site

variable {α : Type*} [DecidableEq α]

theorem sq_diff (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  apply sub_nonneg.mp
  convert sq_nonneg (a+b) using 1
  ring

/-- Ordinary counting mass on a vertex layer, tested on arbitrary finite sets. -/
def vertexBound (x : α) (j : ℕ) (a : Finset α → ℝ) (M : ℝ) : Prop :=
  ∀ U : Finset (Finset α), (∀ S ∈ U, x ∉ S ∧ S.card = j) → (∑ S ∈ U, a S ^ 2) ≤ M

theorem two_blocks {x : α} {j : ℕ} {a : Finset α → ℝ} {M : ℝ}
    (ha : vertexBound x j a M) (U : Finset (Finset α))
    (f g : Finset α → Finset α)
    (hf : Set.InjOn f (↑U : Set (Finset α))) (hg : Set.InjOn g (↑U : Set (Finset α)))
    (hf' : ∀ S ∈ U, x ∉ f S ∧ (f S).card = j)
    (hg' : ∀ S ∈ U, x ∉ g S ∧ (g S).card = j) :
    ∑ S ∈ U, (a (f S) - a (g S))^2 ≤ 4*M := by
  have hfM := ha (U.image f) (by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
    exact hf' S hS)
  have hgM := ha (U.image g) (by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
    exact hg' S hS)
  rw [sum_image hf] at hfM
  rw [sum_image hg] at hgM
  calc
    _ ≤ ∑ S ∈ U, (2 * a (f S)^2 + 2 * a (g S)^2) :=
      sum_le_sum (fun _ _ => sq_diff _ _)
    _ = 2 * (∑ S ∈ U, a (f S)^2) + 2 * (∑ S ∈ U, a (g S)^2) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * M + 2 * M :=
      add_le_add (mul_le_mul_of_nonneg_left hfM (by positivity))
        (mul_le_mul_of_nonneg_left hgM (by positivity))
    _ = _ := by ring

theorem keep_bound {x : α} {j : ℕ} {a : Finset α → ℝ} {M : ℝ}
    (e : α ≃ α) (ha : vertexBound x j a M)
    (U : Finset (Finset α)) (hu : ∀ S ∈ U, x ∉ S ∧ e x ∉ S ∧ S.card = j) :
    ∑ S ∈ U, keep e a S ^ 2 ≤ 4*M := by
  refine two_blocks ha U (fun S => S.map e.symm.toEmbedding) id
    (map_injective _).injOn Function.injective_id.injOn ?_ ?_
  · intro S hS
    simpa only [mem_map_equiv, Equiv.symm_symm, card_map] using (hu S hS).2
  · intro S hS
    exact ⟨(hu S hS).1, (hu S hS).2.2⟩

theorem add_vertex_inj {U : Finset (Finset α)} {x : α} (hx : ∀ S ∈ U, x ∉ S) :
    Set.InjOn (insert x) (↑U : Set (Finset α)) := by
  intro S hS T hT he
  simpa only [erase_insert (hx S hS), erase_insert (hx T hT)]
    using congrArg (fun V : Finset α => V.erase x) he

theorem drop_bound {x : α} {j : ℕ} {a : Finset α → ℝ} {M : ℝ}
    (e : α ≃ α) (hne : e x ≠ x) (ha : vertexBound x (j+1) a M)
    (U : Finset (Finset α)) (hu : ∀ S ∈ U, x ∉ S ∧ e x ∉ S ∧ S.card = j) :
    ∑ S ∈ U, drop x e a S ^ 2 ≤ 4*M := by
  refine two_blocks ha U (fun S => (insert x S).map e.symm.toEmbedding) (insert (e x))
    ?_ (add_vertex_inj (fun S hS => (hu S hS).2.1)) ?_ ?_
  · intro S hS T hT he
    exact add_vertex_inj (U := U) (x := x) (fun S hS => (hu S hS).1) hS hT (map_injective _ he)
  · intro S hS
    obtain ⟨hx, hy, hj⟩ := hu S hS
    simp only [mem_map_equiv, Equiv.symm_symm, mem_insert, hne, hy, or_self, not_false_eq_true,
      card_map, card_insert_of_notMem hx, hj, and_self]
  · intro S hS
    obtain ⟨hx, hy, hj⟩ := hu S hS
    simp [Ne.symm hne, hx, card_insert_of_notMem hy, hj]

/-- A degree-N truncation changes the output only from layer N onwards. -/
def truncate (N : ℕ) (a : Finset α → ℝ) (S : Finset α) : ℝ :=
  if S.card ≤ N then a S else 0

theorem low_unchanged (x : α) (e : α ≃ α) (a : Finset α → ℝ) (t : ℝ)
    {N : ℕ} {S : Finset α} (hx : x ∉ S) (hy : e x ∉ S) (hs : S.card < N) :
    residual t x e (truncate N a) S = residual t x e a S := by
  simp only [residual, keep, drop, shift, truncate, card_map, card_insert_of_notMem hx,
    card_insert_of_notMem hy, if_pos (Nat.le_of_lt hs), if_pos (Nat.succ_le_of_lt hs)]

theorem top_layer (x : α) (e : α ≃ α) (a : Finset α → ℝ) (t : ℝ)
    {N : ℕ} (hn : 0 < N) {S : Finset α} (hx : x ∉ S) (hy : e x ∉ S) (hs : S.card = N) :
    residual t x e (truncate N a) S = keep e a S := by
  have hS : S ≠ ∅ := by
    intro he
    rw [he, card_empty] at hs
    exact hn.ne hs
  simp [-Finset.map_insert, residual, keep, drop, shift, truncate, card_insert_of_notMem hx,
    card_insert_of_notMem hy, hs, hS]

theorem high_zero (x : α) (e : α ≃ α) (a : Finset α → ℝ) (t : ℝ)
    {N : ℕ} {S : Finset α} (hx : x ∉ S) (hy : e x ∉ S) (hs : N < S.card) :
    residual t x e (truncate N a) S = 0 := by
  have hS : S ≠ ∅ := by
    intro he
    rw [he, card_empty] at hs
    exact Nat.not_lt_zero N hs
  simp [-Finset.map_insert, residual, keep, drop, shift, truncate, card_insert_of_notMem hx,
    card_insert_of_notMem hy, hS, Nat.not_le_of_lt hs, Nat.not_le_of_lt (Nat.lt_succ_of_lt hs)]

end Site

