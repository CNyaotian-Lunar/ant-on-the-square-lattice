import Gradient

open Finset
noncomputable section
namespace Site

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι] {p : ℝ}

/-- Free coordinates indexed by ι. Outside values are irrelevant except at the two endpoints. -/
def extendOpen (v : ι ↪ α) (η : ι → Bool) : α → Bool :=
  Function.extend v η (fun _ => true)

omit [DecidableEq α] [DecidableEq ι] in
theorem outside (v : ι ↪ α) (η : ι → Bool) {x : α} (hx : x ∉ univ.map v) :
    extendOpen v η x = true := by
  have h : ¬∃ i, v i = x := by
    rintro ⟨i, rfl⟩
    exact hx (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  exact Function.extend_apply' η (fun _ => true) x h

omit [DecidableEq ι] in
theorem changeIndex (v : ι ↪ α) (g : Finset α → ℝ) :
    ∑ T : Finset ι, g (T.map v) = ∑ S ∈ (univ.map v).powerset, g S := by
  refine sum_bij (fun T _ => T.map v) ?_ ?_ ?_ ?_
  · exact fun T _ => mem_powerset.mpr (map_subset_map.mpr (subset_univ T))
  · exact fun _ _ _ _ h => map_injective v h
  · intro S hS
    refine ⟨univ.filter (fun i => v i ∈ S), mem_univ _, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp (mem_powerset.mp hS hx)
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨hi, hx⟩, rfl⟩
  · exact fun _ _ => rfl

omit [DecidableEq ι] in
theorem cyl_as_series (p : ℝ) (v : ι ↪ α) (a : Finset α → ℝ) (η : ι → Bool) :
    cylinder p (univ.map v) a (extendOpen v η) =
      series p (fun T => a (T.map v)) η := by
  unfold cylinder series
  rw [← changeIndex]
  simp only [chi, prod_map, extendOpen, v.injective.extend_apply]

theorem cyl_energy (h0 : 0 < p) (hp : p < 1) (v : ι ↪ α) (a : Finset α → ℝ) :
    ∑ η, law p η * cylinder p (univ.map v) a (extendOpen v η) ^ 2 =
      ∑ S ∈ (univ.map v).powerset, odds p ^ S.card * a S ^ 2 := by
  simp only [cyl_as_series]
  rw [parseval h0 hp, ← changeIndex]
  simp only [card_map]

def residual (t : ℝ) (x : α) (e : α ≃ α) (a : Finset α → ℝ) (S : Finset α) :=
  (if S = ∅ then t else 0) + (keep e a S + drop x e a S)

theorem residual_repr {D W : Finset α} {x : α} (e : α ≃ α)
    (hx : x ∉ W) (hy : e x ∉ W)
    (hD : D ⊆ insert (e x) W) (hE : D.map e.toEmbedding ⊆ insert x W)
    (hp : p < 1) (a : Finset α → ℝ) (t : ℝ) {ω : α → Bool}
    (ho : ω x = true) (ho' : ω (e x) = true) :
    t + (cylinder p D a (ω ∘ e) - cylinder p D a ω) =
    cylinder p W (residual t x e (pad D a)) ω := by
  rw [gradient e hx hy hD hE hp a ho ho']
  unfold cylinder residual
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq']
  simp [chi]

theorem group_energy (p : ℝ) (W : Finset α) (x : α) (e : α ≃ α)
    (hx : x ∉ W) (hy : e x ∉ W) (t : ℝ) (a : Finset α → ℝ) :
    ∑ S ∈ W.powerset, odds p ^ S.card * residual t x e a S ^ 2 =
    ∑ j ∈ range (W.card+1), odds p ^ j *
      ∑ S ∈ powersetCard j W,
        ((if j = 0 then t else 0) +
          (keep e (layer j a) S + drop x e (layer (j+1) a) S)) ^ 2 := by
  have hh : ∀ S ∈ W.powerset, S.card ∈ range (W.card+1) := by
    intro S hS
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hS)))
  rw [← sum_fiberwise_of_maps_to hh]
  apply sum_congr rfl
  intro j _
  rw [powersetCard_eq_filter, mul_sum]
  apply sum_congr rfl
  intro S hS
  obtain ⟨hSW, hj⟩ := mem_filter.mp hS
  have hs := mem_powerset.mp hSW
  have hc : S = ∅ ↔ j = 0 := by rw [← hj, card_eq_zero]
  rw [residual, levels x e a j hj (fun h => hx (hs h)) (fun h => hy (hs h)), hj, if_congr hc rfl rfl]

/-- Conditional mean square for a single direction; take t = 1 or t = 0. -/
theorem edge_energy (h0 : 0 < p) (hp : p < 1) (v : ι ↪ α)
    {D : Finset α} {x : α} (e : α ≃ α)
    (hx : x ∉ univ.map v) (hy : e x ∉ univ.map v)
    (hD : D ⊆ insert (e x) (univ.map v)) (hE : D.map e.toEmbedding ⊆ insert x (univ.map v))
    (a : Finset α → ℝ) (t : ℝ) :
    ∑ η, law p η * (t + (cylinder p D a (extendOpen v η ∘ e)
                           - cylinder p D a (extendOpen v η))) ^ 2 =
    ∑ j ∈ range ((univ.map v).card+1), odds p ^ j *
      ∑ S ∈ powersetCard j (univ.map v),
        ((if j = 0 then t else 0) +
          (keep e (layer j (pad D a)) S + drop x e (layer (j+1) (pad D a)) S)) ^ 2 := by
  rw [← group_energy p _ x e hx hy, ← cyl_energy h0 hp v]
  apply sum_congr rfl
  intro η _
  rw [residual_repr e hx hy hD hE hp a t (outside v η hx) (outside v η hy)]

end Site

