import Blocks

open Finset
noncomputable section
namespace Site

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι] {p : ℝ}

/-- Every finite observable admits a representation by absolute-site coefficients. -/
theorem all_cylinders (h0 : 0 < p) (hp : p < 1) (v : ι ↪ α)
    (f : (ι → Bool) → ℝ) :
    ∃ a : Finset α → ℝ, ∀ ω : α → Bool, cylinder p (univ.map v) a ω = f (ω ∘ v) := by
  refine ⟨fun S => coef p f (univ.filter (fun i => v i ∈ S)), ?_⟩
  intro ω
  have ht (T : Finset ι) : univ.filter (fun i => v i ∈ T.map v) = T := by
    ext i
    simp
  unfold cylinder
  rw [← changeIndex]
  simp only [ht, chi, prod_map]
  exact congrFun (inversion h0 hp f) (ω ∘ v)

/-- No spatial boundary rows are removed. -/
def window (D : Finset α) (x : α) (e : α ≃ α) :=
  ((D ∪ D.map e.toEmbedding).erase x).erase (e x)

theorem window_ok {D : Finset α} {x : α} (e : α ≃ α) (hr : x ∉ D) :
    x ∉ window D x e ∧ e x ∉ window D x e ∧
    D ⊆ insert (e x) (window D x e) ∧
    D.map e.toEmbedding ⊆ insert x (window D x e) := by
  refine ⟨by simp [window], by simp [window], ?_, ?_⟩
  · intro y hy
    by_cases he : y = e x
    · exact mem_insert.mpr (Or.inl he)
    · have hn : y ≠ x := fun h => hr (h ▸ hy)
      exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨he, mem_erase.mpr ⟨hn, mem_union_left _ hy⟩⟩))
  · intro y hy
    by_cases he : y = x
    · exact mem_insert.mpr (Or.inl he)
    · have hn : y ≠ e x := by
        intro h
        rw [h, mem_map_equiv, Equiv.symm_apply_apply] at hy
        exact hr hy
      exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨hn, mem_erase.mpr ⟨he, mem_union_right _ hy⟩⟩))

def labels (W : Finset α) : W ↪ α := ⟨Subtype.val, Subtype.val_injective⟩

omit [DecidableEq α] in
theorem labels_ok (W : Finset α) : univ.map (labels W) = W := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact j.property
  · intro hi
    exact mem_map.mpr ⟨⟨i, hi⟩, mem_univ _, rfl⟩

/-- The gradient energy identity on every rooted cylinder, without a window hypothesis. -/
theorem canonical_energy (h0 : 0 < p) (hp : p < 1) {D : Finset α} {x : α}
    (e : α ≃ α) (hr : x ∉ D) (a : Finset α → ℝ) (t : ℝ) :
    let W := window D x e
    ∑ η, law p η * (t + (cylinder p D a (extendOpen (labels W) η ∘ e)
                           - cylinder p D a (extendOpen (labels W) η))) ^ 2 =
    ∑ j ∈ range (W.card+1), odds p ^ j *
      ∑ S ∈ powersetCard j W,
        ((if j = 0 then t else 0) +
          (keep e (layer j (pad D a)) S + drop x e (layer (j+1) (pad D a)) S)) ^ 2 := by
  intro W
  have hh := window_ok e hr
  change x ∉ W ∧ e x ∉ W ∧ D ⊆ insert (e x) W ∧ D.map e.toEmbedding ⊆ insert x W at hh
  rw [← labels_ok W] at hh
  have h := edge_energy h0 hp (labels W) e hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 a t
  rw [labels_ok] at h
  exact h

end Site

