import Basis

open Finset
noncomputable section
namespace Site
variable {α : Type*} [DecidableEq α] {p : ℝ}

def cylinder (p : ℝ) (D : Finset α) (a : Finset α → ℝ) (ω : α → Bool) : ℝ :=
  ∑ S ∈ D.powerset, a S * chi p S ω

/-- Includes both coefficients that survive setting the other endpoint open. -/
theorem pin {x : α} {W : Finset α} (hx : x ∉ W) (hp : p < 1)
    (a : Finset α → ℝ) {ω : α → Bool} (ho : ω x = true) :
    cylinder p (insert x W) a ω =
    cylinder p W (fun S => a S + a (insert x S)) ω := by
  have hd : Disjoint W.powerset (W.powerset.image (insert x)) := by
    rw [disjoint_left]
    intro S hS hi
    obtain ⟨T, _, rfl⟩ := mem_image.mp hi
    exact hx (mem_powerset.mp hS (mem_insert_self x T))
  have hinj : Set.InjOn (insert x) (↑W.powerset : Set (Finset α)) := by
    intro S hS T hT h
    have hs : x ∉ S := fun e => hx (mem_powerset.mp hS e)
    have ht : x ∉ T := fun e => hx (mem_powerset.mp hT e)
    simpa only [erase_insert hs, erase_insert ht] using congrArg (fun U : Finset α => U.erase x) h
  unfold cylinder
  rw [powerset_insert, sum_union hd, sum_image hinj, ← sum_add_distrib]
  apply sum_congr rfl
  intro S hS
  have hs : x ∉ S := fun e => hx (mem_powerset.mp hS e)
  simp [chi, prod_insert hs, ho, opened hp, add_mul]

def shift (e : α ≃ α) (a : Finset α → ℝ) (S : Finset α) :=
  a (S.map e.symm.toEmbedding)

omit [DecidableEq α] in
theorem undo (e : α ≃ α) (S : Finset α) :
    (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
  ext i
  simp only [mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]

omit [DecidableEq α] in
theorem translate (p : ℝ) (D : Finset α) (e : α ≃ α)
    (a : Finset α → ℝ) (ω : α → Bool) :
    cylinder p D a (ω ∘ e) =
    cylinder p (D.map e.toEmbedding) (shift e a) ω := by
  unfold cylinder
  refine sum_bij' (fun S _ => S.map e.toEmbedding) (fun T _ => T.map e.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hS))
  · intro T hT
    have h := (map_subset_map (f := e.symm.toEmbedding)).mpr (mem_powerset.mp hT)
    rw [undo] at h
    exact mem_powerset.mpr h
  · intro S _
    exact undo e S
  · intro T _
    exact undo e.symm T
  · intro S _
    simp only [shift, undo, chi, prod_map, Equiv.toEmbedding_apply, Function.comp_apply]

def pad (D : Finset α) (a : Finset α → ℝ) (S : Finset α) : ℝ :=
  if S ⊆ D then a S else 0

theorem enlarge (p : ℝ) {D E : Finset α} (hs : D ⊆ E) (a : Finset α → ℝ)
    (ω : α → Bool) :
    cylinder p D a ω = cylinder p E (pad D a) ω := by
  unfold cylinder
  calc
    _ = ∑ S ∈ D.powerset, pad D a S * chi p S ω := by
      apply sum_congr rfl
      intro S hS
      rw [pad, if_pos (mem_powerset.mp hS)]
    _ = _ := by
      apply sum_subset (fun S hS => mem_powerset.mpr ((mem_powerset.mp hS).trans hs))
      intro S _ hS
      rw [pad, if_neg (mt mem_powerset.mpr hS), zero_mul]

def keep (e : α ≃ α) (a : Finset α → ℝ) (S : Finset α) : ℝ :=
  shift e a S - a S

def drop (x : α) (e : α ≃ α) (a : Finset α → ℝ) (S : Finset α) : ℝ :=
  shift e a (insert x S) - a (insert (e x) S)

omit [DecidableEq α] in
theorem keep_zero (e : α ≃ α) (a : Finset α → ℝ) : keep e a ∅ = 0 := by
  simp [keep, shift]

theorem shift_pad (e : α ≃ α) (D : Finset α) (a : Finset α → ℝ) :
    pad (D.map e.toEmbedding) (shift e a) = shift e (pad D a) := by
  funext S
  have h : S ⊆ D.map e.toEmbedding ↔ S.map e.symm.toEmbedding ⊆ D := by
    rw [← map_subset_map (f := e.symm.toEmbedding), undo]
  simp only [shift, pad, h]

/-- For each directed edge x → e x, W contains all other variables from both translates. -/
theorem gradient {D W : Finset α} {x : α} (e : α ≃ α)
    (hx : x ∉ W) (hy : e x ∉ W)
    (hD : D ⊆ insert (e x) W) (hE : D.map e.toEmbedding ⊆ insert x W)
    (hp : p < 1) (a : Finset α → ℝ) {ω : α → Bool} (ho : ω x = true) (ho' : ω (e x) = true) :
    cylinder p D a (ω ∘ e) - cylinder p D a ω =
    cylinder p W (fun S => keep e (pad D a) S + drop x e (pad D a) S) ω := by
  rw [translate, enlarge p hE, enlarge p hD, shift_pad, pin hx hp _ ho, pin hy hp _ ho']
  unfold cylinder
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  unfold keep drop
  ring

def layer (j : ℕ) (a : Finset α → ℝ) (S : Finset α) : ℝ :=
  if S.card = j then a S else 0

theorem levels (x : α) (e : α ≃ α) (a : Finset α → ℝ)
    (j : ℕ) {S : Finset α} (hs : S.card = j) (hx : x ∉ S) (hy : e x ∉ S) :
    keep e a S + drop x e a S =
    keep e (layer j a) S + drop x e (layer (j+1) a) S := by
  simp only [keep, drop, shift, layer, card_map, card_insert_of_notMem hx,
    card_insert_of_notMem hy, hs, if_true]

end Site

