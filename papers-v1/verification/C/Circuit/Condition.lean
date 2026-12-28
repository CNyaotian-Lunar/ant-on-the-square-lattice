import Split
open Finset AntCycle AntBridge AntW
noncomputable section
namespace AntGlue
variable {R N L : ℕ}

def localSq (p : ℝ) (a : Shape → ℝ) (R : ℕ) (d : Bool) (η : ↥(W R d) → Bool) :=
  let ω := Site.extendOpen (Site.labels (W R d)) η
  (imposed d + (Site.cylinder p (box R) a (ω ∘ trans d) - Site.cylinder p (box R) a ω))^2

theorem agree (d : Bool) (x : Offset (R+1) → Bool) (z : Offset (R+1))
    (h : z.val ∈ W R d) :
    x z = Site.extendOpen (Site.labels (W R d)) (x ∘ free R d) z.val := by
  let u : ↥(W R d) := ⟨z.val,h⟩
  exact ((Site.labels (W R d)).injective.extend_apply (x ∘ free R d) (fun _ => true) u).symm

theorem plane_factor (p : ℝ) (a : Shape → ℝ) (d : Bool) (x : Offset (R+1) → Bool) :
    planeCost (R:=R) (pot p a) d x =
    both (x ∘ ends R d) * localSq p a R d (x ∘ free R d) := by
  let ω := Site.extendOpen (Site.labels (W R d)) (x ∘ free R d)
  have hw := Site.window_ok (trans d) (show (0:AntW.Site) ∉ box R from notMem_erase _ _)
  have h0 : ω 0 = true := Site.outside _ _ (by rw [Site.labels_ok]; exact hw.1)
  have h1 : ω (trans d 0) = true := Site.outside _ _ (by rw [Site.labels_ok]; exact hw.2.1)
  have hv (z : Offset R) : (along d z).val = trans d z.val := add_comm _ _
  have ho : both (x ∘ ends R d) =
      if x (inside (origin R)) && x (along d (origin R)) then 1 else 0 := rfl
  rw [ho,planeCost]
  split
  · rename_i h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp h
    have hl' : pot p a (fun z : Offset R => x (inside z)) = Site.cylinder p (box R) a ω := by
      apply pot_eq
      intro z hz
      have hm : z.val ∈ box R := mem_erase.mpr ⟨hz,z.property⟩
      rcases mem_insert.mp (hw.2.2.1 hm) with he|he
      · rw [he,h1]
        have he' : inside z = along d (origin R) := Subtype.ext (he.trans (hv (origin R)).symm)
        rw [he',hr]
      · exact agree d x (inside z) he
    have hr' : pot p a (fun z : Offset R => x (along d z)) =
        Site.cylinder p (box R) a (ω ∘ trans d) := by
      apply pot_eq
      intro z hz
      have hm : z.val ∈ box R := mem_erase.mpr ⟨hz,z.property⟩
      rw [Function.comp_apply, ← hv]
      rcases mem_insert.mp (hw.2.2.2 (mem_map.mpr ⟨z.val,hm,(hv z).symm⟩)) with he|he
      · rw [he,h0]
        have he' : along d z = inside (origin R) := Subtype.ext he
        rw [he',hl]
      · exact agree d x (along d z) he
    rw [hl',hr',one_mul]
    rfl
  · rw [zero_mul]

theorem both_avg (p : ℝ) : avg p both = p^2 :=
  (marginal p both _ (distinct 0 true)).symm.trans (open_mass p 0 true)

theorem condition_eq (p : ℝ) (hp : 0 < p) (a : Shape → ℝ) (d : Bool) :
    conditional (R:=R) p (pot p a) d = Site.mse p (box R) 0 (trans d) (imposed d) a := by
  let f : (Bool ⊕ ↥(W R d) → Bool) → ℝ :=
    fun w => both (w ∘ Sum.inl) * localSq p a R d (w ∘ Sum.inr)
  have he : planeCost (R:=R) (pot p a) d = fun x => f (fun i => x (pick R d i)) :=
    funext (plane_factor p a d)
  unfold conditional
  rw [open_mass, he, marginal p f _ (pick_inj R d)]
  unfold f
  rw [factor,both_avg,mul_div_cancel_left₀ _ (pow_pos hp _).ne']
  rfl

end AntGlue
