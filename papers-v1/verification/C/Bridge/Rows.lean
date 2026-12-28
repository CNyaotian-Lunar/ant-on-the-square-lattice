import Match
open Finset
noncomputable section
namespace AntBridge
open AntW
variable {N R : ℕ}

theorem raw_support (r : Edge) (h : r ∈ outputs N R) :
    r.2 ⊆ box R ∪ (box R).map (trans r.1).toEmbedding := by
  simp only [outputs, mem_insert,mem_union,mem_image,mem_product,mem_univ,true_and] at h
  rcases h with he|⟨⟨d,s⟩,hs,he⟩|⟨⟨d,s⟩,hs,he⟩
  · rw [he]; simp
  · rw [← he]
    have hb : s ⊆ box R := mem_powerset.mp (mem_filter.mp hs).1
    exact (erase_subset _ _).trans (hb.trans subset_union_left)
  · rw [← he]
    have hb : s ⊆ box R := mem_powerset.mp (mem_filter.mp hs).1
    have heq : right d s = (s.erase (-step d)).map (trans d).toEmbedding := by
      rw [map_eq_image]; rfl
    change right d s ⊆ box R ∪ (box R).map (trans d).toEmbedding
    rw [heq]
    exact (map_subset_map.mpr ((erase_subset _ _).trans hb)).trans subset_union_right

theorem in_window (d : Bool) (S : Shape) (h : (d,S) ∈ outputs N R) :
    S ⊆ Site.window (box R) 0 (trans d) := by
  have hf := AntW.supported (⟨(d,S),h⟩ : Row N R)
  change S.card ≤ N ∧ (0 : AntW.Site) ∉ S ∧ step d ∉ S at hf
  intro y hy
  unfold Site.window
  rw [trans_zero]
  exact mem_erase.mpr ⟨fun e => hf.2.2 (e ▸ hy),
    mem_erase.mpr ⟨fun e => hf.2.1 (e ▸ hy), raw_support _ h hy⟩⟩

theorem direction (x : Col N R → ℝ) (d : Bool) (j : ℕ) :
    (∑ r ∈ (outputs N R).filter (fun r => r.1 = d),
      if r.2.card = j then residual x r ^ 2 else 0) =
    Site.cost (box R) 0 (trans d) (imposed d) (coeff x) j := by
  let W := Site.window (box R) 0 (trans d)
  have hu : (outputs N R).filter (fun r => r.1 = d) ⊆ W.powerset.image (fun S => (d,S)) := by
    rintro ⟨d',S⟩ hr
    obtain ⟨ho,hd⟩ := mem_filter.mp hr
    change d'=d at hd
    subst d'
    exact mem_image.mpr ⟨S,mem_powerset.mpr (in_window d S ho),rfl⟩
  rw [sum_subset hu]
  · rw [sum_image (show Set.InjOn (fun S : Shape => (d,S)) (↑W.powerset : Set Shape)
      from fun _ _ _ _ h => (Prod.mk.inj h).2)]
    change (∑ S ∈ W.powerset, if S.card=j then residual x (d,S)^2 else 0) = _
    rw [← sum_filter, ← powersetCard_eq_filter]
    unfold Site.cost
    apply sum_congr rfl
    intro S hs
    obtain ⟨hx,hy,_⟩ := Site.free hs
    rw [trans_zero] at hy
    rw [row_eq x d S hx hy]
  · intro r hr hn
    obtain ⟨S,_,rfl⟩ := mem_image.mp hr
    have ho : (d,S) ∉ outputs N R := fun h => hn (mem_filter.mpr ⟨h,rfl⟩)
    simp [outside x _ ho]

theorem layer_eq (x : Col N R → ℝ) (j : ℕ) :
    layer j x = ∑ d : Bool, Site.cost (box R) 0 (trans d) (imposed d) (coeff x) j := by
  let f := fun r : Edge => if r.2.card = j then residual x r ^ 2 else 0
  have h : layer j x = ∑ r ∈ outputs N R, f r := sum_attach (outputs N R) f
  rw [h, ← sum_fiberwise (outputs N R) Prod.fst f]
  exact sum_congr rfl fun d _ => direction x d j

theorem total_energy {p : ℝ} (h0 : 0 < p) (hp : p < 1) (x : Col N R → ℝ) :
    (∑ d : Bool, Site.mse p (box R) 0 (trans d) (imposed d) (coeff x)) =
    ∑ j ∈ range (N+1), Site.odds p ^ j * layer j x := by
  have hm (d : Bool) := Site.p1_energy h0 hp (trans d)
    (show (0:AntW.Site) ∉ box R from notMem_erase _ _) (coeff x) (imposed d) N
  simp only [truncated] at hm
  simp only [hm,layer_eq,mul_sum]
  rw [sum_comm]

end AntBridge
