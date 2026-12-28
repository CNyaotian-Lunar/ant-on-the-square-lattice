import FaceBessel
open MeasureTheory AntAbe AntW AntTrial AntFlowRoot Finset
noncomputable section
namespace AntFace
variable {p : ℝ} {f : World → ℝ} {s W : Shape}

lemma noSupport (hp : 0 < p) (hu : p < 1) (F : (↥W → Bool) → ℝ) (hs : ¬s ⊆ W) :
    coeff (Q hp.le hu.le) p (fun w => F (restrictW W w)) s = 0 := by
  letI := probQ hp.le hu.le
  let a := Site.coef p F
  let τ := fun t : Finset (↥W) => t.map (Site.labels W)
  have e (w : World) : F (restrictW W w) = ∑ t, a t * X p (τ t) w := by
    have hh := congrFun (Site.inversion hp hu F) (restrictW W w)
    rw [← hh]
    unfold Site.series
    apply Finset.sum_congr rfl
    intro t _
    simp only [X,Site.chi,τ,Finset.prod_map]; rfl
  have hi (t : Finset (↥W)) (_ : t ∈ Finset.univ) :
      Integrable (fun w => a t*(X p s w*X p (τ t) w)) (Q hp.le hu.le) :=
    (intXF (intX p (τ t)) p s).const_mul _
  unfold coeff
  simp only [e,Finset.mul_sum,mul_left_comm (X p s _) (a _)]
  rw [integral_finset_sum _ hi]
  apply Finset.sum_eq_zero
  intro t _
  have hn : s ≠ τ t := by
    rintro rfl
    apply hs
    intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hx
    exact z.property
  rw [integral_const_mul,gramQ hp.le hu,if_neg hn,mul_zero]

def shift (f : Site) := MeasurableEquiv.piCongrLeft (fun _ : Site => Bool) (Equiv.subRight f)

lemma shiftVal (f : Site) (w : World) (z : Site) : shift f w z = w (z+f) := by
  have h : shift f w (z+f-f) = w (z+f) :=
    Equiv.piCongrLeft_apply_apply (fun _ : Site => Bool) (Equiv.subRight f) w (z+f)
  simpa using h

lemma preserve (hp : 0 ≤ p) (hu : p ≤ 1) (f : Site) :
    MeasurePreserving (shift f) (Q hp hu) (Q hp hu) := by
  letI := normalized hp hu
  exact ⟨(shift f).measurable,Measure.infinitePi_map_piCongrLeft (X:=fun _ : Site => Bool)
    (fun _ => coin p) (Equiv.subRight f)⟩

lemma shifted (hp : 0 ≤ p) (hu : p ≤ 1) (f : World → ℝ) (z : Site) (s : Shape) :
    coeff (Q hp hu) p f (AntFlow.view z s) = coeff (Q hp hu) p (f ∘ shift z) s := by
  unfold coeff
  rw [← (preserve hp hu z).integral_comp (shift z).measurableEmbedding]
  have h (w : World) : X p (AntFlow.view z s) (shift z w) = X p s w := by
    unfold X Site.chi AntFlow.view
    rw [Finset.prod_image (show Function.Injective (fun a : Site => a-z) from
      fun _ _ e => sub_left_inj.mp e).injOn]
    simp [shiftVal]
  simp only [h,Function.comp_apply]
#print axioms noSupport
#print axioms shifted
end AntFace
