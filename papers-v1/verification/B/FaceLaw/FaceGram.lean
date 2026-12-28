import ClosedInput
open MeasureTheory AntAbe AntW AntTrial Finset
noncomputable section
namespace AntFace
variable {p : ℝ} {s t W : Shape}

def X (p : ℝ) (s : Shape) (w : World) := Site.chi p s w
def coeff (μ : Measure World) (p : ℝ) (f : World → ℝ) (s : Shape) :=
  ∫ w, X p s w * f w ∂μ
def restrictW (W : Shape) (w : World) : ↥W → Bool := fun z => w z.val
def label (W : Shape) (s : Shape) := s.subtype (· ∈ W)

lemma probQ (hp : 0 ≤ p) (hu : p ≤ 1) : IsProbabilityMeasure (Q hp hu) := by
  letI := normalized hp hu
  unfold Q
  infer_instance

lemma cylInt (hp : 0 ≤ p) (hu : p ≤ 1) (W : Shape) (F : (↥W → Bool) → ℝ) :
    ∫ w, F (restrictW W w) ∂Q hp hu = ∑ x, Site.law p x * F x := by
  letI := normalized hp hu
  let μ := Measure.pi (α:=fun _ : ↥W => Bool) (fun _ => coin p)
  have h : Measure.map (restrictW W) (Q hp hu) = μ :=
    Measure.infinitePi_map_restrict (X:=fun _ : Site => Bool) (fun _ => coin p) (I:=W)
  have hr : Measurable (restrictW W) := measurable_pi_lambda _ (fun z => measurable_pi_apply z.val)
  have he (x : ↥W → Bool) : μ.real {x} = Site.law p x := by
    rw [measureReal_def,← Set.univ_pi_singleton x]
    unfold μ
    rw [Measure.pi_pi,ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => atom hp hu (x i)
  have hi : Integrable F μ := by
    obtain ⟨C,hc⟩ := (Set.finite_range (fun z => ‖F z‖)).bddAbove
    exact Integrable.of_bound (measurable_of_finite F).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => hc (Set.mem_range_self x))
  rw [← integral_map hr.aemeasurable (measurable_of_finite F).aestronglyMeasurable,h,integral_fintype F hi]
  simp only [he,smul_eq_mul]

lemma labelEq (hs : s ⊆ W) : (label W s).map (Site.labels W) = s :=
  Finset.subtype_map_of_mem (p:=(· ∈ W)) (fun _ h => hs h)

lemma basisLabel (p : ℝ) (hs : s ⊆ W) (w : World) :
    X p s w = Site.chi p (label W s) (restrictW W w) := by
  unfold X Site.chi
  conv => lhs; rw [← labelEq hs,Finset.prod_map]
  rfl

lemma gramQ (hp : 0 ≤ p) (hu : p < 1) (s t : Shape) :
    ∫ w, X p s w * X p t w ∂Q hp hu.le =
      if s = t then AntFlowRoot.odds p ^ s.card else 0 := by
  let W := s ∪ t
  have hs : s ⊆ W := Finset.subset_union_left
  have ht : t ⊆ W := Finset.subset_union_right
  have h := cylInt hp hu.le W (fun x => Site.chi p (label W s) x * Site.chi p (label W t) x)
  simp only [← basisLabel p hs,← basisLabel p ht,← mul_assoc] at h
  have he : label W s = label W t ↔ s = t := by
    refine ⟨fun e => ?_,congrArg _⟩
    exact (labelEq hs).symm.trans ((congrArg (Finset.map (Site.labels W)) e).trans (labelEq ht))
  have hc : (label W s).card = s.card := by
    simpa using congrArg Finset.card (labelEq hs)
  rw [h,Site.gram hu,if_congr he (by rw [hc]) rfl]
  rfl

lemma basisMeas (p : ℝ) (s : Shape) : Measurable (X p s) := by
  have hr : Measurable (restrictW s) := measurable_pi_lambda _ (fun z => measurable_pi_apply z.val)
  rw [show X p s = Site.chi p (label s s) ∘ restrictW s from
    funext (basisLabel p (Finset.Subset.refl _))]
  exact (measurable_of_finite _).comp hr
lemma boundedX (p : ℝ) (s : Shape) : ∃ C, ∀ w, ‖X p s w‖ ≤ C := by
  obtain ⟨C,hc⟩ := (Set.finite_range (fun z => ‖Site.chi p (label s s) z‖)).bddAbove
  refine ⟨C,fun w => ?_⟩
  rw [basisLabel p (Finset.Subset.refl s)]
  exact hc (Set.mem_range_self _)
#print axioms gramQ
end AntFace

