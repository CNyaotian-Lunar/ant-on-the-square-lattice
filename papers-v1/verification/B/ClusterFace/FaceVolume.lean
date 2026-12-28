import ErrorFace
open AntW AntTrial AntMean AntConstruct AntFace AntAbe MeasureTheory Filter Topology
noncomputable section
namespace AntClosed
open scoped Classical
variable {w : World} {C k : ℝ} {M : ℕ} {μ : Measure World}

lemma law {c : ℝ} (h8 : Volume8 c) : FaceLaw c := by
  intro p hpc hu hp
  obtain ⟨C,k,_,hk,ht⟩ := h8 p hp hu hpc
  letI := probQ hp.le hu.le
  let ν := Q hp.le hu.le
  have hh := tail hp.le hu.le ht
  have hf := finiteAE hk hh
  obtain ⟨hi,hpos⟩ := majorInt hk hh
  have hs : Integrable (fun w => psi w ^ 2) ν := by
    apply hi.mono' (measPsi.pow_const 2).aestronglyMeasurable
    filter_upwards [hf] with w hw
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hg : Good w 0
    · have h := boundPsi hg
      norm_num at h
      have h1 : 1 ≤ major k w := oneTerm hw k 0
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by simpa using h1)
    · simpa [truncPsi,hg] using errPoint hk hw 0
  refine ⟨_,_,hpos,half_pos hk,psi,?_,hs,sealAE hp.le hu.le hk hh,?_⟩
  · apply (hs.add (integrable_const 1)).mono' measPsi.aestronglyMeasurable
    filter_upwards with w
    simp only [Real.norm_eq_abs,Pi.add_apply]
    nlinarith [sq_nonneg (|psi w|-1),sq_abs (psi w)]
  apply Eventually.of_forall
  intro M
  have hb : ∀ᵐ w ∂ν, (truncPsi M w - psi w)^2 ≤ major k w * Real.exp (-(k/2)*M) :=
    hf.mono (fun _ h => errPoint hk h M)
  have hm := hi.mul_const (Real.exp (-(k/2)*M))
  have he : Integrable (fun w => (truncPsi M w - psi w)^2) ν := by
    apply hm.mono' (((measT M).sub measPsi).pow_const 2).aestronglyMeasurable
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb
  refine ⟨_,cylinder M,?_,he,?_⟩
  · apply Integrable.of_bound (measT M).aestronglyMeasurable ((M:ℝ)+1)
    filter_upwards with w
    rw [Real.norm_eq_abs,truncPsi]
    split
    · exact boundPsi (by assumption)
    · rw [abs_zero]; positivity
  · rw [← integral_mul_const]
    exact integral_mono_ae he hm hb
open AntFlowRoot AntFlow AntRoot AntUpper
theorem volumeLimit {R : ℕ → ℕ} (ha : Abe pc) (hv : VolumeTail pc) (hr : CriticalRSW)
    (h8 : Volume8 pc) (h : Growth R) :
    Tendsto (root (optimum R)) atTop (𝓝 (pc/(1-pc))) :=
  AntFace.projectedLimit ha hv hr (law h8) h
#print axioms law
#print axioms volumeLimit
end AntClosed
