import ClusterPsi
open AntW AntTrial AntMean AntConstruct AntFace AntAbe MeasureTheory Filter Topology
noncomputable section
namespace AntClosed
open scoped Classical
variable {w : World} {p C k : ℝ} {M : ℕ} {μ : Measure World}

def badFace (M : ℕ) := {w : World | ¬ Good w M}
def big (M : ℕ) := {w : World | (M:ℕ∞) < (cluster8 w).encard}
def Volume8 (c : ℝ) := ∀ (p : ℝ) (hp : 0 < p) (hu : p < 1), c < p →
  ∃ C k : ℝ, 0 < C ∧ 0 < k ∧ ∀ R : ℕ, (Q hp.le hu.le).real (big R) ≤ C*Real.exp (-k*R)

lemma noCorner (h : ∀ z ∈ corners 0, w z ≠ false) : Good w M := by
  refine ⟨∅,?_,by simp⟩
  have hh (g : Site) (hg : Link w 0 g) : g = 0 := by
    induction hg with
    | start => rfl
    | via _ hz hu _ ih => exact (h _ (memCorners.mpr (ih ▸ hu)) hz).elim
  ext z
  simp only [Finset.coe_empty,Set.notMem_empty,iff_false]
  rintro ⟨hz,g,hg,ht⟩
  exact h z (memCorners.mpr (hh g hg ▸ ht)) hz

lemma badIncl (M : ℕ) :
    badFace M ⊆ ⋃ z ∈ corners 0, (shift z) ⁻¹' (big M) := by
  intro w hw
  have h : ¬ ∀ z ∈ corners 0, w z ≠ false := fun e => hw (noCorner e)
  push_neg at h
  obtain ⟨z,hz,he⟩ := h
  refine Set.mem_iUnion₂.mpr ⟨z,hz,?_⟩
  have hh := toCluster he (memCorners.mp hz)
  have hi : active w 0 ⊆ (fun u => u+z) '' cluster8 (shift z w) := by
    intro u hu
    exact ⟨u-z,hh ((memShift w z u 0).mpr hu),sub_add_cancel _ _⟩
  have hc := (Set.encard_le_encard hi).trans (Set.encard_image_le _ _)
  change (M:ℕ∞) < (cluster8 (shift z w)).encard
  by_contra! hn
  obtain ⟨hf,hm⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp (hc.trans hn)
  exact hw ⟨hf.toFinset,by simp,by rwa [← Set.ncard_eq_toFinset_card _ hf]⟩

lemma tail (hp : 0 ≤ p) (hu : p ≤ 1)
    (ht : ∀ R : ℕ, (Q hp hu).real (big R) ≤ C*Real.exp (-k*R)) (M : ℕ) :
    (Q hp hu).real (badFace M) ≤ 4*C*Real.exp (-k*M) := by
  letI := probQ hp hu
  refine (measureReal_mono (badIncl M)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hh (z : Site) : (Q hp hu).real (shift z ⁻¹' big M) ≤ C*Real.exp (-k*M) := by
    rw [measureReal_def,(preserve hp hu z).measure_preimage_emb (shift z).measurableEmbedding]
    exact ht M
  refine (Finset.sum_le_sum (fun z _ => hh z)).trans ?_
  rw [Finset.sum_const,cornerSize,nsmul_eq_mul]
  push_cast
  exact le_of_eq (mul_assoc _ _ _).symm

lemma badMeas (M : ℕ) : MeasurableSet (badFace M) := by
  let W := Region (M+3)
  let A := {x : ↥W → Bool | ¬Good (Site.extendOpen (Site.labels W) x) M}
  have e : badFace M = restrictW W ⁻¹' A := by
    ext w
    exact not_congr (localGood (w:=w) (M:=M) (fun z hz =>
      ((Site.labels W).injective.extend_apply (restrictW W w) (fun _ => true) ⟨z,hz⟩).symm))
  rw [e]
  have hr : Measurable (restrictW W) := measurable_pi_lambda _ (fun z => measurable_pi_apply z.val)
  exact hr (Set.toFinite A).measurableSet

lemma finiteAE [IsFiniteMeasure μ] (hk : 0 < k)
    (ht : ∀ M : ℕ, μ.real (badFace M) ≤ C*Real.exp (-k*M)) :
    ∀ᵐ w ∂μ, (active w 0).Finite := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hk)
  have h' : Tendsto (fun M : ℕ => C*Real.exp (-k*M)) atTop (𝓝 0) := by
    simpa [Function.comp_def,neg_mul] using h.const_mul C
  apply ge_of_tendsto' h'
  intro M
  refine (measureReal_mono ?_).trans (ht M)
  rintro w hw ⟨s,ha,_⟩
  exact hw (ha.symm ▸ s.finite_toSet)

lemma sealAE (hp : 0 ≤ p) (hu : p ≤ 1) (hk : 0 < k)
    (ht : ∀ M : ℕ, (Q hp hu).real (badFace M) ≤ C*Real.exp (-k*M)) :
    Sealed (Q hp hu) psi := by
  letI := probQ hp hu
  intro z d x hx
  obtain ⟨hl,hr⟩ := touches d x hx
  let f := L d x
  filter_upwards [(preserve hp hu f).quasiMeasurePreserving.ae (finiteAE hk ht)] with w hw
  intro hz
  apply atSeal _ hz hl hr
  have h : active w f ⊆ (fun u => u+f) '' active (shift f w) 0 := by
    intro u hu
    have he := (memShift w f u f).mpr hu
    rw [sub_self] at he
    exact ⟨u-f,he,sub_add_cancel _ _⟩
  exact (hw.image _).subset h
#print axioms sealAE
#print axioms tail
end AntClosed
