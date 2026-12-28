import FaceEndpoint
open MeasureTheory AntAbe AntW AntTrial AntFlowRoot AntConstruct AntMean AntFlow AntRoot AntUpper
open Filter Topology
noncomputable section
namespace AntFace

def Cylinder (M : ℕ) (g : World → ℝ) :=
  ∃ W : Shape, (∀ z ∈ W, near M z) ∧ ∃ F : (↥W → Bool) → ℝ, g = fun w => F (restrictW W w)

def Approx (μ : Measure World) (f : World → ℝ) (C k : ℝ) :=
  Integrable f μ ∧ Integrable (fun w => f w ^ 2) μ ∧ Sealed μ f ∧
    ∀ᶠ M : ℕ in atTop, ∃ g : World → ℝ, Cylinder (M+3) g ∧
      Integrable g μ ∧ Integrable (fun w => (g w - f w)^2) μ ∧
      (∫ w, (g w - f w)^2 ∂μ) ≤ C * Real.exp (-k*M)

def FaceLaw (c : ℝ) := ∀ d : ℝ, c < d → ∀ hd : d < 1, ∀ hp : 0 < d,
  ∃ C k : ℝ, 0 < C ∧ 0 < k ∧ ∃ f : World → ℝ, Approx (Q hp.le hd.le) f C k

lemma radius {p : ℝ} (hp : 0 < p) (hu : p < 1) {M : ℕ} {g : World → ℝ}
    (h : Cylinder M g) : Local (clean (coeff (Q hp.le hu.le) p g)) M := by
  obtain ⟨W,hw,F,rfl⟩ := h
  intro t ht z hz
  apply hw
  by_contra hn
  have hn' : ¬t ⊆ W := fun e => hn (e hz)
  exact ht (by simp [clean,noSupport hp hu F hn'])

theorem toClosed {c : ℝ} (hc : 0 < c) (h : FaceLaw c) : ClosedInput c := by
  intro d hd hu
  have hp := hc.trans hd
  obtain ⟨C,k,hC,hk,f,hf,hs,he,hm⟩ := h d hd hu hp
  let μ := Q hp.le hu.le
  let A := ∫ w, f w^2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hr : 0 < odds d := div_pos hp (sub_pos.mpr hu)
  refine ⟨A+1,C,k,by linarith,hC,hk,clean (coeff μ d f),by simp [clean],endpoint hp.le hu hf he,?_,?_⟩
  · intro S
    exact (cleanBound hr (bessel hp hu hf hs) S).trans (by unfold A μ; linarith)
  filter_upwards [hm] with M hM
  obtain ⟨g,hg,hi,hj,hb⟩ := hM
  refine ⟨clean (coeff μ d g),radius hp hu hg,by simp [clean],?_⟩
  have eq : clean (coeff μ d g) - clean (coeff μ d f) = clean (coeff μ d (fun w => g w - f w)) := by
    rw [minus hi hf]
    funext t
    by_cases h : t = ∅ <;> simp [clean,h,μ]
  rw [eq]
  intro S
  exact (cleanBound hr (bessel hp hu (hi.sub hf) hj) S).trans hb

theorem projectedLimit {R : ℕ → ℕ} (ha : Abe pc) (hv : VolumeTail pc) (hr : CriticalRSW)
    (ht : FaceLaw pc) (h : Growth R) :
    Tendsto (root (optimum R)) atTop (𝓝 (pc/(1-pc))) :=
  closedLimit ha hv hr (toClosed (by linarith [pc_bounds.1]) ht) h
#print axioms toClosed
#print axioms projectedLimit
end AntFace

