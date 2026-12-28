import FaceGram
open MeasureTheory AntAbe AntW AntTrial AntFlowRoot Finset
noncomputable section
namespace AntFace
variable {p : ℝ} {μ : Measure World} {f g : World → ℝ}

lemma intX [IsFiniteMeasure μ] (p : ℝ) (s : Shape) : Integrable (X p s) μ := by
  obtain ⟨C,hc⟩ := boundedX p s
  exact Integrable.of_bound (basisMeas p s).aestronglyMeasurable C (Filter.Eventually.of_forall hc)
lemma intXF (hf : Integrable f μ) (p : ℝ) (s : Shape) :
    Integrable (fun w => X p s w * f w) μ :=
  hf.bdd_mul (basisMeas p s).aestronglyMeasurable (boundedX p s)
lemma minus (hf : Integrable f μ) (hg : Integrable g μ) (p : ℝ) :
    coeff μ p (fun w => f w - g w) = coeff μ p f - coeff μ p g := by
  funext s
  simp only [coeff,mul_sub,Pi.sub_apply]
  exact integral_sub (intXF hf p s) (intXF hg p s)

lemma squared [IsFiniteMeasure μ] (hf : Integrable f μ) (hs : Integrable (fun w => f w ^ 2) μ)
    (p : ℝ) (s : Shape) (c : ℝ) :
    let g := fun w => f w - c * X p s w
    Integrable (fun w => g w ^ 2) μ ∧
      ∫ w, g w ^ 2 ∂μ = (∫ w, f w ^ 2 ∂μ) - 2*c*coeff μ p f s +
        c^2*(∫ w, X p s w * X p s w ∂μ) := by
  have hi := (intXF hf p s).const_mul (2*c)
  have hj := (intXF (intX (μ:=μ) p s) p s).const_mul (c^2)
  dsimp only
  have he : (fun w => (f w - c * X p s w)^2) =
      (fun w => f w^2 - (2*c)*(X p s w*f w) + c^2*(X p s w*X p s w)) := by
    funext w; ring
  rw [he]
  refine ⟨(hs.sub hi).add hj,?_⟩
  have hh : Integrable (fun w => f w^2 - (2*c)*(X p s w*f w)) μ := hs.sub hi
  rw [integral_add hh hj,integral_sub hs hi,integral_const_mul,integral_const_mul]
  rfl

theorem bessel (hp : 0 < p) (hu : p < 1)
    (hf : Integrable f (Q hp.le hu.le)) (hs : Integrable (fun w => f w ^ 2) (Q hp.le hu.le)) :
    Weighted (coeff (Q hp.le hu.le) p f) (odds p) (∫ w, f w^2 ∂Q hp.le hu.le) := by
  letI := probQ hp.le hu.le
  let μ := Q hp.le hu.le
  intro S
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty]
    exact integral_nonneg fun _ => sq_nonneg _
  | @insert s S hn ih =>
    let c := coeff μ p f s / odds p ^ s.card
    let g := fun w => f w - c*X p s w
    have hg : Integrable g μ := hf.sub ((intX p s).const_mul c)
    obtain ⟨hgs,he⟩ := squared hf hs p s c
    rw [gramQ hp.le hu s s,if_pos rfl] at he
    have h := ih hg hgs
    have eq (t : Shape) (ht : t ∈ S) : coeff μ p g t = coeff μ p f t := by
      have hn' : t ≠ s := fun e => hn (e ▸ ht)
      rw [minus hf ((intX p s).const_mul c),Pi.sub_apply]
      have he' : coeff μ p (fun w => c * X p s w) t = 0 := by
        unfold coeff μ
        simp only [mul_left_comm (X p t _) c,integral_const_mul,gramQ hp.le hu,if_neg hn',mul_zero]
      rw [he',sub_zero]
    rw [Finset.sum_insert hn]
    have e : ∑ t ∈ S, (coeff μ p f t)^2 / odds p ^ t.card =
        ∑ t ∈ S, (coeff μ p g t)^2 / odds p ^ t.card :=
      Finset.sum_congr rfl fun t ht => by rw [eq t ht]
    rw [e]
    refine (add_le_add le_rfl h).trans ?_
    rw [he]
    have ho : 0 < odds p := div_pos hp (sub_pos.mpr hu)
    unfold c μ
    apply le_of_eq
    field_simp
    ring
#print axioms bessel
end AntFace

