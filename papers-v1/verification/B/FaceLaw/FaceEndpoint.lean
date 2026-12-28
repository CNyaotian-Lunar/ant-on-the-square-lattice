import FaceShift
open MeasureTheory AntAbe AntW AntTrial AntFlowRoot AntConstruct AntMean Finset
noncomputable section
namespace AntFace
variable {p : ℝ} {f : World → ℝ} {μ : Measure World}
def clean (a : AntMean.Field) (t : Shape) := if t = ∅ then 0 else a t
lemma cleanBound {a : AntMean.Field} {r E : ℝ} (hr : 0 < r) (h : Weighted a r E) :
    Weighted (clean a) r E := by
  intro S
  refine le_trans ?_ (h S)
  apply Finset.sum_le_sum
  intro t _
  unfold clean
  split
  · rw [zero_pow (by decide : 2 ≠ 0),zero_div]; positivity
  exact le_rfl

def height (f : World → ℝ) (z : Site) (w : World) : ℝ := f (shift z w) + z.2
def Sealed (μ : Measure World) (f : World → ℝ) :=
  ∀ z : Site, ∀ d : Bool, ∀ x : Site, z = x ∨ z = x + step d →
    ∀ᵐ w ∂μ, w z = false → height f (L d x) w = height f (U d x) w

lemma constGram (hp : 0 ≤ p) (hu : p < 1) (t : Shape) :
    ∫ w, X p t w ∂Q hp hu.le = if t = ∅ then 1 else 0 := by
  have hh := gramQ hp hu t ∅
  have he : X p ∅ = fun _ => 1 := by funext; simp [X,Site.chi]
  rw [he] at hh
  simp only [mul_one] at hh
  rw [hh]
  split
  next h => simp [h]
  rfl

lemma intHeight (hp : 0 ≤ p) (hu : p ≤ 1) (hf : Integrable f (Q hp hu)) (z : Site) :
    Integrable (height f z) (Q hp hu) := by
  letI := probQ hp hu
  exact ((preserve hp hu z).integrable_comp hf.aestronglyMeasurable |>.mpr hf).add
    (integrable_const _)

lemma heightCoeff (hp : 0 ≤ p) (hu : p < 1) (hf : Integrable f (Q hp hu.le))
    (z : Site) (t : Shape) :
    coeff (Q hp hu.le) p (height f z) t = input (coeff (Q hp hu.le) p f) z t := by
  letI := probQ hp hu.le
  have hi : Integrable (f ∘ shift z) (Q hp hu.le) :=
    ((preserve hp hu.le z).integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [input,shifted]
  unfold coeff height
  simp only [mul_add,← Function.comp_apply (f:=f) (g:=shift z)]
  rw [integral_add (intXF hi p t) ((intX p t).mul_const (z.2:ℝ)),integral_mul_const,constGram hp hu]
  split <;> simp

lemma cleanDiff (a : AntMean.Field) (z y : Site) (s : Shape) :
    input (clean a) z s - input (clean a) y s = input a z s - input a y s := by
  by_cases he : s = ∅
  · simp [input,clean,he,AntFlow.view]
  have h (f : Site) : AntFlow.view f s ≠ ∅ := by simp [AntFlow.view,he]
  simp [input,clean,h]

theorem endpoint (hp : 0 ≤ p) (hu : p < 1) (hf : Integrable f (Q hp hu.le))
    (he : Sealed (Q hp hu.le) f) : Endpoint (clean (coeff (Q hp hu.le) p f)) := by
  intro t z hz d x hx
  rw [cleanDiff,cleanDiff,← heightCoeff hp hu hf,← heightCoeff hp hu hf,
    ← heightCoeff hp hu hf,← heightCoeff hp hu hf]
  have hl := intHeight hp hu.le hf (L d x)
  have hr := intHeight hp hu.le hf (U d x)
  unfold coeff
  rw [← integral_sub (intXF hl _ _) (intXF hr _ _),← integral_sub (intXF hl _ _) (intXF hr _ _)]
  apply integral_congr_ae
  filter_upwards [he z d x hx] with w hw
  cases h : w z with
  | false => rw [hw h,sub_self,sub_self]
  | true =>
    have e : X p (insert z t) w = X p t w := by
      simp [X,Site.chi,Finset.prod_insert hz,h,Site.opened hu]
    rw [e]
#print axioms endpoint
end AntFace
