import FromInputs
import Area
open Finset MeasureTheory
namespace Ant.BV
noncomputable section
def average (l u : ℝ) (f : ℕ → ℝ → ℝ) (n : ℕ) := ∫ x in l..u, f n x
structure Side (l u : ℝ) (f : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ i, Continuous (f i)
  rule : ∀ x ∈ Set.Ioo l u, ∀ i, 0 ≤ f i x ∧ f (i+1) x ≤ f i x
  major : ∃ g : ℝ → ℝ, IntervalIntegrable g volume l u ∧
    ∀ x ∈ Set.Ioo l u, ∀ n, (∑ i ∈ range n, f i x) ≤ g x

theorem integrated {l u : ℝ} (lu : l ≤ u) {f : ℕ → ℝ → ℝ} (h : Side l u f) :
    (∀ n, 0 ≤ average l u f n) ∧ (∀ n, average l u f (n+1) ≤ average l u f n) ∧
    bounded (ps (average l u f)) := by
  have hi (i : ℕ) : IntervalIntegrable (f i) volume l u := (h.cont i).intervalIntegrable _ _
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · have e := intervalIntegral.integral_mono_on_of_le_Ioo (f := fun _ : ℝ => (0:ℝ))
      lu (continuous_const.intervalIntegrable _ _) (hi n) (fun x hx => (h.rule x hx n).1)
    simpa [average] using e
  · exact intervalIntegral.integral_mono_on_of_le_Ioo lu (hi _) (hi _)
      (fun x hx => (h.rule x hx n).2)
  · obtain ⟨g,hg,ge⟩ := h.major
    refine ⟨∫ x in l..u, g x, fun n => ?_⟩
    rw [ps_eq]
    unfold average
    rw [← intervalIntegral.integral_finset_sum (f := f) (fun i _ => hi i)]
    exact intervalIntegral.integral_mono_on_of_le_Ioo lu
      ((continuous_finset_sum _ (fun i _ => h.cont i)).intervalIntegrable _ _)
      hg (fun x hx => ge x hx n)

def upperF (n : ℕ) (x : ℝ) := density n x / ((n:ℝ)+1)
def lowerF (n : ℕ) (x : ℝ) := (1-density n x) / ((n:ℝ)+1)
theorem viaSides (c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hu : Side c 1 upperF) (hd : Side 0 c lowerF) :
    HasSum series c ∧ Summable (fun n => |series n|) := by
  have u := integrated hc.2 hu
  have d := integrated hc.1 hd
  have eu : average c 1 upperF = up c := by
    funext n
    simp only [average,upperF,up,intervalIntegral.integral_div]
  have ed : average 0 c lowerF = down c := by
    funext n
    simp only [average,lowerF,down,intervalIntegral.integral_div]
  rw [eu] at u
  rw [ed] at d
  exact sumFromInputs c _ _ ⟨u.1,d.1,u.2.1,d.2.1,u.2.2,d.2.2,decomposition c⟩
#print axioms viaSides
end
end Ant.BV
