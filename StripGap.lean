import FaceStrip
namespace Ant.Site
open Finset MeasureTheory Ant.BV
noncomputable section
theorem shortLocal (x : Point) (n : ℕ) (f : Face) (b : Bool) :
    localEvent (shortCross x n f b) (strip x n f) := by
  intro ω η e
  have a : mask (strip x n f) b ω = mask (strip x n f) b η := by
    funext i
    by_cases h : i ∈ strip x n f
    · simp [mask,h,e i h]
    · simp [mask,h]
  unfold shortCross
  rw [a]; exact id
theorem noShort {x : Point} {n : ℕ} {f : Face} {b : Bool} {c : ℝ} (hc : 0 < c)
    (h : prob critMark (shortCross x n f b) ≤ 1-c) :
    Likely critMark (!b) (fun ω => ¬shortCross x n f b ω) c := by
  refine ⟨⟨_,negLocal (shortLocal x n f b)⟩,?_,hc.le,?_⟩
  · intro i ω z r
    apply z
    obtain ⟨u,v,t,l,a⟩ := r
    refine ⟨u,v,t,l,a.mono ?_⟩
    intro j
    by_cases y : j = i
    · cases b <;> by_cases k : i ∈ strip x n f <;> simp [mask,put,y,k]
    · simp [mask,put,y]
  · rw [(negGain critMark (shortLocal x n f b)).1]; linarith
def StripBound (b : Bool) := ∃ c : ℝ, 0 < c ∧ c < 1 ∧
  ∀ x : Point, ∀ n : ℕ, 0 < n → ∀ f, prob critMark (shortCross x n f b) ≤ 1-c
theorem stripGap {b : Bool} (a : StripBound b) : AnnGap b := by
  obtain ⟨c,h,l,w⟩ := a
  have g : c*c*(c*c) < 1 := by
    have e := mul_lt_one_of_nonneg_of_lt_one_left h.le l l.le
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) e e.le
  refine ⟨1-c*c*(c*c),sub_pos.mpr g,sub_lt_self _ (by positivity),?_⟩
  intro x n hn
  have t (f) := noShort h (w x n hn f)
  have m := ((t .east).both (t .west)).both ((t .north).both (t .south))
  have u : c*c*(c*c) ≤ prob critMark (fun ω => ¬wired b x n ω) := by
    apply m.bound.trans
    apply measureReal_mono _ (measure_ne_top _ _)
    intro v e r
    obtain ⟨f,k⟩ := wiredCross hn r
    cases f
    · exact e.1.1 k
    · exact e.1.2 k
    · exact e.2.1 k
    · exact e.2.2 k
  rw [(negGain critMark (wiredLocal b x n hn)).1] at u
  linarith
theorem byStrips (a : StripBound true) (b : StripBound false) :
    HasSum series pc ∧ Summable (fun n => |series n|) :=
  byAnnuli (stripGap a) (stripGap b)
#print axioms byStrips
end
end Ant.Site
