import StripGap
namespace Ant.Site
open Finset MeasureTheory Ant.BV
noncomputable section
def across (x y : Point) : Face → ℕ
| .east | .west => (x.2-y.2).natAbs
| .north | .south => (x.1-y.1).natAbs
def rect6 (x : Point) (a m : ℕ) (f : Face) :=
  (block x (a+3*m)).filter (fun y =>
    (a:ℤ) ≤ side x y f ∧ side x y f ≤ (a:ℤ)+m ∧ across x y f ≤ 3*m)
def cross6 (x : Point) (a m : ℕ) (f : Face) (b : Bool) (ω : Env) :=
  ∃ u v, side x u f = a ∧ side x v f = (a:ℤ)+m ∧
    trail b (mask (rect6 x a m f) b ω) u v
theorem stripSub (x : Point) (n : ℕ) (hn : 0 < n) (f : Face) :
    strip x n f ⊆ rect6 x (n+1) (2*n-1) f := by
  intro y
  simp only [strip,rect6,mem_filter,inBlock,near]
  cases f <;> simp only [side,across] <;> omega
theorem crossSub {x : Point} {n : ℕ} (hn : 0 < n) {f : Face} {b : Bool} {ω : Env}
    (h : shortCross x n f b ω) : cross6 x (n+1) (2*n-1) f b ω := by
  obtain ⟨u,v,t,l,a⟩ := h
  refine ⟨u,v,by omega,by omega,a.mono ?_⟩
  intro i
  by_cases e : i ∈ strip x n f
  · simp [mask,e,stripSub x n hn f e]
  · cases b <;> simp [mask,e]
def RSW6 (b : Bool) := ∃ c : ℝ, 0 < c ∧ c < 1 ∧
  ∀ x : Point, ∀ a m : ℕ, 0 < m → ∀ f, prob critMark (cross6 x a m f b) ≤ 1-c
theorem rswStrip {b : Bool} (r : RSW6 b) : StripBound b := by
  obtain ⟨c,h,l,t⟩ := r
  refine ⟨c,h,l,?_⟩
  intro x n hn f
  apply le_trans _ (t x (n+1) (2*n-1) (by omega) f)
  exact measureReal_mono (fun _ e => crossSub hn e) (measure_ne_top _ _)
theorem byRSW6 (a : RSW6 true) (b : RSW6 false) :
    HasSum series pc ∧ Summable (fun n => |series n|) :=
  byStrips (rswStrip a) (rswStrip b)
#print axioms byRSW6
#check byRSW6
end
end Ant.Site
