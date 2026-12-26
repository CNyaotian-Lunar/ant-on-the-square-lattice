import FluxEnd
namespace Ant.Site
open Finset
noncomputable section
def along (x y : Point) : Face → ℤ
| .east | .west => y.2-x.2
| .north | .south => y.1-x.1
def chart (x : Point) (f : Face) (y : Point) : Point := (side x y f,along x y f)
theorem chartInj (x : Point) (f : Face) : Function.Injective (chart x f) := by
  intro u v h
  apply Prod.ext
  · cases f <;> simp only [chart,side,along,Prod.mk.injEq] at h <;> omega
  · cases f <;> simp only [chart,side,along,Prod.mk.injEq] at h <;> omega
theorem chartStep (x : Point) (f : Face) {b : Bool} {u v : Point} (h : link b u v) :
    link b (chart x f u) (chart x f v) := by
  cases b <;> cases f <;> simp [link,chart,side,along,near,adj] at * <;> omega
def region (s : Finset Point) (ω : Env) (b : Bool) (x : Point) (f : Face) (z : Point) :=
  ∃ i ∈ s, ω i = b ∧ chart x f i = z
theorem chartPath (x : Point) (f : Face) {s : Finset Point} {ω : Env} {b : Bool} {u v : Point}
    (h : trail b (mask s b ω) u v) :
    traceOn (region s ω b x f) (link b) (chart x f u) (chart x f v) := by
  have m (i : Point) (e : mask s b ω i = b) : region s ω b x f (chart x f i) := by
    by_cases a : i ∈ s
    · exact ⟨i,a,by simpa [mask,a] using e,rfl⟩
    · cases b <;> simp [mask,a] at e
  induction h with
  | start a => exact .start (m _ a)
  | more _ l e ih => exact ih.more (chartStep x f l) (m _ e)
#print axioms chartPath
end
end Ant.Site
