import Oriented
namespace Ant.Site
open Finset MeasureTheory Ant.BV
noncomputable section
def long6 (x : Point) (a m : ℕ) (f : Face) (ω : Env) :=
  ∃ u v, along x u f = -3*(m:ℤ) ∧ along x v f = 3*(m:ℤ) ∧
    trail true (mask (rect6 x a m f) true ω) u v
theorem exclusion6 {x : Point} {a m : ℕ} {f : Face} {ω : Env}
    (h : long6 x a m f ω) (g : cross6 x a m f false ω) : False := by
  obtain ⟨u,v,l,r,t⟩ := h
  obtain ⟨d,e,i,j,s⟩ := g
  apply fluxExclude (chartPath x f t) (chartPath x f s)
  · rintro _ _ ⟨y,_,p,rfl⟩ ⟨z,_,q,rfl⟩ eq
    have w := chartInj x f eq
    rw [w,q] at p
    contradiction
  · rintro _ ⟨y,hy,_,rfl⟩
    have z := (mem_filter.mp hy).2
    simp only [chart,i,j]
    exact ⟨z.1,z.2.1⟩
  · rintro _ ⟨y,hy,_,rfl⟩
    have z := (mem_filter.mp hy).2.2.2
    simp only [chart,l,r]
    cases f <;> simp only [across,along] at * <;> omega
def SiteRSW := ∃ c : ℝ, 0 < c ∧ c < 1 ∧
  ∀ x : Point, ∀ a m : ℕ, 0 < m → ∀ f,
    prob critMark (cross6 x a m f true) ≤ 1-c ∧ c ≤ prob critMark (long6 x a m f)
theorem bySiteRSW (h : SiteRSW) :
    HasSum series pc ∧ Summable (fun n => |series n|) := by
  obtain ⟨c,u,v,t⟩ := h
  apply byRSW6 ⟨c,u,v,fun x a m l f => (t x a m l f).1⟩
  refine ⟨c,u,v,?_⟩
  intro x a m l f
  have k : localEvent (cross6 x a m f false) (rect6 x a m f) := by
    intro ω η e
    have z : mask (rect6 x a m f) false ω = mask (rect6 x a m f) false η := by
      funext y
      by_cases q : y ∈ rect6 x a m f
      · simp [mask,q,e y q]
      · simp [mask,q]
    unfold cross6
    rw [z]; exact id
  have w : c ≤ prob critMark (fun ω => ¬cross6 x a m f false ω) :=
    (t x a m l f).2.trans (measureReal_mono (fun _ e => exclusion6 e) (measure_ne_top _ _))
  rw [(negGain critMark k).1] at w
  linarith
#print axioms exclusion6
#print axioms bySiteRSW
#check bySiteRSW
end
end Ant.Site
