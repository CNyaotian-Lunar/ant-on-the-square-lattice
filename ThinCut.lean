import ThinLawAll
namespace Ant.Site
open MeasureTheory
noncomputable section
open Classical in
def fails (N : ℕ) (ω : Env) : ℤ := if crosses N ω ∅ then 0 else 1

theorem crossLocal (N : ℕ) (ω η : Env) (e : ∀ x ∈ square N, ω x = η x)
    (h : crosses N ω ∅) : crosses N η ∅ := by
  intro S left right
  obtain ⟨x,hx,y,hy,a,b,c,d,u,v,k⟩ := h S left right
  exact ⟨x,hx,y,hy,a,b,c,d,(e x hx).symm.trans u,(e y hy).symm.trans v,k⟩

theorem failC (N : ℕ) : cyl (fails N) := by
  refine ⟨(square N).toList,?_⟩
  intro ω η he
  simp only [Finset.mem_toList] at he
  have e : crosses N ω ∅ ↔ crosses N η ∅ := ⟨crossLocal N ω η he,crossLocal N η ω (fun x hx => (he x hx).symm)⟩
  by_cases c : crosses N ω ∅
  · simp [fails,c,e.mp c]
  · simp [fails,c,mt e.mpr c]

theorem killCut {N : ℕ} {ω : Env} {D : Finset Point} (h : ¬crosses N ω D)
    (q : unitInterval) (v : Marks) (hv : v ∈ allOff q D) :
    fails N (thin ω (config q v)) = 1 := by
  have e (x) (hx : thin ω (config q v) x = true) : x ∉ D ∧ ω x = true := by
    simp [thin,config] at hx
    exact ⟨fun t => (not_lt.mpr hx.2) (hv x t),hx.1⟩
  unfold fails
  apply if_neg
  intro hc
  apply h
  intro S left right
  obtain ⟨x,hx,y,hy,a,b,_,_,u,w,k⟩ := hc S left right
  exact ⟨x,hx,y,hy,a,b,(e x u).1,(e y w).1,(e x u).2,(e y w).2,k⟩

theorem lossGiven (p q : unitInterval) (N : ℕ) (u : Marks)
    (D : Finset Point) (h : ¬crosses N (config p u) D) :
    (1-(q:ℝ))^D.card ≤ innerMean p q (fails N) u := by
  have step : (allOff q D).indicator (fun _ => (1:ℝ)) ≤ inside p q (fails N) u := by
    intro v
    by_cases h' : v ∈ allOff q D
    · rw [Set.indicator_of_mem h',inside,killCut h q v h']; simp
    · rw [Set.indicator_of_notMem h',inside,fails]
      split <;> norm_num
  have a := integral_mono ((integrable_const _).indicator (offMeas q D))
    ((thinLawAll p q _ (failC N)).2.1 u) step
  rw [integral_indicator (offMeas _ _),setIntegral_const,probOff,smul_eq_mul,mul_one] at a
  exact a
#print axioms lossGiven
end
end Ant.Site
