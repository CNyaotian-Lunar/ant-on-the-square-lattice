import LastPort
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
def mirrorY (h : ℕ) (i : Point) : Point := (i.1,(h:ℤ)-i.2)
theorem mirrorInj (h : ℕ) : Function.Injective (mirrorY h) := by
  intro i j t; simpa [mirrorY,Prod.ext_iff] using t
theorem mirrorStep (h : ℕ) {b : Bool} (i j : Point) (a : link b i j) :
    link b (mirrorY h i) (mirrorY h j) := by
  cases b <;> simp [mirrorY,link,adj,near] at * <;> omega
theorem mirrorAxis (w h : ℕ) : ∀ i ∈ axisBox w h, mirrorY h i ∈ axisBox w h := by
  intro i; simp only [mirrorY,axisBox,mem_product,mem_Icc]; omega
theorem mirrorOff (k t h : ℕ) : ∀ i ∈ offBox k t h, mirrorY h i ∈ offBox k t h := by
  intro i; simp only [mirrorY,offBox,mem_product,mem_Icc]; omega
theorem portLocal (b : Bool) (k t h : ℕ) (top : Bool) :
    localEvent (viaPort b k t h top) (axisBox (k+t) h) := by
  rintro ω η e ⟨l,i,j,a,c,d,u,v,w⟩
  have r {s : Finset Point} (q : s ⊆ axisBox (k+t) h) : mask s b ω = mask s b η := by
    funext y
    by_cases z : y ∈ s
    · simp [mask,z,e y (q z)]
    · simp [mask,z]
  rw [r (Subset.refl _)] at v
  rw [r (offSub k t h)] at w
  exact ⟨l,i,j,a,c,d,u,v,w⟩
theorem portHalf (p : unitInterval) (b : Bool) (k t h : ℕ) :
    prob p (axisCross b (k+t) h)/2 ≤ prob p (viaPort b k t h true) := by
  have m : prob p (viaPort b k t h false) ≤ prob p (viaPort b k t h true) := by
    apply mapBound (portLocal _ _ _ _ _) (mirrorInj h)
    rintro ω ⟨l,i,j,a,c,d,u,v,w⟩
    simp only [Bool.false_eq_true,if_false] at u
    exact ⟨mirrorY h l,mirrorY h i,mirrorY h j,a,c,d,by simp [mirrorY]; omega,
      trailMap (mirrorStep h) (mirrorAxis _ _) v,trailMap (mirrorStep h) (mirrorOff _ _ _) w⟩
  let U := fun r => {u | viaPort b k t h r (config p u)}
  have e : {u | axisCross b (k+t) h (config p u)} ⊆ U true ∪ U false := fun _ g => lastPort g
  have z := (measureReal_mono (μ := law) e (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  unfold U at z
  unfold prob at *
  linarith
#print axioms portHalf
end
end Ant.Site
