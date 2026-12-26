import Hooks
namespace Ant.Site
open MeasureTheory
noncomputable section
theorem hookMono {b top : Bool} {k w h : ℕ} {m : ℤ} {ω η : Env}
    (a : ∀ i ∈ axisBox (k+w) h, ω i = b → η i = b)
    (t : hookAt b k w h top m ω) : hookAt b k w h top m η := by
  have u {s : Finset Point} (v : s ⊆ axisBox (k+w) h) :
      ∀ i, mask s b ω i = b → mask s b η i = b := by
    intro i e
    obtain ⟨j,l⟩ := rawMark e
    simp [mask,j,a i (v j) l]
  rcases t with ⟨x,y,l,r,t⟩|⟨x,y,z,l,r,v,p,q⟩
  · exact .inl ⟨x,y,l,r,t.mono (u (Finset.Subset.refl _))⟩
  · exact .inr ⟨x,y,z,l,r,v,p.mono (u (Finset.Subset.refl _)),q.mono (u (offSub _ _ _))⟩
theorem hookLikely (p : unitInterval) (b : Bool) (k w h : ℕ) (top : Bool) (m : ℤ) :
    Likely p b (hookAt b k w h top m) (prob p (hookAt b k w h top m)) := by
  refine ⟨⟨axisBox (k+w) h,?_⟩,?_,measureReal_nonneg,le_rfl⟩
  · intro ω η e
    exact hookMono (fun i hi t => (e i hi).symm.trans t)
  · intro i ω
    apply hookMono
    intro j _
    by_cases z : j = i <;> simp [put,z]
theorem hookProb (p : unitInterval) (b : Bool) (k w h : ℕ) (m : ℤ) :
    prob p (hookAt b k w h true m) * prob p (hookAt b k w h false m) *
    prob p (axisCross b w h) ≤ prob p (axisCross b (k+w) h) := by
  have u := hookLikely p b k w h true m
  have d := hookLikely p b k w h false m
  have c := pulledLikely p b w h (shiftInjective k)
  apply ((u.both d).both c).bound.trans
  exact measureReal_mono (fun _ t => hooksCross t.1.1 t.1.2 t.2) (measure_ne_top _ _)
#print axioms hookProb
end
end Ant.Site
