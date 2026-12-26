import ClipBand
namespace Ant.Site
open MeasureTheory Finset
noncomputable section
theorem growHeight {w h m : ℕ} (a : h ≤ m) {ω : Env} {b : Bool} (t : axisCross b w h ω) :
    axisCross b w m ω := by
  obtain ⟨u,v,l,r,p⟩ := t
  refine ⟨u,v,l,r,trailExpand p ?_⟩
  intro y
  simp only [axisBox,mem_product,mem_Icc]
  omega
theorem windowBound (p : unitInterval) (b : Bool) (w n M : ℕ) (hn : 0 < n) :
    prob p (axisCross b w (M*n)) ≤ (M+1:ℕ)*(2*prob p (axisCross b w (w+n))) := by
  let U := fun k : ℕ => {u | axisCross b w (w+n) (config p u ∘ upBox (k*n:ℕ))}
  let V := fun k : ℕ => {u | axisCross b w w (config p u ∘ upShift ((k+1)*n:ℕ))}
  have sub : {u | axisCross b w (M*n) (config p u)} ⊆ ⋃ k ∈ range (M+1), U k ∪ V k := by
    intro u a
    obtain ⟨k,e,t⟩ := windowSplit hn a
    exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨mem_range.mpr (by omega),t⟩⟩
  have h (k) : law.real (U k ∪ V k) ≤ 2*prob p (axisCross b w (w+n)) := by
    apply (measureReal_union_le _ _).trans
    have r (a : ℤ) : Function.Injective (upBox a) := by
      intro i j d; simpa [upBox,Prod.ext_iff] using d
    have s (a : ℤ) : Function.Injective (upShift a) := by
      intro i j d; simpa [upShift,Prod.ext_iff,and_comm] using d
    rw [two_mul]
    apply add_le_add
    · exact (sameProb p (r (k*n:ℕ)) (axisLocal b w (w+n)) (pullLocal (axisLocal b w (w+n)) _) (fun _ => Iff.rfl)).symm.le
    · apply le_trans _ (show prob p (axisCross b w w) ≤ prob p (axisCross b w (w+n)) from
        measureReal_mono (fun _ e => growHeight (by omega) e) (measure_ne_top _ _))
      exact (sameProb p (s ((k+1)*n:ℕ)) (axisLocal b w w) (pullLocal (axisLocal b w w) _) (fun _ => Iff.rfl)).symm.le
  apply ((measureReal_mono sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)).trans
  simpa using sum_le_sum (s := range (M+1)) (fun k _ => h k)
#print axioms windowBound
end
end Ant.Site
