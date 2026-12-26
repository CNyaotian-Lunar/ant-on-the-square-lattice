import DensityCore
open Filter Topology
namespace Ant.BV
noncomputable section

theorem transfer {l u : ℝ} {f g : ℝ → ℝ}
    (cf : ContinuousOn f (Set.Ioo l u)) (cg : ContinuousOn g (Set.Ioo l u))
    (h : ∀ q : ℚ, (q:ℝ) ∈ Set.Ioo l u → f q ≤ g q)
    (x : ℝ) (hx : x ∈ Set.Ioo l u) : f x ≤ g x := by
  by_contra! e
  have N := isOpen_Ioo.mem_nhds hx
  obtain ⟨m,em,mf⟩ := exists_between e
  have near : ∀ᶠ y in 𝓝 x, y ∈ Set.Ioo l u ∧ g y < f y :=
    Filter.Eventually.and N (((cg.continuousAt N).eventually (gt_mem_nhds em)).and
      ((cf.continuousAt N).eventually (lt_mem_nhds mf)) |>.mono
        (fun y hy => lt_trans hy.1 hy.2))
  obtain ⟨a,b,⟨ax,xb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨q,aq,qb⟩ := exists_rat_btwn (ax.trans xb)
  have z := sub (show (q:ℝ) ∈ Set.Ioo a b from ⟨aq,qb⟩)
  exact (not_lt_of_ge (h q z.1)) z.2
#print axioms transfer
end
end Ant.BV
