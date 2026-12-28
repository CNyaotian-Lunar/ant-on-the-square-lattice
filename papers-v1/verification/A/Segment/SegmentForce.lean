import WindowMinimum
open AntCycle Classical Finset
noncomputable section
namespace Axis
variable {I : Type} [Fintype I] [DecidableEq I] (q : Param)
def force (s : Finset I) (x : I → Bool) (i : I) := if i ∈ s then true else x i
omit [DecidableEq I] in
theorem pos_mass (x : I → Bool) : 0 < mass q.p x := by
  apply prod_pos
  intro i _
  unfold bit
  split
  · exact q.hp
  · exact sub_pos.mpr q.hu
theorem force_le (s : Finset I) (f : (I → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    q.p^s.card * avg q.p (fun x => f (force s x)) ≤ avg q.p f := by
  let K := {j : I // j ∉ s}
  let a : ↥s ⊕ K ≃ I := Equiv.sumCompl (fun j => j ∈ s)
  let b : (I → Bool) ≃ (↥s → Bool) × (K → Bool) :=
    (a.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow ↥s K Bool)
  let g := fun x : K → Bool => f (b.symm (fun _ => true,x))
  have he (x : I → Bool) : f (force s x) = g (fun i => x i.val) := by
    have e : b (force s x) = (fun _ => true,fun i => x i.val) := by
      apply Prod.ext
      · funext i
        change force s x i.val = true
        simp [force]
      · funext i
        change force s x i.val = x i.val
        simp [force,i.property]
    unfold g
    rw [← e,b.symm_apply_apply]
  simp_rw [he]
  rw [marginal q.p g (fun i : K => i.val) Subtype.val_injective]
  have hb (x : I → Bool) : mass q.p x = mass q.p (b x).1 * mass q.p (b x).2 := by
    unfold mass
    rw [← a.prod_comp (fun j => bit q.p (x j)), Fintype.prod_sum_type]
    rfl
  unfold avg
  rw [← b.symm.sum_comp (fun x => mass q.p x * f x), Fintype.sum_prod_type]
  refine le_trans ?_ (single_le_sum (f:=fun u : ↥s → Bool =>
    ∑ v : K → Bool, mass q.p (b.symm (u,v)) * f (b.symm (u,v)))
    (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (pos_mass q _).le (hf _))
    (mem_univ (fun _ => true)))
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  rw [hb,b.apply_symm_apply]
  have ht : mass q.p (fun _ : ↥s => true) = q.p ^ s.card := by simp [mass,bit]
  exact le_of_eq (by simp only [ht,g,mul_assoc])
theorem jensen (f : (I → Bool) → ℝ) :
    avg q.p f ^ 2 ≤ avg q.p (fun x => (f x)^2) := by
  let m := avg q.p f
  have h := avg_mono q.hp.le q.hu.le (f:=fun x => 2*m*f x - m^2)
    (g:=fun x => (f x)^2) (fun x => by nlinarith [sq_nonneg (f x-m)])
  have e : avg q.p (fun x => 2*m*f x - m^2) = m^2 := by
    unfold avg
    simp_rw [mul_sub,mul_left_comm (mass q.p _) (2*m)]
    rw [sum_sub_distrib,← sum_mul,mass_one,← mul_sum]
    change 2*m*m-1*m^2 = _
    ring
  rw [e] at h
  exact h
end Axis
#print axioms Axis.force_le

