import AxialCell
open AntCycle Finset
noncomputable section
namespace AntBK
variable {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}
abbrev Pair (I : Type) := (I → Bool) × (I → Bool)
def flip (z : I → Bool) (u : Pair I) : Pair I :=
  (mix u.1 u.2 z,mix u.2 u.1 z)
omit [Fintype I] [DecidableEq I] in
theorem inv (z : I → Bool) : Function.Involutive (flip z) := by
  intro u
  apply Prod.ext <;> funext i <;> cases e : z i <;> simp [flip,mix,e]

def wt (p : ℝ) (u : Pair I) := mass p u.1 * mass p u.2
omit [DecidableEq I] in
theorem invariant (p : ℝ) (z : I → Bool) (u : Pair I) : wt p (flip z u) = wt p u := by
  unfold wt mass
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases e : z i <;> simp [flip,mix,e,mul_comm]

theorem average (p : ℝ) (f : Pair I → ℝ) :
    (∑ u, wt p u * ∑ z, f (flip z u)) =
      (Fintype.card (I → Bool):ℝ) * ∑ u, wt p u * f u := by
  have h (z : I → Bool) : (∑ u, wt p u * f (flip z u)) = ∑ u, wt p u * f u := by
    apply Fintype.sum_equiv (inv z).toPerm
    intro u
    change _ = wt p (flip z u) * f (flip z u)
    rw [invariant]
  simp only [mul_sum]
  rw [sum_comm]
  simp only [h,sum_const,card_univ,nsmul_eq_mul,← mul_sum]

theorem factor (p : ℝ) (f g : (I → Bool) → ℝ) :
    ∑ u : Pair I, wt p u * (f u.1 * g u.2) = avg p f * avg p g := by
  rw [Fintype.sum_prod_type]
  simp only [avg,wt,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem bk (hp : 0 ≤ p) (hu : p ≤ 1) {A B D : Event I}
    (ha : Up A) (hb : Up B) (hd : ∀ x, D x → Separate A B x) :
    avg p (hit D) ≤ avg p (hit A) * avg p (hit B) := by
  have hm (x : I → Bool) : 0 ≤ mass p x := by
    apply prod_nonneg
    intro i _
    unfold bit
    split
    · exact hp
    · exact sub_nonneg.mpr hu
  let f := fun u : Pair I => hit D u.1
  let g := fun u : Pair I => hit A u.1 * hit B u.2
  have h : (∑ u, wt p u * ∑ z, f (flip z u)) ≤ ∑ u, wt p u * ∑ z, g (flip z u) :=
    sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (cell A B D ha hb hd u.1 u.2)
      (mul_nonneg (hm _) (hm _))
  rw [average,average] at h
  have hc : 0 < (Fintype.card (I → Bool):ℝ) := by positivity
  have h₁ : (∑ u, wt p u * f u) = avg p (hit D) := by
    simpa [avg,mass_one,f] using factor p (hit D) (fun _ => 1)
  have h₂ : (∑ u, wt p u * g u) = _ := factor p (hit A) (hit B)
  rw [h₁,h₂] at h
  exact le_of_mul_le_mul_left h hc
end AntBK
#print axioms AntBK.bk
#check AntBK.bk

