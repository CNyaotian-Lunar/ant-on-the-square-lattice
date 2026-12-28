import CPExpand
noncomputable section
namespace AntPole.Comp
open MvPolynomial
variable {L B T I : Type*} [Field L] [Field B] [Field T]
variable (c : L →+* T) (b : B →+* T)
theorem eliminate (x : I → T) {J : Type} (a : J → L)
    (pull : ∀ (s : Finset J) (q : J → MvPolynomial I B),
      eval x (∑ i ∈ s, C (c (a i)) * MvPolynomial.map b (q i)) = 0 →
      ∀ i ∈ s, q i ≠ 0 → ∃ r : J → B, r i ≠ 0 ∧ ∑ k ∈ s, c (a k)*b (r k) = 0)
    (s : Finset J) (q : J → MvPolynomial I B)
    (h : eval x (∑ i ∈ s, C (c (a i)) * MvPolynomial.map b (q i)) = 0) :
    ∑ i ∈ s, C (c (a i)) * MvPolynomial.map b (q i) = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing q with
  | _ s ih =>
    by_cases all : ∀ i ∈ s, q i = 0
    · exact Finset.sum_eq_zero fun i hi => by rw [all i hi,map_zero,mul_zero]
    push Not at all
    obtain ⟨i,hi,hq⟩ := all
    obtain ⟨r,hr,rel⟩ := pull s q h i hi hq
    let u := fun k => C (r i)*q k - C (r k)*q i
    have eq : ∑ k ∈ s.erase i, C (c (a k))*MvPolynomial.map b (u k) =
        C (b (r i))*(∑ k ∈ s, C (c (a k))*MvPolynomial.map b (q k)) := by
      have ee := Finset.sum_erase_add s (fun k => C (c (a k))*MvPolynomial.map b (u k)) hi
      simp only [show u i = 0 by simp [u],map_zero,mul_zero,add_zero] at ee
      rw [ee]
      calc
        _ = C (b (r i))*(∑ k ∈ s, C (c (a k))*MvPolynomial.map b (q k)) -
            C (∑ k ∈ s, c (a k)*b (r k))*MvPolynomial.map b (q i) := by
          rw [map_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          simp only [u,map_sub,map_mul,MvPolynomial.map_C]
          ring
        _ = _ := by rw [rel,map_zero,zero_mul,sub_zero]
    have e := ih (s.erase i) (Finset.erase_ssubset hi) u (by rw [eq,map_mul,h,mul_zero])
    rw [eq] at e
    exact (mul_eq_zero.mp e).resolve_left ((map_ne_zero_iff C (C_injective I T)).mpr
      ((map_ne_zero_iff b b.injective).mpr hr))
end AntPole.Comp
#print axioms AntPole.Comp.eliminate
