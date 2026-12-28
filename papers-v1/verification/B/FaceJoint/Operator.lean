import Mass
open AntW AntFlow AntConstruct
noncomputable section
namespace AntMean
variable {s : Shape} {N : ℕ} {E : ℝ} {a : Field}
lemma deltaEq (a b : Field) (s : Shape) (f : Site) :
    repaired a s f - repaired b s f = alt (view f s) (deltaA (a-b)) := by
  have hh (t : Shape) : avg a t f - avg b t f = deltaA (a-b) (view f t) := by
    have e (g : Site) : V a (view f t) g - V b (view f t) g = deltaV (a-b) (view f t) g := by
      rw [vAlt,vAlt]
      simp only [alt,deltaV,input,← Finset.sum_sub_distrib,← mul_sub,Pi.sub_apply,add_sub_add_right_eq_sub]
    have h₁ := avgMove a t f f
    have h₂ := avgMove b t f f
    rw [sub_self] at h₁ h₂
    rw [← sub_sub_sub_cancel_right (avg a t f) (avg b t f) (f.2:ℝ),← h₁,← h₂]
    simp only [deltaA,avg,← sub_div,← Finset.sum_sub_distrib,e]
  have h : (view f s).powerset = s.powerset.image (view f) := by
    ext t
    rw [Finset.mem_powerset,Finset.mem_image]
    constructor
    · intro ht
      have hk := viewSub (-f) ht
      rw [AntConstruct.back] at hk
      exact ⟨_,Finset.mem_powerset.mpr hk,by simpa using AntConstruct.back (-f) t⟩
    rintro ⟨u,hu,rfl⟩
    exact viewSub f (Finset.mem_powerset.mp hu)
  have hi : Function.Injective (view f) :=
    Function.LeftInverse.injective (g:=view (-f)) (AntConstruct.back f)
  unfold repaired alt
  rw [h,Finset.sum_image hi.injOn]
  simp only [viewCard,← Finset.sum_sub_distrib,← mul_sub,hh]

theorem operatorBound (hn : 0 < N) (ha : Control a N E) (S : Finset Shape)
    (hs : ∀ s ∈ S, s.card ≤ N) :
    ∑ s ∈ S, (alt s (deltaA a))^2 ≤ ((2:ℝ)^51)^N * E := by
  have h (s : Shape) (hm : s ∈ S) : (alt s (deltaA a))^2 ≤ (2:ℝ)^(6*N)*mass a s N := by
    have he := row a (hs s hm)
    rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add] at he
    have hp := pow_le_pow_left₀ (abs_nonneg _) he 2
    have hz : 0 ≤ mass a s N := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [sq_abs,mul_pow,Real.sq_sqrt hz,← pow_mul,show (N+N+N)*2=6*N by omega] at hp
    exact hp
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (allMass hn ha S hs) (by positivity : (0:ℝ) ≤ 2^(6*N))).trans ?_
  rw [← mul_assoc,← pow_add,← pow_mul,show 6*N+45*N=51*N by omega]
#print axioms operatorBound
#print axioms deltaEq
end AntMean

