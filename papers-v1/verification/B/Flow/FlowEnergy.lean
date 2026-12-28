import Counts
open AntW
noncomputable section
namespace AntFlow
open scoped Classical
variable {N R : ℕ} {J : ArrayJ}

lemma positive (h : Feasible N R J) (hn : 0 < N) : 0 < R := by
  by_contra! hr
  have hs : ({0} : Shape).card ≤ N := by simpa using hn
  have hd := h.div _ hs (1,0)
  have hz (x : Site) (d : Bool) (hx : x.1 = 1) : K J {0} d x = 0 := by
    by_contra hh
    have hp := support h hs hh (Finset.mem_singleton_self _)
    cases d <;> simp [near,step,Prod.ext_iff,hx] at hp <;> omega
  rw [hz _ _ rfl,hz _ _ rfl,hz ((1,0)-step false) _ rfl] at hd
  simp [K,view,trim,step,h.unit] at hd

theorem necessary (h : Feasible N R J) : N ≤ R := by
  by_contra! hlt
  have hs := size R N
  rw [Nat.choose_eq_zero_of_lt hlt,mul_zero,mul_zero,Finset.card_eq_zero] at hs
  have ht := total h (positive h (by omega)) le_rfl
  rw [hs,Finset.sum_empty] at ht
  exact (pow_ne_zero N (by norm_num : (-2:ℝ) ≠ 0)) ht.symm

def rows (N R : ℕ) (d : Bool) : Finset Shape :=
  ((Finset.Icc (-(R:ℤ)) (R:ℤ) ×ˢ Finset.Icc (-(R:ℤ)) (R:ℤ)).powerset).filter
    fun t => t.card = N ∧ 0 ∉ t ∧ step d ∉ t ∧ ∀ p ∈ t, near R p ∧ near R (p-step d)
def cost (N R : ℕ) (J : ArrayJ) :=
  (∑ t ∈ rows N R true, J true t ^ 2) + ∑ t ∈ rows N R false, J false t ^ 2

lemma incl (hr : 0 < R) : clean R N ⊆ rows N R true := by
  intro t ht
  obtain ⟨⟨hc,_,_⟩,hj,_⟩ := (memClean _).mp ht
  rw [rows,Finset.mem_filter,Finset.mem_powerset]
  refine ⟨?_,hj,avoid 0 ht,avoid 1 ht,?_⟩
  · intro p hp
    have := hc p hp
    rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]; omega
  intro p hp
  have := hc p hp
  simp [near,step]; omega

lemma cs (s : Finset Shape) (f : Shape → ℝ) (hc : 0 < (s.card:ℝ)) :
    (∑ t ∈ s, f t)^2 ≤ (s.card:ℝ) * ∑ t ∈ s, f t ^ 2 := by
  let a := ∑ t ∈ s, f t
  let c : ℝ := s.card
  have h : 0 ≤ ∑ t ∈ s, (c^2*f t^2 - 2*c*a*f t + a^2) := by
    apply Finset.sum_nonneg
    intro t _
    nlinarith [sq_nonneg (c*f t-a)]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hc
  unfold a c at h
  linarith

theorem lower (h : Feasible N R J) (hn : 0 < N) :
    (2:ℝ)^N / AntExact.D R N ≤ cost N R J := by
  have hr := positive h hn
  have hd : 0 < AntExact.D R N := by
    have := Nat.choose_pos (necessary h)
    unfold AntExact.D
    positivity
  have hc : ((clean R N).card:ℝ) = 2^N * AntExact.D R N := by
    rw [size,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; rfl
  have hu := cs (clean R N) (J true) (by rw [hc]; positivity)
  have he : ((-2:ℝ)^N)^2 = (2:ℝ)^N * 2^N := by
    rw [← pow_mul,mul_comm N,pow_mul,← mul_pow]; norm_num
  rw [total h hr le_rfl,hc,he,mul_assoc] at hu
  refine le_trans ?_ (le_add_of_nonneg_right (by apply Finset.sum_nonneg; intros; positivity))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (incl hr) (fun _ _ _ => sq_nonneg _))
  rw [div_le_iff₀ hd,mul_comm]
  exact le_of_mul_le_mul_left hu (by positivity)
#print axioms necessary
#print axioms lower
end AntFlow
