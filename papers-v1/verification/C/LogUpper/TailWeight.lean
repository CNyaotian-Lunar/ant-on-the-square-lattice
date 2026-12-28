import PressWeight
open Axis Real AntAbe Finset
noncomputable section
namespace Press
variable {N R m : ℕ} {p : ℝ}
def mass (m k : ℕ) (p : ℝ) := p^k*(1-p)^(m-k)
lemma mass_change (hr : 1 ≤ R) (hp : 0 < p) (hs : p ≤ cut R)
    {k : ℕ} (hk : R ≤ k) :
    mass m k p * (1-cut R)^m ≤ (p/cut R)^R * mass m k (cut R) := by
  have hc := (cut_mem hr).1
  have hu := inside (cut_mem hr)
  have he : p^k ≤ (p/cut R)^R * cut R^k := by
    rw [← div_le_iff₀ (pow_pos hc k),← div_pow]
    exact pow_le_pow_of_le_one (div_nonneg hp.le hc.le) ((div_le_one hc).mpr hs) hk
  have h1 : (1-p)^(m-k) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h2 : (1-cut R)^m ≤ (1-cut R)^(m-k) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _)
  unfold mass
  rw [mul_assoc,← mul_assoc ((p/cut R)^R)]
  apply mul_le_mul he _ (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    (by positivity)
  exact (mul_le_of_le_one_left (pow_nonneg (by linarith) _) h1).trans h2

def tail {ι : Type*} (S : Finset ι) (k : ι → ℕ) (m : ℕ) (p : ℝ) :=
  ∑ i ∈ S, mass m (k i) p
theorem tail_bound {ι : Type*} (S : Finset ι) (k : ι → ℕ) (hk : ∀ i ∈ S, R ≤ k i)
    (hn : 1 ≤ N) (hr : N ≤ R) (hp : p ∈ Set.Ioo 0 pc)
    (hm : ((m+N:ℕ):ℝ) ≤ 8*((R:ℝ)+1)^2)
    {C : ℝ} (hc : 0 ≤ C)
    (hy : ∀ q ∈ Set.Ioo 0 pc, cut R ≤ q →
      tail S k m q ≤ C*((R:ℝ)+1)^4 / q * exp (-(R:ℝ)*Axis.inverse q)) :
    wt N p * tail S k m p ≤ 32*C*((R:ℝ)+1)^6 * scale N R := by
  rcases le_total (cut R) p with hs|hs
  · apply (large_weight hn hr hp hs hc (hy p hp hs)).trans
    have := exp_pos (N*P ((R:ℝ)/N))
    unfold scale
    linarith [show 0 ≤ C*((R:ℝ)+1)^6*exp (N*P ((R:ℝ)/N)) by positivity]
  have ht := cut_mem (hn.trans hr)
  have hu := inside ht
  have hd := sub_pos.mpr hu
  have hw : 0 ≤ wt N p := pow_nonneg (div_pos (sub_pos.mpr (inside hp)) hp.1).le _
  have hq := large_weight hn hr ht le_rfl hc (hy _ ht le_rfl)
  have hz : wt N p * tail S k m p ≤ 2*wt N (cut R)*tail S k m (cut R) := by
    unfold tail
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    apply le_of_mul_le_mul_right _ (pow_pos hd m)
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mass_change (hn.trans hr) hp.1 hs (hk i hi)) hw).trans
    rw [← mul_assoc]
    have hh : 0 ≤ mass m (k i) (cut R) := mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg hd.le _)
    exact (mul_le_mul_of_nonneg_right (small_weight hn hr hp.1 hs hm) hh).trans_eq (by ring)
  linarith
#print axioms tail_bound
end Press

