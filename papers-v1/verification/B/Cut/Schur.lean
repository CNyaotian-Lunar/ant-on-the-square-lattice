import CutBound
open AntW AntPair
noncomputable section
namespace AntCut
variable {I J : Type} [Fintype I] [Fintype J]
lemma schurRow (a x : J → ℝ) {L : ℝ} (hl : 0 < L) (ha : ∑ j, |a j| ≤ L) :
    (∑ j, a j*x j)^2 ≤ L * ∑ j, |a j| * (x j)^2 := by
  let t := ∑ j, a j*x j
  have h : ∑ j, 2*L*t*(a j*x j) ≤ ∑ j, (t^2*|a j| + L^2*(|a j| *(x j)^2)) := by
    apply Finset.sum_le_sum
    intro j _
    rcases le_total 0 (a j) with hp|hp
    · rw [abs_of_nonneg hp]
      nlinarith [mul_nonneg hp (sq_nonneg (t-L*x j))]
    rw [abs_of_nonpos hp]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg (t+L*x j))]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at h
  apply le_of_mul_le_mul_left _ hl
  unfold t at h
  linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg t)]

theorem schur (A : I → J → ℝ) (x : J → ℝ) {L K : ℝ} (hl : 0 < L)
    (ha : ∀ i, ∑ j, |A i j| ≤ L) (hb : ∀ j, ∑ i, |A i j| ≤ K) :
    (∑ i, (∑ j, A i j*x j)^2) ≤ L*K * ∑ j, x j ^ 2 := by
  refine le_trans (Finset.sum_le_sum (fun i _ => schurRow (A i) x hl (ha i))) ?_
  rw [← Finset.mul_sum,mul_assoc,Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ hl.le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hb j) (sq_nonneg _)

variable {M N R D : ℕ}
abbrev LowIdx (N D : ℕ) := Fin N × Row N D
def lowVec (x : Col N D → ℝ) (i : LowIdx N D) :=
  if i.2.val.2.card = i.1.val then residual x i.2.val else 0
lemma lowSq (x : Col N D → ℝ) :
    (∑ i, lowVec x i ^ 2) = lowEnergy N x := by
  rw [Fintype.sum_prod_type,lowEnergy,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro e _
  unfold lowVec
  split <;> simp

theorem finiteBound (x : Col M D → ℝ) (hn : 0 < N) (hd : D ≤ R)
    (A : Col N R → LowIdx N D → ℝ)
    {L K : ℝ} (hl : 0 < L)
    (ha : ∀ i, ∑ j, |A i j| ≤ L) (hb : ∀ j, ∑ i, |A i j| ≤ K)
    (hg : AntExact.Low (cut N R x + fun i => ∑ j, A i j * lowVec (cut N D x) j)) :
    sInf (potentials N R) ≤ 16 * (mass x N + L*K * lowEnergy N x) := by
  apply corrected x _ hn hd hg
  have hh := schur A (lowVec (cut N D x)) hl ha hb
  rw [lowSq,lowerCut x le_rfl] at hh
  rw [lowerCut x hd]
  exact hh
#print axioms finiteBound
end AntCut
