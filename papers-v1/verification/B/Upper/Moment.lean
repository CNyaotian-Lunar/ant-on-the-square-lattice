import FinalBound
import Root
open AntW AntCut AntRoot AntPair Filter Topology
noncomputable section
namespace AntUpper
variable {N D M R : ℕ} {r A C k : ℝ}
def weighted (M : ℕ) (r : ℝ) (q : ℕ → ℝ) :=
  ∑ j ∈ Finset.range (M+1), (r⁻¹)^j * q j
def moment (r : ℝ) (x : Col M D → ℝ) := weighted M r (mass x)
def output (r : ℝ) (x : Col M D → ℝ) := weighted M r (fun j => layer j x)
def value (R : ℕ → ℕ) (n : ℕ) := sInf (potentials n (R n))
def depth (R : ℕ → ℕ) (n : ℕ) := R n - n - 2

/-- External subcritical input, required before any degree truncation. -/
def Centroid (c : ℝ) : Prop :=
  ∀ b : ℝ, 1/4 < b → b < c → ∃ A C k : ℝ, 0 < A ∧ 0 < C ∧ 0 < k ∧
    ∀ᶠ D : ℕ in atTop, ∃ M : ℕ, ∃ x : Col M D → ℝ,
      moment (rate b) x ≤ A ∧ output (rate b) x ≤ C * Real.exp (-k * D)

lemma layerPos (x : Col M D → ℝ) (j : ℕ) : 0 ≤ layer j x := by
  rw [layerSum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma massBound (x : Col M D → ℝ) (hr : 0 < r) (ha : 0 < A)
    (hm : moment r x ≤ A) (N : ℕ) : mass x N ≤ A * r^N := by
  by_cases h : N ≤ M
  · have ht : (r⁻¹)^N * mass x N ≤ moment r x :=
      Finset.single_le_sum (f:=fun j => (r⁻¹)^j * mass x j)
        (fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    have hh := mul_le_mul_of_nonneg_right (ht.trans hm) (pow_nonneg hr.le N)
    rwa [inv_pow,mul_comm _ (mass x N),mul_assoc,inv_mul_cancel₀ (pow_pos hr _).ne',mul_one] at hh
  have he : (cols M D).filter (fun s => s.card = N) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨hs,hc⟩ := Finset.mem_filter.mp hs
    exact h (hc ▸ ((col_spec _).mp hs).2.2)
  rw [mass,he,Finset.sum_empty]
  positivity

lemma lowBound (x : Col M D → ℝ) (hr : 0 < r) (N : ℕ) :
    lowEnergy N x ≤ max 1 r ^ N * output r x := by
  have h (j : ℕ) (hj : M < j) : layer j x = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    have hn : e.val.2.card ≠ j := ne_of_lt ((supported e).1.trans_lt hj)
    simp [hn]
  refine le_trans (b:=∑ j ∈ Finset.range N, max 1 r ^ N * ((r⁻¹)^j * layer j x)) ?_ ?_
  · apply Finset.sum_le_sum
    intro j hj
    have hv : r^j ≤ max 1 r ^ N :=
      (pow_le_pow_left₀ hr.le (le_max_right _ _) j).trans
        (pow_le_pow_right₀ (le_max_left _ _) (Finset.mem_range.mp hj).le)
    have he := mul_le_mul_of_nonneg_right hv
      (mul_nonneg (by positivity : 0 ≤ (r⁻¹)^j) (layerPos x j))
    rwa [← mul_assoc,inv_pow,mul_inv_cancel₀ (pow_pos hr _).ne',one_mul,← inv_pow] at he
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total N (M+1) with hn|hn
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun i _ _ => mul_nonneg (by positivity) (layerPos x i))
  exact le_of_eq (Finset.sum_subset (Finset.range_mono hn)
    (fun i _ hi => by rw [h i (by simp only [Finset.mem_range] at hi; omega),mul_zero])).symm
#print axioms lowBound
#print axioms massBound
end AntUpper
