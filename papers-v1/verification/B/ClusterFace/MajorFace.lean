import ClusterTail
open AntW AntTrial AntMean AntConstruct AntFace AntAbe MeasureTheory Filter Topology
noncomputable section
namespace AntClosed
open scoped Classical
variable {w : World} {C k : ℝ} {M : ℕ} {μ : Measure World}

def spike (k : ℝ) : ℕ → World → ℝ
  | 0 => fun _ => 1
  | n+1 => (badFace n).indicator fun _ => ((n:ℝ)+2)^2 * Real.exp (k/2*n)
def major (k : ℝ) (w : World) := ∑' n, spike k n w
lemma spPos (k : ℝ) (n : ℕ) (w : World) : 0 ≤ spike k n w := by
  cases n with
  | zero => simp [spike]
  | succ n => rw [spike,Set.indicator]; split <;> positivity
lemma majorInt [IsProbabilityMeasure μ] (hk : 0 < k)
    (ht : ∀ M : ℕ, μ.real (badFace M) ≤ C*Real.exp (-k*M)) :
    Integrable (major k) μ ∧ 0 < ∫ w, major k w ∂μ := by
  have hi : ∀ n, Integrable (spike k n) μ := by
    rintro (_|n)
    · exact integrable_const _
    · exact (integrable_const _).indicator (badMeas n)
  have hs : Summable fun n => ∫ w, spike k n w ∂μ := by
    rw [← summable_nat_add_iff 1]
    have h := fun j => Real.summable_pow_mul_exp_neg_nat_mul j (half_pos hk)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (spPos _ _)) ?_
      ((((h 2).add ((h 1).mul_left 4)).add ((h 0).mul_left 4)).mul_left C)
    intro n
    rw [spike,integral_indicator_const _ (badMeas n),smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (ht n) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm,← Real.exp_add,show -k * (n:ℝ) + k/2*n = -(k/2)*n by ring]
    ring
  have he := integral_tsum_of_summable_integral_norm hi (by
    simp only [Real.norm_of_nonneg (spPos _ _ _)]
    exact hs)
  have hp : 0 < ∫ w, major k w ∂μ := by
    unfold major
    rw [← he]
    exact lt_of_lt_of_le (by simp [spike]) (hs.le_tsum 0 (fun j _ => integral_nonneg (spPos _ _)))
  refine ⟨?_,hp⟩
  by_contra hn
  exact hp.ne' (integral_undef hn)
lemma oneTerm (ha : (active w 0).Finite) (k : ℝ) (i : ℕ) :
    spike k i w ≤ major k w := by
  have hs : Summable fun n => spike k n w := by
    apply summable_of_ne_finset_zero (s := Finset.range (ha.toFinset.card+1))
    intro n hn
    simp only [Finset.mem_range] at hn
    cases n with
    | zero => omega
    | succ n =>
      have hg : Good w n := ⟨ha.toFinset,by simp,by omega⟩
      simp [spike,badFace,hg] 
  exact hs.le_tsum i (fun j _ => spPos _ _ _)
#print axioms majorInt
end AntClosed

