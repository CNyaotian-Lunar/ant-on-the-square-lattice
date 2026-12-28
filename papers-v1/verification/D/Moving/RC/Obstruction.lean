import ClearMany
open Polynomial Filter Topology
noncomputable section
namespace AntPole.Moving
lemma weighted {f : ℕ → ℂ} (h : Regular f 1) {z : ℂ} (hz : z ≠ 0) :
    Regular (fun n => z^n * f n) z := by
  have eq : ratio (fun n => z^n * f n) = fun n => z * ratio f n := by
    funext n
    unfold ratio
    dsimp only
    rw [pow_succ,mul_assoc,mul_div_mul_left _ _ (pow_ne_zero n hz),mul_div_assoc]
  unfold Regular
  rw [eq]
  simpa only [mul_one] using (tendsto_const_nhds (x:=z)).mul h

lemma obstruction (T : Finset ℂ) (hT : ∀ z ∈ T, z ≠ 0)
    (Q : ℂ → Polynomial (Rat ℂ)) (R : ℕ → Polynomial ℂ)
    (rep : ∀ n : ℕ, ι (R n) = ∑ z ∈ T, algebraMap ℂ (Rat ℂ) z ^ n * (Q z).eval (n:Rat ℂ))
    (x : ℕ → ℂ) (test : Test x) (l : ℕ) (le : T.card ≤ l)
    (b : Blocks l (fun n => (R n).eval (x n) = 0)) : ∀ n, R n = 0 := by
  classical
  obtain ⟨d,hd,P,hP⟩ := clearMany T Q
  have eq (n : ℕ) : d * R n = ∑ z ∈ T, C z ^ n * (P z).eval (n:Polynomial ℂ) := by
    apply inj
    rw [map_mul,rep,Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [map_mul,map_pow,← hP z hz,mul_left_comm]
    rfl
  let A := T.filter fun z => P z ≠ 0
  by_cases h : A.Nonempty
  · exfalso
    apply no_blocks A h (fun z hz => hT z (Finset.mem_filter.mp hz).1)
      (fun z n => z^n * sample (P z) n (x n))
      (fun z hz => weighted (test _ (Finset.mem_filter.mp hz).2) (hT z (Finset.mem_filter.mp hz).1))
    apply b.weaken ((Finset.card_filter_le _ _).trans le)
    apply Eventually.of_forall
    intro n hn
    have e := congrArg (fun p : Polynomial ℂ => p.eval (x n)) (eq n)
    simp only [eval_mul,hn,mul_zero,eval_finset_sum,eval_pow,eval_C] at e
    unfold A sample
    rw [Finset.sum_filter]
    refine Eq.trans ?_ e.symm
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : P z = 0 <;> simp [h]
  intro n
  apply (mul_eq_zero.mp (show d * R n = 0 from ?_)).resolve_left hd
  rw [eq]
  apply Finset.sum_eq_zero
  intro z hz
  have h0 : P z = 0 := Classical.byContradiction fun hn => h ⟨z,Finset.mem_filter.mpr ⟨hz,hn⟩⟩
  simp [h0]
end AntPole.Moving
#print axioms AntPole.Moving.obstruction
