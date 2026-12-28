import TailWeight
import Top
open Real AntW AntPair Axis Finset
noncomputable section
namespace Press
variable {N R : ℕ} {ι : Type*} {B D : ℝ}

theorem collect (I : Finset ι) (x : Col N R → ℝ) (v : ι → Col N R → ℝ)
    (hs : ∀ s ∈ cols N R, s.card = N → AntCut.ext x s = ∑ i ∈ I, AntCut.ext (v i) s)
    (hb : ∀ i ∈ I, AntCut.mass (v i) N ≤ B) :
    AntCut.mass x N ≤ (I.card:ℝ)^2 * B := by
  calc
    _ ≤ ∑ s ∈ (cols N R).filter (fun s => s.card = N),
        (I.card:ℝ) * ∑ i ∈ I, AntCut.ext (v i) s ^ 2 := by
      apply sum_le_sum
      intro s h
      rcases mem_filter.mp h with ⟨hh,he⟩
      rw [hs s hh he]
      simpa using sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => AntCut.ext (v i) s)
    _ = (I.card:ℝ)*∑ i ∈ I, AntCut.mass (v i) N := by
      rw [← mul_sum,sum_comm]
      rfl
    _ ≤ (I.card:ℝ)*∑ _i ∈ I, B :=
      mul_le_mul_of_nonneg_left (sum_le_sum hb) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

lemma scalar (a d b r t : ℝ) (ha : 0 < a) (hd : 0 < d) (hb : 0 < b) (hr : 0 < r)
    (h : a ≤ 8*((d*r^3)^2*(b*r^8*exp t))) :
    log a ≤ t + 14*log r + log (8*d^2*b) := by
  have hf : a ≤ 8*d^2*b*r^14*exp t := h.trans_eq (by ring)
  have hh := log_le_log ha hf
  rw [log_mul (by positivity) (exp_pos _).ne',log_mul (by positivity) (by positivity),
    log_pow,log_exp] at hh
  push_cast at hh
  linarith

set_option maxHeartbeats 400000 in
theorem transport_upper (hn : 1 ≤ N) (hr : N ≤ R)
    (I : Finset ι) (x : Col N R → ℝ) (v : ι → Col N R → ℝ)
    (hx : AntExact.Low x)
    (hs : ∀ s ∈ cols N R, s.card = N → AntCut.ext x s = ∑ i ∈ I, AntCut.ext (v i) s)
    (hB : 0 < B) (hD : 0 < D)
    (hb : ∀ i ∈ I, AntCut.mass (v i) N ≤ B*((R:ℝ)+1)^8 * scale N R)
    (hd : (I.card:ℝ) ≤ D*((R:ℝ)+1)^3) :
    log (sInf (potentials N R)) ≤ N * P ((R:ℝ)/N) + 14*log ((R:ℝ)+1) + log (8*D^2*B) := by
  have ha : 0 < sInf (potentials N R) := by
    let q : Param := ⟨1/2,by norm_num,by norm_num⟩
    exact pos_of_mul_pos_right ((H_pos q R).trans_le (test_exact q hr))
      (pow_nonneg (div_pos q.hp (sub_pos.mpr q.hu)).le _)
  have hl : sInf (potentials N R) ≤ layer N x := by
    apply csInf_le _ (show layer N x ∈ potentials N R from ⟨x,hx,rfl⟩)
    refine ⟨0,?_⟩
    rintro _ ⟨y,_,rfl⟩
    apply sum_nonneg
    intro i _
    split <;> first | exact sq_nonneg _ | exact le_rfl
  have hw := (hl.trans (AntCut.top x hn)).trans
    (mul_le_mul_of_nonneg_left (collect I x v hs hb) (by norm_num))
  have hz : 0 < scale N R := exp_pos _
  have hrp := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) R) zero_lt_one
  refine scalar (sInf (potentials N R)) D B ((R:ℝ)+1) ((N:ℝ)*P ((R:ℝ)/N)) ha hD hB hrp ?_
  apply hw.trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) I.card) hd 2)
      (mul_nonneg (mul_nonneg hB.le (pow_nonneg hrp.le 8)) hz.le)) (by norm_num)
#print axioms transport_upper
end Press
