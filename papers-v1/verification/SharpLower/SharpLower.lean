import LogLower
import SquareFinal
open Axis Real AntPair AntW
namespace Press
variable {N R : ℕ}
theorem sharp_point_lower (q : Param) (hn : 1 ≤ N) (h : N ≤ R) :
    (N:ℝ)*b q.p - R*zeta q - 14*log ((R:ℝ)+2) ≤ log (sInf (potentials N R)) := by
  have hw : 3 ≤ (R:ℝ)+2 := by
    have : (1:ℝ) ≤ R := by exact_mod_cast hn.trans h
    linarith
  have hc : (8192:ℝ) ≤ ((R:ℝ)+2)^9 :=
    le_trans (by norm_num : (8192:ℝ) ≤ 3^9) (pow_le_pow_left₀ (by norm_num) hw _)
  have hq := test_exact q h
  have ho : 0 < AntP1.odds q.p := div_pos q.hp (sub_pos.mpr q.hu)
  have ha := pos_of_mul_pos_right ((H_pos q R).trans_le hq) (pow_nonneg ho.le N)
  have hf := (SqPath.polynomial q R).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) hq (H_pos q R).le (by positivity))
  have hh := log_le_log (exp_pos _) hf
  have hb : log (AntP1.odds q.p) = -b q.p := by
    unfold AntP1.odds b
    rw [← log_inv, inv_div]
  rw [log_exp,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) ha.ne',log_pow,log_pow,log_pow,hb] at hh
  push_cast at hh
  linarith

theorem log14 (hn : 1 ≤ N) (h : N ≤ R) :
    (N:ℝ)*P ((R:ℝ)/N) - 14*log ((R:ℝ)+2) ≤ log (sInf (potentials N R)) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [sub_le_iff_le_add,mul_comm,← le_div_iff₀ hn']
  apply csSup_le (show (values ((R:ℝ)/N)).Nonempty from ⟨_,1/24,sample,rfl⟩)
  rintro _ ⟨p,hp,rfl⟩
  rw [le_div_iff₀ hn',obj,Axis.inverse,dif_pos ⟨hp.1,inside hp⟩,sub_mul,
    mul_right_comm ((R:ℝ)/N),div_mul_cancel₀ _ hn'.ne']
  have ht := sharp_point_lower ⟨p,hp.1,inside hp⟩ hn h
  dsimp only at ht
  linarith

#print axioms log14
end Press

