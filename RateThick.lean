import ThinRate
namespace Ant.Site
open Real Ant.BV
noncomputable section
theorem rateThick (h : MissRate) : Thick := by
  obtain ⟨B,a,hB,ha,e⟩ := h
  refine ⟨B / (4 * (2:ℝ)^a),a+1,by positivity,?_⟩
  intro p l r M
  let x := (p.val-pc)/2
  have hx : 0 < x := half_pos (sub_pos.mpr l)
  have hu : x < 1 := by unfold x; linarith [pcSpec.1]
  let q : unitInterval := ⟨1-x,by constructor <;> linarith⟩
  have hq : q.val < 1 := by change 1-x < 1; linarith
  have z : (p*q).val = p.val * (1-x) := rfl
  have cmp : x ≤ (p*q).val - pc := by
    rw [z]
    have s : 2*x = p.val-pc := by unfold x; ring
    nlinarith [mul_le_mul_of_nonneg_right r.le hx.le]
  have pl : pc < (p*q).val := sub_pos.mp (hx.trans_le cmp)
  have pr : (p*q).val < 1 := by
    rw [z]
    nlinarith [mul_nonneg p.property.1 hx.le]
  let t := B * x^a
  have ht : 0 < t := mul_pos hB (rpow_pos_of_pos hx a)
  obtain ⟨k,hk⟩ := exists_nat_gt (2/t)
  obtain ⟨N,big,missN⟩ := e (p*q) pl pr (max k M)
  refine ⟨N,(le_max_right _ _).trans big,?_⟩
  apply thinHalf p q N hq
  apply missN.trans
  have lt : 2 ≤ t * N := by
    have kn : (k:ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans big
    linarith [(div_lt_iff₀ ht).mp (hk.trans_le kn)]
  have de : B / (4 * (2:ℝ)^a) * (p.val-pc)^(a+1) = t*x/2 := by
    rw [rpow_add (sub_pos.mpr l),rpow_one]
    unfold t x
    rw [Real.div_rpow (sub_pos.mpr l).le (by norm_num)]
    ring
  rw [de,show 1-q.val = x by change 1-(1-x) = x; ring]
  apply le_trans _ (halfRate x t N hx lt)
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hx.le cmp ha) hB.le) (Nat.cast_nonneg N)))

theorem byRates (h : MissRate) (a : ArmDecay) :
    HasSum series pc ∧ Summable (fun n => |series n|) :=
  byBoxes (rateThick h) a
#print axioms byRates
end
end Ant.Site
