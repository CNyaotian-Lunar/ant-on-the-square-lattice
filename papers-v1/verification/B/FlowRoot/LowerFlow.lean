import ExactIff
open Filter Topology AntW AntPair AntRoot AntAbe AntUpper
noncomputable section
namespace AntFlowRoot

def wide (n : ℕ) := n*n
lemma wideGrowth : Growth wide := by
  apply (tendsto_natCast_atTop_atTop (R:=ℝ)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [wide,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)]

lemma reciprocal {n r : ℕ} (hd : n ≤ wide n) (hr : n ≤ r) :
    (root (value wide) n)⁻¹ ≤ (sInf (flows n r)) ^ (1/(n:ℝ)) := by
  obtain ⟨a,b,ha,hb,_,he,hf,_⟩ := AntMin.joint hd hr
  have hp := AntPot.product hd hr
  rw [he,hf] at hp
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h := Real.rpow_le_rpow zero_le_one hp (by positivity : 0 ≤ 1/(n:ℝ))
  rw [Real.one_rpow, Real.mul_rpow ha'.le hb'.le,mul_comm] at h
  unfold root value
  rw [he,hf,inv_eq_one_div]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos ha' _)).mpr h

theorem lower (ha : Abe pc) (hv : VolumeTail pc) (hr : CriticalRSW) :
    ∀ t < pc/(1-pc), ∀ᶠ n in atTop, ∀ r : ℕ, (flows n r).Nonempty →
      t < (sInf (flows n r)) ^ (1/(n:ℝ)) := by
  have hu := strict pc_pos pc_bounds.2 hr
  have h := ((exact_iff ha hv hr wide).mpr wideGrowth).inv₀ (rate_pos (by linarith [pc_bounds.1] : 0 < pc) hu).ne'
  rw [inv_div] at h
  intro t ht
  filter_upwards [h.eventually_const_lt ht, large wideGrowth] with n hn hd
  exact fun _ hf => hn.trans_le (reciprocal hd (AntConstruct.exists_iff.mp hf))
#print axioms lower
end AntFlowRoot

