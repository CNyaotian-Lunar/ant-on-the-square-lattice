import MovingField
import Mathlib.Analysis.Meromorphic.Basic
open Filter Topology
noncomputable section
namespace AntPole.Moving
def invN (n : ℕ) := (n : ℂ)⁻¹
lemma punctured : Tendsto invN atTop (𝓝[≠] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨PositiveBases.inv_nat,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')

lemma regPow (k : ℤ) : Regular (fun n => invN n ^ k) 1 := by
  have hs := PositiveBases.inv_nat.comp (tendsto_add_atTop_nat 1)
  have h : Regular invN 1 := by
    have l := (tendsto_const_nhds (x:=(1:ℂ))).sub hs
    rw [sub_zero] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [Function.comp_apply,ratio,invN,Nat.cast_add,Nat.cast_one,div_inv_eq_mul]
    field_simp
    ring
  have hk := Tendsto.zpow₀ h k (by simp)
  rw [one_zpow] at hk
  apply hk.congr'
  exact Eventually.of_forall fun n => div_zpow _ _ _

lemma germRatio {f : ℂ → ℂ} (hm : MeromorphicAt f 0)
    (hn : ¬ ∀ᶠ t in 𝓝[≠] (0:ℂ), f t = 0) :
    Regular (fun n => f (invN n)) 1 := by
  obtain ⟨k,g,hg,eq⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp hm
  have h0 : ¬ ∀ᶠ t in 𝓝 (0:ℂ), g t = 0 := by
    intro h
    apply hn
    filter_upwards [eq,h.filter_mono nhdsWithin_le_nhds] with t e he
    rw [e,he,smul_zero]
  obtain ⟨j,u,hu,hnz,hj⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h0
  have reg := mulFactor (regPow (k+j)) (hu.continuousAt.tendsto.comp PositiveBases.inv_nat) hnz
  have e : (fun n => f (invN n)) =ᶠ[atTop] (fun n => invN n ^ (k+(j:ℤ)) * u (invN n)) := by
    filter_upwards [punctured.eventually eq,PositiveBases.inv_nat.eventually hj,
      eventually_gt_atTop 0] with n en he hpos
    have hn' : invN n ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hpos.ne')
    change g (invN n) = (invN n - 0) ^ j • u (invN n) at he
    rw [en,he,sub_zero,smul_eq_mul,smul_eq_mul,zpow_add₀ hn',zpow_natCast,mul_assoc]
  have h1 := e.comp_tendsto (tendsto_add_atTop_nat 1)
  apply Tendsto.congr' _ reg
  filter_upwards [e,h1] with n hn hs
  exact congrArg₂ (· / ·) hs.symm hn.symm
end AntPole.Moving
#print axioms AntPole.Moving.germRatio
