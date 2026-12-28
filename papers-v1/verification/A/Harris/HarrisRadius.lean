import HarrisPlane
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
namespace AntCycle
noncomputable section

theorem radius_energy {R m : ℕ} {p b : ℝ} (hm : 0 < m)
    (hp : 0 < p) (hu : p ≤ 1) (hb : 0 ≤ b) (hc : ∀ d, b ≤ crossProb p m d)
    (F : (Offset R → Bool) → ℝ) :
    let S : ℝ := 4 * (m:ℝ) * ↑⌈((R:ℝ)+1)/m⌉₊
    b ^ (2*S/(m:ℝ)) ≤ S^2 * p^2 * rho p F := by
  let a := ⌈((R:ℝ)+1)/m⌉₊
  let k := 4*a
  let L := k*m
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have ha : R+1 ≤ a*m := by
    have h : ((R:ℝ)+1)/m ≤ (a:ℝ) := Nat.le_ceil _
    exact_mod_cast (div_le_iff₀ hm').mp h
  have hap : 0 < a := Nat.pos_of_ne_zero (by intro he; simp [he] at ha)
  have hk : 0 < k := Nat.mul_pos (by decide) hap
  have hL : 2*m < L := Nat.mul_lt_mul_of_pos_right (by unfold k; omega) hm
  have hr : 2*R+2 < L := by
    unfold L k
    rw [Nat.mul_assoc]
    omega
  letI : NeZero L := ⟨(Nat.mul_pos hk hm).ne'⟩
  have h := planar_energy hk (show k*m=L from rfl) hL hr hp hu hb hc F
  have he : 4 * (m:ℝ) * (a:ℝ) = (L:ℝ) := by
    simp only [L,k,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have he' : 2 * (L:ℝ) / (m:ℝ) = ((2*k:ℕ):ℝ) := by
    simp only [L,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  change b ^ (2 * (4 * (m:ℝ) * (a:ℝ)) / (m:ℝ)) ≤ (4 * (m:ℝ) * (a:ℝ))^2 * p^2 * rho p F
  rw [he,he',Real.rpow_natCast]
  exact h
end
end AntCycle
#print axioms AntCycle.radius_energy
#check AntCycle.radius_energy
