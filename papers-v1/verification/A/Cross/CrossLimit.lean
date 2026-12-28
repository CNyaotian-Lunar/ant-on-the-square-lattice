import CrossPaths
import FullIndep
namespace AntCycle
noncomputable section
open Filter Topology
variable {p η M : ℝ} {n R : ℕ}

def packProb (p η : ℝ) (n : ℕ) := avg p (hit (channels η n))
def profile (η M : ℝ) (n : ℕ) :=
  η * (1 - 1/((n:ℝ)+1)) * (1 - (2*M+1)*(1/((n:ℝ)+1)))

theorem profile_id (η M : ℝ) (n : ℕ) :
    profile η M n * ((n:ℝ)+1)^2 = η * n * ((n:ℝ)-2*M) := by
  unfold profile
  have h : 0 < (n:ℝ)+1 := by positivity
  field_simp
  ring

theorem pack_finite (hp : 0 < p) (hu : p ≤ 1) (hη : 0 ≤ η)
    (F : (Offset R → Bool) → ℝ) (hM : ∀ x, |F x| ≤ M) (hn : 2*M ≤ (n:ℝ))
    (hl : 2*R+2 < n+1) :
    packProb p η n * (profile η M n)^2 ≤ 2 * p^2 * rho p F := by
  have HH : packProb p η n * (η * n * ((n:ℝ)-2*M))^2 ≤
      2*((n:ℝ)+1)^2 * avg p (fun w : V (n+1) → Bool => total w (localPot F w)) := by
    have h := avg_mono hp.le hu (I:=V (n+1))
      (f:=fun w => hit (channels η n) w * (η * n * ((n:ℝ)-2*M))^2)
      (g:=fun w => 2*((n:ℝ)+1)^2 * total w (localPot F w))
    have he (w : V (n+1) → Bool) :
        hit (channels η n) w * (η * n * ((n:ℝ)-2*M))^2 ≤ 2*((n:ℝ)+1)^2 * total w (localPot F w) := by
      by_cases hw : channels η n w
      · rw [show hit (channels η n) w = 1 by simp [hit,hw],one_mul]
        exact channel_energy hη hw hn (fun v => hM _)
      · rw [show hit (channels η n) w = 0 by simp [hit,hw],zero_mul]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun e _ => nonneg w _ e))
    specialize h he
    unfold avg at h
    unfold packProb avg
    rw [Finset.sum_mul,Finset.mul_sum]
    convert h using 1
    · apply Finset.sum_congr rfl
      intro w _
      ring
    · apply Finset.sum_congr rfl
      intro w _
      ring
  rw [expected hl p hp F,Nat.cast_add,Nat.cast_one,← profile_id] at HH
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)+1)^4 by positivity)
  linarith only [HH]

theorem pack_limit (hp : 0 < p) (hu : p ≤ 1) (hη : 0 ≤ η)
    (hpacks : Tendsto (packProb p η) atTop (𝓝 1)) (F : (Offset R → Bool) → ℝ) :
    η^2 / (2*p^2) ≤ rho p F := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun x => |F x|)).bddAbove
  have hm (x) : |F x| ≤ M := hM (Set.mem_range_self x)
  have hz := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto (profile η M) atTop (𝓝 η) := by
    simpa only [profile,mul_zero,sub_zero,mul_one] using
      ((tendsto_const_nhds (x:=η)).mul (hz.const_sub 1)).mul ((hz.const_mul (2*M+1)).const_sub 1)
  have hs : Tendsto (fun n => packProb p η n * (profile η M n)^2) atTop (𝓝 (η^2)) := by
    simpa using hpacks.mul (he.pow 2)
  rw [div_le_iff₀ (by positivity : 0 < 2*p^2),mul_comm (rho p F)]
  apply le_of_tendsto hs
  filter_upwards [eventually_ge_atTop (2*R+2),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2*M))] with n hl hn
  exact pack_finite hp hu hη F hm hn (by omega)
end
end AntCycle
#print axioms AntCycle.pack_limit
