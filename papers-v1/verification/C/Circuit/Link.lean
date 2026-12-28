import Condition
import Actual
open Filter Topology AntRadius ActualP1
open Finset AntCycle AntBridge AntW
noncomputable section
namespace AntGlue
variable {R N L : ℕ}

theorem weighted_eq {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (x : Col N R → ℝ) :
    rho (R:=R) p (pot p (coeff x)) = weighted x p := by
  unfold rho
  simp only [condition_eq p hp]
  rw [total_energy hp hp1 x, sum_range_succ, add_comm]
  rfl

theorem torus [NeZero L] (hl : 2*R+2 < L) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (x : Col N R → ℝ) :
    prob p (Connect (L:=L)) ≤ (L:ℝ)^2 * p^2 * weighted x p := by
  rw [← weighted_eq hp hp1 x]
  exact AntCycle.P1 hl hp hp1.le _

def periodLen (R m : ℕ) := 4*m*⌈((R:ℝ)+1)/m⌉₊

theorem cast_length (R m : ℕ) : (periodLen R m : ℝ) = side R m := by
  simp [periodLen,side]

theorem large (R m : ℕ) (hm : 1 ≤ m) : 2*R+2 < periodLen R m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have h := (div_le_iff₀ hm').mp (Nat.le_ceil (((R:ℝ)+1)/m))
  have hs : 2*(R:ℝ)+2 < (periodLen R m : ℝ) := by
    rw [cast_length, side]
    nlinarith
  exact_mod_cast hs

def pathProb (p : ℝ) (L : ℕ) : ℝ :=
  if h : L = 0 then 0 else
    letI : NeZero L := ⟨h⟩
    prob p (Connect (L:=L))

def PathLower (r : ℕ → ℕ) (c a ε b : ℝ) (M : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ m : ℕ, M ≤ m → 1 ≤ m →
    let p := c - ε / (m:ℝ)^a
    let L := periodLen (r n) m
    b^(2*(L:ℝ)/(m:ℝ)) ≤ pathProb p L

theorem circuit {r : ℕ → ℕ} {c a ε b : ℝ} {M : ℕ} (hc1 : c < 1) (he : 0 < ε)
    (hp : ∀ m : ℕ, M ≤ m → 1 ≤ m → 0 < c - ε / (m:ℝ)^a)
    (h : PathLower r c a ε b M) : Circuit r c a ε b M := by
  filter_upwards [h] with n hn
  intro m hm hm1 x _
  have hl := large (r n) m hm1
  have hnz : periodLen (r n) m ≠ 0 := by omega
  letI : NeZero (periodLen (r n) m) := ⟨hnz⟩
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm1)
  have hp1 : c - ε / (m:ℝ)^a < 1 := (sub_lt_self c (by positivity)).trans hc1
  have hh := hn m hm hm1
  dsimp only [pathProb] at hh
  rw [dif_neg hnz] at hh
  have ht := hh.trans (torus hl (hp m hm hm1) hp1 x)
  rw [cast_length] at ht
  exact ht

theorem eventually_circuit {r : ℕ → ℕ} {c a ε b : ℝ} {M : ℕ}
    (hc : 0 < c) (hc1 : c < 1) (ha : 0 < a) (he : 0 < ε)
    (h : PathLower r c a ε b M) : ∃ K : ℕ, M ≤ K ∧ Circuit r c a ε b K := by
  have hp := (tendsto_const_nhds (x := ε)).div_atTop
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hp.eventually_lt_const hc)
  refine ⟨max M J,le_max_left _ _,circuit hc1 he ?_ ?_⟩
  · intro m hm _
    exact sub_pos.mpr (hJ m ((le_max_right _ _).trans hm))
  · filter_upwards [h] with n hn
    exact fun m hm => hn m ((le_max_left _ _).trans hm)

open Real in
theorem from_paths {r : ℕ → ℕ} {c a ε b : ℝ} {M : ℕ}
    (hc : 1/4 < c) (hc1 : c < 1) (ha : 0 < a) (ha1 : a < 1)
    (he : 0 < ε) (hb : 0 < b) (hb1 : b ≤ 1)
    (hs : Crossing r c) (ht : Centroid r c) (hw : PathLower r c a ε b M) :
    (Tendsto (fun n => AntW.W n (r n) ^ (1 / (n : ℝ))) atTop (𝓝 ((1-c)/c)) ↔
      Tendsto (fun n => (r n : ℝ) / n) atTop atTop) ∧
    (∀ B : ℝ, (∀ᶠ n in atTop, AntW.W n (r n) * AntP1.odds c ^ n ≤ (n:ℝ)^B) →
      ∃ k : ℝ, 0 < k ∧ ∀ᶠ (n : ℕ) in atTop, k * log n * ((n:ℝ)/log n)^(1/a) ≤ r n) := by
  obtain ⟨_,_,hw'⟩ := eventually_circuit (by linarith : 0 < c) hc1 ha he hw
  exact actual hc hc1 ha ha1 he hb hb1 hs ht hw'

end AntGlue
