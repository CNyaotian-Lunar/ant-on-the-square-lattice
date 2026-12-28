import Link
import HarrisRadius
open Filter Topology AntRadius ActualP1 AntCycle AntW AntBridge
noncomputable section
namespace AntGlue

def RectLower (c a ε b : ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ d : Bool, b ≤ crossProb (c - ε / (m:ℝ)^a) m d

theorem rect_weighted {m N R : ℕ} {p b : ℝ} (hm : 0 < m)
    (hp : 0 < p) (hp1 : p < 1) (hb : 0 ≤ b) (h : ∀ d, b ≤ crossProb p m d)
    (x : Col N R → ℝ) :
    b ^ (2 * side R m / (m:ℝ)) ≤ side R m ^ 2 * p ^ 2 * weighted x p := by
  rw [← weighted_eq hp hp1 x]
  exact radius_energy hm hp hp1.le hb h _

theorem rect_scale {c a ε b : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < a) (he : 0 < ε) (h : RectLower c a ε b) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m →
      let p := c - ε / (m:ℝ)^a
      0 < p ∧ p < 1 ∧ ∀ d, b ≤ crossProb p m d := by
  have hp := (tendsto_const_nhds (x := ε)).div_atTop
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply eventually_atTop.1
  filter_upwards [hp.eventually_lt_const hc, h] with m hm hh
  intro hm1
  have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr hm1
  exact ⟨sub_pos.mpr hm, (sub_lt_self c (by positivity)).trans hc1, hh⟩

theorem rect_circuit {c a ε b : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < a) (he : 0 < ε) (hb : 0 ≤ b) (h : RectLower c a ε b) :
    ∃ M : ℕ, ∀ r : ℕ → ℕ, Circuit r c a ε b M := by
  obtain ⟨M,hM⟩ := rect_scale hc hc1 ha he h
  refine ⟨M,fun r => Eventually.of_forall ?_⟩
  intro n m hm hm1 x _
  obtain ⟨hp,hp1,hh⟩ := hM m hm hm1
  exact rect_weighted hm1 hp hp1 hb hh x

theorem rect_paths {c a ε b : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < a) (he : 0 < ε) (hb : 0 ≤ b) (h : RectLower c a ε b) :
    ∃ M : ℕ, ∀ r : ℕ → ℕ, PathLower r c a ε b M := by
  obtain ⟨M,hM⟩ := rect_scale hc hc1 ha he h
  refine ⟨M,fun r => Eventually.of_forall ?_⟩
  intro n m hm hm1
  obtain ⟨hp,hp1,hh⟩ := hM m hm hm1
  let A := ⌈((r n:ℝ)+1)/m⌉₊
  let k := 4*A
  let L := periodLen (r n) m
  have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr hm1
  have ha' : 0 < A := Nat.ceil_pos.mpr (by positivity)
  have hk : 0 < k := Nat.mul_pos (by decide) ha'
  have heq : k*m = L := by change 4*A*m = 4*m*A; ring
  have hL : 2*m < L := by
    rw [← heq]
    exact Nat.mul_lt_mul_of_pos_right (by unfold k; omega) hm1
  have hnz : L ≠ 0 := by omega
  letI : NeZero L := ⟨hnz⟩
  have ht := planar_periodic hk heq hL hp.le hp1.le hb hh
  have he' : 2 * (L:ℝ) / (m:ℝ) = ((2*k:ℕ):ℝ) := by
    rw [← heq]
    push_cast
    field_simp
  change b^(2*(L:ℝ)/(m:ℝ)) ≤ pathProb _ L
  rw [he',Real.rpow_natCast,pathProb,dif_neg hnz]
  exact ht

open Real in
theorem from_rectangles {r : ℕ → ℕ} {c a ε b : ℝ}
    (hc : 1/4 < c) (hc1 : c < 1) (ha : 0 < a) (ha1 : a < 1)
    (he : 0 < ε) (hb : 0 < b) (hb1 : b ≤ 1)
    (hs : Crossing r c) (ht : Centroid r c) (hw : RectLower c a ε b) :
    (Tendsto (fun n => AntW.W n (r n) ^ (1 / (n : ℝ))) atTop (𝓝 ((1-c)/c)) ↔
      Tendsto (fun n => (r n : ℝ) / n) atTop atTop) ∧
    (∀ B : ℝ, (∀ᶠ n in atTop, AntW.W n (r n) * AntP1.odds c ^ n ≤ (n:ℝ)^B) →
      ∃ k : ℝ, 0 < k ∧ ∀ᶠ (n : ℕ) in atTop, k * log n * ((n:ℝ)/log n)^(1/a) ≤ r n) := by
  obtain ⟨M,hM⟩ := rect_paths (by linarith : 0 < c) hc1 ha he hb.le hw
  exact from_paths hc hc1 ha ha1 he hb hb1 hs ht (hM r)

end AntGlue
