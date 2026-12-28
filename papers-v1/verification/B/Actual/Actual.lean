import AntMin
import Joint

open Filter Topology Real AntW AntRoot AntRadius
open AntP1 (odds odds_pos)
namespace ActualP1

variable {N R : ℕ}

noncomputable def low (x : Col N R → ℝ) (p : ℝ) :=
  ∑ j ∈ Finset.range N, odds p ^ j * layer j x

noncomputable def weighted (x : Col N R → ℝ) (p : ℝ) :=
  odds p ^ N * layer N x + low x p

theorem layer_nonneg (x : Col N R → ℝ) (j : ℕ) : 0 ≤ layer j x := by
  unfold layer
  apply Finset.sum_nonneg
  intro r _
  split
  · exact sq_nonneg _
  · exact le_rfl

/-- Supercritical lower estimate on actual optimizers. -/
def Crossing (r : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ d : ℝ, c < d → d < 1 → ∃ D : ℝ, 0 < D ∧
    ∀ᶠ n in atTop, ∀ x : Col n (r n) → ℝ, energy x = W n (r n) → D ≤ weighted x d

/-- A subcritical trial vector with controlled top and lower output layers. -/
def Centroid (r : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ t : ℝ, 1/4 < t → t < c → ∃ A C k : ℝ, 0 < A ∧ 0 < C ∧ 0 < k ∧
    ∀ᶠ n in atTop, ∃ y : Col n (r n) → ℝ,
      odds t ^ n * layer n y ≤ A ∧ low y t ≤ C * exp (-k * r n)

/-- Winding lower estimate at the same optimizer, uniform in all large m. -/
def Circuit (r : ℕ → ℕ) (c a ε b : ℝ) (M : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ m : ℕ, M ≤ m → 1 ≤ m →
    ∀ x : Col n (r n) → ℝ, energy x = W n (r n) →
    let p := c - ε / (m:ℝ)^a
    let L := side (r n) m
    b^(2*L/(m:ℝ)) ≤ L^2 * p^2 * weighted x p

theorem removeWeight {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (y : Col N R → ℝ) (j : ℕ) :
    rate p ^ j * (odds p ^ j * layer j y) = layer j y := by
  have he : rate p = (odds p)⁻¹ := by simp [rate,odds]
  rw [he, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_pos (odds_pos hp hp1) j).ne', one_mul]

theorem trial {p A C k : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (y : Col N R → ℝ) (ht : odds p ^ N * layer N y ≤ A)
    (hl : low y p ≤ C * exp (-k * R)) :
    W N R ≤ A * rate p ^ N + 8^N * max 1 (rate p ^ N) * C * exp (-k * R) := by
  obtain ⟨_,_,_,_,_,hle,_⟩ := attained N R
  apply (hle y).trans
  have hr := rate_pos hp hp1
  have ho := odds_pos hp hp1
  unfold energy
  apply add_le_add
  · rw [mul_comm A, ← removeWeight hp hp1 y N]
    exact mul_le_mul_of_nonneg_left ht (pow_nonneg hr.le _)
  · have hlow : ∑ j ∈ Finset.range N, layer j y ≤ max 1 (rate p ^ N) * low y p := by
      unfold low
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hjn := (Finset.mem_range.mp hj).le
      have hmax : rate p ^ j ≤ max 1 (rate p ^ N) := by
        rcases le_total (rate p) 1 with h | h
        · exact (pow_le_one₀ hr.le h).trans (le_max_left _ _)
        · exact (pow_le_pow_right₀ h hjn).trans (le_max_right _ _)
      exact (removeWeight hp hp1 y j).symm.le.trans (mul_le_mul_of_nonneg_right hmax
        (mul_nonneg (pow_nonneg ho.le _) (layer_nonneg y j)))
    rw [mul_assoc _ C, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hlow.trans (mul_le_mul_of_nonneg_left hl (by positivity))


theorem actual {r : ℕ → ℕ} {c a ε b : ℝ} {M : ℕ}
    (hc : 1/4 < c) (hc1 : c < 1) (ha : 0 < a) (ha1 : a < 1)
    (hε : 0 < ε) (hb : 0 < b) (hb1 : b ≤ 1)
    (hs : Crossing r c) (ht : Centroid r c) (hw : Circuit r c a ε b M) :
    (Tendsto (fun n => W n (r n) ^ (1 / (n : ℝ))) atTop (𝓝 ((1-c)/c)) ↔
      Tendsto (fun n => (r n : ℝ) / n) atTop atTop) ∧
    (∀ B : ℝ, (∀ᶠ n in atTop, W n (r n) * odds c ^ n ≤ (n:ℝ)^B) →
      ∃ k : ℝ, 0 < k ∧ ∀ᶠ (n : ℕ) in atTop, k * log n * ((n:ℝ)/log n)^(1/a) ≤ r n) := by
  have hmin (n : ℕ) : ∃ x : Col n (r n) → ℝ, energy x = W n (r n) := by
    obtain ⟨x,_,_,_,h,_⟩ := attained n (r n)
    exact ⟨fun s => x s, h⟩
  choose x hx using hmin
  let Q := fun n j => layer j (x n)
  let R' := fun n => (r n : ℝ)
  have hvalue : AntP1.value Q = (fun n => W n (r n)) := funext hx
  have hsup : AntP1.Super Q c := by
    intro d hd hd1
    obtain ⟨D,hD,h⟩ := hs d hd hd1
    refine ⟨D,hD,?_⟩
    filter_upwards [h] with n hn
    exact hn (x n) (hx n)
  have hsub : AntP1.Sub (AntP1.value Q) R' c := by
    rw [hvalue]
    intro p hp hpc
    obtain ⟨A,C,k,hA,hC,hk,h⟩ := ht p hp hpc
    refine ⟨A,C,k,hA,hC,hk,?_⟩
    filter_upwards [h] with n hn
    obtain ⟨y,hy,hl⟩ := hn
    exact trial (by linarith : 0 < p) (hpc.trans hc1) y hy hl
  have hwind : AntP1.Winding Q R' c a ε b M := by
    filter_upwards [hw] with n hn
    intro m hm hm1
    exact hn m hm hm1 (x n) (hx n)
  have h := AntP1.joint hc hc1 ha ha1 hε hb hb1
    (fun n => Nat.cast_nonneg (r n)) (fun n j => layer_nonneg (x n) j)
    hsup hsub hwind
  rw [hvalue] at h
  exact h

#print weighted
#print low
#print Crossing
#print Centroid
#print Circuit
#check actual
#print axioms trial
#print axioms actual
end ActualP1

