import AntStrip
import Mathlib.Data.Real.Archimedean
namespace AntW
variable {N R : ℕ}

theorem combinatorial (x : Col N R → ℝ) :
    1 / (((2 * R).choose N : ℝ) * (1 - 1 / 8^N) + 2^(2*R) / 8^N) ≤ energy x := by
  let g := fun s : Shape => (price N (true,s))⁻¹
  have hp (s : Shape) : 0 < price N (true,s) := by
    unfold price
    split
    · exact zero_lt_one
    · exact pow_pos (by norm_num) _
  have h := Finset.sq_sum_div_le_sum_sq_div (strip R).powerset
    (fun s => residual x (true,s)) (g := g) (fun s _ => inv_pos.mpr (hp s))
  have he : ∑ s ∈ (strip R).powerset, g s =
      ((2*R).choose N : ℝ) * (1 - 1 / 8^N) + 2^(2*R) / 8^N := by
    calc
      _ = ∑ s ∈ (strip R).powerset, ((if s.card = N then 1 - 1 / (8 : ℝ)^N else 0) +
          1 / 8^N) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases h : s.card = N <;> simp [g, price, h]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
        simp [Finset.sum_const, Finset.card_powersetCard, Finset.card_powerset, size_strip,
          nsmul_eq_mul, div_eq_mul_inv, mul_sub]
  rw [cancel_strip, one_pow, he] at h
  refine h.trans ?_
  refine le_trans ?_ (strip_le x)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro s _
  simp [g, mul_comm]

noncomputable def W (N R : ℕ) : ℝ := ⨅ x : Col N R → ℝ, energy x

theorem attained (N R : ℕ) :
    ∃ (x : Col N R → ℚ) (q : ℚ), W N R = (q : ℝ) ∧ 0 < q ∧
      energy (fun s => (x s : ℝ)) = W N R ∧ (∀ y : Col N R → ℝ, W N R ≤ energy y) ∧
      (∀ t : ℝ, 1 ≤ t → t ≤ 8 → t^N / (1+t)^(2*R) ≤ W N R) ∧
      1 / (((2*R).choose N : ℝ) * (1 - 1 / 8^N) + 2^(2*R) / 8^N) ≤ W N R := by
  obtain ⟨x,q,hx,hl⟩ := rational_W N R
  let y : Col N R → ℝ := fun j => x j
  have he : W N R = (q : ℝ) := by
    apply le_antisymm
    · exact (ciInf_le (show BddBelow (Set.range (energy (N := N) (R := R))) from
        ⟨q, by rintro _ ⟨z,rfl⟩; exact hl z⟩) y).trans hx.le
    · exact le_ciInf hl
  have hy : energy y = W N R := hx.trans he.symm
  refine ⟨x, q, he, ?_, hy, he.symm ▸ hl, ?_, ?_⟩
  · have hpos := lt_of_lt_of_le (div_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _))
      (S454 y)
    rw [show energy y = (q : ℝ) from hx] at hpos
    exact Rat.cast_pos.mp hpos
  · rw [← hy]
    exact spatial y
  · rw [← hy]
    exact combinatorial y

end AntW
#print axioms AntW.attained
#check AntLS.rational_min
#check AntW.attained
