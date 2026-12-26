import SquareLower
namespace Ant.Site
open Finset
noncomputable section
theorem coarea (N n : ℕ) (ω : Env) (δ : ℝ) (hδ : 0 ≤ δ)
    (big : 4*n+2 ≤ N) (h : robust N ω δ) :
    (δ * 8^n / 2)^2 * (N:ℝ)^2 ≤ squareE N n ω := by
  let m : ℤ := 8^n
  let I := Ico (m*(n:ℤ)) (m*((N:ℤ)-1)-m*(n:ℤ))
  let w := fun x => width m (drift n) (relative ω x)
  let v := potential m (drift n) ω
  have b (i : ℤ) (hi : i ∈ I) : δ*N ≤ ((cutAt (square N) v w i).card : ℝ) := by
    apply cutSize h
    · intro x _ hx
      unfold potential
      rw [hx,mul_zero,zero_add]
      exact (abs_le.mp (driftBound n _)).2.trans (mem_Ico.mp hi).1
    · intro x _ hx
      unfold potential
      rw [hx]
      apply (mem_Ico.mp hi).2.trans_le
      rw [sub_eq_add_neg]
      exact add_le_add_left (abs_le.mp (driftBound n _)).1 _
  have t := (sum_le_sum b).trans (cutTotal (square N) v w (fun _ => widthPos _ _ _) I)
  rw [sum_const,nsmul_eq_mul] at t
  have size : (8:ℝ)^n * N ≤ 2 * (I.card:ℝ) := by
    have u : m*N ≤ 2 * (I.card:ℤ) := by
      unfold I
      rw [Int.card_Ico]
      have e : (4:ℤ)*n+2 ≤ N := by exact_mod_cast big
      have l := mul_le_mul_of_nonneg_left e (by unfold m; positivity : 0 ≤ m)
      have aux (x : ℤ) : x ≤ (x.toNat:ℤ) := by omega
      linarith [aux (m*((N:ℤ)-1)-m*(n:ℤ)-m*(n:ℤ))]
    unfold m at u
    exact_mod_cast u
  have low : δ*8^n/2 * (N:ℝ)^2 ≤ ∑ x ∈ square N, (w x:ℝ) := by
    apply le_trans _ t
    linarith [mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ δ*N)]
  have p : 0 < N := by omega
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)^2)
  apply le_trans _ (squareCS N n ω)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) low 2)
  exact le_of_eq (by ring)
#print axioms coarea
end
end Ant.Site
