import FullCut
namespace AntCycle
noncomputable section
variable {p δ : ℝ} {k n : ℕ}
theorem arm_recur (hp : 0 ≤ p) (hu : p ≤ 1) (hd : 0 ≤ δ) (hn : 0 < n) (hk : 2*n ≤ k)
    (hs : avg p (hit (shortCross n)) ≤ 1-δ) :
    avg p (hit (radial k)) ≤ avg p (hit (radial (n-1))) * (1-δ^4) := by
  let B := fun w => ¬ blocked n w
  have hB : avg p (hit B) ≤ 1-δ^4 := by
    unfold B
    rw [opposite]
    exact sub_le_sub_left (block_prob hp hu hd hs) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB (hit_bounds hp hu _).1)
  rw [← split_independent, ← marginal p (fun w : Offset (n-1) ⊕ Shell n → Bool =>
    hit (radial (n-1)) (w ∘ Sum.inl) * hit B (w ∘ Sum.inr)) _ (disjoint_shell hn hk)]
  apply avg_mono hp hu
  intro w
  change hit (radial k) w ≤ hit (radial (n-1)) (w ∘ innerMap hk) * hit B (w ∘ outerMap hk)
  by_cases hr : radial k w
  · obtain ⟨a,b⟩ := radial_split hn hk hr
    have hb : B (w ∘ outerMap hk) := b
    simp [hit,hr,a,hb]
  · rw [show hit (radial k) w = 0 by simp [hit,hr]]
    apply mul_nonneg <;> unfold hit <;> split <;> simp

theorem decay_step {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hk : k+1 ≤ 4*n) :
    (1-q) * ((k:ℝ)+1)^(q/4) ≤ (n:ℝ)^(q/4) := by
  have h : (4:ℝ)^(q/4) ≤ 1+(q/4)*3 := by
    have he : (4:ℝ)^(q/4) = (1+3:ℝ)^(q/4) := by norm_num
    rw [he]
    exact rpow_one_add_le_one_add_mul_self (by norm_num) (by linarith) (by linarith)
  have h1 : (1-q) * (4:ℝ)^(q/4) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq')]
  have hb : (k:ℝ)+1 ≤ 4*(n:ℝ) := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb
    (show 0 ≤ q/4 by linarith)) (sub_nonneg.mpr hq')).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (Nat.cast_nonneg n),← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) h1

open Filter in
theorem single_arm (hp : 0 ≤ p) (hu : p ≤ 1) (hd : 0 < δ)
    (hs : ∀ᶠ n : ℕ in atTop, avg p (hit (shortCross n)) ≤ 1-δ) :
    0 < δ^4/4 ∧ δ^4/4 < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      avg p (hit (radial k)) ≤ C * ((k:ℝ)+1)^(-(δ^4/4)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  have hd' : δ ≤ 1 := by linarith [(hit_bounds hp hu (shortCross N)).1,hN N le_rfl]
  have hq : δ^4 ≤ 1 := pow_le_one₀ hd.le hd'
  let a := δ^4/4
  have ha : 0 < a := by unfold a; positivity
  let C := ((2:ℝ)*N+2)^a
  refine ⟨ha,by linarith,C,by unfold C; positivity,?_⟩
  have aux (k : ℕ) : avg p (hit (radial k)) * ((k:ℝ)+1)^a ≤ C := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hl : k < 2*N+2
      · have hx : (k:ℝ)+1 ≤ 2*(N:ℝ)+2 := by exact_mod_cast (show k+1 ≤ 2*N+2 by omega)
        exact (mul_le_of_le_one_left (by positivity : 0 ≤ ((k:ℝ)+1)^a)
          (hit_bounds hp hu _).2).trans (Real.rpow_le_rpow (by positivity) hx ha.le)
      let n := k/2
      have hn : 0 < n := by unfold n; omega
      have hr := arm_recur hp hu hd.le hn (show 2*n ≤ k by unfold n; omega)
        (hN n (by unfold n; omega))
      have hs' := decay_step (pow_nonneg hd.le 4) hq (show k+1 ≤ 4*n by unfold n; omega)
      have hh := ih (n-1) (by unfold n; omega)
      rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel] at hh
      refine (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ ((k:ℝ)+1)^a)).trans ?_
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hs' (hit_bounds hp hu _).1).trans hh
  intro k
  rw [Real.rpow_neg (by positivity : 0 ≤ (k:ℝ)+1),← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity : 0 < ((k:ℝ)+1)^a)).mpr (aux k)
end
end AntCycle
#print axioms AntCycle.single_arm

