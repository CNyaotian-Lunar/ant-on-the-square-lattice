import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace Site

/-- Conditional variables use the original Bernoulli law away from the open sites. -/
def mass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
def odds (p : ℝ) : ℝ := p / (1-p)
def xi (p : ℝ) (b : Bool) : ℝ := ((if b then 1 else 0)-p) / (1-p)

variable {p : ℝ}

theorem opened (hp : p < 1) : xi p true = 1 := by
  exact div_self (sub_pos.mpr hp).ne'

theorem two (f : Bool → ℝ) : ∑ b, f b = f false + f true := by
  have h : (univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  rw [h]
  simp

theorem centered (hp : p < 1) : ∑ b, mass p b * xi p b = 0 := by
  rw [two, opened hp]
  have hn := (sub_pos.mpr hp).ne'
  simp [mass, xi]
  field_simp
  ring

theorem variance (hp : p < 1) :
    ∑ b, mass p b * xi p b * xi p b = odds p := by
  rw [two, opened hp]
  have hn := (sub_pos.mpr hp).ne'
  simp [mass, xi, odds]
  field_simp
  ring

variable {α : Type*}

def chi (p : ℝ) (S : Finset α) (ω : α → Bool) : ℝ := ∏ i ∈ S, xi p (ω i)

variable [DecidableEq α] [Fintype α]

def law (p : ℝ) (ω : α → Bool) : ℝ := ∏ i, mass p (ω i)

theorem law_sum (p : ℝ) : ∑ ω : α → Bool, law p ω = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun (_ : α) (b : Bool) => mass p b)]
  apply prod_eq_one
  intro i _
  rw [two]
  simp [mass]

theorem chi_univ (p : ℝ) (S : Finset α) (ω : α → Bool) :
    chi p S ω = ∏ i, if i ∈ S then xi p (ω i) else 1 := by
  rw [prod_ite_mem, univ_inter]
  rfl

theorem gram (hp : p < 1) (S T : Finset α) :
    ∑ ω, law p ω * chi p S ω * chi p T ω =
      if S = T then odds p ^ S.card else 0 := by
  let g := fun (i : α) (b : Bool) =>
    mass p b * (if i ∈ S then xi p b else 1) * (if i ∈ T then xi p b else 1)
  have h : (∑ ω, law p ω * chi p S ω * chi p T ω) = ∏ i, ∑ b, g i b := by
    rw [Fintype.prod_sum]
    simp only [law, chi_univ, g, prod_mul_distrib]
  rw [h]
  by_cases he : S = T
  · rw [if_pos he]
    have a : (∏ i, ∑ b, g i b) = ∏ i, if i ∈ S then odds p else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simpa [g, ← he, hi] using variance hp
      · simp [g, ← he, hi, mass]
    rw [a, prod_ite_mem, univ_inter, prod_const]
  · rw [if_neg he]
    have hx : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra! ht
      exact he (Finset.ext ht)
    obtain ⟨i, hi⟩ := hx
    apply prod_eq_zero (mem_univ i)
    by_cases hs : i ∈ S
    · have ht : i ∉ T := by simpa [hs] using hi
      simpa [g, hs, ht] using centered hp
    · have ht : i ∈ T := by simpa [hs] using hi
      simpa [g, hs, ht] using centered hp

theorem local_inverse (h0 : 0 < p) (hp : p < 1) (b d : Bool) :
    mass p b * (1 + xi p b * xi p d / odds p) = if b = d then 1 else 0 := by
  have hn := (sub_pos.mpr hp).ne'
  cases b <;> cases d <;> simp [opened hp, mass, odds, show xi p false = -p / (1-p) by simp [xi]]
    <;> field_simp <;> ring_nf <;> simp

omit [DecidableEq α] in
theorem inverse_kernel (h0 : 0 < p) (hp : p < 1) (ω η : α → Bool) :
    law p ω * (∑ S, chi p S ω * chi p S η / odds p ^ S.card) =
    if ω = η then 1 else 0 := by
  have h := prod_one_add (f := fun i => xi p (ω i) * xi p (η i) / odds p) univ
  simp only [powerset_univ, prod_div_distrib, prod_mul_distrib, prod_const] at h
  unfold law chi
  rw [← h, ← prod_mul_distrib]
  simp only [local_inverse h0 hp]
  by_cases he : ω = η
  · simp [he]
  · rw [if_neg he]
    have hx : ∃ i, ω i ≠ η i := by
      by_contra! ht
      exact he (funext ht)
    obtain ⟨i, hi⟩ := hx
    exact prod_eq_zero (mem_univ i) (if_neg hi)

def coef (p : ℝ) (f : (α → Bool) → ℝ) (S : Finset α) : ℝ :=
  (∑ ω, law p ω * chi p S ω * f ω) / odds p ^ S.card

def series (p : ℝ) (a : Finset α → ℝ) (ω : α → Bool) : ℝ :=
  ∑ S, a S * chi p S ω

theorem inversion (h0 : 0 < p) (hp : p < 1) (f : (α → Bool) → ℝ) :
    series p (coef p f) = f := by
  funext η
  unfold series coef
  simp only [div_eq_mul_inv, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ ω, f ω * (law p ω * (∑ S, chi p S ω * chi p S η / odds p ^ S.card)) := by
      apply sum_congr rfl
      intro ω _
      simp only [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = f η := by simp [inverse_kernel h0 hp]

theorem uniqueness (h0 : 0 < p) (hp : p < 1) (a : Finset α → ℝ) :
    coef p (series p a) = a := by
  funext S
  have hn : 0 < odds p := div_pos h0 (sub_pos.mpr hp)
  unfold series coef
  simp only [mul_sum]
  rw [sum_comm]
  have he (T : Finset α) :
      (∑ ω, law p ω * chi p S ω * (a T * chi p T ω)) =
        a T * (if S = T then odds p ^ S.card else 0) := by
    rw [← gram hp, mul_sum]
    apply sum_congr rfl
    intro ω _
    ring
  simp only [he, mul_ite, mul_zero]
  rw [sum_ite_eq, if_pos (mem_univ S), mul_div_cancel_right₀ _ (pow_ne_zero _ hn.ne')]

theorem parseval (h0 : 0 < p) (hp : p < 1) (a : Finset α → ℝ) :
    ∑ ω, law p ω * series p a ω ^ 2 = ∑ S, odds p ^ S.card * a S ^ 2 := by
  have hn : 0 < odds p := div_pos h0 (sub_pos.mpr hp)
  calc
    _ = ∑ ω, ∑ S, a S * (law p ω * chi p S ω * series p a ω) := by
      apply sum_congr rfl
      intro ω _
      rw [sq]
      conv => lhs; arg 2; arg 1; unfold series
      simp only [mul_sum, sum_mul]
      apply sum_congr rfl
      intro S _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro S _
      rw [← mul_sum]
      have e := congrFun (uniqueness h0 hp a) S
      unfold coef at e
      rw [(div_eq_iff (pow_ne_zero _ hn.ne')).mp e]
      ring
end Site

