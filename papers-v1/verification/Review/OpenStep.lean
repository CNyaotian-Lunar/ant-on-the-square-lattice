import Basis
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
open Finset Site
namespace OpenStep
variable {α : Type*} [DecidableEq α] [Fintype α] {a b : ℝ}

def rate (a b : ℝ) := (b-a)/(1-a)
def K (a b : ℝ) (f : (α → Bool) → ℝ) (x : α → Bool) :=
  ∑ y, law (rate a b) y * f (fun i => x i || y i)

lemma bit (hab : a < b) (hb : b < 1) (x : Bool) :
    ∑ y, mass (rate a b) y * xi b (x || y) = xi a x := by
  have ha := hab.trans hb
  have na := (sub_pos.mpr ha).ne'
  have nb := (sub_pos.mpr hb).ne'
  rw [two]
  cases x <;> simp [mass,xi,rate] <;> field_simp <;> ring

lemma kernel (hab : a < b) (hb : b < 1) (S : Finset α) (x : α → Bool) :
    K a b (chi b S) x = chi a S x := by
  let g := fun (i : α) (y : Bool) =>
    mass (rate a b) y * (if i ∈ S then xi b (x i || y) else 1)
  calc
    _ = ∏ i, ∑ y, g i y := by
      rw [Fintype.prod_sum]
      simp only [K,law,chi_univ,g,prod_mul_distrib]
    _ = _ := by
      rw [chi_univ]
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simpa [g,hi] using bit hab hb (x i)
      · rw [two]; simp [g,hi,mass]

theorem transport (hab : a < b) (hb : b < 1) (A : Finset α → ℝ) :
    K a b (series b A) = series a A := by
  funext x
  unfold K series
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← kernel hab hb S x]
  unfold K
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

theorem normal (ha : 0 ≤ a) (hab : a < b) (hb : b < 1)
    (f : (α → Bool) → ℝ) :
    K a b f = series a (coef b f) := by
  rw [← transport hab hb, inversion (ha.trans_lt hab) hb]

lemma push (ha : 0 ≤ a) (hab : a < b) (hb : b < 1)
    (f : (α → Bool) → ℝ) :
    ∑ x, law a x * K a b f x = ∑ y, law b y * f y := by
  have h (p : ℝ) (hp : p < 1) (A : Finset α → ℝ) :
      ∑ x, law p x * series p A x = A ∅ := by
    unfold series
    simp only [mul_sum]
    rw [sum_comm]
    have eq (S : Finset α) : (∑ x, law p x * (A S * chi p S x)) =
        A S * (if (∅ : Finset α) = S then odds p ^ (∅ : Finset α).card else 0) := by
      rw [← gram hp, mul_sum]
      apply sum_congr rfl
      intro x _
      simp [chi,mul_left_comm]
    simp only [eq, mul_ite,mul_zero,card_empty,pow_zero,mul_one]
    simp
  rw [normal ha hab hb, h a (hab.trans hb)]
  simpa only [inversion (ha.trans_lt hab) hb] using (h b hb (coef b f)).symm

omit [DecidableEq α] in
lemma law_nn (ha : 0 ≤ a) (hu : a < 1) (x : α → Bool) : 0 ≤ law a x := by
  apply prod_nonneg
  intro i _
  unfold mass
  split
  · exact ha
  · exact (sub_pos.mpr hu).le

lemma rangeK (hab : a < b) (hb : b < 1)
    (Y : (α → Bool) → ℝ) (hy : ∀ x, Y x ∈ Set.Icc (0:ℝ) 1)
    (x : α → Bool) : K a b Y x ∈ Set.Icc (0:ℝ) 1 := by
  have h := sub_pos.mpr (hab.trans hb)
  have h0 : 0 ≤ rate a b := (div_pos (sub_pos.mpr hab) h).le
  have h1 : rate a b < 1 := (div_lt_one h).mpr (sub_lt_sub_right hb a)
  constructor
  · exact sum_nonneg fun y _ => mul_nonneg (law_nn h0 h1 y) (hy _).1
  · exact le_trans (sum_le_sum fun y _ =>
      mul_le_of_le_one_right (law_nn h0 h1 y) (hy _).2) (law_sum (α := α) _).le

#print axioms transport
#print axioms normal
#print axioms push
#print axioms rangeK
end OpenStep


