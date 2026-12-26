import Kaluza
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Ant.Kaluza
noncomputable section
open Finset

def blend (a : ℕ → ℝ) (t : ℝ) (n : ℕ) := 1-t+t*a n

theorem convex {a : ℕ → ℝ} (pos : ∀ i, 0 ≤ a i) (dec : Antitone a) (h : Ratio a)
    (i j : ℕ) (l : i ≤ j) : a (i+1) + a j ≤ a i + a (j+1) := by
  have p := pos j
  rcases p.eq_or_lt with e|e
  · linarith [dec (Nat.le_succ i),pos (j+1)]
  · apply le_of_mul_le_mul_right _ e
    have g := mul_nonneg (sub_nonneg.mpr (dec l)) (sub_nonneg.mpr (dec (Nat.le_succ j)))
    linarith [h i j l]

theorem ratioBlend {a : ℕ → ℝ} (pos : ∀ i, 0 ≤ a i) (dec : Antitone a)
    (h : Ratio a) {t : ℝ} (p : 0 ≤ t) (q : t ≤ 1) : Ratio (blend a t) := by
  intro i j l
  have g := mul_nonneg (mul_nonneg (sub_nonneg.mpr q) p)
    (sub_nonneg.mpr (convex pos dec h i j l))
  have f := mul_nonneg (mul_nonneg p p) (sub_nonneg.mpr (h i j l))
  unfold blend
  linarith

theorem positiveInverse {a u : ℕ → ℝ} (norm : a 0 = 1) (dec : Antitone a)
    (conv : ∀ n, (∑ i ∈ range (n+1), u i * a (n-i)) = 1) :
    ∀ n, 0 ≤ u n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have g := conv n
    rw [sum_range_succ,Nat.sub_self,norm,mul_one] at g
    cases n with
    | zero => simp only [sum_range_zero,zero_add] at g; rw [g]; exact zero_le_one
    | succ n =>
      have e : (∑ i ∈ range (n+1), u i * a (n+1-i)) ≤ ∑ i ∈ range (n+1), u i * a (n-i) := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (dec (by omega)) (ih i (mem_range.mp hi))
      rw [conv n] at e
      linarith

theorem blendRule {a u : ℕ → ℝ} (norm : a 0 = 1) (pos : ∀ i, 0 ≤ a i)
    (dec : Antitone a) (h : Ratio a) {t : ℝ} (p : 0 ≤ t) (q : t < 1)
    (conv : ∀ n, (∑ i ∈ range (n+1), u i * blend a t (n-i)) = 1) :
    ∀ n, 0 ≤ u (n+1) ∧ u (n+1) ≤ u n := by
  have h0 : blend a t 0 = 1 := by simp [blend,norm]
  have hp (i : ℕ) : 0 < blend a t i := add_pos_of_pos_of_nonneg
    (sub_pos.mpr q) (mul_nonneg p (pos _))
  have hd : Antitone (blend a t) :=
    fun _ _ e => add_le_add_left (mul_le_mul_of_nonneg_left (dec e) p) _
  have u0 := conv 0
  simp [h0] at u0
  exact fun i => ⟨positiveInverse h0 hd conv _,decreasing h0 hp
    (ratioBlend pos dec h p q.le) u0 conv i⟩
#print axioms blendRule
end
end Ant.Kaluza
