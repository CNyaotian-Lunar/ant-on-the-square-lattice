import BlendLink
namespace Ant.Kaluza
open Finset
noncomputable section
abbrev Seq := ℕ → ℝ
def times (a b : Seq) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), a i * b (n-i)
def tail (a : Seq) (n : ℕ) := a (n+1)
def scale (c : ℝ) (a : Seq) (n : ℕ) := c * a n
def euler (a : Seq) (n : ℕ) := (n : ℝ) * a n

theorem comm (a b : Seq) : times a b = times b a := by
  funext n
  unfold times
  rw [← sum_range_reflect (fun i => a i * b (n-i)) (n+1)]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [Nat.add_sub_cancel,show n-(n-i)=i by omega,mul_comm]

theorem cons (a b : Seq) : tail (times a b) = times (tail a) b + scale (a 0) (tail b) := by
  funext n
  simp only [tail,times,Pi.add_apply,scale]
  rw [sum_range_succ']
  simp

theorem leftAdd (a b c : Seq) : times (a+b) c = times a c + times b c := by
  funext n; simp only [times,Pi.add_apply,add_mul,sum_add_distrib]

theorem leftScale (x : ℝ) (a b : Seq) : times (scale x a) b = scale x (times a b) := by
  funext n; simp only [times,scale,mul_assoc,mul_sum]

theorem assoc (a b c : Seq) : times (times a b) c = times a (times b c) := by
  funext n
  induction n generalizing a with
  | zero => simp [times,mul_assoc]
  | succ n ih =>
    change tail (times (times a b) c) n = tail (times a (times b c)) n
    rw [cons,cons a b,cons a (times b c),leftAdd,leftScale]
    simp only [Pi.add_apply,ih]
    have e : times a b 0 = a 0 * b 0 := by simp [times]
    rw [e]
    have f := congrFun (cons b c) n
    simp only [Pi.add_apply,scale] at *
    change _ = _ + a 0 * tail (times b c) n
    rw [f]; ring

theorem deriv (a b : Seq) : euler (times a b) = times (euler a) b + times a (euler b) := by
  funext n
  simp only [euler,times,mul_sum,Pi.add_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  ring
#print axioms assoc
#print axioms deriv
end
end Ant.Kaluza
