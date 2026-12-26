import OperatorSeq
import DualExact
namespace Ant.Kaluza
open Finset Ant.Compression
noncomputable section
variable {V : Type} (B : V → V → ℝ) (P Q : V → V) (h : V) (r : ℕ → ℚ)

theorem duhamel
    (update : ∀ x y, B x (Q y) = B (P x) y + B x h * B h y)
    (sym : ∀ x y, B x y = B y x)
    (mom : ∀ i, (r i : ℝ) = momentsOf B P h i) (n : ℕ) :
    geom r 1 (n+1) = momentsOf B Q h n := by
  have unfoldAt (n j : ℕ) :
      B (powApply P h j) (powApply Q h n) =
      (r (j+n) : ℝ) + ∑ i ∈ range n, (r (j+i) : ℝ) * momentsOf B Q h (n-1-i) := by
    induction n generalizing j with
    | zero =>
      simp only [sum_range_zero,add_zero,powApply,mom]
      exact sym _ _
    | succ n ih =>
      rw [show powApply Q h (n+1) = Q (powApply Q h n) from rfl,update, sum_range_succ']
      change B (powApply P h (j+1)) (powApply Q h n) + _ = _
      rw [ih (j+1),sym _ h,← show (r j : ℝ) = B h (powApply P h j) from mom j]
      have eq : (∑ i ∈ range n, (r (j+1+i) : ℝ) * momentsOf B Q h (n-1-i)) =
          ∑ i ∈ range n, (r (j+(i+1)) : ℝ) * momentsOf B Q h (n+1-1-(i+1)) := by
        refine sum_congr rfl (fun i _ => ?_)
        rw [show j+1+i = j+(i+1) by omega, show n-1-i = n+1-1-(i+1) by omega]
      rw [eq,show j+1+n=j+(n+1) by omega]
      simp only [Nat.add_zero,Nat.sub_zero,Nat.add_sub_cancel,momentsOf,add_assoc]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have q := unfoldAt n 0
    simp only [Nat.zero_add,powApply] at q
    rw [geomStep, sum_range_succ, Nat.sub_self,geomZero,one_mul,mul_one,add_comm]
    change _ = B h (powApply Q h n)
    rw [q]
    congr 1
    apply sum_congr rfl
    intro i hi
    have e := mem_range.mp hi
    rw [one_mul,show n-i = (n-1-i)+1 by omega,ih _ (by omega)]

theorem dualMoments
    (update : ∀ x y, B x (Q y) = B (P x) y + B x h * B h y)
    (sym : ∀ x y, B x y = B y x)
    (mom : ∀ i, (r i : ℝ) = momentsOf B P h i)
    (p : 0 ≤ B h (P h)) (q : PositiveStep B Q) : Moments (geom r 1) := by
  have b : B h h * B h h ≤ B h (Q h) := by
    rw [update,sym (P h) h]
    exact le_add_of_nonneg_left p
  have le : B h h ≤ 1 := by
    have t := b.trans (q.le h)
    by_contra hn
    have l : 1 < B h h := lt_of_not_ge hn
    exact (not_lt_of_ge t) (by simpa using mul_lt_mul_of_pos_right l (lt_trans zero_lt_one l))
  exact (opMoments B Q q h).shift (duhamel B P Q h r update sym mom)
    (geomZero r 1) le b

theorem primalMoments {W : Type} (C : W → W → ℝ) (T : W → W) (u : W)
    (norm : C u u = 1) (q : PositiveStep C T)
    (link : ∀ i, (r i : ℝ) = momentsOf C T u i - momentsOf C T u (i+1)) :
    Moments (primal r) := by
  have e : primal r = momentsOf C T u := by
    funext n
    induction n with
    | zero => simpa [primal,momentsOf,powApply] using norm.symm
    | succ n ih => linarith [diffA r n,link n]
  rw [e]
  exact opMoments C T q u
#print axioms dualMoments
#print axioms primalMoments
#print axioms duhamel
end
end Ant.Kaluza
