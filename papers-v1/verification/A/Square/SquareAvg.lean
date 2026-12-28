import SquareWind
open AntCycle AntTrial Classical Finset Axis Real Fuse
noncomputable section
namespace SqPath
variable {r : ℕ} (q : Param) (F : Config r → ℝ) (m : ℤ)
def cut (x y : Config r) : Config r := fun z => if z.val.1 ≤ m then x z else y z
def pre (x : Config r) := avg q.p (fun y => F (cut m x y))
def normP := avg q.p (fun x => (pre q F m x)^2)
theorem cut_avg :
    avg q.p (pre q F m) = avg q.p F := by
  let i : Offset r → Offset r ⊕ Offset r := fun z => if z.val.1 ≤ m then Sum.inl z else Sum.inr z
  have hi : Function.Injective i := by
    intro a b e
    unfold i at e
    split_ifs at e <;> simp_all
  have h (x y : Config r) : cut m x y = fun z => Sum.elim x y (i z) := by
    funext z
    unfold cut i
    split <;> rfl
  unfold pre
  simp only [h]
  exact (doubleAvg q (fun z : Offset r ⊕ Offset r → Bool => F (fun j => z (i j)))).trans
    (marginal q.p F _ hi)
theorem pair (n : ℤ) (h : m ≤ n) :
    avg q.p (fun x => pre q F n x * pre q F m x) = normP q F m := by
  have aux (k : ℤ) (hk : m ≤ k) :
      avg q.p (fun x => pre q F k x * pre q F m x) =
      avg q.p (fun x => F x * pre q F m x) := by
    rw [← cut_avg q (fun x => F x * pre q F m x) k]
    have e (x y z : Config r) : cut m (cut k x y) z = cut m x z := by
      funext i
      unfold cut
      split_ifs <;> first | rfl | omega
    simp only [pre,e,avg,mul_assoc,sum_mul]
  rw [aux n h,← aux m le_rfl]
  simp only [normP,sq]
theorem gap (n : ℤ) (h : m ≤ n) :
    avg q.p (fun x => (pre q F n x - pre q F m x)^2) = normP q F n - normP q F m := by
  have k := pair q F m n h
  unfold normP at *
  unfold avg at *
  simp only [sub_sq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    show ∀ a b c : ℝ, a*(2*b*c) = 2*(a*(b*c)) by intros; ring,← mul_sum]
  linarith only [k]
end SqPath
#print axioms SqPath.gap

