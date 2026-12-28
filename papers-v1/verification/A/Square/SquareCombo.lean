import SquareTower
open AntCycle AntTrial Classical Finset Axis Real Fuse
noncomputable section
namespace SqPath
variable {r : ℕ} (q : Param) (F : Config r → ℝ) (u : Plane) (n : ℕ)
    (S : Finset Plane) (t : Plane)
def combo (l : ℕ) (x : ↥S → Bool) :=
  (∑ k ∈ range (l+1), band q F (Fuse.world S t x) u k (n+1)) -
    ∑ k ∈ range l, band q F (Fuse.world S t x) u k n
theorem telesc (ht : (n:ℤ)+1 < t.1) (l : ℕ) :
    (∑ k ∈ range l, avg q.p (fun x => (changeB q F u k n S t x)^2)) +
    normP q F ((n:ℤ)+1-l) ≤ normP q F ((n:ℤ)+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    push_cast
    rw [show (n:ℤ)+1-(l+1) = (n:ℤ)-l by ring]
    linarith only [ih,difference q F u l n S t ht]
theorem combo_bound (ht : (n:ℤ)+1 < t.1) (l : ℕ) :
    avg q.p (fun x => (combo q F u n S t l x)^2) ≤ ((l:ℝ)+1)*normP q F ((n:ℤ)+1) := by
  let B := fun x => band q F (Fuse.world S t x) u l (n+1)
  let D := fun k x => if k = l then B x else changeB q F u k n S t x
  have e (x : ↥S → Bool) : combo q F u n S t l x = ∑ k ∈ range (l+1), D k x := by
    rw [combo,sum_range_succ,sum_range_succ]
    have h : ∑ k ∈ range l, D k x = ∑ k ∈ range l, changeB q F u k n S t x :=
      sum_congr rfl (fun k hk => if_neg (mem_range.mp hk).ne)
    rw [h]
    simp only [changeB,sum_sub_distrib,D,if_true,B]
    ring
  have a := avg_mono q.hp.le q.hu.le (fun x : ↥S → Bool => cs (range (l+1)) (fun k => D k x))
  simp_rw [e]
  apply a.trans
  rw [card_range]
  push_cast
  have fac (g : (↥S → Bool) → ℝ) : avg q.p (fun x => ((l:ℝ)+1)*g x) = ((l:ℝ)+1)*avg q.p g := by
    simp only [avg,mul_sum,mul_left_comm (mass q.p _) ((l:ℝ)+1)]
  rw [fac,avgSum,sum_range_succ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (telesc q F u n S t ht l)
  apply add_le_add
  · apply sum_le_sum
    intro k hk
    simp only [D,if_neg (mem_range.mp hk).ne,le_refl]
  simp only [D,if_true,B]
  have g := contraction q (pre q F (((n+1:ℕ):ℤ)-l)) u l (n+1) S t (by omega)
  simp_rw [tower q F _ u l (n+1) (n+1) le_rfl] at g
  push_cast at g
  exact g
end SqPath
#print axioms SqPath.combo_bound
