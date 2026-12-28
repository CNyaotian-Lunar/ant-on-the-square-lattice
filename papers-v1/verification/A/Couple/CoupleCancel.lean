import SegmentSparse
open AntCycle AntTrial Classical Finset
noncomputable section
namespace Fuse
open Axis
variable {R : ℕ} (q : Param) (f : Config R → ℝ) (w : Plane → Option Bool) (u : Plane)
def visible (k n : ℕ) (z : Plane) := 0 ≤ z.1+k ∧ z.1+k ≤ n
def patch {r : ℕ} (k n : ℕ) (x : Config r) : Config r := fun z =>
  if visible k n z.val then (w (u+z.val)).getD (x z) else x z
def v (k n : ℕ) := avg q.p (fun x => f (patch w u k n x))
def bundle (n : ℕ) := ∑ k ∈ range (n+1), v q f w u k n
def phi := bundle q f w u (R+1) - bundle q f w u R
def step (d : Bool) : ℕ := if d then 1 else 0
def diff (d : Bool) (k n : ℕ) :=
  (step d:ℝ) + (v q f w (u+dir d) (k+step d) n - v q f w u k n)
def aggregate (d : Bool) (n : ℕ) :=
  ∑ k ∈ range (n+1-step d), diff q f w u d k n
theorem left : v q f w u 0 (R+1) = v q f w u 0 R := by
  have e (z : Offset R) : visible 0 (R+1) z.val ↔ visible 0 R z.val := by
    have h := offset_le z
    unfold visible; omega
  unfold v patch
  simp only [e]
theorem right : v q f w u (R+1) (R+1) = v q f w u R R := by
  have e (z : Offset R) : visible (R+1) (R+1) z.val ↔ visible R R z.val := by
    have h := offset_le z
    unfold visible; omega
  unfold v patch
  simp only [e]
theorem horiz (n : ℕ) : aggregate q f w u true n = n +
    (bundle q f w (u+dir true) n - v q f w (u+dir true) 0 n) -
    (bundle q f w u n - v q f w u n n) := by
  have e := sum_range_succ' (fun k => v q f w (u+dir true) k n) n
  simp only [aggregate,diff,step,ite_true,Nat.add_sub_cancel,Nat.cast_one,sum_add_distrib,
    sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,bundle,e,
    sum_range_succ (fun k => v q f w u k n)]
  ring_nf
theorem cancel (d : Bool) :
    (step d:ℝ) + (phi q f w (u+dir d) - phi q f w u) =
    aggregate q f w u d (R+1) - aggregate q f w u d R := by
  cases d
  · simp only [step,Bool.false_eq_true,ite_false,Nat.cast_zero,zero_add,phi,aggregate,diff,
      Nat.sub_zero,sum_sub_distrib,bundle]
    ring_nf
  · rw [horiz,horiz,left,right,phi,phi]
    simp only [step,ite_true,Nat.cast_add,Nat.cast_one]
    ring_nf
theorem phi_period (t : Plane) (h : ∀ a, w (a+t) = w a) :
    phi q f w (u+t) = phi q f w u := by
  have e (z : Plane) : w (u+t+z) = w (u+z) := by rw [add_right_comm,h]
  unfold phi bundle v patch
  simp only [e]
end Fuse
#print axioms Fuse.cancel


