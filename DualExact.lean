import Complement
import DensityCore
namespace Ant.Kaluza
open Finset
noncomputable section

def primal (r : ℕ → ℚ) (n : ℕ) : ℝ := 1 - ∑ i ∈ range n, (r i : ℝ)
def rationalB (r : ℕ → ℚ) (n : ℕ) : ℚ :=
  qsum (List.range (n+1)) (fun i => powerCoeff r i n)
def flip (r : ℕ → ℚ) (n : ℕ) : ℚ := rationalB r n - rationalB r (n+1)

theorem diffA (r : ℕ → ℚ) (i : ℕ) : (r i : ℝ) = primal r i - primal r (i+1) := by
  unfold primal
  rw [sum_range_succ]; ring

theorem castB (r : ℕ → ℚ) (n : ℕ) : (rationalB r n : ℝ) = geom r 1 n := by
  rw [rationalB,castSum]
  simp [geom]

theorem diffB (r : ℕ → ℚ) (i : ℕ) :
    (flip r i : ℝ) = geom r 1 i - geom r 1 (i+1) := by
  rw [flip,Rat.cast_sub,castB,castB]

theorem dualProd (r : ℕ → ℚ) : times (geom r 1) (primal r) = fun _ => 1 := by
  funext n
  simpa only [times,blend,sub_self,one_mul,zero_add] using
    bridge (by simp [primal]) (diffA r) 1 n

theorem flipGeom (r : ℕ → ℚ) : geom (flip r) 1 = primal r := by
  have eq : times (geom (flip r) 1) (geom r 1) = fun _ => 1 := by
    funext n
    simpa only [times,blend,sub_self,one_mul,zero_add] using
      bridge (geomZero r 1) (diffB r) 1 n
  have sums (n : ℕ) : (∑ i ∈ range (n+1), geom (flip r) 1 i) =
      ∑ i ∈ range (n+1), primal r i := by
    have e := assoc (geom (flip r) 1) (geom r 1) (primal r)
    rw [eq,dualProd,comm (fun _ => 1) (primal r)] at e
    simpa only [times,mul_one] using (congrFun e n).symm
  funext n
  cases n with
  | zero => simpa using sums 0
  | succ n =>
    have e := sums (n+1)
    rw [sum_range_succ, sum_range_succ (primal r) (n+1),sums n] at e
    exact add_left_cancel e

theorem paperDual (p : ℚ) (hp : 0 < p) (n : ℕ) :
    1 - BV.density n (p : ℝ) = logD (flip (renewal p)) (n+1) := by
  rw [BV.densityRat n p hp,actual]
  have e := complement (by simp [primal]) (diffA (renewal p)) (diffB _) rfl (flipGeom _) n
  linarith 
theorem involution (r : ℕ → ℚ) : flip (flip r) = r := by
  funext n
  apply Rat.cast_injective (α := ℝ)
  rw [diffB,flipGeom,← diffA]
#print axioms involution
#print axioms paperDual
end
end Ant.Kaluza
