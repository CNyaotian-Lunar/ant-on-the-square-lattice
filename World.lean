import Lattice
namespace Ant.Site
open Direction

def worldSum (ω : Env) : ℕ → Point → ℤ
| 0, x => x.1 * x.1
| n+1, x => 4 * worldSum ω n x +
  worldSum ω n (nextSite ω x east) +
  worldSum ω n (nextSite ω x west) +
  worldSum ω n (nextSite ω x north) +
  worldSum ω n (nextSite ω x south)

theorem coord (ω : Env) (x : Point) (d : Direction) :
    (nextSite ω x d).1 = x.1 + (step d).1 * gate d (relative ω x) := by
  have e : relative ω x origin = ω x := by simp [relative,origin]
  rw [gate,e,show relative ω x (step d) = ω (offset x d) from rfl,nextSite]
  split <;> simp [offset]

theorem identify (ω : Env) (n : ℕ) (x : Point) :
    worldSum ω n x = Ant.paths n x.1 (relative ω x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [worldSum,Ant.paths,ih,ih,ih,ih,ih]
    simp only [localStep,coord,step,one_mul,neg_one_mul,zero_mul,add_zero,sub_eq_add_neg]

theorem worldMSD (p : ℚ) (n : ℕ) :
    msd p n = expect p (fun ω => worldSum ω n origin) / 8^n := by
  have h : (fun ω => worldSum ω n origin) = Ant.paths n 0 := by
    funext ω
    rw [identify,show relative ω origin = ω from by funext y; simp [relative,origin]]
    rfl
  rw [h,pathMSD]
#print axioms worldMSD
end Ant.Site
