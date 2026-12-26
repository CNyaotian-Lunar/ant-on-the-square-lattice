import StopCover
namespace Ant.Site
open Finset
noncomputable section
def reflectX (n : ℕ) (i : Point) : Point := (32*(n:ℤ)-i.1,i.2)
def wide (n : ℕ) := offBox (2*n) (28*n) (17*n)
def sendUp (n : ℕ) (z : Point) : Point := (z.2+7*(n:ℤ),z.1)
theorem refInj (n : ℕ) : Function.Injective (reflectX n) := by
  intro i j e; simpa [reflectX,Prod.ext_iff] using e
theorem refLink (n : ℕ) {b : Bool} (i j : Point) (a : link b i j) :
    link b (reflectX n i) (reflectX n j) := by
  cases b <;> simp [reflectX,link,adj,near] at * <;> omega
theorem refWide (n : ℕ) (i : Point) (a : i ∈ wide n) : reflectX n i ∈ wide n := by
  simp only [wide,offBox,mem_product,mem_Icc,reflectX] at *; omega
theorem refTwice (n : ℕ) (i : Point) : reflectX n (reflectX n i) = i := by simp [reflectX]
theorem refArm {n : ℕ} {b : Bool} {ω : Env} {u v : Point}
    (h : trail b (mask (wide n) b ω) u v) :
    trail b (mask (wide n) b (ω ∘ reflectX n)) (reflectX n u) (reflectX n v) := by
  have e : ((ω ∘ reflectX n) ∘ reflectX n) = ω := by funext i; simp [refTwice]
  exact trailMap (refLink n) (refWide n) (by rw [e]; exact h)
def upright (n : ℕ) (b : Bool) (ω : Env) :=
  ∃ u v : Point, u.2 = 0 ∧ v.2 = (17:ℤ)*n ∧ trail b (mask (wide n) b ω) u v
theorem uprightBound (p : unitInterval) (n : ℕ) (b : Bool) :
    prob p (axisCross b (17*n) (18*n)) ≤ prob p (upright n b) := by
  have inj : Function.Injective (sendUp n) := by
    intro i j e; simpa [sendUp,Prod.ext_iff,and_comm] using e
  apply mapBound (axisLocal _ _ _) inj
  rintro ω ⟨i,j,a,c,t⟩
  refine ⟨sendUp n i,sendUp n j,a,by simpa [sendUp] using c,trailMap ?_ ?_ t⟩
  · intro u v h; simpa [sendUp,link,near,adj,and_comm,add_comm] using h
  · intro z m
    simp only [axisBox,wide,offBox,mem_product,mem_Icc,sendUp] at m ⊢
    omega
#print axioms uprightBound
end
end Ant.Site
