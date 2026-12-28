import CoupleCancel
open AntCycle AntTrial Classical Finset Axis
noncomputable section
namespace Fuse
abbrev Field := Plane → Option Bool
variable {R : ℕ} (q : Param) (f : Config R → ℝ) (w : Field) (u : Plane) (d : Bool) (k n : ℕ)
def delta (x : Config (R+1)) :=
  (step d:ℝ) + (f (fun z => patch w u k n x (along d z)) -
    f (fun z => patch w u k n x (inside z)))
theorem deltaMean : avg q.p (delta f w u d k n) = diff q f w u d k n := by
  have ein : Function.Injective (@inside R) := by
    intro x y h
    have e := congrArg (fun z : Offset (R+1) => z.val) h
    exact Subtype.ext e
  have eout : Function.Injective (@along R d) := by
    intro x y h
    have e := congrArg (fun z : Offset (R+1) => z.val) h
    change dir d+x.val = dir d+y.val at e
    exact Subtype.ext (add_left_cancel e)
  have g (x : Config (R+1)) :
      (fun z => patch w u k n x (along d z)) =
      patch w (u+dir d) (k+step d) n (fun z => x (along d z)) := by
    funext z
    have he : visible k n (along d z).val ↔ visible (k+step d) n z.val := by
      cases d <;> simp [visible,step,along,dir]; omega
    have h : u+(along d z).val = u+dir d+z.val := (add_assoc _ _ _).symm
    simp only [patch,he,h]
  unfold diff v
  rw [← marginal q.p (fun x => f (patch w (u+dir d) (k+step d) n x)) _ eout,
      ← marginal q.p (fun x => f (patch w u k n x)) _ ein]
  simp only [avg,delta,g,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,mass_one,one_mul]
  rfl
def charge := avg q.p (fun x => planeCost f d (patch w u k n x))
theorem charge_nn : 0 ≤ charge q f w u d k n := by
  apply sum_nonneg
  intro x _
  apply mul_nonneg (pos_mass q x).le
  unfold planeCost
  split <;> positivity
theorem diff_sq (h₁ : w u = some true) (h₂ : w (u+dir d) = some true) (hk : k+step d ≤ n) :
    (diff q f w u d k n)^2 ≤ charge q f w u d k n := by
  rw [← deltaMean]
  apply (jensen q _).trans
  apply avg_mono q.hp.le q.hu.le
  intro x
  have e : patch w u k n x (inside (origin R)) = true := by
    have h : visible k n 0 := by simp [visible]; omega
    change (if visible k n 0 then (w (u+0)).getD _ else _) = true
    simp [h,h₁]
  have g : patch w u k n x (along d (origin R)) = true := by
    have h : visible k n (dir d) := by cases d <;> simp [step,visible,dir] at hk ⊢ <;> omega
    have eq : (along d (origin R)).val = dir d := add_zero _
    simp [patch,eq,h,h₂]
  rw [planeCost,e,g]
  cases d <;> simp [delta,step]
end Fuse
#print axioms Fuse.diff_sq

