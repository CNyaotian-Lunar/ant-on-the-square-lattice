import SegmentForce
open AntCycle Classical Finset
noncomputable section
namespace Axis
variable (q : Param) {R : ℕ} (f : Config R → ℝ) (l i : ℕ)
def stripSites (r l i : ℕ) : Finset (Offset r) :=
  univ.filter fun z => z.val.2 = 0 ∧ 0 ≤ z.val.1+i ∧ z.val.1+i ≤ l
theorem stripCard : (stripSites R l i).card ≤ l+1 := by
  rw [← card_range (l+1)]
  apply card_le_card_of_injOn (fun z : Offset R => (z.val.1+i).toNat)
  · intro x hx
    have g := (mem_filter.mp hx).2
    exact mem_range.mpr (by dsimp; omega)
  · intro x hx y hy e
    have g := (mem_filter.mp hx).2
    have h := (mem_filter.mp hy).2
    dsimp only at e
    exact Subtype.ext (Prod.ext (by omega) (by omega))
def meanAt := avg q.p (fun x => f (force (stripSites R l i) x))
theorem sameStart (hl : R ≤ l) : meanAt q f l 0 = meanAt q f R 0 := by
  have e : stripSites R l 0 = stripSites R R 0 := by
    ext z
    have t := offset_le z
    simp [stripSites]; omega
  rw [meanAt,meanAt,e]
theorem sameEnd (hl : R ≤ l) : meanAt q f l l = meanAt q f R R := by
  have e : stripSites R l l = stripSites R R R := by
    ext z
    have t := offset_le z
    simp [stripSites]; omega
  rw [meanAt,meanAt,e]
def stepRes (x : Config (R+1)) :=
  1 + (f (fun z => force (stripSites (R+1) l i) x (along true z)) -
       f (fun z => force (stripSites (R+1) l i) x (inside z)))
theorem squared (hi : i < l) (x : Config (R+1)) :
    (stepRes f l i x)^2 = planeCost f true (force (stripSites (R+1) l i) x) := by
  have h : inside (origin R) ∈ stripSites (R+1) l i := by
    simp [stripSites,inside,origin]; omega
  have g : along true (origin R) ∈ stripSites (R+1) l i := by
    simp [stripSites,along,dir,origin]; omega
  simp [stepRes,planeCost,force,h,g]
theorem stepMean : avg q.p (stepRes f l i) =
    1 + (meanAt q f l (i+1) - meanAt q f l i) := by
  have ein : Function.Injective (@inside R) := by
    intro x y h
    have e := congrArg (fun z : Offset (R+1) => z.val) h
    exact Subtype.ext e
  have eout : Function.Injective (@along R true) := by
    intro x y h
    have e := congrArg (fun z : Offset (R+1) => z.val) h
    change dir true+x.val = dir true+y.val at e
    exact Subtype.ext (add_left_cancel e)
  have e (x : Config (R+1)) :
      (fun z => force (stripSites (R+1) l i) x (inside z)) =
      force (stripSites R l i) (fun z => x (inside z)) := by
    funext z; simp [force,stripSites,inside]
  have g (x : Config (R+1)) :
      (fun z => force (stripSites (R+1) l i) x (along true z)) =
      force (stripSites R l (i+1)) (fun z => x (along true z)) := by
    funext z
    have he : along true z ∈ stripSites (R+1) l i ↔ z ∈ stripSites R l (i+1) := by
      simp [along,dir,stripSites]; omega
    simp only [force,he]
  unfold meanAt
  rw [← marginal q.p (fun x => f (force (stripSites R l (i+1)) x)) _ eout,← marginal q.p (fun x => f (force (stripSites R l i) x)) _ ein]
  simp only [avg,stepRes,e,g,mul_add,mul_one,mul_sub,sum_add_distrib,sum_sub_distrib,mass_one]
end Axis
#print axioms Axis.stepMean



#check Finset.sum_mul_sq_le_sq_mul_sq
#check Finset.sum_range_sub
#check pow_le_pow_of_le_one

