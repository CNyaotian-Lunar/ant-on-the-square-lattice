import SquareCombo
open AntCycle AntTrial Classical Finset Axis Real Fuse
noncomputable section
namespace SqPath
variable {R : ℕ} (q : Param) (f : Config R → ℝ) (w : Fuse.Field) (u : Plane) (d : Bool)
def residual (x : Config (R+1)) :=
  if x (inside (origin R)) && x (along d (origin R)) then
    (Fuse.step d:ℝ) + (f (fun z => x (along d z)) - f (fun z => x (inside z))) else 0
theorem res_sq (x : Config (R+1)) : residual f d x ^2 = planeCost f d x := by
  cases d <;> simp [residual,planeCost,Fuse.step]
theorem sums (n : ℕ) (h₁ : w u = some true) (h₂ : w (u+dir d) = some true) :
    (∑ k ∈ range (n+1-Fuse.step d), band q (residual f d) w u k n) =
    aggregate q f w u d n := by
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [← deltaMean]
  have e (x : Config (R+1)) : Fuse.patch w u k n x (inside (origin R)) = true := by
    have h : Fuse.visible k n 0 := by simp [Fuse.visible]; omega
    change (if Fuse.visible k n 0 then (w (u+0)).getD _ else _) = true
    simp [h,h₁]
  have g (x : Config (R+1)) : Fuse.patch w u k n x (along d (origin R)) = true := by
    have h : Fuse.visible k n (dir d) := by cases d <;> simp [Fuse.step,Fuse.visible,dir] at hk ⊢ <;> omega
    have eq : (along d (origin R)).val = dir d := add_zero _
    simp [Fuse.patch,eq,h,h₂]
  simp only [band,residual,e,g,Bool.and_self,if_true]
  rfl
variable (S : Finset Plane) (t : Plane)
theorem edge_bound (ht : t.1 = (R:ℤ)+2) :
    avg q.p (fun x => edge q f S t x u d) ≤ ((R:ℝ)+2)*avg q.p (planeCost f d) := by
  let l := R+1-Fuse.step d
  apply le_trans _ ((combo_bound q (residual f d) u R S t (by omega) l).trans _)
  · apply avg_mono q.hp.le q.hu.le
    intro x
    unfold edge
    split
    · rename_i h
      have e : ((dir d).1:ℝ) = (Fuse.step d:ℝ) := by cases d <;> simp [Fuse.step,dir]
      have g : l+1 = R+1+1-Fuse.step d := by cases d <;> simp [l,Fuse.step]
      rw [coord,coord,Prod.fst_add,Int.cast_add,e,
        show ∀ a b c d : ℝ, a+b+c-(a+d)=b+(c-d) by intros; ring,cancel,combo,g,
        sums q f _ u d _ h.1 h.2]
      unfold l
      rw [sums q f _ u d _ h.1 h.2]
    exact sq_nonneg _
  have v : normP q (residual f d) ((R:ℤ)+1) = avg q.p (planeCost f d) := by
    have g (x y : Config (R+1)) : cut ((R:ℤ)+1) x y = x := by
      funext z
      exact if_pos (by have h := offset_le z; omega)
    have h (x : Config (R+1)) : pre q (residual f d) ((R:ℤ)+1) x = residual f d x := by
      simp only [pre,g,avg,← sum_mul,mass_one,one_mul]
    simp only [normP,h,res_sq]
  rw [← v]
  apply mul_le_mul_of_nonneg_right
  · have e : (l:ℝ) ≤ (R:ℝ)+1 := by exact_mod_cast (show l ≤ R+1 by unfold l; omega)
    linarith
  exact sum_nonneg (fun x _ => mul_nonneg (pos_mass q x).le (sq_nonneg _))
end SqPath
#print axioms SqPath.edge_bound

