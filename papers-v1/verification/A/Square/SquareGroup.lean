import SquareEdge
open AntCycle AntTrial Classical Finset Axis Real Fuse Slopes
noncomputable section
namespace SqPath
variable {R : ℕ} (q : Param) (f : Config R → ℝ)
def factor (r : ℕ) := 16*((offsets r).card:ℝ)*((r:ℝ)+1)
theorem total_bound (S : Finset Plane) (t : Plane) (ht : t.1 = (R:ℤ)+2) :
    avg q.p (fun x => ∑ u ∈ S, ∑ d : Bool, edge q f S t x u d) ≤
    S.card * (((R:ℝ)+2)*q.p^2*rho q.p f) := by
  have hp := q.hp
  rw [avgSum]
  apply le_trans _ (show ∑ _u ∈ S, ((R:ℝ)+2)*q.p^2*rho q.p f = _ by rw [sum_const,nsmul_eq_mul]).le
  apply sum_le_sum
  intro u _
  rw [avgSum,rho,mul_sum]
  apply sum_le_sum
  intro d _
  apply (edge_bound q f u d S t ht).trans_eq
  rw [conditional,open_mass]
  field_simp
theorem tilt_bound (j : ℤ) :
    avg q.p (hit (tilted (R+1) j)) ≤ factor (R+1)*q.p^2*rho q.p f := by
  let S := offsets (R+1)
  let t : Plane := ((R:ℤ)+2,j)

  let B := fun x => ∑ u ∈ S, ∑ d : Bool, edge q f S t x u d
  have g : avg q.p (hit (tilted (R+1) j)) ≤ avg q.p (fun x => 16*B x) := by
    apply avg_mono q.hp.le q.hu.le
    intro x
    unfold hit
    split
    · rename_i h
      obtain ⟨a,b,ha,hb,hj,g⟩ := h
      push_cast at hb
      exact SqPath.winds q f a b ha hb t (by ext <;> simp [dir,t] <;> omega) x g
    · exact mul_nonneg (by norm_num) (sum_nonneg fun u _ => sum_nonneg fun d _ => edge_nn q f S t x u d)
  have hh : avg q.p (fun x => 16*B x) = 16 * avg q.p B := by
    simp only [avg,mul_sum,mul_left_comm (mass q.p _) 16]
  rw [hh] at g
  apply (g.trans (mul_le_mul_of_nonneg_left (total_bound q f S t rfl) (by norm_num))).trans_eq
  unfold S factor
  push_cast; ring
theorem right_bound :
    avg q.p (hit (right (R+1))) ≤ (4*((R:ℝ)+1)+1)*(factor (R+1)*q.p^2*rho q.p f) := by
  let s := Icc (-2*((R:ℤ)+1)) (2*((R:ℤ)+1))
  have g (x : Config (R+1)) (h : right (R+1) x) : ∃ j ∈ s, tilted (R+1) j x := by
    obtain ⟨b,hb,h⟩ := h
    obtain ⟨a,ha,e,t⟩ := Fuse.last x h (by simp) (by omega)
    have u := in_box.mp ha
    have v := in_box.mp (Conn.rev h).start.choose
    unfold spanBox at u v
    exact ⟨b.2-a.2,mem_Icc.mpr (by omega),a,b,e,hb,rfl,t⟩
  apply (unionLe q _ s _ _ g).trans
  apply (sum_le_sum (s:=s) (fun j _ => tilt_bound q f j)).trans_eq
  have hc : s.card = 4*(R+1)+1 := by unfold s; rw [Int.card_Icc]; omega
  rw [sum_const,nsmul_eq_mul,hc]; push_cast; rfl
end SqPath
#print axioms SqPath.right_bound

