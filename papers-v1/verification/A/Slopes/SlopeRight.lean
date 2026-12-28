import CoupleFinal
open AntCycle AntTrial Classical Finset Axis Real Fuse
noncomputable section
namespace Slopes
variable {R : ℕ} (q : Param) (f : Config R → ℝ)
def right (r : ℕ) (x : Config r) := ∃ b : Plane, b.1 = (r:ℤ) ∧ access (offsets r) 0 b x
def tilted (r : ℕ) (j : ℤ) (x : Config r) := ∃ a b : Plane, a.1 = 0 ∧ b.1 = (r:ℤ) ∧
  b.2-a.2 = j ∧ through a b r x
theorem tilt_bound (j : ℤ) :
    avg q.p (hit (tilted (R+1) j)) ≤ loss (R+1)*q.p^2*rho q.p f := by
  let S := offsets (R+1)
  let t : Plane := ((R:ℤ)+2,j)
  let c := (2*(((offsets (R+1)).card:ℝ)+1))^2
  have g : avg q.p (hit (tilted (R+1) j)) ≤ avg q.p (fun x : ↥S → Bool => c*bill q f S t x) := by
    apply avg_mono q.hp.le q.hu.le
    intro x
    unfold hit
    split
    · rename_i h
      obtain ⟨a,b,ha,hb,hj,g⟩ := h
      push_cast at hb
      exact winds q f a b ha hb t (by ext <;> simp [dir,t] <;> omega) x g
    · exact mul_nonneg (sq_nonneg _) (bill_nn ..)
  apply g.trans_eq
  have hh : avg q.p (fun x : ↥S → Bool => c*bill q f S t x) = c * avg q.p (bill q f S t) := by
    simp only [avg,mul_sum,mul_left_comm (mass q.p _) c]
  rw [hh,bill_avg q f S t rfl]
  unfold c S loss
  push_cast; ring
theorem right_bound :
    avg q.p (hit (right (R+1))) ≤ (4*((R:ℝ)+1)+1)*(loss (R+1)*q.p^2*rho q.p f) := by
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
end Slopes
#print axioms Slopes.right_bound
