import SlopeRight
open AntCycle AntTrial Classical Finset Axis Real Fuse
noncomputable section
namespace Slopes
variable {R : ℕ} (q : Param) (f : Config R → ℝ)
def face (r : ℕ) (g : Plane → Plane) (x : Config r) :=
  ∃ b : Plane, (g b).1 = (r:ℤ) ∧ access (offsets r) 0 b x
theorem rotate (r : ℕ) (g : Plane → Plane) (h : Function.Injective g)
    (e : ∀ x y, Near x y → Near (g x) (g y)) (h0 : g 0 = 0)
    (hs : ∀ z, spanBox (g z) = spanBox z) :
    avg q.p (hit (face r g)) ≤ avg q.p (hit (right r)) := by
  let j : Offset r → Offset r := fun i => ⟨g i,in_box.mpr ((hs i).trans_le (in_box.mp i.property))⟩
  have hj : Function.Injective j := by
    intro i k eq
    have t := congrArg Subtype.val eq
    exact Subtype.ext (h t)
  rw [← marginal q.p (hit (face r g)) j hj]
  apply avg_mono q.hp.le q.hu.le
  intro x
  apply hitLe
  rintro ⟨b,hb,c⟩
  have t := Conn.map (Q:=live (offsets r) x) c g e (by
    rintro z ⟨hz,k⟩; exact ⟨(j ⟨z,hz⟩).property,k⟩)
  rw [h0] at t
  exact ⟨g b,hb,t⟩
def rot (i : Bool × Bool) (z : Plane) :=
  let y := if i.1 then z else z.swap
  if i.2 then y else -y
theorem arm_four (r : ℕ) : arm q r ≤ 4*avg q.p (hit (right r)) := by
  have g (x : Config r) (h : ray (offsets r) 0 r x) :
      ∃ i ∈ (univ : Finset (Bool × Bool)), face r (rot i) x := by
    obtain ⟨z,hz,t⟩ := h
    have hh : spanBox z = r := by simpa using hz
    unfold spanBox at hh
    by_cases e : z.1.natAbs = r
    · exact ⟨(true,decide (0 ≤ z.1)),mem_univ _,z,by simp [rot]; split <;> (try simp) <;> omega,t⟩
    exact ⟨(false,decide (0 ≤ z.2)),mem_univ _,z,by simp [rot]; split <;> (try simp) <;> omega,t⟩
  have a (i : Bool × Bool) (_ : i ∈ (univ : Finset (Bool × Bool))) :
      avg q.p (hit (face r (rot i))) ≤ avg q.p (hit (right r)) := by
    apply rotate
    · rintro x y h
      rcases i with ⟨_|_,_|_⟩ <;> simpa [rot] using h
    · intro x y e
      rcases i with ⟨_|_,_|_⟩ <;> simp [rot,Near] at * <;> omega
    · rcases i with ⟨_|_,_|_⟩ <;> simp [rot]
    · intro z
      rcases i with ⟨_|_,_|_⟩ <;> simp [rot,spanBox,max_comm]
  apply (unionLe q _ univ _ (fun i => face r (rot i)) g).trans
  exact (sum_le_sum a).trans_eq (by simp [nsmul_eq_mul])
end Slopes
#print axioms Slopes.arm_four



