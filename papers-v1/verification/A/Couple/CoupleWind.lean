import CoupleWalk
open AntCycle AntTrial Classical Finset Axis Real
noncomputable section
namespace Fuse
variable {R : ℕ} (q : Param) (f : Config R → ℝ) (a b : Plane)
def through (r : ℕ) (x : Config r) :=
  Conn (fun z => live (offsets r) x z ∧ 0 ≤ z.1) a b
theorem winds (ha : a.1 = 0) (hb : b.1 = (R:ℤ)+1)
    (t : Plane) (he : b+dir true = a+t) (x : Config (R+1)) (h : through a b (R+1) x) :
    1 ≤ (2*(((offsets (R+1)).card:ℝ)+1))^2 * bill q f (offsets (R+1)) t x := by
  let S := offsets (R+1)
  have ht : t.1 = (R:ℤ)+2 := by
    have g := congrArg Prod.fst he
    simp only [dir,ite_true,Prod.fst_add] at g; omega
  have liveW (z : Plane) (hz : live S x z ∧ 0 ≤ z.1) :
      z ∈ S ∧ world S t x z = some true := by
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hz
    have k := offset_le (R:=R+1) ⟨z,h₁⟩
    have h₄ : z.1 < t.1 := by dsimp only at k; omega
    exact ⟨h₁,by simp [world,wrap_id t z h₃ h₄,h₁,h₂]⟩
  have c := Conn.simple h
  have path := walk_bound q f S t x c liveW S (fun z hz => (liveW z hz).1)
  have h₁ := liveW _ (Conn.start h)
  have h₂ := liveW _ (Conn.start (Conn.rev h))
  have e := edge_abs q f S t x b h₂.1 true h₂.2
    (by rw [he,world_per S t x (by omega)]; exact h₁.2)
  rw [he] at e
  rw [abs_sub_comm] at path
  have g := (abs_sub_le _ (coord q f S t x b) _).trans (add_le_add e path)
  have shift : coord q f S t x (a+t) - coord q f S t x a = (R:ℝ)+2 := by
    rw [coord,coord,phi_period q f _ _ _ (world_per S t x (by omega)),Prod.fst_add,ht]
    push_cast; ring
  rw [shift,abs_of_nonneg (by positivity)] at g
  have g' : 1 ≤ 2*((S.card:ℝ)+1)*sqrt (bill q f S t x) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (R:ℝ)+2)
    unfold unit at g
    linarith only [g]
  have v := pow_le_pow_left₀ zero_le_one g' 2
  rw [one_pow,mul_pow,sq_sqrt (bill_nn ..)] at v
  exact v
def loss (r : ℕ) := (2*(((offsets r).card:ℝ)+1))^2 * (2*((offsets r).card:ℝ)*((r:ℝ)+1))
theorem through_le (ha : a.1 = 0) (hb : b.1 = (R:ℤ)+1) :
    avg q.p (hit (through a b (R+1))) ≤ loss (R+1)*q.p^2*rho q.p f := by
  let S := offsets (R+1)
  let t := b+dir true-a
  have ht : t.1 = (R:ℤ)+2 := by simp only [t,dir,ite_true,Prod.fst_add,Prod.fst_sub]; omega
  let c := (2*((S.card:ℝ)+1))^2
  have g : avg q.p (hit (through a b (R+1))) ≤ avg q.p (fun x : ↥S → Bool => c*bill q f S t x) := by
    apply avg_mono q.hp.le q.hu.le
    intro x
    unfold hit
    split
    · exact winds q f a b ha hb t (by unfold t; abel) x (by assumption)
    · exact mul_nonneg (sq_nonneg _) (bill_nn ..)
  apply g.trans_eq
  have hh : avg q.p (fun x : ↥S → Bool => c*bill q f S t x) = c * avg q.p (bill q f S t) := by
    simp only [avg,mul_sum,mul_left_comm (mass q.p _) c]
  rw [hh,bill_avg q f S t ht]
  unfold c S loss
  push_cast; ring
end Fuse
#print axioms Fuse.through_le
