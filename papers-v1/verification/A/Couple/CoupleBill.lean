import CoupleWrap
open AntCycle AntTrial Classical Finset Axis
noncomputable section
namespace Fuse
variable {R : ℕ} (q : Param) (f : Config R → ℝ) (S : Finset Plane) (t : Plane)
theorem doubleAvg {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (g : (I ⊕ J → Bool) → ℝ) :
    avg q.p (fun x : I → Bool => avg q.p (fun y : J → Bool => g (Sum.elim x y))) = avg q.p g := by
  let e := Equiv.sumArrowEquivProdArrow I J Bool
  unfold avg
  rw [← e.symm.sum_comp (fun z => mass q.p z * g z),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  conv_rhs => lhs; unfold mass; rw [Fintype.prod_sum_type]
  rw [mul_assoc]
  rfl
theorem charge_avg (u : Plane) (d : Bool) (k n : ℕ) (ht : (n:ℤ) < t.1) :
    avg q.p (fun x : ↥S → Bool => charge q f (world S t x) u d k n) =
    avg q.p (planeCost f d) := by
  simp only [charge,patch_eq]
  exact (doubleAvg q (fun z : ↥S ⊕ Offset (R+1) → Bool =>
    planeCost f d (fun i => z (index S t u k n i)))).trans
    (marginal q.p (planeCost f d) _ (index_inj S t u k n ht))
def bill (x : ↥S → Bool) := ∑ u ∈ S, ∑ d : Bool, ∑ k ∈ range (R+2),
  (charge q f (world S t x) u d k (R+1) + charge q f (world S t x) u d k R)
theorem bill_nn (x : ↥S → Bool) : 0 ≤ bill q f S t x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    add_nonneg (charge_nn ..) (charge_nn ..)
theorem bill_le (x : ↥S → Bool) (u : Plane) (hu : u ∈ S) (d : Bool) (k n : ℕ)
    (hk : k ≤ R+1) (hn : n = R ∨ n = R+1) :
    charge q f (world S t x) u d k n ≤ bill q f S t x := by
  unfold bill
  apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    add_nonneg (charge_nn ..) (charge_nn ..)) hu)
  apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
    add_nonneg (charge_nn ..) (charge_nn ..)) (mem_univ d))
  apply le_trans _ (single_le_sum (fun _ _ => add_nonneg (charge_nn ..) (charge_nn ..))
    (show k ∈ range (R+2) from mem_range.mpr (by omega)))
  rcases hn with rfl|rfl
  · exact le_add_of_nonneg_left (charge_nn ..)
  · exact le_add_of_nonneg_right (charge_nn ..)
theorem avgSum {I J : Type} [Fintype I] [DecidableEq I] (s : Finset J)
    (g : J → (I → Bool) → ℝ) :
    avg q.p (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg q.p (g i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
theorem bill_avg (ht : t.1 = (R:ℤ)+2) :
    avg q.p (bill q f S t) = 2*S.card*((R:ℝ)+2)*q.p^2*rho q.p f := by
  have hp := q.hp
  unfold bill
  rw [avgSum]
  apply Eq.trans (b:=∑ _u ∈ S, 2*((R:ℝ)+2)*q.p^2*rho q.p f)
  · apply sum_congr rfl
    intro u _
    rw [avgSum,rho,mul_sum]
    apply sum_congr rfl
    intro d _
    rw [avgSum,conditional,open_mass]
    have e (k : ℕ) :
        avg q.p (fun x : ↥S → Bool => charge q f (world S t x) u d k (R+1) +
          charge q f (world S t x) u d k R) = 2*avg q.p (planeCost f d) := by
      rw [two_mul,← charge_avg q f S t u d k (R+1) (by omega)]
      conv_rhs => rhs; rw [charge_avg q f S t u d k (R+1) (by omega),
        ← charge_avg q f S t u d k R (by omega)]
      simp only [avg,mul_add,sum_add_distrib]
    simp_rw [e]
    rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    field_simp
  · rw [sum_const,nsmul_eq_mul]; ring
end Fuse
#print axioms Fuse.bill_avg

