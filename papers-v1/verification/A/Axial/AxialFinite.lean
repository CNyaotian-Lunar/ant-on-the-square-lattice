import AxialRate
open AntCycle AntTrial AntAbe AntBK MeasureTheory Filter Classical Finset Real
noncomputable section
namespace Axis
variable (q : Param) (x : Plane) (r : ℕ)
theorem reflectX (hr : 0 < r) (h : x.1 = r) : T q 0 x ≤ exp (-(r:ℝ)*zeta q) := by
  have rev : T q 0 x ≤ T q x 0 := measureReal_mono fun _ t => Conn.rev t
  let f := fun z : Plane => (2*(r:ℤ)-z.1,z.2)
  have e := T_map q x 0 f (by
    intro a b eq; simp only [f,Prod.mk.injEq] at eq; ext <;> omega)
    (by simp only [Near,f]; intros; omega)
  rw [show f x = x by ext <;> simp [f,h]; omega,show f 0 = pt (2*r) by simp [f,pt]] at e
  have g := (mul_le_mul_of_nonneg_left (rev.trans e) (show 0 ≤ T q 0 x from measureReal_nonneg)).trans
    ((T_join q 0 x (pt (2*r))).trans (tau_exp q _ (by omega)))
  rw [show -((↑(2*r:ℕ)):ℝ)*zeta q = -(r:ℝ)*zeta q + -(r:ℝ)*zeta q by push_cast; ring,exp_add] at g
  nlinarith [Real.exp_pos (-(r:ℝ)*zeta q)]
theorem reflectAbs (hr : 0 < r) (h : x.1.natAbs = r) : T q 0 x ≤ exp (-(r:ℝ)*zeta q) := by
  by_cases e : 0 ≤ x.1
  · exact reflectX q x r hr (by omega)
  have t := T_map q 0 x (fun z => -z) neg_injective
    (by simp only [Near,Prod.fst_neg,Prod.snd_neg]; intros; omega)
  dsimp only at t
  rw [neg_zero] at t
  exact t.trans (reflectX q (-x) r hr (by rw [Prod.fst_neg]; omega))
theorem reflect (hr : 0 < r) (h : spanBox x = r) : T q 0 x ≤ exp (-(r:ℝ)*zeta q) := by
  unfold spanBox at h
  by_cases e : x.1.natAbs = r
  · exact reflectAbs q x r hr e
  have g := T_map q 0 x Prod.swap Prod.swap_injective
    (by simp only [Near,Prod.fst_swap,Prod.snd_swap]; tauto)
  exact g.trans (reflectAbs q x.swap r hr (by rw [Prod.fst_swap]; omega))
theorem upper (hr : 0 < r) : arm q r ≤ 8*(r:ℝ)*exp (-(r:ℝ)*zeta q) := by
  calc
    _ ≤ ∑ i ∈ rim r, F q (offsets r) 0 i := by
      apply unionLe q (offsets r) (rim r) _ (access (offsets r) 0)
      rintro w ⟨z,hz,g⟩
      exact ⟨z,(memR hr).mpr (by simpa using hz),g⟩
    _ ≤ ∑ _i ∈ rim r, exp (-(r:ℝ)*zeta q) :=
      sum_le_sum fun i hi => (F_le q _ _ _).trans (reflect q i r hr ((memR hr).mp hi))
    _ = _ := by rw [sum_const,nsmul_eq_mul,cardR hr]; push_cast; rfl
theorem finite_arm (m : ℕ) (hm : 2 ≤ m) :
    exp (-(m:ℝ)*zeta q) ≤ 8*(m:ℝ)*arm q (m-1) ∧
    8*(m:ℝ)*arm q (m-1) ≤ 64*(m:ℝ)*((m:ℝ)-1)*exp (-((m:ℝ)-1)*zeta q) := by
  refine ⟨lower q m (by omega),?_⟩
  have h := mul_le_mul_of_nonneg_left (upper q (m-1) (by omega)) (by positivity : 0 ≤ 8*(m:ℝ))
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at h
  exact h.trans_eq (by ring)
end Axis
#print axioms Axis.finite_arm
#check Axis.finite_arm

