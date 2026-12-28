import LayerOpen
open Finset AntW AntTrial AntCycle AntAbe Real
noncomputable section
namespace OpenStep
variable {N R : ℕ} {a b : ℝ}
def slot (z : Offset R) : Option (Data R) :=
  if h : z.val = 0 then none else some ⟨z.val,mem_erase.mpr ⟨h,z.property⟩⟩

lemma inj (R : ℕ) : Function.Injective (@slot R) := by
  intro x y h
  apply Subtype.ext
  unfold slot at h
  split_ifs at h with hx hy hy
  · exact hx.trans hy.symm
  · exact congrArg (fun z : Data R => z.val) (Option.some.inj h)

def Y (R : ℕ) (x : Data R → Bool) := hit (Press.big R) (fun z => liftBit true x (slot z))

lemma root (R : ℕ) (hb : 0 < b) :
    ∑ x, Site.law b x * Y R x = Press.condBig R b := by
  unfold Press.condBig
  rw [← marginal b _ _ (inj R), split_avg]
  have hz (x : Data R → Bool) :
      hit (Press.big R) (fun z => liftBit false x (slot z)) = 0 := by
    rw [hit, if_neg]
    rintro ⟨z,_,hz,_⟩
    obtain ⟨h0,h⟩ := Axis.Conn.start hz
    simp [slot,liftBit] at h
  simp only [hz]
  have h0 : avg b (fun _ : Data R → Bool => (0:ℝ)) = 0 := by simp [avg]
  rw [h0, mul_zero, add_zero, mul_div_cancel_left₀ _ hb.ne']
  rfl

lemma spacing (hn : 1 ≤ N) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hs : log (Site.odds b) - log (Site.odds a) = 1/(N:ℝ)) :
    Press.wt N a = exp 1 * Press.wt N b := by
  have h1 : 0 < Site.odds a := div_pos ha (sub_pos.mpr (hab.trans hb))
  have h2 : 0 < Site.odds b := div_pos (ha.trans hab) (sub_pos.mpr hb)
  have hn0 : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hw (p : ℝ) : Press.wt N p = (Site.odds p ^ N)⁻¹ := by
    rw [← inv_pow,Site.odds,inv_div];rfl
  rw [hw,hw]
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_mul (by positivity) (by positivity), log_exp,log_inv,log_inv,log_pow,log_pow]
  have h := (eq_div_iff hn0).mp hs
  linarith

theorem step_mass (hn : 1 ≤ N) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hs : log (Site.odds b) - log (Site.odds a) = 1/(N:ℝ))
    (X : (Data R → Bool) → ℝ) (hx : ∀ x, |X x| ≤ R) :
    AntCut.mass (layer N a (fun x => X x * K a b (Y R) x)) N ≤
      (R:ℝ)^2 * (exp 1 * Press.wt N b) * Press.condBig R b := by
  rw [← root R (ha.trans hab),← spacing hn ha hab hb hs]
  apply increment N ha hab hb X (Y R) hx
  intro x
  unfold Y hit
  split <;> norm_num

#print axioms root
#print axioms spacing
#print axioms step_mass
end OpenStep


namespace OpenStep
variable {N R : ℕ} {a b : ℝ}
theorem start_mass (N : ℕ) (ha : 0 < a) (hu : a < 1)
    (X : (Data R → Bool) → ℝ) (hx : ∀ x, |X x| ≤ R) :
    AntCut.mass (layer N a X) N ≤ (R:ℝ)^2 * Press.wt N a := by
  apply (layer_bound N ha hu X).trans
  rw [mul_comm ((R:ℝ)^2)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_pos (sub_pos.mpr hu) ha).le _)
  calc
    _ ≤ ∑ x, Site.law a x * (R:ℝ)^2 :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr ((hx x).trans (le_abs_self _))) (law_nn ha.le hu x)
    _ = _ := by rw [← sum_mul,Site.law_sum,one_mul]

theorem pressure_step (hn : 1 ≤ N) (hr : N ≤ R)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hc : b ≤ pc)
    (hs : log (Site.odds b) - log (Site.odds a) = 1/(N:ℝ))
    (X : (Data R → Bool) → ℝ) (hx : ∀ x, |X x| ≤ R) :
    AntCut.mass (layer N a (fun x => X x * K a b (Y R) x)) N ≤
      (256*exp 1)*((R:ℝ)+1)^6 * Press.scale N R :=
  Press.regular_closed hn hr (p := b) ⟨ha.trans hab,hc⟩ _ (step_mass hn ha hab hb hs X hx)

#print axioms start_mass
#print axioms pressure_step
end OpenStep

