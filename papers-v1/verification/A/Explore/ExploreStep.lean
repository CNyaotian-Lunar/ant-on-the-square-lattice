import Harris
namespace AntCycle
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def mix (p a b : ℝ) := p*a + (1-p)*b
def cap (a : ℝ) := 2*a-a^2
def varBit (c : ℝ) := c*(1-c)

theorem cap_step {p c a b : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hc : 0 ≤ c) (hv : c ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    varBit c * mix c (cap a) (cap b) ≤ varBit c * cap (mix p a b) + (p-c)^2 := by
  have bounds (r : ℝ) (h : 0 ≤ r) (h' : r ≤ 1) : 0 ≤ mix r a b ∧ mix r a b ≤ 1 := by
    unfold mix
    exact ⟨add_nonneg (mul_nonneg h ha) (mul_nonneg (sub_nonneg.mpr h') hb),
      by nlinarith [mul_le_mul_of_nonneg_left ha' h, mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr h')]⟩
  let t := 2 - mix p a b - mix c a b
  have hh : 0 ≤ t ∧ t ≤ 2 := by
    unfold t
    constructor <;> linarith [(bounds p hp hu).1,(bounds p hp hu).2,(bounds c hc hv).1,(bounds c hc hv).2]
  have hs : 0 ≤ (p-c)^2 * (4-t^2) := mul_nonneg (sq_nonneg _) (by nlinarith [hh.1, hh.2])
  have e : 4 * (varBit c * cap (mix p a b) + (p-c)^2 - varBit c * mix c (cap a) (cap b)) =
      (2 * varBit c * (a-b) + (p-c)*t)^2 + (p-c)^2 * (4-t^2) := by
    unfold t varBit cap mix
    ring
  linarith only [e,hs,sq_nonneg (2 * varBit c * (a-b) + (p-c)*t)]

def patch (S : Finset I) (x y : I → Bool) (j : I) := if j ∈ S then y j else x j
def condAvg (p : ℝ) (S : Finset I) (x : I → Bool) (f : (I → Bool) → ℝ) :=
  avg p (fun y => f (patch S x y))

theorem cond_split (p : ℝ) (S : Finset I) (x : I → Bool) (f : (I → Bool) → ℝ)
    (i : I) (hi : i ∈ S) :
    condAvg p S x f = mix p (condAvg p (S.erase i) (Function.update x i true) f)
      (condAvg p (S.erase i) (Function.update x i false) f) := by
  let J := {j : I // j ≠ i}
  let e : Option J ≃ I := Equiv.optionSubtypeNe i
  let g := fun w : Option J → Bool => f (patch S x (fun j => w (e.symm j)))
  have hg : condAvg p S x f = avg p g := by
    rw [← marginal p g e e.injective]
    simp [g,condAvg]
  have branch (b : Bool) : condAvg p (S.erase i) (Function.update x i b) f =
      avg p (fun w => g (liftBit b w)) := by
    rw [← marginal p (fun w => g (liftBit b w)) (fun j : J => j.val) Subtype.val_injective]
    unfold condAvg
    congr 1
    funext w
    apply congrArg f
    funext j
    by_cases hj : j = i
    · subst j
      have he : e.symm i = none := e.symm_apply_eq.mpr rfl
      simp [patch,hi,he,liftBit]
    · have he : e.symm j = some ⟨j,hj⟩ := e.symm_apply_eq.mpr rfl
      simp [patch,hj,he,liftBit]
  rw [hg,split_avg,branch,branch]
  rfl
end
end AntCycle
#print axioms AntCycle.cap_step
