import TorusPeriodic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace AntCycle
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
def bit (p : ℝ) (b : Bool) := if b then p else 1-p
def mass (p : ℝ) (x : I → Bool) := ∏ i, bit p (x i)
variable [DecidableEq I] [DecidableEq J]
def avg (p : ℝ) (f : (I → Bool) → ℝ) := ∑ x, mass p x * f x

theorem mass_one (p : ℝ) : ∑ x : I → Bool, mass p x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun _ => bit p)]
  simp [bit]

theorem marginal (p : ℝ) (f : (I → Bool) → ℝ) (e : I → J) (he : Function.Injective e) :
    avg p (fun x : J → Bool => f (fun i => x (e i))) = avg p f := by
  classical
  let K := {j : J // j ∉ Set.range e}
  let a : I ⊕ K ≃ J := (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl K)).trans
    (Equiv.sumCompl (fun j => j ∈ Set.range e))
  let b : (J → Bool) ≃ (I → Bool) × (K → Bool) :=
    (a.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow I K Bool)
  have hb (x : J → Bool) : mass p x = mass p (b x).1 * mass p (b x).2 := by
    unfold mass
    rw [← a.prod_comp (fun j => bit p (x j)), Fintype.prod_sum_type]
    rfl
  calc
    _ = ∑ y : (I → Bool) × (K → Bool), mass p y.1 * mass p y.2 * f y.1 := by
      apply Fintype.sum_equiv b
      intro x
      rw [hb]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold avg
      apply Finset.sum_congr rfl
      intro x _
      change (∑ y : K → Bool, mass p x * mass p y * f x) = _
      rw [← Finset.sum_mul, ← Finset.mul_sum, mass_one, mul_one]

variable {R L : ℕ}
def inside (z : Offset R) : Offset (R+1) :=
  ⟨z.val, by
    have hh := offset_le z
    simp only [offsets, Finset.mem_product, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
    omega⟩
def along (d : Bool) (z : Offset R) : Offset (R+1) :=
  ⟨dir d + z.val, by
    have hh := offset_le z
    cases d <;> simp [offsets, dir] <;> omega⟩
def origin (R : ℕ) : Offset R := ⟨(0,0),by simp [offsets]⟩
def planeCost (F : (Offset R → Bool) → ℝ) (d : Bool) (x : Offset (R+1) → Bool) :=
  if x (inside (origin R)) && x (along d (origin R)) then
    ((if d then 1 else 0) + (F (fun z => x (along d z)) - F (fun z => x (inside z))))^2
  else 0

theorem two_windows (w : V L → Bool) (F : (Offset R → Bool) → ℝ) (v : V L) (d : Bool) :
    cost w (localPot F w) (v,d) = planeCost F d (fun z => w (v + proj L z.val)) := by
  have hdir : proj L (dir d) = unitStep d := by cases d <;> simp [dir,proj,unitStep]
  have h0 : proj L ((0,0) : Plane) = 0 := by simp [proj]
  simp only [cost, tip, localPot, err, planeCost, inside, along, origin, proj_add, hdir, h0,
    add_zero, add_assoc]

theorem mean_edge [NeZero L] (hl : 2*R+2 < L) (p : ℝ) (F : (Offset R → Bool) → ℝ)
    (v : V L) (d : Bool) :
    avg p (fun w => cost w (localPot F w) (v,d)) = avg p (planeCost F d) := by
  simp only [two_windows]
  exact marginal p _ _ (injective_pair hl v)
end
end AntCycle
#print axioms AntCycle.mean_edge
