import Rays
noncomputable section
namespace AntPole.Counter
open PowerSeries
variable {K γ J : Type*} [Field K]

def tagged (d : ℕ) (v w : K) := mono d v + mono (d+1) w

lemma first (d : ℕ) (v w : K) : coeff d (tagged d v w) = v := by
  simp [tagged,mono,coeff_C_mul,coeff_X_pow]
lemma second (d : ℕ) (v w : K) : coeff (d+1) (tagged d v w) = w := by
  simp [tagged,mono,coeff_C_mul,coeff_X_pow]
lemma below {d i : ℕ} (v w : K) (h : i < d) : coeff i (tagged d v w) = 0 := by
  simp [tagged,mono,coeff_C_mul,coeff_X_pow,h.ne,(show i ≠ d+1 by omega)]

variable [Fintype γ] [CharZero K]
theorem extend (D : γ → ℕ) (v : γ → K) (hD : ∀ i, 0 < D i) (hv : ∀ i, v i ≠ 0)
    (e : J → γ) (hin : Function.Injective (fun j => v (e j))) :
    ∃ g : γ → PowerSeries K, Function.Injective g ∧
      (∀ i, g i ≠ 0) ∧ (∀ i, constantCoeff (g i) = 0) ∧
      (∀ i, (g i).order.toNat = D i) ∧ (∀ i, coeff (D i) (g i) = v i) ∧
      ∀ j, g (e j) = mono (D (e j)) (v (e j)) := by
  classical
  let num := fun i => (Fintype.equivFin γ i).val + 1
  let w := fun i => if i ∈ Set.range e then (0 : K) else (num i : K)
  let g := fun i => tagged (D i) (v i) (w i)
  have hn (i) : (num i : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have fl (i) : coeff (D i) (g i) = v i := first _ _ _
  have ord (i) : (g i).order.toNat = D i := by
    have ho : (g i).order = D i := order_eq_nat.mpr
      ⟨by rw [fl]; exact hv i,fun _ h => below _ _ h⟩
    rw [ho,ENat.toNat_coe]
  refine ⟨g,?_,?_,?_,ord,fl,?_⟩
  · intro i j h
    have de : D i = D j := by rw [← ord,h,ord]
    have ve : v i = v j := by rw [← fl,h,de,fl]
    have we : w i = w j := by
      have he : coeff (D i + 1) (g i) = coeff (D j + 1) (g j) := by rw [de,h]
      simpa only [g,second] using he
    unfold w at we
    split at we <;> split at we
    · rename_i hi hj
      obtain ⟨a,rfl⟩ := hi
      obtain ⟨b,rfl⟩ := hj
      exact congrArg e (hin ve)
    · exact (hn j we.symm).elim
    · exact (hn i we).elim
    · apply (Fintype.equivFin γ).injective
      apply Fin.ext
      exact Nat.succ.inj (Nat.cast_injective we)
  · intro i h
    apply hv i
    rw [← fl,h,map_zero]
  · intro i
    rw [← coeff_zero_eq_constantCoeff]
    exact below _ _ (hD i)
  · intro j
    simp [g,tagged,w,mono]
end AntPole.Counter
#print axioms AntPole.Counter.extend
