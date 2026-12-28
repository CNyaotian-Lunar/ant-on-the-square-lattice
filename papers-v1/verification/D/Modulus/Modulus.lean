import Guarantee
import Mathlib.GroupTheory.OrderOfElement
noncomputable section
namespace AntPole.Modulus
open Fourier
variable {γ K : Type*} [Field K]

def Common (D : γ → ℕ) (v : γ → K) (m : ℕ) : Prop :=
  ∀ i j, D i = D j → orderOf (v i / v j) ≠ 0 → orderOf (v i / v j) ∣ m

variable [Fintype γ]

theorem exists_common (D : γ → ℕ) (v : γ → K) : ∃ m, 0 < m ∧ Common D v m := by
  let f := fun p : γ × γ => orderOf (v p.1 / v p.2)
  let s := Finset.univ.filter (fun p : γ × γ => D p.1 = D p.2 ∧ f p ≠ 0)
  refine ⟨∏ p ∈ s, f p, Nat.pos_of_ne_zero ?_,?_⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun p hp => (Finset.mem_filter.mp hp).2.2)
  · intro i j hd h
    exact Finset.dvd_prod_of_mem f (a := (i,j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,h⟩)

open Classical in
def least (D : γ → ℕ) (v : γ → K) := Nat.find (exists_common D v)

theorem spec (D : γ → ℕ) (v : γ → K) : 0 < least D v ∧ Common D v (least D v) := by
  classical
  exact Nat.find_spec (exists_common D v)

theorem least_dvd (D : γ → ℕ) (v : γ → K) (m : ℕ) :
    least D v ∣ m ↔ Common D v m := by
  classical
  constructor
  · exact fun h i j hd hn => ((spec D v).2 i j hd hn).trans h
  · intro h
    apply Nat.dvd_of_mod_eq_zero
    by_contra hn
    apply Nat.find_min (exists_common D v) (Nat.mod_lt m (spec D v).1)
    refine ⟨Nat.pos_of_ne_zero hn,?_⟩
    intro i j hd he
    rw [Nat.mod_eq_sub_mul_div]
    exact Nat.dvd_sub (h i j hd he) (dvd_mul_of_dvd_left ((spec D v).2 i j hd he) _)

theorem trivial (D : γ → ℕ) (v : γ → K)
    (h : ∀ i j, D i = D j → orderOf (v i / v j) ≠ 0 → v i = v j)
    (hv : ∀ i, v i ≠ 0) : least D v = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [least_dvd]
  intro i j hd hn
  rw [h i j hd hn,div_self (hv j),orderOf_one]

omit [Fintype γ] in
theorem same (D : γ → ℕ) (v : γ → K) (hv : ∀ i, v i ≠ 0)
    (m : ℕ) (hm : 0 < m) (hc : Common D v m) (i j : γ) (hd : D i = D j) :
    v i ^ m = v j ^ m ↔ ∃ r : ℕ, 0 < r ∧ (v i / v j)^r = 1 := by
  have eq (r : ℕ) : (v i / v j)^r = 1 ↔ v i ^ r = v j ^ r := by
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hv j))]
  constructor
  · exact fun e => ⟨m,hm,(eq m).mpr e⟩
  · rintro ⟨r,hr,e⟩
    apply (eq m).mp
    apply orderOf_dvd_iff_pow_eq_one.mp
    apply hc i j hd
    intro hz
    have he := orderOf_dvd_of_pow_eq_one e
    rw [hz,zero_dvd_iff] at he
    omega

variable [DecidableEq K]
theorem separated (D : γ → ℕ) (v : γ → K) (hv : ∀ i, v i ≠ 0)
    (m : ℕ) (hm : 0 < m) (hc : Common D v m) (d : ℕ) :
    Separated (leads D v d) m := by
  intro h hh a ha b hb e
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  have hd := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  apply (same D v hv m hm hc i j hd).mpr
  refine ⟨m*h,Nat.mul_pos hm hh,?_⟩
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hv j)),pow_mul,pow_mul]
  exact e
end AntPole.Modulus
#print axioms AntPole.Modulus.least_dvd
#print axioms AntPole.Modulus.trivial
#print axioms AntPole.Modulus.same
#print axioms AntPole.Modulus.separated
