import SparseOrders
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

noncomputable section
namespace AntPole.Polygon
open Modulus Progressions Comp PowerSeries
set_option maxHeartbeats 1400000

/-- Consequences of Rechnitzer, arXiv:math/0406450v2, Corollary 13 and
Theorem 16. The cover at n=0 includes the fact that H₀=0 has no poles.
Only the prime-index part of Theorem 16 is used. -/
structure SectionData (F : ℕ → Rat ℂ) : Prop where
  cover : ∀ n z, ¬ Reg z (F n) → ∃ j : ℕ, 0 < j ∧ j ≤ (n+2)/3 ∧ z^j = 1
  hit : ∀ p : ℕ, Nat.Prime p → 3 ≤ p → ∀ z : ℂ,
    (∀ j : ℕ, z^j = 1 ↔ p ∣ j) → ¬ Reg z (F (3*p-2))

def phase (p : ℕ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))

def Parameters := {cd : ℝ × ℕ // 0 < cd.1 ∧ 0 < cd.2}

def substY (u : Parameters) : PowerSeries ℂ :=
  monomial u.val.2 (u.val.1 : ℂ)

theorem phase_order {p : ℕ} (hp : 0 < p) (n : ℕ) : phase p ^ n = 1 ↔ p ∣ n := by
  let a := 2 * (Real.pi : ℂ) * Complex.I
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  change Complex.exp (a / (p:ℂ)) ^ n = 1 ↔ _
  rw [← Complex.exp_nat_mul,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,hk⟩
    have eq : (n:ℂ) = p * (k:ℂ) := by
      apply mul_right_cancel₀ ha
      rw [← mul_div_assoc,div_eq_iff hp'] at hk
      rw [hk]
      unfold a
      ring
    apply Int.natCast_dvd_natCast.mp
    refine ⟨k,?_⟩
    exact_mod_cast eq
  · rintro ⟨k,rfl⟩
    refine ⟨(k:ℤ),?_⟩
    rw [Nat.cast_mul,Int.cast_natCast,← mul_div_assoc,div_eq_iff hp']
    unfold a
    ring

theorem phase_inj {p : ℕ} (hp : 0 < p) :
    Set.InjOn (fun i : ℕ => phase p ^ (i+1)) ↑(Finset.range (p-1)) := by
  have aux (i j : ℕ) (hi : i < p-1) (hj : j < p-1)
      (he : phase p ^ (i+1) = phase p ^ (j+1)) : j ≤ i := by
    by_contra h
    have he1 : phase p ^ (j-i) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero (i+1) (Complex.exp_ne_zero _))
      change phase p ^ (i+1) * phase p ^ (j-i) = phase p ^ (i+1) * 1
      rw [← pow_add,show i+1+(j-i) = j+1 by omega,mul_one,he]
    have := Nat.le_of_dvd (by omega : 0 < j-i) ((phase_order hp _).mp he1)
    omega
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  exact Nat.le_antisymm (aux j i hj' hi' he.symm) (aux i j hi' hj' he)

theorem prime_count (F : ℕ → Rat ℂ) (h : SectionData F) {p : ℕ}
    (hp : Nat.Prime p) (h3 : 3 ≤ p) : p-1 ≤ (allNew F (3*p-2)).card := by
  rw [← Finset.card_range (p-1)]
  apply Finset.card_le_card_of_injOn _ _ (phase_inj hp.pos)
  intro i hi
  have hi' := Finset.mem_range.mp hi
  let z := phase p ^ (i+1)
  have primitive (j : ℕ) : z^j = 1 ↔ p ∣ j := by
    unfold z
    rw [← pow_mul,phase_order hp.pos,hp.dvd_mul]
    exact or_iff_right (fun hd => by
      have := Nat.le_of_dvd (Nat.succ_pos i) hd
      omega)
  apply (allNew_iff _ _ z).mpr
  refine ⟨h.hit p hp h3 z primitive,?_⟩
  intro n hn
  by_contra hbad
  obtain ⟨j,hj,hbound,hpow⟩ := h.cover n z hbad
  have := Nat.le_of_dvd hj ((primitive j).mp hpow)
  omega

theorem unbounded_count (F : ℕ → Rat ℂ) (h : SectionData F) (M : ℕ) :
    ∃ n, M < (allNew F n).card := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (M+3)
  exact ⟨3*p-2,lt_of_lt_of_le (by omega) (prime_count F h hprime (by omega))⟩

theorem independent (F : ℕ → Rat ℂ) (h : SectionData F)
    (q : MvPolynomial (ℕ × Parameters × ℕ) ↥(compositum ℂ))
    (he : MvPolynomial.eval₂Hom (compositum ℂ).subtype (family F substY) q = 0) :
    q = 0 := by
  have cn (u : Parameters) : (u.val.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr u.property.1.ne'
  have ord (u : Parameters) : (substY u).order.toNat = u.val.2 := by
    simp [substY,order_monomial,cn u]
  have lc (u : Parameters) : coeff (substY u).order.toNat (substY u) = (u.val.1 : ℂ) := by
    rw [ord]
    simp [substY]
  have inj : Function.Injective substY := by
    intro u v e
    apply Subtype.ext
    apply Prod.ext
    · apply Complex.ofReal_injective
      rw [← lc u,← lc v,e]
    · rw [← ord u,← ord v,e]
  refine Sparse.T2 F (unbounded_count F h) substY inj ?_ ?_ ?_ q he
  · intro u hu
    apply cn u
    rw [← lc u,hu,map_zero]
  · intro u
    rw [← coeff_zero_eq_constantCoeff]
    simp [substY,coeff_monomial,(u.property.2.ne)]
  · intro u
    rw [lc]
    simpa [Sparse.Pos] using u.property.1

end AntPole.Polygon
#print axioms AntPole.Polygon.phase_order
#print axioms AntPole.Polygon.phase_inj
#print axioms AntPole.Polygon.prime_count
#print axioms AntPole.Polygon.unbounded_count
#print axioms AntPole.Polygon.independent
