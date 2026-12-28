import Connect
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section
namespace JetFormula
open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

def dy (f : PowerSeries R) : PowerSeries R := PowerSeries.derivative R f

lemma dy_mul (f g : PowerSeries R) : dy (f*g) = dy f*g + f*dy g := by
  unfold dy
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

lemma dy_add (f g : PowerSeries R) : dy (f+g) = dy f + dy g :=
  map_add (PowerSeries.derivative R) f g

lemma dy_map (f : R →+* S) (g : PowerSeries R) : dy (map f g) = map f (dy g) := by
  ext k
  simp only [dy,coeff_derivative,coeff_map,map_mul,map_add,map_natCast,map_one]

lemma dy_pow (g : PowerSeries R) (n : ℕ) :
    g * dy (g^n) = dy g * (n : PowerSeries R) * g^n := by
  induction n with
  | zero => simp [dy]
  | succ n ih =>
    rw [pow_succ,dy_mul,mul_add,← mul_assoc g,ih,Nat.cast_succ]
    ring

def piece (g : PowerSeries R) (H : ℕ → R) (a l : ℕ) :=
  C ((l : R)^a * H l) * g^l

def cut (g : PowerSeries R) (H : ℕ → R) (a n : ℕ) :=
  ∑ l ∈ Finset.range n, piece g H a l

def jet (g : PowerSeries R) (H : ℕ → R) (a : ℕ) :=
  PowerSeries.mk fun k => coeff k (cut g H a (k+1))

lemma piece_step (g : PowerSeries R) (H : ℕ → R) (a l : ℕ) :
    g * dy (piece g H a l) = dy g * piece g H (a+1) l := by
  unfold piece
  rw [dy_mul,show dy (C ((l : R)^a * H l)) = 0 from derivative_C _, zero_mul,zero_add,
    mul_left_comm g,dy_pow,pow_succ,map_mul,map_mul,map_mul,map_natCast]
  ring

lemma cut_step (g : PowerSeries R) (H : ℕ → R) (a n : ℕ) :
    g * dy (cut g H a n) = dy g * cut g H (a+1) n := by
  induction n with
  | zero => simp [cut,dy]
  | succ n ih =>
    unfold cut at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,dy_add,mul_add,mul_add,ih,piece_step]

lemma stable (g : PowerSeries R) (hg : constantCoeff g = 0) (H : ℕ → R)
    (a n k : ℕ) (hk : k < n) :
    coeff k (jet g H a) = coeff k (cut g H a n) := by
  rw [jet,coeff_mk,cut,cut,map_sum,map_sum]
  apply Finset.sum_subset (Finset.range_mono hk)
  intro l _ h
  have hl : k < l := by rw [Finset.mem_range] at h; omega
  have hd : X ^ l ∣ piece g H a l :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) _) _
  exact X_pow_dvd_iff.mp hd k hl

lemma mul_match (f g w : PowerSeries R) (k : ℕ)
    (e : ∀ i ≤ k, coeff i f = coeff i g) : coeff k (w*f) = coeff k (w*g) := by
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_antidiagonal.mp hi
  rw [e _ (by omega)]

theorem step (g : PowerSeries R) (hg : constantCoeff g = 0) (H : ℕ → R) (a : ℕ) :
    g * dy (jet g H a) = dy g * jet g H (a+1) := by
  ext k
  have hd (i) (hi : i ≤ k) :
      coeff i (dy (jet g H a)) = coeff i (dy (cut g H a (k+2))) := by
    rw [dy,dy,coeff_derivative,coeff_derivative,stable g hg H a (k+2) _ (by omega)]
  rw [mul_match _ _ g k hd,cut_step]
  exact (mul_match _ _ _ k (fun i hi => stable g hg H (a+1) (k+2) i (by omega))).symm

lemma dy_ne_zero [IsDomain R] [CharZero R] (g : PowerSeries R)
    (hg : constantCoeff g = 0) (hn : g ≠ 0) : dy g ≠ 0 := by
  intro h
  apply hn
  ext k
  cases k with
  | zero => rw [coeff_zero_eq_constantCoeff,hg,map_zero]
  | succ k =>
    have e := congrArg (coeff k) h
    rw [dy,coeff_derivative,map_zero,← Nat.cast_succ] at e
    exact ((mul_eq_zero.mp e).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))).trans
      (map_zero _).symm

end JetFormula
#print axioms JetFormula.step
#print axioms JetFormula.dy_ne_zero

