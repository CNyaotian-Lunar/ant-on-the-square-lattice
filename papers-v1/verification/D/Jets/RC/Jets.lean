import JetFormula
import Tri
noncomputable section
open PowerSeries JetFormula
namespace Tri
variable {R S : Type*} [CommRing R] [CommRing S]

lemma Lower.weaken {f : R →+* S} {x : ℕ → S} {n : ℕ} {v : S} (h : Lower f x n v) :
    Lower f x (n+1) v := by
  induction h with
  | zero => exact .zero
  | var i hi => exact .var i (by omega)
  | add _ _ hi hj => exact .add hi hj
  | scale c _ hi => exact .scale c hi

variable (f : R →+* S) (g : PowerSeries R) (x : ℕ → PowerSeries S)
  (step : ∀ i, map f g * dy (x i) = map f (dy g) * x (i+1))

include step in
lemma delta {n : ℕ} {v : PowerSeries S} (h : Lower (map f) x n v) :
    Lower (map f) x (n+1) (map f g * dy v) := by
  induction h with
  | zero =>
    rw [show dy (0 : PowerSeries S) = 0 from map_zero (PowerSeries.derivative S),mul_zero]
    exact .zero
  | var i hi =>
    rw [step]
    exact .scale _ (.var _ (by omega))
  | add _ _ hi hj =>
    rw [dy_add,mul_add]
    exact .add hi hj
  | @scale c u hu ih =>
    rw [dy_mul,dy_map,mul_add,← mul_assoc,← map_mul,mul_left_comm (map f g)]
    exact .add (.scale _ hu.weaken) (.scale _ ih)

include step in
lemma expansion (n : ℕ) :
    ∃ w, Lower (map f) x n w ∧
      (map f g)^n * dy^[n] (x 0) = (map f (dy g))^n * x n + w := by
  induction n with
  | zero => exact ⟨0,.zero,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw,he⟩ := ih
    let c : PowerSeries R := -(n : PowerSeries R) * dy g
    let b : PowerSeries R := g * dy ((dy g)^n)
    refine ⟨map f b * x n + map f g * dy w + map f c * ((map f (dy g))^n * x n + w),
      .add (.add (.scale _ (.var _ (by omega))) (delta f g x step hw))
        (.scale _ (.add (by rw [← map_pow]; exact .scale _ (.var _ (by omega))) hw.weaken)),?_⟩
    have hd := congrArg (fun z => map f g * dy z) he
    dsimp only at hd
    rw [dy_mul,dy_add,dy_mul,mul_add,← mul_assoc,dy_pow,dy_map,
        mul_add (map f g),mul_add (map f g),mul_left_comm (map f g) ((map f (dy g))^n),step] at hd
    have ed : dy (map f (dy g)^n) = map f (dy ((dy g)^n)) := by rw [← map_pow,dy_map]
    rw [ed] at hd
    rw [Function.iterate_succ_apply',← he]
    simp only [b,c,map_mul,map_neg,map_natCast,pow_succ]
    linear_combination hd

include step in
theorem triangular [IsDomain R] (hg : g ≠ 0) (hd : dy g ≠ 0) :
    Triangular (map f) x (fun n => dy^[n] (x 0)) := by
  intro n
  obtain ⟨w,hw,he⟩ := expansion f g x step n
  exact ⟨g^n,(dy g)^n,w,pow_ne_zero _ hg,pow_ne_zero _ hd,hw,by rw [map_pow,map_pow];exact he⟩

end Tri
#print axioms Tri.triangular

