import RayHarris
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
def rayNet (n : ℕ) := (range 80).image (fun i : ℕ => ((i:ℤ)*n,(0:ℤ)))
theorem rayNetCover {n i : ℕ} (hn : 0 < n) (h : i < 80*n) :
    ∃ x ∈ rayNet n, ((i:ℤ),0) ∈ block x n := by
  have t : i/n < 80 := (Nat.div_lt_iff_lt_mul hn).mpr h
  refine ⟨(((i/n:ℕ):ℤ)*n,0),?_,?_⟩
  · exact mem_image.mpr ⟨i/n,mem_range.mpr t,rfl⟩
  · have j := Nat.mod_lt i hn
    have e := Nat.mod_add_div i n
    rw [mul_comm n] at e
    rw [inBlock]
    simp only [near,← Nat.cast_mul]
    omega
def rayBad (p : unitInterval) (s : Finset Point) (n : ℕ) :=
  ⋃ x ∈ rayNet n, hitBad p s n x
theorem rayOne (p : unitInterval) (s : Finset Point) {n : ℕ} (hn : 0 < n) :
    law.real (rayBad p s n) ≤ 80 * (prob p (litSet s)*prob p (band false origin n)) := by
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (sum_le_sum (s := rayNet n) (fun x _ => badBound p s hn x)).trans
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg measureReal_nonneg measureReal_nonneg)
  have a : (rayNet n).card ≤ 80 := card_image_le.trans (card_range _).le
  exact_mod_cast a
theorem rayScale {n i : ℕ} (hn : 0 < n) (h : 4*n ≤ i) :
    ∃ j : ℕ, 4*(20^j*n) ≤ i ∧ i < 80*(20^j*n) := by
  obtain ⟨j,l,r⟩ := exists_nat_pow_near (x := i/(4*n)) (y := 20)
    ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega)) (by decide)
  rw [Nat.le_div_iff_mul_le (by omega)] at l
  rw [Nat.div_lt_iff_lt_mul (by omega),pow_succ] at r
  exact ⟨j,by nlinarith,by nlinarith⟩
#print axioms rayScale
#print axioms rayOne
end
end Ant.Site
