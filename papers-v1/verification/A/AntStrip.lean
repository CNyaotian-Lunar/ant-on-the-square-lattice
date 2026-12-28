import AntW
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
namespace AntW
variable {N R : ℕ}

def strip (R : ℕ) : Shape :=
  (((Finset.Icc (-(R:ℤ)) (R+1 : ℤ)).erase 0).erase 1).image (fun i => (i,0))

theorem size_strip (R : ℕ) : (strip R).card = 2 * R := by
  have h : (0:ℤ) ∈ Finset.Icc (-(R:ℤ)) (R+1 : ℤ) := by simp; omega
  have k : (1:ℤ) ∈ (Finset.Icc (-(R:ℤ)) (R+1 : ℤ)).erase 0 := by simp
  unfold strip
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_erase_of_mem k, Finset.card_erase_of_mem h, Int.card_Icc]
  omega

theorem in_strip (z : Site) : z ∈ strip R ↔
    z.1 ≠ 1 ∧ z.1 ≠ 0 ∧ (-(R:ℤ) ≤ z.1 ∧ z.1 ≤ R+1) ∧ z.2 = 0 := by
  obtain ⟨a,b⟩ := z
  simp [strip, and_assoc, eq_comm]

theorem in_both (s : Col N R) :
    left true s.val ∈ (strip R).powerset ↔ right true s.val ∈ (strip R).powerset := by
  rw [Finset.mem_powerset, Finset.mem_powerset]
  have hb := ((col_spec _).mp s.property).1
  constructor
  · intro hs z hz
    obtain ⟨⟨a,b⟩, he, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp he
    obtain ⟨ho,hl,hu,_,_⟩ := hb (a,b) hm
    have hzero : b = 0 := by
      by_cases h : (a,b) = step true
      · exact congrArg Prod.snd h
      exact ((in_strip _).mp (hs (Finset.mem_erase.mpr ⟨h,hm⟩))).2.2.2
    subst b
    simp [step, Prod.ext_iff] at hn ho
    rw [in_strip]
    simp [step]
    omega
  · intro hs z hz
    obtain ⟨a,b⟩ := z
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hz
    obtain ⟨ho,hl,hu,_,_⟩ := hb (a,b) hm
    have hzero : b = 0 := by
      by_cases h : (a,b) = -step true
      · exact congrArg Prod.snd h
      have he : (a,b) + step true ∈ right true s.val :=
        Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h,hm⟩)
      simpa [step] using ((in_strip _).mp (hs he)).2.2.2
    subst b
    simp [step, Prod.ext_iff] at hn ho
    rw [in_strip]
    simp
    omega

theorem cancel_strip (x : Col N R → ℝ) :
    ∑ t ∈ (strip R).powerset, residual x (true,t) = 1 := by
  unfold residual
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := (strip R).powerset)]
  have h : ∀ s : Col N R, ∑ t ∈ (strip R).powerset,
      (entry (true,t) s.val : ℝ) * x s = 0 := by
    intro s
    simp [entry, sub_mul, Finset.sum_sub_distrib, apply_ite Rat.cast, ite_mul, in_both s]
  simp [h, field, apply_ite Rat.cast]

noncomputable def price (N : ℕ) (r : Edge) : ℝ :=
  if r.2.card = N then 1 else 8^N

theorem strip_le (x : Col N R → ℝ) :
    ∑ t ∈ (strip R).powerset, price N (true,t) * residual x (true,t)^2 ≤ energy x := by
  let F := fun r : Edge => price N r * residual x r ^ 2
  let U := (strip R).powerset.image (fun t => (true,t))
  have he : energy x = ∑ r ∈ outputs N R, F r := by
    rw [convert_cost, Finset.sum_subtype (outputs N R) (fun _ => Iff.rfl) F]
    apply Finset.sum_congr rfl
    intro r _
    simp [F, price, wt, rhs, mat, residual, sub_eq_add_neg, add_comm, apply_ite Rat.cast]
  have hu : ∑ t ∈ (strip R).powerset, F (true,t) = ∑ r ∈ U, F r :=
    (Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)).symm
  change ∑ t ∈ (strip R).powerset, F (true,t) ≤ energy x
  rw [hu, he]
  calc
    _ ≤ ∑ r ∈ outputs N R ∪ U, F r := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      intro r _ _
      apply mul_nonneg _ (sq_nonneg _)
      unfold price
      split
      · exact zero_le_one
      · exact pow_nonneg (by norm_num) _
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_left
      intro r _ hr
      simp [F, outside x r hr]

theorem spatial (x : Col N R → ℝ) (t : ℝ) (ht : 1 ≤ t) (hu : t ≤ 8) :
    t^N / (1+t)^(2*R) ≤ energy x := by
  have hp := lt_of_lt_of_le zero_lt_one ht
  have h := Finset.sq_sum_div_le_sum_sq_div (strip R).powerset
    (fun s => residual x (true,s)) (g := fun s => t ^ s.card) (fun _ _ => pow_pos hp _)
  have hs := Finset.prod_one_add (f := fun _ : Site => t) (strip R)
  simp only [Finset.prod_const, size_strip] at hs
  rw [cancel_strip, one_pow, ← hs] at h
  rw [← mul_one (t^N), mul_div_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left h (pow_nonneg hp.le N)) ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (strip_le x)
  apply Finset.sum_le_sum
  intro s _
  rw [← mul_div_assoc, mul_comm (t^N), mul_div_assoc, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold price
  change t^N / t^s.card ≤ if s.card = N then (1 : ℝ) else 8^N
  split
  · rename_i he
    rw [he, div_self (pow_pos hp N).ne']
  · exact (div_le_self (pow_nonneg hp.le N) (one_le_pow₀ ht)).trans (pow_le_pow_left₀ hp.le hu N)

theorem S454 (x : Col N R → ℝ) : (3 : ℝ)^N / 4^(2*R) ≤ energy x := by
  convert spatial x 3 (by norm_num) (by norm_num) using 1
  norm_num
end AntW
#print axioms AntW.spatial
#print axioms AntW.S454
