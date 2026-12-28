import RootOpen
open Finset AntW AntTrial AntCycle Axis
noncomputable section
namespace OpenStep
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {R : ℕ} {a b : ℝ}

def fill (x y : J → Bool) := fun i => x i || y i

theorem restrictK (a b : ℝ) (f : (I → Bool) → ℝ) (x : J → Bool) (e : I ↪ J) :
    K a b f (x ∘ e) =
      ∑ y, Site.law (rate a b) y * f (fill x y ∘ e) :=
  (marginal (rate a b) (fun z => f (fill (x ∘ e) z)) e e.injective).symm

theorem big_up (R : ℕ) (x y : Data R → Bool) (h : Y R x = 1) :
    Y R (fill x y) = 1 := by
  unfold Y hit at *
  split at h
  · rename_i hx
    rw [if_pos]
    have he : (fun z : Offset R => liftBit true x (slot z)) ≤
        (fun z => liftBit true (fill x y) (slot z)) := by
      intro z
      change liftBit true x (slot z) ≤ liftBit true (fill x y) (slot z)
      cases slot z with
      | none => exact le_rfl
      | some i =>
        change x i ≤ (x i || y i)
        cases x i <;> cases y i <;> decide
    obtain ⟨z,hz,h0,w,hw,h1⟩ := hx
    exact ⟨z,hz,accessUp _ _ _ he h0,w,hw,accessUp _ _ _ he h1⟩
  · norm_num at h

lemma absorb (a b : ℝ) (x : Data R → Bool) :
    K a b (Y R) x * Y R x = Y R x := by
  by_cases h : Y R x = 1
  · have hz : K a b (Y R) x = 1 := by
      unfold K
      apply Eq.trans _ (Site.law_sum (α := Data R) (rate a b))
      apply sum_congr rfl
      intro y _
      rw [show Y R (fun i => x i || y i) = 1 from big_up R x y h,mul_one]
    rw [hz,one_mul]
  · have h0 : Y R x = 0 := by
      unfold Y hit at *
      split at h <;> simp_all
    rw [h0,mul_zero]

def next (a b : ℝ) (X F : (Data R → Bool) → ℝ) (x : Data R → Bool) :=
  K a b F x + X x * K a b (Y R) x

theorem restore (a b t : ℝ) (x : J → Bool) (L U : Data R ↪ J)
    (X F : (Data R → Bool) → ℝ)
    (hy : ∀ y, Y R (fill x y ∘ U) = Y R (fill x y ∘ L))
    (hf : ∀ y, t + (F (fill x y ∘ U) - F (fill x y ∘ L)) = t * Y R (fill x y ∘ L))
    (hx : t + (X (x ∘ U) - X (x ∘ L)) = t * Y R (x ∘ L)) :
    t + (next a b X F (x ∘ U) - next a b X F (x ∘ L)) = t * Y R (x ∘ L) := by
  have he : K a b (Y R) (x ∘ U) = K a b (Y R) (x ∘ L) := by
    rw [restrictK,restrictK]
    exact sum_congr rfl fun y _ => congrArg _ (hy y)
  have hg : t + (K a b F (x ∘ U) - K a b F (x ∘ L)) = t * K a b (Y R) (x ∘ L) := by
    rw [restrictK,restrictK,restrictK]
    have hc : t = ∑ y : J → Bool, Site.law (rate a b) y * t := by
      rw [← sum_mul,Site.law_sum,one_mul]
    conv => lhs; arg 1; rw [hc]
    rw [← sum_sub_distrib,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro y _
    rw [← mul_sub,← mul_add,hf,mul_left_comm]
  unfold next
  rw [he]
  linear_combination hg + K a b (Y R) (x ∘ L) * hx + t * absorb a b (x ∘ L)

#print axioms restrictK
#print axioms big_up
#print axioms absorb
#print axioms restore
end OpenStep

namespace OpenStep
variable {N R : ℕ} {a b : ℝ}

theorem add_coef (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (X F : (Data R → Bool) → ℝ) (s : Finset (Data R)) :
    Site.coef a (next a b X F) s = Site.coef b F s +
      Site.coef a (fun x => X x * K a b (Y R) x) s := by
  have he : Site.coef a (K a b F) = Site.coef b F := by
    rw [normal ha.le hab hb,Site.uniqueness ha (hab.trans hb)]
  rw [← he]
  simp only [Site.coef,next,mul_add,sum_add_distrib,add_div]

theorem telescope (k : ℕ) (p : ℕ → ℝ) (X : (Data R → Bool) → ℝ)
    (F : ℕ → (Data R → Bool) → ℝ)
    (hi : F 0 = X) (h : ∀ i < k, 0 < p (i+1) ∧ p (i+1) < p i ∧ p i < 1)
    (hf : ∀ i < k, F (i+1) = next (p (i+1)) (p i) X (F i)) (s : Finset (Data R)) :
    Site.coef (p k) (F k) s = Site.coef (p 0) X s +
      ∑ i ∈ range k, Site.coef (p (i+1)) (fun x => X x * K (p (i+1)) (p i) (Y R) x) s := by
  induction k with
  | zero => simp [hi]
  | succ k ih =>
    obtain ⟨h1,h2,h3⟩ := h k (Nat.lt_succ_self k)
    rw [hf k (Nat.lt_succ_self k),add_coef h1 h2 h3,
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) (fun i hi => hf i (Nat.lt_succ_of_lt hi)),
      sum_range_succ,add_assoc]

#print axioms add_coef
#print axioms telescope
end OpenStep
