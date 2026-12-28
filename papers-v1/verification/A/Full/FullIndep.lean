import ExploreRadial
namespace AntCycle
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {p : ℝ}

theorem hit_bounds (hp : 0 ≤ p) (hu : p ≤ 1) (A : (I → Bool) → Prop) :
    0 ≤ avg p (hit A) ∧ avg p (hit A) ≤ 1 := by
  have h := cond_bounds hp hu Finset.univ (fun _ => false) A
  have e (y : I → Bool) : patch Finset.univ (fun _ => false) y = y := by funext i; simp [patch]
  simpa only [condAvg,e] using h

theorem opposite (p : ℝ) (A : (I → Bool) → Prop) :
    avg p (hit (fun w => ¬ A w)) = 1 - avg p (hit A) := by
  have e (w : I → Bool) : hit (fun w => ¬ A w) w = 1 - hit A w := by
    by_cases h : A w <;> simp [hit,h]
  simp only [avg,e,mul_sub,mul_one,Finset.sum_sub_distrib,mass_one]

def Downward (A : (I → Bool) → Prop) := ∀ w z, w ≤ z → A z → A w

omit [Fintype I] [DecidableEq I] in
theorem lower_mono {A : (I → Bool) → Prop} (ha : Downward A) :
    Monotone (fun w => - hit A w) := by
  intro w z h
  by_cases hz : A z
  · simp [hit,hz,ha w z h hz]
  · simp [hit,hz]
    split <;> simp

theorem assoc_down (hp : 0 ≤ p) (hu : p ≤ 1)
    {A B : (I → Bool) → Prop} (ha : Downward A) (hb : Downward B) :
    avg p (hit A) * avg p (hit B) ≤ avg p (hit (fun w => A w ∧ B w)) := by
  have h := harris hp hu _ _ (lower_mono ha) (lower_mono hb)
  have ne (f : (I → Bool) → ℝ) : avg p (fun w => - f w) = - avg p f := by
    simp [avg,Finset.sum_neg_distrib]
  simp only [ne,neg_mul_neg] at h
  refine h.trans_eq ?_
  congr 1
  funext w
  unfold hit
  split_ifs <;> norm_num <;> tauto

theorem all_down {D : Type} [Fintype D] {b : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hb : 0 ≤ b) (A : D → (I → Bool) → Prop) (h : ∀ d, Downward (A d))
    (ha : ∀ d, b ≤ avg p (hit (A d))) :
    b ^ Fintype.card D ≤ avg p (hit (fun w => ∀ d, A d w)) := by
  classical
  have aux (s : Finset D) : b ^ s.card ≤ avg p (hit (fun w => ∀ d ∈ s, A d w)) := by
    induction s using Finset.induction_on with
    | empty => simp [avg,hit,mass_one]
    | @insert i s hi ih =>
      have hs : Downward (fun w => ∀ d ∈ s, A d w) :=
        fun w z hw h' d hd => h d w z hw (h' d hd)
      rw [Finset.card_insert_of_notMem hi,pow_succ']
      refine (mul_le_mul (ha i) ih (pow_nonneg hb _) (hb.trans (ha i))).trans ?_
      simpa using assoc_down hp hu (h i) hs
  simpa using aux Finset.univ

theorem split_independent (p : ℝ) (f : (I → Bool) → ℝ) (g : (J → Bool) → ℝ) :
    avg p (fun w : I ⊕ J → Bool => f (w ∘ Sum.inl) * g (w ∘ Sum.inr)) =
      avg p f * avg p g := by
  let e := Equiv.sumArrowEquivProdArrow I J Bool
  calc
    _ = ∑ y : (I → Bool) × (J → Bool), mass p y.1 * f y.1 * (mass p y.2 * g y.2) := by
      apply Fintype.sum_equiv e
      intro w
      have hm : mass p w = mass p (w ∘ Sum.inl) * mass p (w ∘ Sum.inr) := by
        unfold mass
        rw [Fintype.prod_sum_type]
        rfl
      rw [hm]
      change _ = mass p (w ∘ Sum.inl) * f (w ∘ Sum.inl) * (mass p (w ∘ Sum.inr) * g (w ∘ Sum.inr))
      ring
    _ = _ := by simp only [Fintype.sum_prod_type,avg,Finset.sum_mul,Finset.mul_sum]; rw [Finset.sum_comm]
end
end AntCycle
#print axioms AntCycle.split_independent
#print axioms AntCycle.all_down

