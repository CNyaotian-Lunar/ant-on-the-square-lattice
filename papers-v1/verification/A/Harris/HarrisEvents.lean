import Harris
namespace AntCycle
noncomputable section
variable {L : ℕ} [NeZero L] {p b : ℝ} {J : Type}

def Increasing (A : (V L → Bool) → Prop) := ∀ x y, x ≤ y → A x → A y
open Classical in
def indicator (A : (V L → Bool) → Prop) (w : V L → Bool) : ℝ := if A w then 1 else 0

omit [NeZero L] in
theorem ind_mono {A : (V L → Bool) → Prop} (ha : Increasing A) : Monotone (indicator A) := by
  classical
  intro w z h
  by_cases hw : A w
  · simp [indicator,hw,ha w z h hw]
  · simp [indicator,hw]
    split <;> simp

theorem prob_nn (hp : 0 ≤ p) (hu : p ≤ 1) (A : (V L → Bool) → Prop) : 0 ≤ prob p A := by
  have hz : avg p (fun _ : V L → Bool => (0:ℝ)) = 0 := by simp [avg]
  rw [← hz]
  unfold prob
  apply avg_mono hp hu
  intro w
  dsimp only
  split <;> simp

theorem prob_mono (hp : 0 ≤ p) (hu : p ≤ 1) {A B : (V L → Bool) → Prop}
    (h : ∀ w, A w → B w) : prob p A ≤ prob p B := by
  classical
  unfold prob
  apply avg_mono hp hu
  intro w
  by_cases hw : A w
  · simp [hw,h w hw]
  · simp [hw]
    split <;> simp

theorem positive_association (hp : 0 ≤ p) (hu : p ≤ 1)
    {A B : (V L → Bool) → Prop} (ha : Increasing A) (hb : Increasing B) :
    prob p A * prob p B ≤ prob p (fun w => A w ∧ B w) := by
  classical
  refine (harris hp hu _ _ (ind_mono ha) (ind_mono hb)).trans_eq ?_
  unfold prob
  congr 1
  funext w
  by_cases h : A w <;> simp [indicator,h]

theorem intersections (hp : 0 ≤ p) (hu : p ≤ 1) (s : Finset J)
    (A : J → (V L → Bool) → Prop) (ha : ∀ i, Increasing (A i)) :
    (∏ i ∈ s, prob p (A i)) ≤ prob p (fun w => ∀ i ∈ s, A i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob,avg,mass_one]
  | @insert i s hi ih =>
    have hs : Increasing (fun w => ∀ j ∈ s, A j w) :=
      fun w z hw h j hj => ha j w z hw (h j hj)
    rw [Finset.prod_insert hi]
    refine (mul_le_mul_of_nonneg_left ih (prob_nn hp hu _)).trans ?_
    simpa using positive_association hp hu (ha i) hs

theorem many_events [Fintype J] (hp : 0 ≤ p) (hu : p ≤ 1) (hb : 0 ≤ b)
    (A : J → (V L → Bool) → Prop) (ha : ∀ i, Increasing (A i))
    (hm : ∀ i, b ≤ prob p (A i)) :
    b ^ Fintype.card J ≤ prob p (fun w => ∀ i, A i w) := by
  have h := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : J => b)
    (g := fun i => prob p (A i)) (fun _ _ => hb) (fun i _ => hm i)
  simpa using h.trans (intersections hp hu _ A ha)
end
end AntCycle
#print axioms AntCycle.many_events
