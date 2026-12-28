import TorusBound
namespace AntCycle
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}

theorem avg_mono (hp : 0 ≤ p) (hu : p ≤ 1) {f g : (I → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : avg p f ≤ avg p g := by
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left (h w)
  apply Finset.prod_nonneg
  intro i _
  unfold bit
  split
  · exact hp
  · exact sub_nonneg.mpr hu

def liftBit (b : Bool) (x : I → Bool) : Option I → Bool
  | none => b
  | some i => x i

theorem split_avg (p : ℝ) (f : (Option I → Bool) → ℝ) :
    avg p f = p * avg p (fun x => f (liftBit true x)) +
        (1-p) * avg p (fun x => f (liftBit false x)) := by
  let e := Equiv.piOptionEquivProd (α := I) (β := fun _ => Bool)
  calc
    _ = ∑ y : Bool × (I → Bool), bit p y.1 * (mass p y.2 * f (liftBit y.1 y.2)) := by
      apply Fintype.sum_equiv e
      intro w
      have he : liftBit (e w).1 (e w).2 = w := by funext i; cases i <;> rfl
      rw [he, ← mul_assoc]
      unfold mass
      rw [Fintype.prod_option]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      simp only [avg,bit,Finset.mul_sum, if_true,Bool.false_eq_true,if_false]

private def Associated (p : ℝ) (J : Type) [Fintype J] : Prop :=
  ∀ [DecidableEq J] (f g : (J → Bool) → ℝ), Monotone f → Monotone g →
    avg p f * avg p g ≤ avg p (fun x => f x * g x)

private theorem all_assoc (hp : 0 ≤ p) (hu : p ≤ 1) (J : Type) [Fintype J] :
    Associated p J := by
  classical
  refine Fintype.induction_empty_option (P := Associated p) ?_ ?_ ?_ J
  · intro A B _ e ih _ f g hf hg
    letI := Fintype.ofEquiv B e.symm
    have h := ih (fun x => f (fun b => x (e.symm b))) (fun x => g (fun b => x (e.symm b)))
      (fun _ _ h => hf (fun b => h (e.symm b))) (fun _ _ h => hg (fun b => h (e.symm b)))
    rw [marginal p f e.symm e.symm.injective, marginal p g e.symm e.symm.injective,
      marginal p (fun x => f x * g x) e.symm e.symm.injective] at h
    exact h
  · intro _ f g _ _
    simp [avg,mass]
  · intro A _ ih de f g hf hg
    have hde : de = (by clear de; infer_instance : DecidableEq (Option A)) := Subsingleton.elim _ _
    subst de
    let F := fun b x => f (liftBit b x)
    let G := fun b x => g (liftBit b x)
    have hm (b : Bool) : Monotone (liftBit (I:=A) b) := by
      intro x y h i
      cases i with
      | none => exact le_rfl
      | some a => exact h a
    have hi b := ih (F b) (G b) (hf.comp (hm b)) (hg.comp (hm b))
    have hb (x : A → Bool) : liftBit false x ≤ liftBit true x := by
      intro i
      cases i with
      | none => exact Bool.false_le _
      | some a => exact le_rfl
    have hF : avg p (F false) ≤ avg p (F true) := avg_mono hp hu (fun x => hf (hb x))
    have hG : avg p (G false) ≤ avg p (G true) := avg_mono hp hu (fun x => hg (hb x))
    rw [split_avg p f,split_avg p g,split_avg]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hi true) hp)
      (mul_le_mul_of_nonneg_left (hi false) (sub_nonneg.mpr hu)))
    have hpos := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hu))
      (mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hG))
    dsimp [F,G] at hpos ⊢
    linarith only [hpos]

theorem harris (hp : 0 ≤ p) (hu : p ≤ 1) (f g : (I → Bool) → ℝ)
    (hf : Monotone f) (hg : Monotone g) :
    avg p f * avg p g ≤ avg p (fun x => f x * g x) := all_assoc hp hu I f g hf hg
end
end AntCycle
#print axioms AntCycle.harris
