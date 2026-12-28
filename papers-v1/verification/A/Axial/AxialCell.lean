import AxialSides
open AntCycle Classical Finset
noncomputable section
namespace AntBK
variable {I : Type}
def Cell (I : Type) [Fintype I] := ∀ [DecidableEq I] (A B D : Event I),
    Up A → Up B → (∀ x, D x → Separate A B x) → ∀ x y : I → Bool,
    (∑ z, hit D (mix x y z)) ≤ ∑ z, hit A (mix x y z) * hit B (mix y x z)

theorem sum_opt [Fintype I] [DecidableEq I] (f : (Option I → Bool) → ℝ) :
    ∑ z, f z = ∑ z, (f (liftBit true z) + f (liftBit false z)) := by
  let e := Equiv.piOptionEquivProd (α := I) (β := fun _ => Bool)
  calc
    _ = ∑ y : Bool × (I → Bool), f (liftBit y.1 y.2) := by
      apply Fintype.sum_equiv e
      intro x
      congr 1
      funext i
      cases i <;> rfl
    _ = _ := by rw [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]

theorem mix_opt (x y : Option I → Bool) (z : I → Bool) (b : Bool) :
    mix x y (liftBit b z) = liftBit (if b then x none else y none) (mix (x ∘ some) (y ∘ some) z) := by
  funext i
  cases i <;> rfl

theorem dominate {A D : Event I} (h : ∀ x, D x → A x) (x : I → Bool) :
    hit D x ≤ hit A x := by
  unfold hit
  split_ifs <;> first | norm_num1; done | exact False.elim (by tauto)

theorem cell [Fintype I] : Cell I := by
  refine Fintype.induction_empty_option (P := Cell) ?_ ?_ ?_ I
  · intro J K _ e ih _ A B D ha hb hd x y
    letI := Fintype.ofEquiv K e.symm
    let F := fun (A : Event K) (u : J → Bool) => A (u ∘ e.symm)
    have hup {A : Event K} (h : Up A) : Up (F A) :=
      fun _ _ hxy => h (fun i => hxy (e.symm i))
    have hsep (t : J → Bool) (ht : F D t) : Separate (F A) (F B) t := by
      obtain ⟨u,v,hu,hv,hs,h₁,h₂⟩ := hd _ ht
      have ee (f : K → Bool) : (f ∘ e) ∘ e.symm = f := by funext i; simp
      exact ⟨u ∘ e,v ∘ e,fun i => by simpa [Function.comp] using hu (e i),
        fun i => by simpa [Function.comp] using hv (e i),fun i => hs (e i),
        by simpa [F,ee] using h₁,by simpa [F,ee] using h₂⟩
    have h := ih (F A) (F B) (F D) (hup ha) (hup hb) hsep (x ∘ e) (y ∘ e)
    let E := e.arrowCongr (Equiv.refl Bool)
    have he (A : Event K) (x y : K → Bool) (z : J → Bool) :
        hit (F A) (mix (x ∘ e) (y ∘ e) z) = hit A (mix x y (E z)) := by
      have eq : mix (x ∘ e) (y ∘ e) z ∘ e.symm = mix x y (E z) := by
        funext i
        simp [mix,Function.comp,E]
      unfold hit F
      simp only [eq]
    rw [← E.sum_comp (fun z => hit D (mix x y z)),
        ← E.sum_comp (fun z => hit A (mix x y z) * hit B (mix y x z))]
    simpa only [he] using h
  · intro _ A B D ha hb hd x y
    apply sum_le_sum
    intro z _
    by_cases h : D (mix x y z)
    · obtain ⟨u,v,hu,hv,_,hu',hv'⟩ := hd _ h
      have hb' : B (mix y x z) := hb (by intro i; exact isEmptyElim i) hv'
      simp [hit,h,ha hu hu',hb']
    · unfold hit
      rw [if_neg h]
      split_ifs <;> norm_num
  · intro J _ ih de A B D ha hb hd x y
    have he : de = (by clear de; infer_instance : DecidableEq (Option J)) := Subsingleton.elim _ _
    subst de
    let X := x ∘ some
    let Y := y ∘ some
    let HH := fun a b => ih (restrict A a) (restrict B b) _ (restrict_up ha a)
      (restrict_up hb b) (fun _ h => h) X Y
    rw [sum_opt,sum_opt]
    simp only [mix_opt,if_true,Bool.false_eq_true,if_false]
    refine le_trans ?_ (add_le_add (HH (x none) (y none)) (HH (y none) (x none)) |>.trans_eq ?_)
    · rw [← sum_add_distrib]
      apply sum_le_sum
      intro z _
      exact (add_le_add (dominate hd _) (dominate hd _)).trans (sides ha hb _ _ _)
    · rw [← sum_add_distrib]
      rfl
end AntBK
#print axioms AntBK.cell

