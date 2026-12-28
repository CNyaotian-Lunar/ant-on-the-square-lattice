import AbeMeas
open AntCycle Classical
noncomputable section
namespace AntBK
variable {I : Type}
abbrev Event (I : Type) := (I → Bool) → Prop
def Up (A : Event I) := ∀ ⦃x y⦄, x ≤ y → A x → A y
def Separate (A B : Event I) (w : I → Bool) :=
  ∃ u v, u ≤ w ∧ v ≤ w ∧ (∀ i, u i = true → v i = false) ∧ A u ∧ B v
def restrict (A : Event (Option I)) (a : Bool) : Event I := fun x => A (liftBit a x)
def mix (x y z : I → Bool) := fun i => if z i then x i else y i

variable {A B : Event (Option I)}
theorem restrict_up (h : Up A) (a : Bool) : Up (restrict A a) := by
  intro x y hxy
  apply h
  intro i
  cases i with
  | none => exact le_rfl
  | some i => exact hxy i

theorem force (h : Up A) {u : Option I → Bool} (ha : A u) {a : Bool} (hu : u none ≤ a) :
    restrict A a (u ∘ some) := by
  apply h _ ha
  intro i
  cases i with
  | none => exact hu
  | some i => exact le_rfl

theorem red (ha : Up A) (hb : Up B) (x : I → Bool) (a b c : Bool)
    (h : Separate A B (liftBit c x))
    (hh : ∀ i j : Bool, i ≤ c → j ≤ c → (i = true → j = false) → i ≤ a ∧ j ≤ b) :
    Separate (restrict A a) (restrict B b) x := by
  obtain ⟨u,v,hu,hv,hd,h₁,h₂⟩ := h
  obtain ⟨h₃,h₄⟩ := hh _ _ (hu none) (hv none) (hd none)
  exact ⟨u ∘ some,v ∘ some,fun i => hu (some i),fun i => hv (some i),
    fun i => hd (some i),force ha h₁ h₃,force hb h₂ h₄⟩

theorem onebit (ha : Up A) (hb : Up B) (x : I → Bool) (a b : Bool)
    (h : Separate A B (liftBit a x)) :
    Separate (restrict A a) (restrict B b) x ∨ Separate (restrict A b) (restrict B a) x := by
  obtain ⟨u,v,hu,hv,hd,h₁,h₂⟩ := h
  by_cases he : v none ≤ b
  · exact Or.inl ⟨u ∘ some,v ∘ some,fun i => hu (some i),fun i => hv (some i),
      fun i => hd (some i),force ha h₁ (hu none),force hb h₂ he⟩
  · have hne : u none ≤ b := by
      cases e : u none
      · exact Bool.false_le b
      · exact False.elim (he (by rw [hd none e]; exact Bool.false_le _))
    exact Or.inr ⟨u ∘ some,v ∘ some,fun i => hu (some i),fun i => hv (some i),
      fun i => hd (some i),force ha h₁ hne,force hb h₂ (hv none)⟩

theorem sides (ha : Up A) (hb : Up B) (x : I → Bool) (a b : Bool) :
    hit (Separate A B) (liftBit a x) + hit (Separate A B) (liftBit b x) ≤
    hit (Separate (restrict A a) (restrict B b)) x +
    hit (Separate (restrict A b) (restrict B a)) x := by
  have h₁ := onebit ha hb x a b
  have h₂ := onebit ha hb x b a
  have h₃ (h : Separate A B (liftBit a x)) (h' : Separate A B (liftBit b x)) :
      Separate (restrict A a) (restrict B b) x ∧ Separate (restrict A b) (restrict B a) x := by
    rcases le_total a b with e|e
    · exact ⟨red ha hb x a b a h (fun _ _ i j _ => ⟨i,j.trans e⟩),
        red ha hb x b a a h (fun _ _ i j _ => ⟨i.trans e,j⟩)⟩
    · exact ⟨red ha hb x a b b h' (fun _ _ i j _ => ⟨i.trans e,j⟩),
        red ha hb x b a b h' (fun _ _ i j _ => ⟨i,j.trans e⟩)⟩
  unfold hit
  split_ifs <;> first | norm_num1; done | tauto
end AntBK
#print axioms AntBK.sides
