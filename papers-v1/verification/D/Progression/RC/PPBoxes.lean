import PPTailAP
import Mathlib.Algebra.MvPolynomial.Rename
noncomputable section
namespace AntPole.Progressions
open MvPolynomial
variable {γ B T : Type*} [Field B] [Field T]

theorem boxes (f : B →+* T) (v : ℕ × γ × ℕ → T)
    (hi : ∀ (s : Finset γ) (m n : ℕ)
      (q : MvPolynomial (Fin m × ↥s × Fin n) B),
      eval₂Hom f (fun i => v (i.1.val,i.2.1.val,i.2.2.val)) q = 0 → q = 0)
    (p : MvPolynomial (ℕ × γ × ℕ) B) (hp : eval₂Hom f v p = 0) : p = 0 := by
  classical
  obtain ⟨t,q,rfl⟩ := exists_finset_rename p
  let s := t.image (fun i => i.2.1)
  let m := t.sup Prod.fst + 1
  let n := t.sup (fun i => i.2.2) + 1
  let e : ↥t → Fin m × ↥s × Fin n := fun i =>
    (⟨i.val.1,Nat.lt_succ_of_le (Finset.le_sup (f:=Prod.fst) i.property)⟩,
     ⟨i.val.2.1,Finset.mem_image_of_mem _ i.property⟩,
     ⟨i.val.2.2,Nat.lt_succ_of_le (Finset.le_sup (f:=fun j => j.2.2) i.property)⟩)
  have inj : Function.Injective e := by
    intro i j he
    exact Subtype.ext (congrArg (fun z : Fin m × ↥s × Fin n =>
      (z.1.val,z.2.1.val,z.2.2.val)) he)
  have hz := hi s m n (rename e q) (by
    rw [eval₂Hom_rename] at hp ⊢
    exact hp)
  have hq : q = 0 := rename_injective e inj (hz.trans (map_zero _).symm)
  rw [hq,map_zero]
end AntPole.Progressions
#print axioms AntPole.Progressions.boxes
