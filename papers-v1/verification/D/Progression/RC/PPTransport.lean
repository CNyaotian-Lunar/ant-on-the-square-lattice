import PPRankOrders
noncomputable section
namespace AntPole.Progressions
open MvPolynomial
variable {R T U I : Type*} [CommRing R] [CommRing T] [Field U]
theorem transport (f : R →+* T) (b : T →+* U) (hb : Function.Injective (b.comp f))
    (L : Subfield U) (hl : ∀ a, b (f a) ∈ L) (x : I → T)
    (q : MvPolynomial I R) (hn : q ≠ 0) (he : eval x (map f q) = 0) :
    ∃ p : MvPolynomial (ℕ × I × ℕ) ↥L, p ≠ 0 ∧
      eval₂Hom L.subtype (fun t => b (x t.2.1)) p = 0 ∧
      ∀ y : ℕ × I × ℕ → U, (∀ i, y (0,i,0) = b (x i)) → eval₂Hom L.subtype y p = 0 := by
  let e := fun i : I => ((0:ℕ),i,(0:ℕ))
  let a := (b.comp f).codRestrict L hl
  have ha : Function.Injective a := fun _ _ h => hb (congrArg Subtype.val h)
  have ei : Function.Injective e := fun _ _ h => congrArg (fun t => t.2.1) h
  have aux (y : ℕ × I × ℕ → U) (h : ∀ i, y (0,i,0) = b (x i)) :
      eval₂Hom L.subtype y (rename e (map a q)) = 0 := by
    rw [eval₂Hom_rename]
    have eq : eval₂Hom L.subtype (y ∘ e) (map a q) = b (eval x (map f q)) := by
      clear hn he
      induction q using MvPolynomial.induction_on with
      | C r => rw [map_C,eval₂Hom_C,map_C,eval_C]; rfl
      | add p q ip iq => rw [map_add,map_add,ip,iq,map_add,map_add,map_add]
      | mul_X p i ip =>
        rw [map_mul,map_mul,ip,map_X,eval₂Hom_X',map_mul,map_mul,map_mul,map_X,eval_X]
        rw [Function.comp_apply]
        exact congrArg _ (h i)
    rw [eq,he,map_zero]
  refine ⟨rename e (map a q),?_,aux _ (fun _ => rfl),aux⟩
  apply (map_ne_zero_iff _ (rename_injective _ ei)).mpr
  exact (map_ne_zero_iff _ (MvPolynomial.map_injective a ha)).mpr hn

open Bounded Comp Mixed Connect
variable {K γ : Type*} [Field K]
set_option maxHeartbeats 1300000
theorem promote (F : ℕ → Rat K) (g : γ → PowerSeries K)
    (q : MvPolynomial γ (PowerSeries (Polynomial K))) (hn : q ≠ 0)
    (he : eval (fun i => substituted (g i) F) (map embed q) = 0) :
    ∃ p : MvPolynomial (ℕ × γ × ℕ) ↥(compositum K), p ≠ 0 ∧
      eval₂Hom (compositum K).subtype (family F g) p = 0 := by
  let b := (base (R:=Rat K) (L:=LS K) (atX (K:=K))).comp (j (K:=K))
  have hb : Function.Injective (b.comp embed) :=
    ((base (R:=Rat K) (L:=LS K) (atX (K:=K))).injective).comp
      ((IsFractionRing.injective (PowerSeries (Rat K)) (LS (Rat K))).comp embed_injective)
  have em (a : PowerSeries (Polynomial K)) : j (embed a) ∈ finiteField K :=
    (mem_field _).mpr ⟨0,embed a,⟨∅,fun _ _ => Bounded.embedded a⟩,by rw [pow_zero,mul_one]⟩
  have hl (a) : b (embed a) ∈ compositum K :=
    Subfield.subset_closure (Or.inr ⟨⟨_,em a⟩,rfl⟩)
  obtain ⟨p,hp,_,h⟩ := transport embed b hb (compositum K) hl _ q hn he
  exact ⟨p,hp,h _ (fun _ => rfl)⟩
end AntPole.Progressions
#print axioms AntPole.Progressions.promote
