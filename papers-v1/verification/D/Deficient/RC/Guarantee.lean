import Defect
noncomputable section
namespace AntPole.Counter
open MvPolynomial
variable {R S I : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
local notation "aR" => algebraMap R (FractionRing R)
local notation "aS" => algebraMap S (FractionRing S)

open JetField in
lemma liftRel (f : R →+* S) (hf : Function.Injective f) (x : I → S)
    (q : MvPolynomial I R) (hn : q ≠ 0) (he : eval x (map f q) = 0) :
    ∃ p : MvPolynomial (Unit × I × Fin 1) (FractionRing R), p ≠ 0 ∧
      eval₂Hom (JetField.lift f hf) (fun t => aS (x t.2.1)) p = 0 := by
  let e := fun i : I => ((),i,(0 : Fin 1))
  have ei : Function.Injective e := fun _ _ h => congrArg (fun t => t.2.1) h
  refine ⟨rename e (map aR q),?_,?_⟩
  · apply (map_ne_zero_iff _ (rename_injective _ ei)).mpr
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective aR (IsFractionRing.injective R _))).mpr hn
  · have eq : eval₂Hom (JetField.lift f hf) (fun t : Unit × I × Fin 1 => aS (x t.2.1))
        (rename e (map aR q)) = aS (eval₂Hom f x q) := by
      clear hn he
      induction q using MvPolynomial.induction_on with
      | C a =>
        rw [map_C,rename_C,eval₂Hom_C,eval₂Hom_C,JetField.lift,IsFractionRing.lift_algebraMap]
        rfl
      | add p q ip iq => rw [map_add,map_add,map_add,ip,iq,map_add,map_add]
      | mul_X p i ip =>
        rw [map_mul,map_mul,map_mul,ip,map_X,rename_X,eval₂Hom_X',map_mul,map_mul,eval₂Hom_X']
    rw [← eval₂_eq_eval_map] at he
    rw [eq]
    change aS (eval₂ f x q) = 0
    rw [he,map_zero]
end AntPole.Counter

namespace AntPole.Counter
open PowerSeries Mixed Connect Fourier
variable {K γ : Type*} [Field K] [DecidableEq K] [CharZero K] [Fintype γ] [DecidableEq γ]

def Guarantee (D : γ → ℕ) (v : γ → K) (m : ℕ) (S : Finset ℕ) :=
  ∀ (F : ℕ → Rat K) (E : ℕ → Finset K) (g : γ → PowerSeries K),
    (∀ n x, x ∈ E n ↔ New F n x) →
    (∀ s < m, (∀ M : ℕ, ∃ k, M < (E (m*k+s)).card) ↔ s ∈ S) →
    Function.Injective g → (∀ i, g i ≠ 0) → (∀ i, constantCoeff (g i) = 0) →
    (∀ i, (g i).order.toNat = D i) → (∀ i, coeff (D i) (g i) = v i) →
    ∀ (β : Type) [DecidableEq β] [Fintype β] (N : ℕ) (o : β → ℕ), Function.Injective o →
    ∀ p : MvPolynomial (β × γ × Fin N) (FractionRing (PowerSeries (Polynomial K))),
    MvPolynomial.eval₂Hom (JetField.lift (embed (K := K)) embed_injective)
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0 → p = 0

omit [DecidableEq γ] in
theorem necessary (D : γ → ℕ) (v : γ → K) (hD : ∀ i, 0 < D i)
    (hv : ∀ i, v i ≠ 0) (m : ℕ) (S : Finset ℕ)
    (guar : Guarantee D v m S) : ∀ d, RankOK (leads D v d) m S := by
  by_contra bad
  obtain ⟨F,E,g,hE,_,hs,hg,hn,hz,ho,hc,p,hp,he⟩ := counterexample D v hD hv m S bad
  obtain ⟨q,hq,hzero⟩ := liftRel embed embed_injective (fun i => substituted (g i) F) p hp he
  have eq : mixed F g (fun _ : Unit => 0) 1 = fun t => substituted (g t.2.1) F := by
    funext t
    simp [mixed]
  apply hq
  apply guar F E g hE hs hg hn hz ho hc Unit 1 (fun _ => 0)
    (fun _ _ _ => Subsingleton.elim _ _) q
  rw [eq]
  exact hzero

theorem criterion (D : γ → ℕ) (v : γ → K) (hD : ∀ i, 0 < D i)
    (hv : ∀ i, v i ≠ 0) (m : ℕ) (S : Finset ℕ) (hm : 0 < m) (hs : ∀ s ∈ S, s < m)
    (sml : ∀ d, ResidueRank.SML (Rat K) ↥(classes (leads D v d) m))
    (sep : ∀ d, Separated (leads D v d) m) :
    Guarantee D v m S ↔ ∀ d, RankOK (leads D v d) m S := by
  refine ⟨necessary D v hD hv m S,?_⟩
  intro rank F E g hE hun hg hn hz ho hc β _ _ N o hb p he
  have eq : leading g = leads D v := by
    unfold leading
    simp only [ho,hc]
  apply rank_field F g hg hn hz N o hb m S hm _ _ _ E
    (fun n x h => (hE n x).mp h) (fun s h => (hun s (hs s h)).mpr h) p he
  · rwa [eq]
  · rwa [eq]
  · rwa [eq]

end AntPole.Counter
#print axioms AntPole.Counter.necessary
#print axioms AntPole.Counter.criterion
