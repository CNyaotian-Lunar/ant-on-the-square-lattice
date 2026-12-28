import MixedFinite
noncomputable section
open PowerSeries
namespace AntPole.Bounded
variable {K : Type*} [Field K]
abbrev j : PowerSeries (Rat K) →+* FractionRing (PowerSeries (Rat K)) := algebraMap _ _
abbrev entry : FractionRing (R K) →+* FractionRing (PowerSeries (Rat K)) :=
  JetField.lift incl incl_inj
def FinitePoles (z : FractionRing (PowerSeries (Rat K))) : Prop :=
  ∃ (m : ℕ) (u : PowerSeries (Rat K)), (∃ t : Finset K, ∀ x ∉ t, Safe x u) ∧
    z * (j X)^m = j u

set_option maxHeartbeats 950000
lemma shift (z : FractionRing (PowerSeries (Rat K))) (hz : FinitePoles z) :
    ∃ w, entry w = z := by
  obtain ⟨m,u,hu,he⟩ := hz
  let a : R K := ⟨u,hu⟩
  let b : R K := lift X
  have hb : incl b = X := PowerSeries.map_X (ι (K:=K))
  let r := algebraMap (R K) (FractionRing (R K))
  have hr (v : R K) : entry (r v) = j (incl v) := by
    unfold entry JetField.lift r
    rw [IsFractionRing.lift_algebraMap]
    rfl
  refine ⟨r a / (r b)^m,?_⟩
  rw [map_div₀,map_pow,hr,hr,hb]
  apply (div_eq_iff (pow_ne_zero m ((map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr X_ne_zero))).mpr
  exact he.symm


variable {L : Type*} [Field L]
open MvPolynomial
lemma reduceField (f : L →+* FractionRing (PowerSeries (Rat K)))
    (hf : ∀ l, FinitePoles (f l))
    {I : Type*} (x : I → FractionRing (PowerSeries (Rat K)))
    (hi : ∀ q : MvPolynomial I (FractionRing (R K)), eval₂Hom entry x q = 0 → q = 0)
    (p : MvPolynomial I L) (hp : eval₂Hom f x p = 0) : p = 0 := by
  let g := fun l => Classical.choose (shift (f l) (hf l))
  have eg (l) : entry (g l) = f l := Classical.choose_spec (shift (f l) (hf l))
  have hj := (entry (K:=K)).injective
  let e : L →+* FractionRing (R K) := {
    toFun := g
    map_one' := hj (by rw [eg,map_one,map_one])
    map_zero' := hj (by rw [eg,map_zero,map_zero])
    map_add' := fun a b => hj (by simp only [map_add,eg])
    map_mul' := fun a b => hj (by simp only [map_mul,eg]) }
  have he : eval₂Hom entry x (MvPolynomial.map e p) = eval₂Hom f x p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.map_C,eval₂Hom_C,eval₂Hom_C]; exact eg a
    | add p q ip iq => rw [map_add,map_add,ip,iq,map_add]
    | mul_X p i ip => rw [map_mul,map_mul,ip,MvPolynomial.map_X,eval₂Hom_X',map_mul,eval₂Hom_X']
  exact MvPolynomial.map_injective _ e.injective
    ((hi _ (he.trans hp)).trans (map_zero _).symm)

open Mixed
variable {β γ : Type*} [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ] [CharZero K]
theorem onFinite (f : L →+* FractionRing (PowerSeries (Rat K))) (hf : ∀ l, FinitePoles (f l)) (F : ℕ → Rat K)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, (g i).order.toNat = (g j).order.toNat →
      (coeff (g i).order.toNat (g i))^h = (coeff (g j).order.toNat (g j))^h →
      coeff (g i).order.toNat (g i) = coeff (g j).order.toNat (g j))
    (E : ℕ → Finset K) (fresh : ∀ k, ∀ a ∈ E k, New F (offset+h*k) a)
    (growth : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (E k).card)
    (p : MvPolynomial (β × γ × Fin N) L)
    (he : MvPolynomial.eval₂Hom f
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0) : p = 0 :=
  reduceField f hf _ (independent_field F g hg hn hz N o hb h offset hh nonres E fresh growth) p he


end AntPole.Bounded
#print axioms AntPole.Bounded.shift
#print axioms AntPole.Bounded.onFinite
