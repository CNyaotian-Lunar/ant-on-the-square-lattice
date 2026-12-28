import Modulus
noncomputable section
namespace AntPole.Modulus
open Fourier Counter
variable {γ K : Type*} [Field K] [CharZero K] [Fintype γ] [DecidableEq γ] [DecidableEq K]

theorem criterion_multiple (D : γ → ℕ) (v : γ → K) (hD : ∀ i, 0 < D i)
    (hv : ∀ i, v i ≠ 0) (m : ℕ) (S : Finset ℕ) (hm : 0 < m) (hdiv : least D v ∣ m)
    (hs : ∀ s ∈ S, s < m)
    (sml : ∀ d, ResidueRank.SML (Rat K) ↥(classes (leads D v d) m)) :
    Guarantee D v m S ↔ ∀ d, RankOK (leads D v d) m S :=
  criterion D v hD hv m S hm hs sml (separated D v hv m hm ((least_dvd D v m).mp hdiv))

theorem criterion_least (D : γ → ℕ) (v : γ → K) (hD : ∀ i, 0 < D i)
    (hv : ∀ i, v i ≠ 0) (S : Finset ℕ)
    (hs : ∀ s ∈ S, s < least D v)
    (sml : ∀ d, ResidueRank.SML (Rat K) ↥(classes (leads D v d) (least D v))) :
    Guarantee D v (least D v) S ↔ ∀ d, RankOK (leads D v d) (least D v) S :=
  criterion_multiple D v hD hv _ S (spec D v).1 dvd_rfl hs sml

open Classical in
def unbounded (m : ℕ) (E : ℕ → Finset K) :=
  (Finset.range m).filter (fun s => ∀ M : ℕ, ∃ k, M < (E (m*k+s)).card)

open PowerSeries Mixed Connect
theorem direct (F : ℕ → Rat K) (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (E : ℕ → Finset K) (fresh : ∀ n, ∀ x ∈ E n, New F n x) :
    let D := fun i => (g i).order.toNat
    let v := fun i => coeff (D i) (g i)
    let m := least D v
    (∀ d, ResidueRank.SML (Rat K) ↥(classes (leading g d) m)) →
    (∀ d, RankOK (leading g d) m (unbounded m E)) →
    ∀ {β : Type*} [DecidableEq β] [Fintype β] (N : ℕ) (o : β → ℕ), Function.Injective o →
    ∀ p : MvPolynomial (β × γ × Fin N) (FractionRing (PowerSeries (Polynomial K))),
    MvPolynomial.eval₂Hom (JetField.lift (embed (K := K)) embed_injective)
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0 → p = 0 := by
  classical
  intro D v m sml rank β _ _ N o hb p he
  have hv (i) : v i ≠ 0 := by
    have hc : constantCoeff (divXPowOrder (g i)) ≠ 0 :=
      mt constantCoeff_divXPowOrder_eq_zero_iff.mp (hn i)
    rw [constantCoeff_divXPowOrder] at hc
    exact hc
  exact rank_field F g hg hn hz N o hb m (unbounded m E) (spec D v).1 sml
    (separated D v hv m (spec D v).1 (spec D v).2) rank E fresh
    (fun _ h => (Finset.mem_filter.mp h).2) p he
omit [CharZero K] in
theorem finite_new (F : ℕ → Rat K) (n : ℕ) :
    ∃ A : Finset K, ∀ x, x ∈ A ↔ New F n x := by
  classical
  obtain ⟨p,q,hq,eq⟩ := rep (F n)
  refine ⟨q.roots.toFinset.filter (New F n),?_⟩
  intro x
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hq]
  change q.eval x = 0
  by_contra hx
  exact h.1 ⟨p,q,hx,eq⟩

def allNew (F : ℕ → Rat K) (n : ℕ) := Classical.choose (finite_new F n)

omit [CharZero K] in
theorem allNew_iff (F : ℕ → Rat K) (n : ℕ) (x : K) :
    x ∈ allNew F n ↔ New F n x := Classical.choose_spec (finite_new F n) x

theorem actual (F : ℕ → Rat K) (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0) :
    let D := fun i => (g i).order.toNat
    let v := fun i => coeff (D i) (g i)
    let m := least D v
    (∀ d, ResidueRank.SML (Rat K) ↥(classes (leading g d) m)) →
    (∀ d, RankOK (leading g d) m (unbounded m (allNew F))) →
    ∀ {β : Type*} [DecidableEq β] [Fintype β] (N : ℕ) (o : β → ℕ), Function.Injective o →
    ∀ p : MvPolynomial (β × γ × Fin N) (FractionRing (PowerSeries (Polynomial K))),
    MvPolynomial.eval₂Hom (JetField.lift (embed (K := K)) embed_injective)
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0 → p = 0 :=
  direct F g hg hn hz (allNew F) (fun n x h => (allNew_iff F n x).mp h)

end AntPole.Modulus
#print axioms AntPole.Modulus.criterion_multiple
#print axioms AntPole.Modulus.criterion_least
#print axioms AntPole.Modulus.direct
#print axioms AntPole.Modulus.actual
