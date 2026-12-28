import PPTransport
noncomputable section
namespace AntPole.Progressions
open Modulus Comp Fourier PowerSeries Counter
variable {K γ : Type*} [Field K] [CharZero K] [DecidableEq K] [Fintype γ] [DecidableEq γ]
def Universal (D : γ → ℕ) (v : γ → K) (m : ℕ) (S : Finset ℕ) :=
  ∀ (F : ℕ → Rat K) (g : γ → PowerSeries K),
    unbounded m (allNew F) = S →
    Function.Injective g → (∀ i, g i ≠ 0) → (∀ i, constantCoeff (g i) = 0) →
    (∀ i, (g i).order.toNat = D i) → (∀ i, coeff (D i) (g i) = v i) →
    ∀ p : MvPolynomial (ℕ × γ × ℕ) ↥(compositum K),
    MvPolynomial.eval₂Hom (compositum K).subtype (family F g) p = 0 → p = 0

set_option maxHeartbeats 1000000
omit [DecidableEq γ] in
theorem must (D : γ → ℕ) (v : γ → K) (hD : ∀ i, 0 < D i)
    (hv : ∀ i, v i ≠ 0) (m : ℕ) (S : Finset ℕ) (hs : ∀ s ∈ S, s < m)
    (guar : Universal D v m S) : ∀ d, RankOK (leads D v d) m S := by
  classical
  by_contra bad
  obtain ⟨F,E,g,hE,_,hu,hg,hn,hz,ho,hc,p,hp,he⟩ := counterexample D v hD hv m S bad
  have e : allNew F = E := funext fun n => Finset.ext fun x =>
    (allNew_iff F n x).trans (hE n x).symm
  have u : unbounded m (allNew F) = S := by
    rw [e]
    ext s
    rw [unbounded,Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => (hu s h.1).mp h.2,fun h => ⟨hs s h,(hu s (hs s h)).mpr h⟩⟩
  obtain ⟨q,hq,hzero⟩ := promote F g p hp he
  exact hq (guar F g u hg hn hz ho hc q hzero)

theorem iff_rank (D : γ → ℕ) (v : γ → K) (hD : ∀ i, 0 < D i)
    (hv : ∀ i, v i ≠ 0) (m : ℕ) (S : Finset ℕ) (hm : 0 < m)
    (hs : ∀ s ∈ S, s < m) (cm : Common D v m)
    (sml : ∀ d, ResidueRank.SML (Rat K) ↥(classes (leads D v d) m)) :
    Universal D v m S ↔ ∀ d, RankOK (leads D v d) m S := by
  refine ⟨must D v hD hv m S hs,?_⟩
  intro rank F g hu hg hn hz ho hc
  have eq : leading g = leads D v := by
    unfold leading
    simp only [ho,hc]
  apply T4 F g hg hn hz m hm
  · simp only [ho,hc]
    exact cm
  · rwa [eq]
  · rwa [eq,hu]
end AntPole.Progressions
#print axioms AntPole.Progressions.must
#print axioms AntPole.Progressions.iff_rank
