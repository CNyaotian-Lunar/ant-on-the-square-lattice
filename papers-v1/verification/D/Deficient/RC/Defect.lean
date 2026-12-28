import Tags
noncomputable section
namespace AntPole.Counter
open PowerSeries Mixed Connect Fourier
variable {K γ : Type*} [Field K] [DecidableEq K] [CharZero K] [Fintype γ]

theorem counterexample (D : γ → ℕ) (v : γ → K) (hD : ∀ i, 0 < D i)
    (hv : ∀ i, v i ≠ 0) (m : ℕ) (S : Finset ℕ)
    (bad : ¬ ∀ d, RankOK (leads D v d) m S) :
    ∃ (F : ℕ → Rat K) (E : ℕ → Finset K) (g : γ → PowerSeries K),
      (∀ n x, x ∈ E n ↔ New F n x) ∧
      (∀ n, (E n).card = if n % m ∈ S then n+1 else 0) ∧
      (∀ s < m, (∀ M : ℕ, ∃ k, M < (E (m*k+s)).card) ↔ s ∈ S) ∧
      Function.Injective g ∧ (∀ i, g i ≠ 0) ∧ (∀ i, constantCoeff (g i) = 0) ∧
      (∀ i, (g i).order.toNat = D i) ∧ (∀ i, coeff (D i) (g i) = v i) ∧
      ∃ p : MvPolynomial γ (PowerSeries (Polynomial K)), p ≠ 0 ∧
        MvPolynomial.eval (fun i => substituted (g i) F) (MvPolynomial.map embed p) = 0 := by
  classical
  unfold RankOK at bad
  push_neg at bad
  obtain ⟨d,a,ha,hbad⟩ := bad
  let J := ↥(block (leads D v d) m a)
  have rep (x : J) : ∃ i, D i = d ∧ v i = x.val := by
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (Finset.mem_filter.mp x.property).1
    exact ⟨i,(Finset.mem_filter.mp hi).2,e⟩
  let e := fun x => Classical.choose (rep x)
  have de (x : J) : D (e x) = d := (Classical.choose_spec (rep x)).1
  have ve (x : J) : v (e x) = x.val := (Classical.choose_spec (rep x)).2
  have hin : Function.Injective (fun x => v (e x)) := by
    intro x y h
    exact Subtype.ext (by rw [← ve,← ve]; exact h)
  have hd : 0 < d := by
    obtain ⟨b,hb,_⟩ := Finset.mem_image.mp ha
    obtain ⟨i,hi,_⟩ := Finset.mem_image.mp hb
    rw [← (Finset.mem_filter.mp hi).2]
    exact hD i
  obtain ⟨g,hg,hn,hz,ho,hc,he⟩ := extend D v hD hv e hin
  refine ⟨sample K m S,points K m S,g,fun n => (counted K m S n).1,
    fun n => (counted K m S n).2,residues K m S,hg,hn,hz,ho,hc,?_⟩
  apply dependent _ _ (fun x : J => x.val) e (fun _ _ h => hin (congrArg v h)) d hd
    (fun x => by rw [he,de,ve]) m S a (fun x => (Finset.mem_filter.mp x.property).2) hbad
  intro n h
  rw [sample,if_neg h]

end AntPole.Counter
#print axioms AntPole.Counter.counterexample

