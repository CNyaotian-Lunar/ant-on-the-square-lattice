import Fiber
noncomputable section
namespace AntPole.Fourier
open Connect PowerSeries
variable {K γ α β : Type*} [Field K] [DecidableEq K] [CharZero K]
  [DecidableEq γ] [Fintype γ] [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

structure Test (m : γ → ℕ) (v : γ → K) (l : ℕ) (S : Finset ℕ) : Prop where
  sml : ∀ d, ResidueRank.SML (Rat K) ↥(classes (leads m v d) l)
  sep : ∀ d, Separated (leads m v d) l
  rank : ∀ d, RankOK (leads m v d) l S

set_option maxHeartbeats 1300000 in
theorem independent (F : ℕ → Rat K) (m : γ → ℕ) (hm : ∀ i, 0 < m i)
    (u : γ → PowerSeries K) (hc : ∀ i, constantCoeff (u i) ≠ 0)
    (hg : Function.Injective (fun i => X ^ m i * u i))
    (ord : α → ℕ) (ho : Function.Injective ord) (o : β → ℕ) (hb : Function.Injective o)
    (l : ℕ) (S : Finset ℕ) (hl : 0 < l)
    (data : Test m (fun i => constantCoeff (u i)) l S)
    (E : ℕ → Finset K) (fresh : ∀ n, ∀ a ∈ E n, New F n a)
    (hun : ∀ s ∈ S, ∀ M : ℕ, ∃ k, M < (E (l*k+s)).card) :
    let U := fun i => constants (u i)
    let v := Minimal.family (sub m U) ord (jets F o)
    ∀ p : MvPolynomial (β × γ × α) (PowerSeries (Polynomial K)),
      MvPolynomial.eval v (MvPolynomial.map embed p) = 0 → p = 0 := by
  intro U v q he
  by_contra hn
  have e (i) : constantCoeff (U i) = Polynomial.C (constantCoeff (u i)) := by
    rw [← coeff_zero_eq_constantCoeff,← coeff_zero_eq_constantCoeff]
    exact coeff_map _ _ _
  have hU (i) : constantCoeff (U i) ≠ 0 := by
    rw [e]
    exact (map_ne_zero_iff _ Polynomial.C_injective).mpr (hc i)
  have hsub : Function.Injective (fun i => X ^ m i * U i) := by
    intro i j hij
    apply hg
    apply PowerSeries.map_injective _ Polynomial.C_injective
    simpa only [map_mul,map_pow,constants,map_X,U] using hij
  have nr (i j) (_ : m i = m j) : constantCoeff (U i)^1 = constantCoeff (U j)^1 →
      constantCoeff (U i) = constantCoeff (U j) := by simp
  obtain ⟨p,d,r,B,_,_,hp,_,late⟩ :=
    bridge F m hm U hU hsub ord ho o hb 1 0 Nat.one_pos nr ⟨q,hn,he⟩
  let c := arrange o (extracted m U ord o F p d r)
  obtain ⟨Z,hZ⟩ := scalar_span m u ord o F p d r
  obtain ⟨M,hM⟩ := uniform Z
  let T := leads m (fun i => constantCoeff (u i)) d
  have hT (x) (hx : x ∈ T) : x ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hc i
  obtain ⟨Q,hQ⟩ := represent m u hc ord o F p d r B
  have rep (n) : c n (o B) = ∑ x ∈ T, algebraMap K (Rat K) x ^ n * (Q x).eval (n : Rat K) := by
    unfold c
    rw [arrange_at o hb]
    exact hQ n
  have bd (n) (hn : n ≥ r+1) (hne : c n (o B) ≠ 0) : (E n).card ≤ M :=
    hM (E n) (F n) (c n) (o B) (fun b _ => hZ _ b) hne (fun a ha => (fresh n a ha).1)
      (fun a ha => (hp n hn).reg (fresh n a ha).2)
  have zero := annihilate T l S (data.sml d) hl hT (data.sep d) (data.rank d)
    Q (fun n => c n (o B)) rep (fun n => (E n).card) M (r+1) hun bd
  obtain ⟨k,_,hne⟩ := late 0
  exact hne (zero _)
end AntPole.Fourier
#print axioms AntPole.Fourier.independent
