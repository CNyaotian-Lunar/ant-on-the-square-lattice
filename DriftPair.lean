import ActualLaw
namespace Ant
noncomputable section

theorem pairDrift (p : ℚ) (n : ℕ) {f : Field} (hf : cyl f) :
    pairQ p f (drift (n+1)) = 8 * pairQ p f (drift n) - pairQ p f (walkN flux n) := by
  have e : (fun ω => f ω * drift (n+1) ω) =
      (fun ω => 8*(f ω*drift n ω) - f ω*walkN flux n ω) := by
    funext ω
    rw [driftDiff]; ring
  unfold pairQ
  rw [e,ediff p (scaleC 8 (mulC hf (driftC n))) (mulC hf (walkNC fluxC n)),
    escale p _ (mulC hf (driftC n))]
  norm_num

theorem driftNeg {p : ℚ} (hp : 0 < p) (lt : p < 1) (i n : ℕ) :
    pairQ p (walkN flux i) (drift n) ≤ 0 := by
  induction n with
  | zero =>
    have e : (fun ω => walkN flux i ω * drift 0 ω) = mono [] 0 := by
      funext ω; simp [drift,mono]
    simp [pairQ,e,expectMono p [] 0 (by simp)]
  | succ n ih =>
    rw [pairDrift p n (walkNC fluxC i),rawForm]
    linarith [(rawStep hp lt (n+i)).1]

def energyQ (p : ℚ) (f : Field) (m : ℤ) :=
  (m:ℚ)^2 * p^2 + 2*m*pairQ p flux f + 8*pairQ p f f - pairQ p f (walk8 f)

theorem driftEnergy {p : ℚ} (hp : 0 < p) (lt : p < 1) (n : ℕ) :
    energyQ p (drift n) (8^n) ≤ ((8:ℚ)^n)^2 * p^2 + 8^n * XJ p n := by
  have e : (fun ω => drift n ω * drift (n+1) ω) =
      fun ω => drift n ω * walk8 (drift n) ω - (8:ℤ)^n * (flux ω * drift n ω) := by
    funext ω
    rw [drift]; ring
  have eq := pairDrift p n (driftC n)
  unfold pairQ at eq
  have a := mulC (driftC n) (walkC (driftC n))
  have b := mulC fluxC (driftC n)
  rw [e,ediff p a (scaleC _ b),escale p _ b] at eq
  have neg := driftNeg hp lt n n
  rw [pairSym] at neg
  unfold energyQ XJ pairQ
  unfold pairQ at neg
  push_cast at eq ⊢
  linarith
#print axioms driftEnergy
end
end Ant
