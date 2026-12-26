import PairCS
namespace Ant
noncomputable section
def fluxPair (p : ℚ) (n : ℕ) := pairQ p flux (walkN flux n)
theorem rawForm (p : ℚ) (i j : ℕ) :
    pairQ p (walkN flux i) (walkN flux j) = fluxPair p (j+i) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [walkN,← pairWalk p (walkNC fluxC i) (walkNC fluxC j)]
    exact (ih (j+1)).trans (by rw [show j+1+i = j+(i+1) by omega])

theorem rawStep {p : ℚ} (hp : 0 < p) (lt : p < 1) (n : ℕ) :
    0 ≤ fluxPair p n ∧ fluxPair p (n+1) ≤ 8 * fluxPair p n ∧
    fluxPair p (n+1) * fluxPair p (n+1) ≤ fluxPair p n * fluxPair p (n+2) := by
  let i := n / 2
  let x := walkN flux i
  have h : cyl x := walkNC fluxC i
  have b : pairQ p x x = fluxPair p (i+i) := rawForm p i i
  have c : pairQ p x (walk8 x) = fluxPair p (i+1+i) := rawForm p i (i+1)
  have d : pairQ p (walk8 x) (walk8 x) = fluxPair p (i+1+(i+1)) := rawForm p (i+1) (i+1)
  have e : pairQ p (walk8 x) (walk8 (walk8 x)) = fluxPair p (i+2+(i+1)) :=
    rawForm p (i+1) (i+2)
  have t := walkBounds hp lt h
  have v := pairIneq hp lt h (walkC h)
  rcases (show n=i+i ∨ n=i+i+1 by unfold i; omega) with ev|od
  · rw [show n+1=i+1+i by omega,show n+2=i+1+(i+1) by omega,ev,← b,← c,← d]
    exact ⟨expectPos hp lt (mulC h h) (fun w => mul_self_nonneg _),t.2.1,v.1⟩
  · rw [show n+1=i+1+(i+1) by omega,show n+2=i+2+(i+1) by omega,
      show n=i+1+i by omega,← c,← d,← e]
    have g := v.2
    rw [pairWalk p h (walkC h)] at g
    exact ⟨t.1,t.2.2,g⟩

theorem rawRenew (p : ℚ) (n : ℕ) : renewal p n = fluxPair p n / (8^(n+1)*p^2) := by
  unfold fluxPair pairQ renewal
  rw [corrE,← normalization]
  rw [mul_comm (8^(n+1):ℚ),mul_div_mul_right _ _ (by positivity)]
#print axioms rawStep
#print axioms rawRenew
end
end Ant
