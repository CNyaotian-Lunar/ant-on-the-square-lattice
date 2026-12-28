import Edge
import Schur
open AntW AntFlow AntPair
noncomputable section
namespace AntCut
variable {M N R D S : ℕ}
def delta (N R : ℕ) (x : Col M D → ℝ) := repair (cut N D x) R - cut N R x
theorem jointRepair (x : Col M D → ℝ) (hn : 0 < N) (hr : D+N ≤ R) (hs : N ≤ S) :
    AntExact.Low (repair (cut N D x) R) ∧
    ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ 1 ≤ a*b ∧
      sInf (potentials N R) = (a:ℝ) ∧ sInf (flows N S) = (b:ℝ) ∧
      (a:ℝ) ≤ layer N (repair (cut N D x) R) ∧
      layer N (repair (cut N D x) R) ≤ 16 * (mass x N + normSq (delta N R x)) := by
  have hg := low (cut N D x) hr
  obtain ⟨a,b,ha,hb,hab,he,hf,_⟩ := AntMin.joint (show N ≤ R by omega) hs
  refine ⟨hg,a,b,ha,hb,hab,he,hf,he ▸ minimum hg,?_⟩
  have h := addTop (cut N R x) (delta N R x) hn
  rw [show cut N R x + delta N R x = repair (cut N D x) R by unfold delta; abel] at h
  linarith [topCut x hn (show D ≤ R by omega),top (delta N R x) hn,mass_le (delta N R x) N]

theorem actualSchur (x : Col M D → ℝ) (hn : 0 < N) (hr : D+N ≤ R)
    (A : Col N R → LowIdx N D → ℝ) {L K : ℝ} (hl : 0 < L)
    (ha : ∀ i, ∑ j, |A i j| ≤ L) (hb : ∀ j, ∑ i, |A i j| ≤ K)
    (he : ∀ i, delta N R x i = ∑ j, A i j * lowVec (cut N D x) j) :
    sInf (potentials N R) ≤ 16 * (mass x N + L*K * lowEnergy N x) := by
  apply finiteBound x hn (by omega) A hl ha hb
  rw [← funext he,delta,add_sub_cancel]
  exact low _ hr
#print axioms jointRepair
#print axioms actualSchur
end AntCut
