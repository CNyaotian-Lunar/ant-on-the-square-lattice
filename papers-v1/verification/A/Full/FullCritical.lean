import ExploreRadial
import Rectangles
open Filter Topology AntRadius ActualP1 AntCycle AntW AntBridge Real
noncomputable section
namespace AntGlue

theorem actual_from_critical {r : ℕ → ℕ} {c α C b : ℝ}
    (hc : 1/4 < c) (hc1 : c < 1) (hα : 0 < α) (hα1 : α < 1)
    (hC : 0 ≤ C) (hb : 0 < b)
    (hs : Crossing r c) (ht : Centroid r c)
    (hbox : ∀ᶠ m : ℕ in atTop, ∀ d : Bool, b ≤ crossProb c m d)
    (harm : ∀ k : ℕ, avg c (hit (radial k)) ≤ C * ((k:ℝ)+1)^(-α)) :
    (Tendsto (fun n => AntW.W n (r n) ^ (1 / (n : ℝ))) atTop (𝓝 ((1-c)/c)) ↔
      Tendsto (fun n => (r n : ℝ) / n) atTop atTop) ∧
    (∀ B : ℝ, (∀ᶠ n in atTop, AntW.W n (r n) * AntP1.odds c ^ n ≤ (n:ℝ)^B) →
      ∃ k : ℝ, 0 < k ∧ ∀ᶠ (n : ℕ) in atTop, k * log n * ((n:ℝ)/log n)^(1/(1-α/2)) ≤ r n) := by
  obtain ⟨ε,he,h⟩ := from_critical hα.le hα1 (by linarith : 0 < c) hc1 hC hb hbox harm
  refine from_rectangles hc hc1 (by linarith : 0 < 1-α/2) (by linarith) he
    (lt_min (by linarith : 0 < b/4) zero_lt_one) (min_le_right _ _) hs ht ?_
  exact h.mono fun m hm d => (min_le_left _ _).trans (hm d)
end AntGlue
#print axioms AntGlue.actual_from_critical
#check AntGlue.actual_from_critical
#print ActualP1.Crossing
#print ActualP1.Centroid
#print AntCycle.crossProb
#print AntCycle.planarCross
#print AntCycle.radial
#print AntW.W
