import FullCritical
import FullArm
open Filter Topology AntRadius ActualP1 AntCycle AntW AntBridge Real
noncomputable section
namespace AntGlue

theorem actual_from_boxes {r : ℕ → ℕ} {c δ b : ℝ}
    (hc : 1/4 < c) (hc1 : c < 1) (hd : 0 < δ) (hb : 0 < b)
    (hs : Crossing r c) (ht : Centroid r c)
    (hbox : ∀ᶠ m : ℕ in atTop, ∀ d : Bool, b ≤ crossProb c m d)
    (hstrip : ∀ᶠ n : ℕ in atTop, avg c (hit (shortCross n)) ≤ 1-δ) :
    (Tendsto (fun n => AntW.W n (r n) ^ (1 / (n : ℝ))) atTop (𝓝 ((1-c)/c)) ↔
      Tendsto (fun n => (r n : ℝ) / n) atTop atTop) ∧
    (∀ B : ℝ, (∀ᶠ n in atTop, AntW.W n (r n) * AntP1.odds c ^ n ≤ (n:ℝ)^B) →
      ∃ k : ℝ, 0 < k ∧ ∀ᶠ (n : ℕ) in atTop, k * log n * ((n:ℝ)/log n)^(1/(1-δ^4/8)) ≤ r n) := by
  obtain ⟨ha,ha1,C,hC,harm⟩ := single_arm (by linarith : 0 ≤ c) hc1.le hd hstrip
  rw [show δ^4/8 = δ^4/4/2 by ring]
  exact actual_from_critical hc hc1 ha ha1 hC hb hs ht hbox harm
end AntGlue
#print axioms AntGlue.actual_from_boxes
#check AntGlue.actual_from_boxes
#print ActualP1.Crossing
#print ActualP1.Centroid
#print AntCycle.crossProb
#print AntCycle.planarCross
#print AntCycle.panel
#print AntCycle.band
#print AntCycle.shortCross
#print AntCycle.Near
#print AntCycle.avg
#print AntCycle.mass
#print AntCycle.bit
#print AntW.W
