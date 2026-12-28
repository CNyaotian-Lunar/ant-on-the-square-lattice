import TrialCentroid
open Filter Topology AntRadius ActualP1 AntCycle AntW AntBridge Real AntTrial
noncomputable section
namespace AntGlue
theorem actual_from_decay {r : ℕ → ℕ} {c δ b : ℝ}
    (hc : 1/4 < c) (hc1 : c < 1) (hd : 0 < δ) (hb : 0 < b)
    (hs : ManyPaths c) (ht : SizeDecay c)
    (hbox : ∀ᶠ m : ℕ in atTop, ∀ d : Bool, b ≤ crossProb c m d)
    (hstrip : ∀ᶠ n : ℕ in atTop, avg c (hit (shortCross n)) ≤ 1-δ) :
    (Tendsto (fun n => AntW.W n (r n) ^ (1 / (n : ℝ))) atTop (𝓝 ((1-c)/c)) ↔
      Tendsto (fun n => (r n : ℝ) / n) atTop atTop) ∧
    (∀ B : ℝ, (∀ᶠ n in atTop, AntW.W n (r n) * AntP1.odds c ^ n ≤ (n:ℝ)^B) →
      ∃ k : ℝ, 0 < k ∧ ∀ᶠ (n : ℕ) in atTop, k * log n * ((n:ℝ)/log n)^(1/(1-δ^4/8)) ≤ r n) :=
  actual_from_packing hc hc1 hd hb hs (centroid_of_decay hc1 ht) hbox hstrip
end AntGlue
#print axioms AntGlue.actual_from_decay
#check AntGlue.actual_from_decay
#print AntGlue.ManyPaths
#print AntCycle.packProb
#print AntCycle.channels
#print AntCycle.leftRight
#print AntCycle.flat
#print AntCycle.Walk
#print AntTrial.SizeDecay
#print AntTrial.Tail
#print AntTrial.world
#print AntCycle.shortCross
#print AntCycle.crossProb
#print AntW.W

