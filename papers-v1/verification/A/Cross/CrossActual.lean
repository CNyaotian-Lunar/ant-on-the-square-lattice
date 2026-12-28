import CrossLimit
import FullBoxes
open Filter Topology AntRadius ActualP1 AntCycle AntW AntBridge Real
noncomputable section
namespace AntGlue

def ManyPaths (c : ℝ) : Prop :=
  ∀ d : ℝ, c < d → d < 1 → ∃ η : ℝ, 0 < η ∧ Tendsto (packProb d η) atTop (𝓝 1)

theorem uniform_weighted {N R : ℕ} {p η : ℝ} (hp : 0 < p) (hu : p < 1)
    (hη : 0 ≤ η) (hpacks : Tendsto (packProb p η) atTop (𝓝 1)) (x : Col N R → ℝ) :
    η^2/(2*p^2) ≤ weighted x p := by
  rw [← weighted_eq hp hu x]
  exact pack_limit hp hu.le hη hpacks _

theorem crossing_of_paths {r : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c) (hs : ManyPaths c) :
    Crossing r c := by
  intro d hd hu
  obtain ⟨η,hη,hp⟩ := hs d hd hu
  have h := hc.trans_lt hd
  exact ⟨η^2/(2*d^2),by positivity,Eventually.of_forall fun _ x _ => uniform_weighted h hu hη.le hp x⟩

theorem actual_from_packing {r : ℕ → ℕ} {c δ b : ℝ}
    (hc : 1/4 < c) (hc1 : c < 1) (hd : 0 < δ) (hb : 0 < b)
    (hs : ManyPaths c) (ht : Centroid r c)
    (hbox : ∀ᶠ m : ℕ in atTop, ∀ d : Bool, b ≤ crossProb c m d)
    (hstrip : ∀ᶠ n : ℕ in atTop, avg c (hit (shortCross n)) ≤ 1-δ) :
    (Tendsto (fun n => AntW.W n (r n) ^ (1 / (n : ℝ))) atTop (𝓝 ((1-c)/c)) ↔
      Tendsto (fun n => (r n : ℝ) / n) atTop atTop) ∧
    (∀ B : ℝ, (∀ᶠ n in atTop, AntW.W n (r n) * AntP1.odds c ^ n ≤ (n:ℝ)^B) →
      ∃ k : ℝ, 0 < k ∧ ∀ᶠ (n : ℕ) in atTop, k * log n * ((n:ℝ)/log n)^(1/(1-δ^4/8)) ≤ r n) :=
  actual_from_boxes hc hc1 hd hb (crossing_of_paths (by linarith) hs) ht hbox hstrip
end AntGlue
#print axioms AntGlue.actual_from_packing
#check AntGlue.actual_from_packing
#print AntGlue.ManyPaths
#print AntCycle.packProb
#print AntCycle.channels
#print AntCycle.leftRight
#print AntCycle.flat
#print AntCycle.Walk
#print ActualP1.Centroid
#print AntW.W
