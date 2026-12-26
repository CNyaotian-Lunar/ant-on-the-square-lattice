import Light
namespace Ant.Site
open MeasureTheory Real
noncomputable section
def shade (x : Point) (n : ℕ) (ω : Env) := reaches ω x n

theorem brightSmall (p : unitInterval) (n : ℕ) : prob p (bright origin n) ≤ p.val := by
  have s : {u | bright origin n (config p u)} ⊆ allOn p {origin} := by
    rintro u ⟨y,h,_⟩
    have e : config p u origin = true := ((equiv _ _ _).mp h).1
    simpa [allOn,Set.mem_pi,config] using e
  exact (measureReal_mono s (measure_ne_top _ _)).trans (by simp [probOn])

theorem shadeSmall (p : unitInterval) (x : Point) (n : ℕ) (hn : 1 < n) :
    prob p (shade x n) ≤ 1-p.val := by
  have s : {u | shade x n (config p u)} ⊆ allOff p {x} := by
    intro u h
    obtain ⟨y,k,t⟩ := Or.resolve_left h (not_le.mpr hn)
    have e : config p u x = false := by
      clear t
      induction k with
      | start a => exact a
      | more _ _ _ ih => exact ih
    simpa [allOff,Set.mem_pi,config] using e
  exact (measureReal_mono s (measure_ne_top _ _)).trans (by simp [probOff])

def VarianceGain (p : unitInterval) (P : Env → Prop) (G K : ℝ) :=
  K * (prob p P * (1-prob p P)) ≤ G

theorem derivGain {p : unitInterval} {P : Env → Prop} {G K : ℝ}
    (h : VarianceGain p P G K) (k : 0 ≤ K)
    (q : prob p P ≤ p.val ∨ prob p P ≤ 1-p.val) :
    K * prob p P * (p.val*(1-p.val)) ≤ G := by
  apply le_trans _ h
  rw [mul_assoc]
  have t : 0 ≤ prob p P := measureReal_nonneg
  apply mul_le_mul_of_nonneg_left _ k
  apply mul_le_mul_of_nonneg_left _ t
  rcases q with l|r
  · nlinarith [p.property.2]
  · nlinarith [sq_nonneg p.val]
#print axioms brightSmall
#print axioms shadeSmall
#print axioms derivGain
end
end Ant.Site
