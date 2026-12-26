import Coarea
namespace Ant.Site
open MeasureTheory Finset
noncomputable section
theorem translateMean (q : ℚ) (p : unitInterval) (hp : (q:ℝ) = p.val)
    (x : Point) (f : Field) (hf : cyl f) :
    Agrees q p (fun ω => f (relative ω x)) := by
  obtain ⟨s,h⟩ := hf
  apply agreesLaw q p hp
  refine ⟨s.map (fun y => (x.1+y.1,x.2+y.2)),?_⟩
  intro ω η e
  apply h
  intro y hy
  exact e _ (List.mem_map.mpr ⟨y,hy,rfl⟩)

theorem squareMean (q : ℚ) (p : unitInterval) (hp : (q:ℝ) = p.val)
    (N n : ℕ) :
    Integrable (fun u => squareE N n (config p u)) law ∧
    (∫ u, squareE N n (config p u) ∂law) =
      (N:ℝ)^2 * (2 * (energyQ q (drift n) (8^n) : ℝ)) := by
  let f := localE (8^n) (drift n)
  have c : cyl f := localC _ (driftC n)
  have t (x : Point) := (translateMean q p hp x f c).2
  have mean (x : Point) : (∫ u, (f (relative (config p u) x):ℝ) ∂law) =
      2 * (energyQ q (drift n) (8^n) : ℝ) := by
    rw [(t x).2]
    have inj : Function.Injective (fun y : Point => (x.1+y.1,x.2+y.2)) := by
      intro i j e; simp at e; exact Prod.ext e.1 e.2
    have e : expect q (fun ω => f (relative ω x)) = expect q f :=
      changeCoords q _ inj c
    rw [e,localMean q _ (driftC n)]
    push_cast
    rfl
  unfold squareE
  refine ⟨integrable_finset_sum _ (fun i _ => (t i).1),?_⟩
  rw [integral_finset_sum _ (fun i _ => (t i).1)]
  simp only [mean,sum_const,nsmul_eq_mul,squareCard,Nat.cast_mul,pow_two]
#print axioms squareMean
end
end Ant.Site
