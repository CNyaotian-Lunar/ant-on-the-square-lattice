import Compress
import RatioStep
namespace Ant.Kaluza
open Ant.Compression
noncomputable section
variable {V : Type} (B : V → V → ℝ) (A : V → V)

structure PositiveStep : Prop where
  sym : ∀ x y, B (A x) y = B x (A y)
  pos : ∀ x, 0 ≤ B x (A x)
  le : ∀ x, B x (A x) ≤ B x x
  sq : ∀ x, B (A x) (A x) ≤ B x (A x)
  cs : ∀ x y, B x y * B x y ≤ B x x * B y y
  csa : ∀ x y, B x (A y) * B x (A y) ≤ B x (A x) * B y (A y)

def momentsOf (v : V) (n : ℕ) := B v (powApply A v n)

theorem forms (h : PositiveStep B A) (v : V) (i j : ℕ) :
    B (powApply A v i) (powApply A v j) = momentsOf B A v (j+i) :=
  Ant.Compression.move B A h.sym v i j

theorem opMoments (h : PositiveStep B A) (v : V) : Moments (momentsOf B A v) := by
  have pair (n : ℕ) :
      0 ≤ momentsOf B A v n ∧ momentsOf B A v (n+1) ≤ momentsOf B A v n ∧
        momentsOf B A v (n+1) * momentsOf B A v (n+1) ≤
        momentsOf B A v n * momentsOf B A v (n+2) := by
    let i := n / 2
    let x := powApply A v i
    have b : B x x = momentsOf B A v (i+i) := forms B A h v i i
    have c : B x (A x) = momentsOf B A v (i+1+i) := forms B A h v i (i+1)
    have d : B (A x) (A x) = momentsOf B A v (i+1+(i+1)) := forms B A h v (i+1) (i+1)
    have e : B (A x) (A (A x)) = momentsOf B A v (i+2+(i+1)) := forms B A h v (i+1) (i+2)
    have f : B x (A (A x)) = B (A x) (A x) := (h.sym x (A x)).symm
    rcases (show n=i+i ∨ n=i+i+1 by unfold i; omega) with ev|od
    · rw [show n+1=i+1+i by omega,show n+2=i+1+(i+1) by omega,ev,← b,← c,← d]
      exact ⟨(h.pos x).trans (h.le x),h.le x,h.cs x (A x)⟩
    · rw [show n+1=i+1+(i+1) by omega,show n+2=i+2+(i+1) by omega,
        show n=i+1+i by omega,← c,← d,← e]
      have g := h.csa x (A x)
      rw [f] at g
      exact ⟨h.pos x,h.sq x,g⟩
  exact ⟨fun n => (pair n).1,fun n => (pair n).2.1,fun n => (pair n).2.2⟩
#print axioms opMoments
end
end Ant.Kaluza
