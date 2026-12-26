import Reversible
import Law
namespace Ant
open Direction MeasureTheory
noncomputable section
variable {p : ℚ} (hp : 0 < p) (lt : p < 1)
include hp lt

theorem expectPos {f : Field} (hf : cyl f) (h : ∀ ω, 0 ≤ f ω) : 0 ≤ expect p f := by
  let q : unitInterval := ⟨p,by exact_mod_cast hp.le,by exact_mod_cast lt.le⟩
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [← (Site.agreesLaw p q rfl f hf).2.2]
  exact integral_nonneg (fun u => Int.cast_nonneg.mpr (h _))

theorem walkBounds {f : Field} (hf : cyl f) :
    0 ≤ pairQ p f (walk8 f) ∧ pairQ p f (walk8 f) ≤ 8 * pairQ p f f ∧
    pairQ p (walk8 f) (walk8 f) ≤ 8 * pairQ p f (walk8 f) := by
  let F := fun ω => f ω * f ω
  let G := fun ω => f ω * walk8 f ω
  let H := fun ω => walk8 f ω * walk8 f ω
  have cf : cyl F := mulC hf hf
  have cg : cyl G := mulC hf (walkC hf)
  have ch : cyl H := mulC (walkC hf) (walkC hf)
  have upper : 0 ≤ expect p (fun ω => 8*F ω + walk8 F ω - 2*G ω) := by
    apply expectPos hp lt (diffC (sumC (scaleC 8 cf) (walkC cf)) (scaleC 2 cg))
    intro w
    simp only [F,G,walk8]
    nlinarith [sq_nonneg (f w - f (move w east)),sq_nonneg (f w - f (move w west)),
      sq_nonneg (f w - f (move w north)),sq_nonneg (f w - f (move w south))]
  have lower : 0 ≤ expect p (fun ω => 4*(walk8 F ω - 8*F ω) + 8*G ω - H ω) := by
    apply expectPos hp lt (diffC (sumC (scaleC 4 (diffC (walkC cf) (scaleC 8 cf)))
      (scaleC 8 cg)) ch)
    intro w
    let a := f (move w east)
    let b := f (move w west)
    let c := f (move w north)
    let d := f (move w south)
    change 0 ≤ 4*(4*(f w*f w)+a*a+b*b+c*c+d*d-8*(f w*f w))+
      8*(f w*(4*f w+a+b+c+d))-(4*f w+a+b+c+d)*(4*f w+a+b+c+d)
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  rw [ediff p (sumC (scaleC 8 cf) (walkC cf)) (scaleC 2 cg),esum p (scaleC 8 cf)
    (walkC cf),escale p 8 cf,stationary p cf,escale p 2 cg] at upper
  have cx := scaleC 4 (diffC (walkC cf) (scaleC 8 cf))
  rw [ediff p (sumC cx (scaleC 8 cg)) ch,esum p cx (scaleC 8 cg),
    escale p 4 (diffC (walkC cf) (scaleC 8 cf)),ediff p (walkC cf) (scaleC 8 cf),
    stationary p cf,escale p 8 cf,escale p 8 cg] at lower
  have pos := expectPos hp lt ch (fun ω => mul_self_nonneg _)
  norm_num at upper lower
  change 0 ≤ expect p G ∧ expect p G ≤ 8*expect p F ∧ expect p H ≤ 8*expect p G
  constructor
  · linarith
  constructor <;> linarith
#print axioms walkBounds
end
end Ant
