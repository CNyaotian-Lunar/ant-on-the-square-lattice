import TreeLaw
namespace Ant.Site
open MeasureTheory Finset
noncomputable section
theorem fixedCov (p : unitInterval) {f : Field} (h : ∀ ω η, f ω = f η) (g : Field) :
    joint p f g = 0 := by
  let z : Env := fun _ => false
  have e : evalAt p f = fun _ => (f z : ℝ) := by
    funext u
    unfold evalAt
    rw [h _ z]
  have t : evalAt p (fun ω => f ω*g ω) = fun u => (f z:ℝ)*evalAt p g u := by
    funext u
    unfold evalAt
    rw [Int.cast_mul,h (config p u) z]
  unfold joint meanAt
  rw [t,e,integral_const_mul,integral_const]
  simp

theorem osss {p : unitInterval} {s : Finset Point} {f g : Field} {r : Point → ℝ}
    (tree : Reads p s f r) (cf : cyl f) (bf : binaryF f)
    (cg : cyl g) (mg : rising g) :
    joint p f g ≤ budget p s g r := by
  induction tree generalizing g with
  | leaf fixed pos =>
    rw [fixedCov p fixed g]
    exact sum_nonneg (fun y hy => mul_nonneg (pos y hy) (influenceNonneg p y cg mg))
  | @node s f r x hx root a b next _ _ il ir =>
    have step (v : Bool) : binaryF (pin f x v) := fun ω => bf (put ω x v)
    have l (v : Bool) := il (pinC cf x false) (step false) (pinC cg x v) (pinRising mg x v)
    have h (v : Bool) := ir (pinC cf x true) (step true) (pinC cg x v) (pinRising mg x v)
    apply (hybrid p x cf cg bf mg).trans
    apply le_trans _ (budgetNode p x hx cg mg root next)
    apply add_le_add le_rfl
    apply mixMono
    · exact (mixMono p (l false) (l true)).trans_eq (budgetPin p x _ _ cg)
    · exact (mixMono p (h false) (h true)).trans_eq (budgetPin p x _ _ cg)
#print axioms osss
end
end Ant.Site
