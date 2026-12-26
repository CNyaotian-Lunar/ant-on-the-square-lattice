import PinCov
namespace Ant.Site
noncomputable section
def mix (p : unitInterval) (a b : ℝ) := (1-p.val)*a + p.val*b

theorem mixMono (p : unitInterval) {a b c d : ℝ} (u : a ≤ c) (v : b ≤ d) :
    mix p a b ≤ mix p c d :=
  add_le_add (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr p.property.2))
    (mul_le_mul_of_nonneg_left v p.property.1)

theorem hybrid (p : unitInterval) (x : Point) {f g : Field}
    (cf : cyl f) (cg : cyl g) (bf : binaryF f) (mg : rising g) :
    joint p f g ≤ covAt p g x +
    mix p (mix p (joint p (pin f x false) (pin g x false))
                 (joint p (pin f x false) (pin g x true)))
          (mix p (joint p (pin f x true) (pin g x false))
                 (joint p (pin f x true) (pin g x true))) := by
  let a := pin f x false
  let b := pin f x true
  let c := pin g x false
  let d := pin g x true
  have ca : cyl a := pinC cf x false
  have cb : cyl b := pinC cf x true
  have cc : cyl c := pinC cg x false
  have cd : cyl d := pinC cg x true
  have z : meanAt p (fun ω => b ω*d ω - b ω*c ω) ≤
      meanAt p (fun ω => a ω*d ω - a ω*c ω) + (meanAt p d - meanAt p c) := by
    rw [← meansub p cd cc, ← meanadd p (diffC (mulC ca cd) (mulC ca cc)) (diffC cd cc)]
    apply meanMono p (diffC (mulC cb cd) (mulC cb cc))
      (sumC (diffC (mulC ca cd) (mulC ca cc)) (diffC cd cc))
    intro ω
    have u : b ω - a ω ≤ 1 := by
      exact (sub_le_self _ (bf (put ω x false)).1).trans (bf (put ω x true)).2
    have v : 0 ≤ d ω - c ω := sub_nonneg.mpr (mg x ω)
    linarith [mul_le_mul_of_nonneg_right u v]
  rw [meansub p (mulC cb cd) (mulC cb cc),meansub p (mulC ca cd) (mulC ca cc)] at z
  have w := mul_le_mul_of_nonneg_left z (mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2))
  unfold joint mix
  rw [influence p x cg,meanPin p x (mulC cf cg),meanPin p x cf,meanPin p x cg]
  have t (v : Bool) : pin (fun ω => f ω*g ω) x v = fun ω => pin f x v ω * pin g x v ω := rfl
  rw [t,t]
  unfold a b c d at w
  linarith
#print axioms hybrid
end
end Ant.Site
