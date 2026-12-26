import WalkOrder
namespace Ant
noncomputable section

theorem discrQ (a b c : ℚ) (hc : 0 ≤ c)
    (h : ∀ m n : ℤ, 0 ≤ (m:ℚ)^2*a + 2*m*n*b + (n:ℚ)^2*c) :
    b*b ≤ a*c := by
  have pos (x : ℚ) : 0 ≤ a + 2*x*b + x^2*c := by
    have u := h x.den x.num
    have d : 0 < (x.den:ℚ) := by exact_mod_cast x.den_pos
    have e : (x.num:ℚ) = x * x.den := by
      rw [← div_eq_iff d.ne',Rat.num_div_den]
    rw [e] at u
    push_cast at u
    apply nonneg_of_mul_nonneg_left _ (pow_pos d 2)
    linarith
  rcases hc.eq_or_lt with z|p
  · rw [← z,mul_zero]
    by_cases w : b = 0
    · simp [w]
    have e := pos (-(a+1)/(2*b))
    rw [← z,mul_zero,add_zero] at e
    have y : 2*(-(a+1)/(2*b))*b = -(a+1) := by field_simp
    linarith
  · have e := pos (-b/c)
    field_simp at e
    linarith

theorem squareTest (p : ℚ) (f g u v : Field) (hf : cyl f) (hg : cyl g)
    (hu : cyl u) (hv : cyl v) (sym : pairQ p f v = pairQ p g u)
    (m n : ℤ) :
    pairQ p (fun w => m*f w+n*g w) (fun w => m*u w+n*v w) =
      (m:ℚ)^2*pairQ p f u+2*m*n*pairQ p f v+(n:ℚ)^2*pairQ p g v := by
  let a := fun w => f w*u w
  let b := fun w => f w*v w
  let c := fun w => g w*u w
  let d := fun w => g w*v w
  have ha : cyl a := mulC hf hu
  have hb : cyl b := mulC hf hv
  have hc : cyl c := mulC hg hu
  have hd : cyl d := mulC hg hv
  have eq : (fun w => (m*f w+n*g w)*(m*u w+n*v w)) =
      fun w => m*(m*a w+n*b w)+n*(m*c w+n*d w) := by
    funext w; unfold a b c d; ring
  unfold pairQ at *
  rw [eq,expectLin p (sumC (scaleC m ha) (scaleC n hb)) (sumC (scaleC m hc) (scaleC n hd)),
    expectLin p ha hb,expectLin p hc hd]
  unfold a b c d
  rw [sym]
  ring
theorem pairIneq {p : ℚ} (hp : 0 < p) (lt : p < 1)
    {f g : Field} (hf : cyl f) (hg : cyl g) :
    pairQ p f g * pairQ p f g ≤ pairQ p f f * pairQ p g g ∧
    pairQ p f (walk8 g) * pairQ p f (walk8 g) ≤
      pairQ p f (walk8 f) * pairQ p g (walk8 g) := by
  constructor
  · apply discrQ _ _ (pairQ p g g) (expectPos hp lt (mulC hg hg) (fun w => mul_self_nonneg _))
    intro m n
    rw [← squareTest p f g f g hf hg hf hg (pairSym p f g)]
    have h := sumC (scaleC m hf) (scaleC n hg)
    exact expectPos hp lt (mulC h h) (fun w => mul_self_nonneg _)
  · apply discrQ _ _ _ (walkBounds hp lt hg).1
    intro m n
    rw [← squareTest p f g _ _ hf hg (walkC hf) (walkC hg)
      ((pairWalk p hf hg).trans (pairSym _ _ _))]
    have e : (fun w => m*walk8 f w+n*walk8 g w) = walk8 (fun w => m*f w+n*g w) := by
      funext w; unfold walk8; ring
    rw [e]
    exact (walkBounds hp lt (sumC (scaleC m hf) (scaleC n hg))).1
#print axioms pairIneq
#print axioms discrQ
#print axioms squareTest
end
end Ant
