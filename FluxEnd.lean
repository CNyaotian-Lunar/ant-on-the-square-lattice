import FluxPath
namespace Ant.Site
noncomputable section
variable {P Q : Point → Prop} {x y d e : Point}
theorem fluxEnd (h : traceOn P adj x y) (g : traceOn Q (fun i j => near i j 1) d e)
    (sep : ∀ u v, P u → Q v → u ≠ v)
    (a : ∀ u, P u → d.1 ≤ u.1 ∧ u.1 < e.1)
    (b : ∀ v, Q v → x.2 < v.2 ∧ v.2 ≤ y.2) : False := by
  obtain ⟨F,m,l,r⟩ := fluxPath h sep
  have t : ∀ z, traceOn Q (fun i j => near i j 1) d z → F z = 0 := by
    intro z k
    induction k with
    | start => exact l d (fun u pu => (a u pu).1)
    | @more u v s j w ih =>
      have n := m u v s.last w j
      simp [turn,stepBit,(b u s.last).1,(b v w).1,
        not_lt.mpr (b u s.last).2,not_lt.mpr (b v w).2] at n
      linarith
  have q := r e (fun u pu => (a u pu).2)
  simp [stepBit,(b e g.last).1,not_lt.mpr (b e g.last).2,t e g] at q
theorem liftTrace {L : Point → Point → Prop} (h : traceOn P L x y) (a : ∀ i, P i → Q i) :
    traceOn Q L x y := by
  induction h with
  | start t => exact .start (a _ t)
  | more _ l e ih => exact ih.more l (a _ e)
theorem fluxExclude (h : traceOn P adj x y) (g : traceOn Q (fun i j => near i j 1) d e)
    (sep : ∀ u v, P u → Q v → u ≠ v)
    (a : ∀ u, P u → d.1 ≤ u.1 ∧ u.1 ≤ e.1)
    (b : ∀ v, Q v → x.2 ≤ v.2 ∧ v.2 ≤ y.2) : False := by
  let z : Point := (x.1,x.2-1)
  let w : Point := (e.1+1,e.2)
  let U := fun i => P i ∨ i = z
  let V := fun i => Q i ∨ i = w
  have p : P x := by
    clear a b sep g
    induction h with
    | start t => exact t
    | more _ _ _ ih => exact ih
  have l := (liftTrace h (Q := U) (fun _ t => .inl t)).pre (z := z) (.inr rfl)
    (by simp [adj,z])
  have r := (liftTrace g (Q := V) (fun _ t => .inl t)).more (v := w)
    (by simp [near,w]) (.inr rfl)
  apply fluxEnd l r
  · intro u v pu qv eq
    rcases pu with i|i <;> rcases qv with j|j
    · exact sep u v i j eq
    · have := a u i; have e1 := congrArg Prod.fst (eq.trans j); simp only [w] at e1; omega
    · have := b v j; have e1 := congrArg Prod.snd (eq.symm.trans i); simp only [z] at e1; omega
    · have := a x p; have e1 := congrArg Prod.fst (i.symm.trans (eq.trans j)); simp only [z,w] at e1; omega
  · intro u pu
    rcases pu with i|rfl
    · have := a u i; simp only [w]; omega
    · have := a x p; simp only [z,w]; omega
  · intro v qv
    rcases qv with j|rfl
    · have := b v j; simp only [z]; omega
    · have := b e g.last; simp only [z,w]; omega
#print axioms fluxExclude
end
end Ant.Site
