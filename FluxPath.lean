import FluxCell
namespace Ant.Site
noncomputable section
inductive traceOn (P : Point → Prop) (L : Point → Point → Prop) (x : Point) : Point → Prop
| start : P x → traceOn P L x x
| more {u v} : traceOn P L x u → L u v → P v → traceOn P L x v
variable {P Q : Point → Prop} {L : Point → Point → Prop} {x y : Point}
theorem traceOn.last (h : traceOn P L x y) : P y := by
  cases h with
  | start a => exact a
  | more _ _ a => exact a
theorem traceOn.pre {z : Point} (h : traceOn P L x y) (a : P z) (b : L z x) :
    traceOn P L z y := by
  induction h with
  | start c => exact .more (.start a) b c
  | more _ l e ih => exact .more ih l e
theorem fluxPath (h : traceOn P adj x y) (sep : ∀ u d, P u → Q d → u ≠ d) :
    ∃ F : Point → ℤ,
    (∀ d e, Q d → Q e → near d e 1 → F d - F e = turn x d e - turn y d e) ∧
    (∀ d : Point, (∀ u, P u → d.1 ≤ u.1) → F d = 0) ∧
    (∀ d : Point, (∀ u, P u → u.1 < d.1) → F d = stepBit y.2 d.2 - stepBit x.2 d.2) := by
  induction h with
  | start => exact ⟨fun _ => 0,by simp,by simp,by simp⟩
  | @more u v t l a ih =>
    obtain ⟨F,m,r,s⟩ := ih
    refine ⟨fun d => F d + flux u v d,?_,?_,?_⟩
    · intro d e j k z
      have w := fluxCell l z (sep _ _ t.last j) (sep _ _ t.last k) (sep _ _ a j) (sep _ _ a k)
      linarith [m d e j k z]
    · intro d j
      simp [flux,r d j,stepBit,not_lt.mpr (j u t.last)]
    · intro d j
      dsimp only
      rw [s d j,flux,show stepBit u.1 d.1 = 1 by simp [stepBit,j u t.last]]
      ring
#print axioms fluxPath
end
end Ant.Site
