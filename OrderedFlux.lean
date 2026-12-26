import SmallBoxes
namespace Ant.Site
noncomputable section
theorem fluxPathBot {P Q : Point → Prop} {x y : Point} {E : Point} (h : traceOn P adj x y) (sep : ∀ u d, P u → Q d → u ≠ d) (low : ∀ u, P u → E.2 ≤ u.2) :
    ∃ F : Point → ℤ,
    (∀ d e, Q d → Q e → near d e 1 → F d - F e = turn x d e - turn y d e) ∧
    (∀ d : Point, (∀ u, P u → d.1 ≤ u.1) → F d = 0) ∧
    F E = 0 ∧ (∀ d : Point, (∀ u, P u → u.1 < d.1) → F d = stepBit y.2 d.2 - stepBit x.2 d.2) := by
  induction h with
  | start => exact ⟨fun _ => 0,by simp,by simp,by simp,by simp⟩
  | @more u v t l a ih =>
    obtain ⟨F,m,r,bot,s⟩ := ih
    refine ⟨fun d => F d + flux u v d,?_,?_,?_,?_⟩
    · intro d e j k z
      have w := fluxCell l z (sep _ _ t.last j) (sep _ _ t.last k) (sep _ _ a j) (sep _ _ a k)
      linarith [m d e j k z]
    · intro d j
      simp [flux,r d j,stepBit,not_lt.mpr (j u t.last)]
    · simp [flux,bot,stepBit,not_lt.mpr (low u t.last),not_lt.mpr (low v a)]
    · intro d j
      dsimp only
      rw [s d j,flux,show stepBit u.1 d.1 = 1 by simp [stepBit,j u t.last]]
      ring

theorem leftTurn {x d e : Point} (l : x.1 ≤ d.1) (r : x.1 ≤ e.1)
    (a : x ≠ d) (b : x ≠ e) (t : near d e 1) :
    turn x d e = stepBit x.2 e.2 - stepBit x.2 d.2 := by
  simp only [ne_eq,Prod.ext_iff,near] at *
  unfold turn stepBit
  split_ifs <;> omega
theorem orderedFlux {P Q : Point → Prop} {x y d e : Point}
    (h : traceOn P adj x y) (g : traceOn Q (fun i j => near i j 1) d e)
    (sep : ∀ u v, P u → Q v → u ≠ v)
    (a : ∀ u, P u → d.1 ≤ u.1 ∧ e.2 ≤ u.2)
    (b : ∀ v, Q v → x.1 ≤ v.1 ∧ v.2 ≤ y.2) (l : x.2 < d.2) : False := by
  obtain ⟨F,m,r,bot,rt⟩ := fluxPathBot h sep (fun u t => (a u t).2)
  have px : P x := by
    clear m l b rt
    induction h with
    | start t => exact t
    | more _ _ _ ih => exact ih
  have w : ∀ v, traceOn Q (fun i j => near i j 1) d v → F v + stepBit x.2 v.2 = 1 := by
    intro v t
    induction t with
    | start => simp [r d (fun u p => (a u p).1),stepBit,l]
    | @more i j k z q ih =>
      have f := m i j k.last q z
      rw [leftTurn (b i k.last).1 (b j q).1 (sep x i px k.last) (sep x j px q) z] at f
      have u : turn y i j = 0 := by
        simp [turn,stepBit,not_lt.mpr (b i k.last).2,not_lt.mpr (b j q).2]
      rw [u] at f
      linarith
  have z := w e g
  simp [bot,stepBit,not_lt.mpr (a x px).2] at z
#print axioms orderedFlux
end
end Ant.Site
