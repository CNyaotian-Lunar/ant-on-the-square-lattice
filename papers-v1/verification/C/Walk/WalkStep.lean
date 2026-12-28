import ThreeFive
open AntCycle AntTrial AntAbe AntBK MeasureTheory Axis Finset Classical
noncomputable section
namespace Walk
variable (q : Param) (S : Finset Plane) (a b : Plane)
lemma point : F q S a b ≤ q.p := by
  rw [F_eq]
  have e := prob_bits q.hp.le q.hu.le {a} true
  rw [card_singleton,pow_one] at e
  apply le_trans _ (le_of_eq e)
  exact measureReal_mono fun w h z hz => by
    rw [mem_singleton.mp hz]
    exact (Conn.start h).2
lemma sep (hne : a ≠ b) (w : ↥S → Bool) (h : access S a b w) :
    ∃ i ∈ neighbors a, Separate (access S a a) (access S i b) w := by
  cases Conn.simple h with
  | stay => exact (hne rfl).elim
  | @step _ _ i _ ha hn t =>
    have g := (Simple.conn t).start
    refine ⟨i,(adjacent_iff _ _).mpr ⟨hn,g.2⟩,?_⟩
    let u := fun j : ↥S => if j.val = a then w j else false
    let v := fun j : ↥S => if j.val = a then false else w j
    refine ⟨u,v,?_,?_,?_,Conn.stay ?_,(Simple.conn t).mono ?_⟩
    · intro j; unfold u; split <;> simp
    · intro j; unfold v; split <;> simp
    · intro j; by_cases e : j.val = a <;> simp [u,v,e]
    · obtain ⟨h₁,h₂⟩ := ha
      exact ⟨h₁,by simp [u,h₂]⟩
    · rintro z ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨h₁,by simp [v,h₃,h₂]⟩
theorem step (hne : a ≠ b) :
    F q S a b ≤ ∑ i ∈ neighbors a, q.p * F q S i b := by
  let D := fun i => Separate (access S a a) (access S i b)
  apply le_trans (unionLe q S _ _ D (sep S a b hne))
  apply sum_le_sum
  intro i _
  apply le_trans (bk q.hp.le q.hu.le (accessUp S a a) (accessUp S i b) (fun _ h => h))
  exact mul_le_mul_of_nonneg_right (point q S a a) (by change 0 ≤ F q S i b; rw [F_eq]; exact measureReal_nonneg)
end Walk
