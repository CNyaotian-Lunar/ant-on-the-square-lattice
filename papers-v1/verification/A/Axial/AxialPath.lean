import AxialBK
open AntCycle AntTrial
namespace Axis
inductive Conn (P : Plane → Prop) : Plane → Plane → Prop
  | stay {x} : P x → Conn P x x
  | step {x y b} : P x → Near x y → Conn P y b → Conn P x b
inductive Simple : (Plane → Prop) → Plane → Plane → Prop
  | stay {P x} : P x → Simple P x x
  | step {P x y b} : P x → Near x y → Simple (fun z => P z ∧ z ≠ x) y b → Simple P x b
variable {P Q : Plane → Prop} {a b c : Plane}
theorem Conn.map (h : Conn P a b) (f : Plane → Plane)
    (hf : ∀ x y, Near x y → Near (f x) (f y)) (hq : ∀ z, P z → Q (f z)) :
    Conn Q (f a) (f b) := by
  induction h with
  | stay h => exact .stay (hq _ h)
  | step h e _ ih => exact .step (hq _ h) (hf _ _ e) ih
theorem Conn.mono (h : Conn P a b) (hq : ∀ z, P z → Q z) : Conn Q a b :=
  h.map id (by intros; assumption) hq
theorem Conn.join (h : Conn P a b) (g : Conn P b c) : Conn P a c := by
  induction h with
  | stay _ => exact g
  | step h e _ ih => exact .step h e (ih g)
theorem Conn.start (h : Conn P a b) : P a := by cases h <;> assumption
theorem near_sym {x y : Plane} (h : Near x y) : Near y x := by unfold Near at *; omega
theorem Conn.rev (h : Conn P a b) : Conn P b a := by
  induction h with
  | stay h => exact .stay h
  | step h e t ih => exact ih.join (.step t.start (near_sym e) (.stay h))

theorem Simple.weaken (h : Simple P a b) (hq : ∀ z, P z → Q z) : Simple Q a b := by
  induction h generalizing Q with
  | stay h => exact .stay (hq _ h)
  | step h e _ ih => exact .step (hq _ h) e (ih fun z hz => ⟨hq z hz.1,hz.2⟩)

theorem Simple.avoid (h : Simple P a b) (x : Plane) :
    Simple (fun z => P z ∧ z ≠ x) a b ∨ Simple P x b := by
  induction h with
  | @stay P a h =>
    by_cases e : a = x
    · exact .inr (e ▸ Simple.stay h)
    · exact .inl (.stay ⟨h,e⟩)
  | @step P a y b h e t ih =>
    by_cases he : a = x
    · subst x
      exact .inr (.step h e t)
    rcases ih with ih|ih
    · exact .inl (.step ⟨h,he⟩ e (ih.weaken fun _ hz => ⟨⟨hz.1.1,hz.2⟩,hz.1.2⟩))
    · exact .inr (ih.weaken fun _ hz => hz.1)

theorem Conn.simple (h : Conn P a b) : Simple P a b := by
  induction h with
  | stay h => exact .stay h
  | @step a y b h e t ih =>
    rcases ih.avoid a with t|t
    · exact .step h e t
    · exact t

theorem Simple.conn (h : Simple P a b) : Conn P a b := by
  induction h with
  | stay h => exact .stay h
  | step h e _ ih => exact .step h e (ih.mono fun _ hz => hz.1)

def dist (x y : Plane) := spanBox (y-x)
theorem step_dist (x : Plane) {y z : Plane} (h : Near y z) : dist x z ≤ dist x y + 1 := by
  apply step_span
  simp only [Near,Prod.fst_sub,Prod.snd_sub] at h ⊢
  omega

theorem split_path {m : ℕ} (o : Plane) (h : Simple P a b) (ha : dist o a < m) (hb : m ≤ dist o b) :
    ∃ t z U V, dist o t = m ∧ dist o z = m-1 ∧ Conn U a z ∧ Conn V t b ∧
      (∀ i, U i → P i) ∧ (∀ i, V i → P i) ∧ (∀ i, U i → ¬ V i) := by
  induction h with
  | stay => omega
  | @step P a y b h e g ih =>
    by_cases hh : dist o y < m
    · obtain ⟨t,z,U,V,ht,hz,hu,hv,h₁,h₂,hd⟩ := ih hh hb
      refine ⟨t,z,fun i => i = a ∨ U i,V,ht,hz,.step (.inl rfl) e
        (hu.mono fun _ hi => .inr hi),hv,?_,fun i hi => (h₂ i hi).1,?_⟩
      · rintro i (rfl|hi)
        · exact h
        · exact (h₁ i hi).1
      · rintro i (rfl|hi) hv'
        · exact (h₂ _ hv').2 rfl
        · exact hd i hi hv'
    · have he := step_dist o e
      exact ⟨y,a,fun i => i = a,fun i => P i ∧ i ≠ a,by omega,by omega,.stay rfl,g.conn,
        fun _ eq => eq.symm ▸ h,fun _ hi => hi.1,fun _ eq hi => hi.2 eq⟩
end Axis
#print axioms Axis.split_path
#print axioms Axis.Conn.simple
