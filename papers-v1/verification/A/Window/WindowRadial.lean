import AxialLimit
open AntCycle AntTrial AntAbe Filter Classical Finset Real
noncomputable section
namespace Axis
theorem indexed {P : Plane → Prop} {a b : Plane} : Conn P a b ↔
    ∃ (n : ℕ) (r : ℕ → Plane), r 0 = a ∧ r n = b ∧
    (∀ i < n, Near (r i) (r (i+1))) ∧ (∀ i ≤ n, P (r i)) := by
  constructor
  · intro h
    induction h with
    | @stay x h => exact ⟨0,fun _ => x,rfl,rfl,by simp,fun _ _ => h⟩
    | @step x y b h e _ ih =>
      obtain ⟨n,r,r0,rn,re,rp⟩ := ih
      let s : ℕ → Plane := fun i => Nat.casesOn i x r
      refine ⟨n+1,s,rfl,rn,?_,?_⟩
      · rintro (_|i) hi
        · change Near x (r 0); rwa [r0]
        · exact re i (by omega)
      · rintro (_|i) hi
        · exact h
        · exact rp i (by omega)
  · rintro ⟨n,r,rfl,rfl,re,rp⟩
    induction n with
    | zero => exact .stay (rp _ le_rfl)
    | succ n ih =>
      exact (ih (fun i hi => re i (by omega)) (fun i hi => rp i (by omega))).join
        (.step (rp n (by omega)) (re n (by omega)) (.stay (rp _ le_rfl)))
theorem radial_iff (k : ℕ) (w : Offset k → Bool) :
    radial k w ↔ ray (offsets k) 0 k w := by
  constructor
  · rintro ⟨n,r,h0,hk,he,hp⟩
    exact ⟨r n,by simpa using hk,indexed.mpr ⟨n,r,h0,rfl,he,hp⟩⟩
  · rintro ⟨b,hb,h⟩
    obtain ⟨n,r,h0,rfl,he,hp⟩ := indexed.mp h
    exact ⟨n,r,h0,by simpa using hb,he,hp⟩
theorem arm_eq (q : Param) (k : ℕ) : arm q k = avg q.p (hit (radial k)) := by
  rw [funext (fun w => propext (radial_iff k w))]
  rfl
theorem radial_estimate (q : Param) (m : ℕ) (hm : 2 ≤ m) :
    exp (-(m:ℝ)*zeta q) ≤ 8*(m:ℝ)*avg q.p (hit (radial (m-1))) ∧
    8*(m:ℝ)*avg q.p (hit (radial (m-1))) ≤ 64*(m:ℝ)*((m:ℝ)-1)*exp (-((m:ℝ)-1)*zeta q) := by
  rw [← arm_eq]; exact finite_arm q m hm
end Axis
#print axioms Axis.radial_estimate
