import AxialArm
open AntCycle AntTrial AntAbe AntBK MeasureTheory Filter Classical Finset
noncomputable section
namespace Axis
variable (q : Param) (S : Finset Plane) (a b : Plane) {m : ℕ}
theorem split_access (hm : 0 < m) (hd : m ≤ dist a b) (w : ↥S → Bool) (h : access S a b w) :
    ∃ i ∈ rim m, Separate (ray S a (m-1)) (access S (a+i) b) w := by
  obtain ⟨t,z,U,V,ht,hz,g,k,h₁,h₂,h₃⟩ := split_path a (Conn.simple h) (by simpa) hd
  refine ⟨t-a,(memR hm).mpr ht,?_⟩
  rw [add_sub_cancel]
  let mask := fun (P : Plane → Prop) (i : ↥S) => decide (P i.val)
  have aux (P : Plane → Prop) (hp : ∀ i, P i → live S w i) :
      mask P ≤ w ∧ ∀ i, P i → live S (mask P) i := by
    constructor
    · intro i
      by_cases e : P i
      · obtain ⟨_,hw⟩ := hp i e
        have hw' : w i = true := hw
        simp [mask,e,hw']
      · simp only [mask,decide_eq_false e]
        cases w i <;> decide
    · intro i hi
      exact ⟨(hp i hi).choose,decide_eq_true hi⟩
  refine ⟨mask U,mask V,(aux U h₁).1,(aux V h₂).1,?_,⟨z,hz,g.mono (aux U h₁).2⟩,k.mono (aux V h₂).2⟩
  exact fun i hi => decide_eq_false (h₃ _ (of_decide_eq_true hi))
def cost (m : ℕ) := 8 * (m : ℝ) * arm q (m-1)
theorem arm_nn (r : ℕ) : 0 ≤ arm q r := by
  unfold arm
  rw [← cylinder_law q.hp.le q.hu.le (offsets r)]
  exact measureReal_nonneg
theorem tri (t : Plane) : dist a b ≤ spanBox t + dist (a+t) b := by
  simp only [dist,spanBox,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  omega
theorem block (hm : 0 < m) (k : ℕ) (hd : k*m ≤ dist a b) :
    F q S a b ≤ cost q m ^ k := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero,F_eq]
    apply (measureReal_mono (Set.subset_univ _)).trans
    simp
  | succ k ih =>
    rw [Nat.succ_mul] at hd
    let D := fun i => Separate (ray S a (m-1)) (access S (a+i) b)
    calc
      _ ≤ ∑ i ∈ rim m, avg q.p (hit (D i)) :=
        unionLe q S _ _ D (split_access S a b hm (by omega))
      _ ≤ ∑ _i ∈ rim m, arm q (m-1) * cost q m ^ k := by
        apply sum_le_sum
        intro i hi
        have hh := tri a b i
        rw [(memR hm).mp hi] at hh
        apply le_trans (bk q.hp.le q.hu.le (rayUp S a (m-1)) (accessUp S (a+i) b) (fun _ h => h))
        apply mul_le_mul (rayLe q S a (m-1)) (ih (a+i) (by omega)) _ (arm_nn q _)
        change 0 ≤ F q S _ _
        rw [F_eq]
        exact measureReal_nonneg
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,cardR hm,pow_succ]
        push_cast
        unfold cost
        ring
theorem blockT (hm : 0 < m) (k : ℕ) (hd : k*m ≤ dist a b) : T q a b ≤ cost q m ^ k :=
  le_of_tendsto' (F_lim q a b) (fun _ => block q _ a b hm k hd)
end Axis
#print axioms Axis.blockT

