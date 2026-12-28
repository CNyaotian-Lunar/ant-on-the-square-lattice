import WalkStep
open AntCycle AntTrial AntAbe AntBK MeasureTheory Axis Finset Classical Filter
noncomputable section
namespace Walk
variable (q : Param) (S : Finset Plane) (a b : Plane) {s : ℝ}
lemma weights (s : ℝ) :
    (∑ i ∈ neighbors a, s ^ (i.1-a.1)) = s+s⁻¹+2 := by
  have h1 : (a.1+1,a.2) ∉ ({(a.1-1,a.2),(a.1,a.2+1),(a.1,a.2-1)} : Finset Plane) := by
    simp; omega
  have h2 : (a.1-1,a.2) ∉ ({(a.1,a.2+1),(a.1,a.2-1)} : Finset Plane) := by
    simp
  have h3 : (a.1,a.2+1) ∉ ({(a.1,a.2-1)} : Finset Plane) := by simp; omega
  rw [neighbors,sum_insert h1,sum_insert h2,sum_insert h3,sum_singleton]
  simp [show a.1-1-a.1 = -1 by omega]
  ring
theorem max_bound (hs : 0 < s) (hd : q.p*(s+s⁻¹+2) < 1) :
    F q S a b * s ^ (b.1-a.1) ≤ q.p := by
  let f := fun i : Plane => F q S i b * s ^ (b.1-i.1)
  obtain ⟨z,hz,hm⟩ := exists_max_image (insert a S) f ⟨a,mem_insert_self _ _⟩
  apply (hm a (mem_insert_self _ _)).trans
  by_contra! hh
  have hp := q.hp
  have hpos := hp.trans hh
  have he : z ≠ b := by
    intro e
    subst z
    exact (not_le.mpr hh) (by simpa [f] using point q S b b)
  have hb (i : Plane) : f i ≤ f z := by
    by_cases hi : i ∈ S
    · exact hm i (mem_insert_of_mem hi)
    · have h0 : F q S i b = 0 := by
        rw [F_eq]
        have he' : {w : World | Conn (fun t => t ∈ S ∧ w t = true) i b} = ∅ :=
          Set.eq_empty_of_forall_notMem (fun _ h => hi (Conn.start h).1)
        rw [he',measureReal_empty]
      simpa [f,h0] using hpos.le
  have h : f z ≤ q.p*(s+s⁻¹+2)*f z := by
    apply le_trans (mul_le_mul_of_nonneg_right (step q S z b he)
      (show 0 ≤ s ^ (b.1-z.1) by positivity))
    rw [← weights z s,sum_mul,mul_sum,sum_mul]
    apply sum_le_sum
    intro i _
    calc
      _ = q.p*s^(i.1-z.1)*f i := by
        unfold f
        rw [show b.1-z.1 = i.1-z.1+(b.1-i.1) by omega,zpow_add₀ hs.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb i) (by positivity)
  exact (mul_lt_of_lt_one_left hpos hd).not_ge h

theorem axis_bound (hs : 0 < s) (hd : q.p*(s+s⁻¹+2) < 1) (n : ℕ) :
    tau q n * s^n ≤ q.p := by
  apply le_of_tendsto' ((F_lim q 0 (pt n)).mul_const (s^n))
  intro j
  simpa [pt] using max_bound q (offsets j) 0 (pt n) hs hd
end Walk
