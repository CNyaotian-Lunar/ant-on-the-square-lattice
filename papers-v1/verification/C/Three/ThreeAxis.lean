import ThreePath
open AntCycle AntTrial AntAbe MeasureTheory Axis Finset Real
noncomputable section
namespace Three
theorem reflected (q : Param) (n : ℕ) (hn : 0 < n) (j : ℤ) :
    T q 0 ((n:ℤ),j) ≤ exp (-(n:ℝ)*zeta q) := by
  let f : Plane → Plane := fun t => (t.1+n,j-t.2)
  have hi : Function.Injective f := by
    intro a b e
    simp [f] at e
    exact Prod.ext e.1 e.2
  have he : ∀ x y, Near x y → Near (f x) (f y) := by
    intro x y h; simp only [Near,f] at *; omega
  have g := T_map q 0 ((n:ℤ),j) f hi he
  rw [show f 0 = ((n:ℤ),j) by simp [f], show f ((n:ℤ),j) = pt (n+n) by simp [f,pt]] at g
  have h := (mul_le_mul_of_nonneg_left g (show 0 ≤ T q 0 ((n:ℤ),j) from measureReal_nonneg)).trans
    ((T_join q 0 ((n:ℤ),j) (pt (n+n))).trans (tau_exp q _ (by omega)))
  rw [show -((↑(n+n:ℕ)):ℝ)*zeta q = -(n:ℝ)*zeta q + -(n:ℝ)*zeta q by push_cast; ring,
    Real.exp_add] at h
  nlinarith [Real.exp_pos (-(n:ℝ)*zeta q)]

theorem blocks (q : Param) (k : ℕ) (hk : 0 < k) :
    q.p * v q.p ^ k ≤ (2*(k:ℝ)+1) * exp (-3*zeta q)^k := by
  let J := Finset.Icc (-(k:ℤ)) (k:ℤ)
  let C := fun j : ℤ => {w : World | Conn (fun z => w z = true) 0 (↑(3*k:ℕ),j)}
  have h := (fresh q k 0 0).2 {0} (by simp [past])
  rw [card_singleton,pow_one] at h
  have sub : yes {0} ∩ run k 0 0 ⊆ ⋃ j ∈ J, C j := by
    intro w hw
    obtain ⟨j,hj,hj',e⟩ := route k 0 0 w (hw.1 0 (mem_singleton_self _)) hw.2
    apply Set.mem_iUnion₂.mpr
    refine ⟨j,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    change Conn _ 0 _ 
    simpa using e
  rw [← h]
  apply (measureReal_mono sub).trans
  apply (measureReal_biUnion_finset_le J C).trans
  have hJ : J.card = 2*k+1 := by unfold J; rw [Int.card_Icc]; omega
  calc
    _ ≤ ∑ _j ∈ J, exp (-(↑(3*k:ℕ):ℝ)*zeta q) := by
      exact sum_le_sum fun j _ => reflected q _ (by omega) j
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,hJ,← Real.exp_nat_mul]
      push_cast
      ring_nf
lemma force_le {p a b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (h : ∀ k : ℕ, 0 < k → p * a^k ≤ (2*(k:ℝ)+1)*b^k) : a ≤ b := by
  by_contra! ha
  let d := a/b-1
  have hd : 0 < d := sub_pos.mpr ((one_lt_div hb).mpr ha)
  obtain ⟨m,hm⟩ := exists_nat_gt (5/(p*d^2))
  have hmp : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have hm' : 0 < m := by exact_mod_cast hmp
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm'
  have hz := h (m+m) (by omega)
  have hi : p * (a/b)^(m+m) ≤ 4*(m:ℝ)+1 := by
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    push_cast at hz
    linarith
  have hl : (m:ℝ)*d ≤ (a/b)^m := by
    have hh (j : ℕ) : 1+(j:ℝ)*d ≤ (a/b)^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        push_cast
        have e : a/b = 1+d := by unfold d; ring
        rw [e] at ih ⊢
        nlinarith only [mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+d),
          (by positivity : 0 ≤ (j:ℝ)*d^2)]
    linarith [hh m]
  rw [pow_add] at hi
  have hs := mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) hl) hp.le
  have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hm) hmp
  nlinarith only [h1,hi,hs,hh]

theorem precise (q : Param) : v q.p ≤ exp (-3*zeta q) :=
  force_le q.hp (exp_pos _) (blocks q)

theorem paper (q : Param) :
    q.p^3 + 4*q.p^4 - 10*q.p^5 ≤ exp (-3*zeta q) := by
  apply le_trans _ (precise q)
  have hp := q.hp
  have hu := q.hu
  unfold v
  nlinarith only [mul_nonneg (pow_nonneg hp.le 5) (show 0 ≤ 6-q.p by linarith),
    pow_nonneg hp.le 8]
end Three
#print axioms Three.paper
#print axioms Three.precise
