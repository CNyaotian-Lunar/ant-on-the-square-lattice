import TransportUpper
open Real AntAbe Finset Filter Topology
noncomputable section
namespace Press
variable {N R m : ℕ} {ι : Type*} {C p : ℝ}

def grid (R n : ℕ) : Finset ℝ := insert (cut R)
  ((range (n+1)).image (fun k : ℕ => (k:ℝ)/n))

theorem grid_estimate {f g : ℝ → ℝ} (hp : p ∈ Set.Ioo 0 pc) (hs : cut R ≤ p)
    (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (h : ∀ᶠ n in atTop, ∀ q ∈ grid R n, q ∈ Set.Ioo 0 pc → cut R ≤ q → f q ≤ g q) :
    f p ≤ g p := by
  rcases hs.eq_or_lt with he|he
  · obtain ⟨n,hn⟩ := h.exists
    exact hn p (he ▸ mem_insert_self _ _) hp hs
  let u := fun n : ℕ => (⌊p*(n:ℝ)⌋₊:ℝ)/n
  have ht : Tendsto u atTop (𝓝 p) :=
    (tendsto_nat_floor_mul_div_atTop hp.1.le).comp tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto (hf.tendsto.comp ht) (hg.tendsto.comp ht)
  filter_upwards [h,ht.eventually (isOpen_Ioo.mem_nhds hp),ht.eventually (lt_mem_nhds he)]
    with n hn hi hl
  apply hn (u n) _ hi hl.le
  apply mem_insert_of_mem
  apply mem_image_of_mem
  rw [mem_range,Nat.lt_succ_iff]
  have hw : (⌊p*(n:ℝ)⌋₊:ℝ) ≤ (n:ℝ) :=
    (Nat.floor_le (mul_nonneg hp.1.le (Nat.cast_nonneg n))).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg n) (inside hp).le)
  exact_mod_cast hw

def pairCost (R : ℕ) (C q : ℝ) :=
  C*((R:ℝ)+1)^4 / q * exp (-(R:ℝ)*Axis.inverse q)
theorem grid_tail (S : Finset ι) (k : ι → ℕ) (hk : ∀ i ∈ S, R ≤ k i)
    (hn : 1 ≤ N) (hr : N ≤ R) (hp : p ∈ Set.Ioo 0 pc)
    (hm : ((m+N:ℕ):ℝ) ≤ 8*((R:ℝ)+1)^2)
    (hc : 0 ≤ C)
    (hy : ∀ᶠ n in atTop, ∀ q ∈ grid R n, q ∈ Set.Ioo 0 pc → cut R ≤ q →
      tail S k m q ≤ pairCost R C q) :
    wt N p * tail S k m p ≤ 32*C*((R:ℝ)+1)^6 * scale N R := by
  apply tail_bound S k hk hn hr hp hm hc
  intro q hq hs
  apply grid_estimate (f := tail S k m) (g := pairCost R C) hq hs _ _ hy
  · apply Continuous.continuousAt
    unfold tail mass
    apply continuous_finset_sum
    intro i _
    exact (continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)
  · exact (continuousAt_const.div continuousAt_id hq.1.ne').mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (Axis.cont q hq.1 (inside hq))))
#print axioms grid_tail
end Press
