import PressMeet
open AntCycle AntAbe Filter Topology Finset Classical
noncomputable section
namespace Press
variable {n : ℕ}
def exchange (n : ℕ) : (Square n → Bool) ≃ (Square n → Bool) where
  toFun := flip
  invFun := flip
  left_inv := by intro w; funext z; simp [flip,show rot (rot z) = z from rfl]
  right_inv := by intro w; funext z; simp [flip,show rot (rot z) = z from rfl]
lemma equal_mass (w : Square n → Bool) : mass (1/2) w = mass (1/2) (flip w) := by
  have h (x : Bool) : bit (1/2) x = 1/2 := by cases x <;> norm_num [bit]
  simp only [mass,h]
theorem half_bound {η : ℝ} (he : 0 < η) (hn : 0 < n) :
    avg (1/2) (hit (disjointCrossings η n)) ≤ 1/2 := by
  let f := hit (disjointCrossings η n)
  have h : avg (1/2) f = avg (1/2) (fun w => f (flip w)) := by
    symm
    apply Fintype.sum_equiv (exchange n)
    intro w; rw [equal_mass]; rfl
  have h1 : avg (1/2) f + avg (1/2) (fun w => f (flip w)) ≤ 1 := by
    have h1 : avg (1/2) (fun _ : Square n → Bool => (1:ℝ)) = 1 := by
      simp only [avg,mul_one,mass_one]
    have ha : avg (1/2) (fun w => f w + f (flip w)) ≤ 1 := by
      apply le_trans _ h1.le
      apply avg_mono (by norm_num) (by norm_num)
      intro w
      unfold f hit
      split_ifs with a b <;> first | norm_num; done | exact (incompatible he hn a b).elim
    simpa only [avg,mul_add,sum_add_distrib] using ha
  rw [← h] at h1
  change avg (1/2) f ≤ 1/2
  linarith
theorem pc_half (ha : Abe pc) : 1/2 ≤ pc := by
  by_contra! ht
  obtain ⟨η,C,k,he,_,hk,h⟩ := ha (1/2) (by norm_num) (by norm_num) ht (by norm_num)
  obtain ⟨n,hn,hl,hu⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((error_limit C hk).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).and h)).exists
  rw [cylinder_law _ _ (panel n false) (disjointCrossings η n)] at hu
  exact (not_lt.mpr (hu.trans (half_bound he hn))) hl
end Press
#print axioms Press.pc_half
