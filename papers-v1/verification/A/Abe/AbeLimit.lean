import AbeRoute
import AbeLaw
open Filter Topology Real AntCycle AntGlue
noncomputable section
namespace AntAbe
variable {p c η : ℝ}

def Abe (c : ℝ) := ∀ (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1), c < p → p < 1 →
  ∃ η C k : ℝ, 0 < η ∧ 0 < C ∧ 0 < k ∧ ∀ᶠ n : ℕ in atTop,
    1 - C * n * exp (-k*n) ≤
      (Q hp hu).real {w | disjointCrossings η n (fun z => w z.val)}

theorem compare (hp : 0 ≤ p) (hu : p ≤ 1) (η : ℝ) (n : ℕ) :
    (Q hp hu).real {w | disjointCrossings η n (fun z => w z.val)} ≤ packProb p η n := by
  rw [cylinder_law hp hu (panel n false) (disjointCrossings η n),
    ← marginal p _ emb (emb_inj n)]
  apply avg_mono hp hu
  intro w
  by_cases h : disjointCrossings η n (fun i => w (emb i))
  · exact le_of_eq (by unfold hit; rw [if_pos h,if_pos (to_channels (w:=w) h)])
  · unfold hit
    rw [if_neg h]
    split <;> norm_num

theorem error_limit (C : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => 1 - C * n * exp (-k*n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => k*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hk
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h).const_mul (C/k)
  have ht' : Tendsto (fun n : ℕ => C * n * exp (-k*n)) atTop (𝓝 0) := by
    rw [mul_zero] at ht
    refine ht.congr (fun n => ?_)
    simp only [Function.comp_apply,pow_one,neg_mul]
    field_simp
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ht'

theorem many_of_abe (hc : 0 ≤ c) (ha : Abe c) : ManyPaths c := by
  intro p hp hu
  have h := hc.trans hp.le
  obtain ⟨η,C,k,hη,_,hk,hl⟩ := ha p h hu.le hp hu
  refine ⟨η,hη,tendsto_of_tendsto_of_tendsto_of_le_of_le' (error_limit C hk)
    tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [hl] with n hn
    exact hn.trans (compare h hu.le η n)
  · apply Eventually.of_forall
    intro n
    have e : avg p (fun _ : V (n+1) → Bool => (1:ℝ)) = 1 := by
      simp only [avg,mul_one,mass_one]
    change packProb p η n ≤ 1
    rw [← e]
    apply avg_mono h hu.le
    intro w
    unfold hit
    split <;> norm_num
end AntAbe
#print axioms AntAbe.many_of_abe
