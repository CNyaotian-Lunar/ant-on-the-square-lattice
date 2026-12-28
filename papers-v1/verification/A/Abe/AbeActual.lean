import AbePC
import AbeRSW
import AbeLimit
open Filter Topology Real AntGlue AntCycle AntTrial
noncomputable section
namespace AntAbe

theorem pc_pos : 0 ≤ pc := by linarith [pc_bounds.1]
def CriticalRSW := RSW pc_pos pc_bounds.2

theorem strict {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hr : RSW hp hu) : p < 1 := by
  by_contra! he
  obtain rfl := le_antisymm hu he
  obtain ⟨δ,hd,h⟩ := hr 1 1 (by decide) (by decide)
  have h' := (h 1 (by decide)).2
  have hf : H (p:=1) hp hu 1 1 = 1 := by
    apply full
    let a : Rect 1 1 := ⟨0,by simp [rectangle]⟩
    let b : Rect 1 1 := ⟨(1,0),by simp [rectangle]⟩
    refine ⟨1,fun i => if i = 0 then a else b,rfl,by simp [b],?_,fun _ _ => rfl⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    norm_num [a,b,Near]
  simp only [one_mul,hf] at h'
  linarith

theorem critical_inputs (hr : CriticalRSW) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧
      (∀ᶠ m : ℕ in atTop, ∀ d : Bool, b ≤ crossProb pc m d) ∧
      (∀ᶠ n : ℕ in atTop, avg pc (hit (shortCross n)) ≤ 1-δ) := by
  obtain ⟨δ,hd,hs⟩ := hr 1 4 (by decide) (by decide)
  obtain ⟨a,ha,ha'⟩ := hr 1 1 (by decide) (by decide)
  obtain ⟨b,hb,hb'⟩ := hr 2 1 (by decide) (by decide)
  refine ⟨δ,min a b,hd,lt_min ha hb,?_,?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    intro d
    refine le_trans ?_ (lower pc_pos pc_bounds.2 m d)
    cases d
    · simpa only [Bool.false_eq_true,if_false,one_mul] using
        (min_le_left a b).trans (ha' m hm).1
    · simpa only [if_true,one_mul] using (min_le_right a b).trans (hb' m hm).1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    refine (upper pc_pos pc_bounds.2 n).trans ?_
    simpa only [one_mul] using (hs n hn).2

theorem standard (ha : Abe pc) (hv : VolumeTail pc) (hr : CriticalRSW) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ → ℕ,
    (Tendsto (fun n => AntW.W n (r n) ^ (1 / (n : ℝ))) atTop (𝓝 ((1-pc)/pc)) ↔
      Tendsto (fun n => (r n : ℝ) / n) atTop atTop) ∧
    (∀ B : ℝ, (∀ᶠ n in atTop, AntW.W n (r n) * AntP1.odds pc ^ n ≤ (n:ℝ)^B) →
      ∃ k : ℝ, 0 < k ∧ ∀ᶠ (n : ℕ) in atTop, k * log n * ((n:ℝ)/log n)^(1/(1-δ^4/8)) ≤ r n) := by
  obtain ⟨δ,b,hd,hb,hbox,hstrip⟩ := critical_inputs hr
  have hu := strict pc_pos pc_bounds.2 hr
  exact ⟨δ,hd,fun _ => actual_from_decay (by linarith [pc_bounds.1]) hu hd hb
    (many_of_abe pc_pos ha) (size_of_volume hu hv) hbox hstrip⟩

theorem actual_W (ha : Abe pc) (hv : VolumeTail pc) (hr : CriticalRSW) (r : ℕ → ℕ) :
    Tendsto (fun n => AntW.W n (r n) ^ (1 / (n : ℝ))) atTop (𝓝 ((1-pc)/pc)) ↔
      Tendsto (fun n => (r n : ℝ) / n) atTop atTop := by
  obtain ⟨_,_,h⟩ := standard ha hv hr
  exact (h r).1
end AntAbe
#print axioms AntAbe.standard
#print axioms AntAbe.actual_W
#check AntAbe.standard
#check AntAbe.actual_W
#print AntAbe.Q
#print AntAbe.coin
#print AntAbe.pc
#print AntAbe.cluster
#print AntTrial.Reach
#print AntCycle.Near
#print AntAbe.Abe
#print AntAbe.disjointCrossings
#print AntAbe.crossing
#print AntAbe.adjacent
#print AntAbe.Square
#print AntCycle.panel
#print AntAbe.VolumeTail
#print AntAbe.CriticalRSW
#print AntAbe.RSW
#print AntAbe.H
#print AntAbe.horizontal
#print AntAbe.rectangle
#print AntW.W
