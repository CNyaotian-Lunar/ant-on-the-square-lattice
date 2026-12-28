import RestoreOpen
open Real AntW AntPair Axis Finset AntAbe AntTrial
noncomputable section
namespace OpenStep
variable {N R : ℕ} {B D : ℝ}

def finish (N : ℕ) (a : ℝ) (F : (Data R → Bool) → ℝ) (d : Col N R → ℝ)
    (s : Col N R) := layer N a F s + d s

def pieces (N : ℕ) (k : ℕ) (p : ℕ → ℝ) (X : (Data R → Bool) → ℝ)
    (d : Col N R → ℝ) : ℕ → Col N R → ℝ
  | 0 => layer N (p 0) X
  | i+1 => if i = k then d else
      layer N (p (i+1)) (fun x => X x * K (p (i+1)) (p i) (Y R) x)

lemma decomposition (k : ℕ) (p : ℕ → ℝ) (X : (Data R → Bool) → ℝ)
    (F : ℕ → (Data R → Bool) → ℝ) (d : Col N R → ℝ)
    (hi : F 0 = X) (h : ∀ i < k, 0 < p (i+1) ∧ p (i+1) < p i ∧ p i < 1)
    (hf : ∀ i < k, F (i+1) = next (p (i+1)) (p i) X (F i)) (s : Shape)
    (hs : s ∈ cols N R) :
    AntCut.ext (finish N (p k) (F k) d) s =
      ∑ i ∈ range (k+2), AntCut.ext (pieces N k p X d i) s := by
  rw [sum_range_succ,sum_range_succ']
  simp only [AntCut.ext,dif_pos hs,pieces,if_true,finish,layer]
  rw [telescope k p X F hi h hf,add_comm (Site.coef (p 0) X _)]
  congr 1
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [if_neg (mem_range.mp hi).ne]
  rfl

set_option maxHeartbeats 600000 in
theorem upper (hn : 1 ≤ N) (hr : N ≤ R)
    (k : ℕ) (p : ℕ → ℝ) (X : (Data R → Bool) → ℝ)
    (F : ℕ → (Data R → Bool) → ℝ) (d : Col N R → ℝ)
    (hp : p 0 = pc) (hu : pc < 1)
    (hi : F 0 = X) (h : ∀ i < k, 0 < p (i+1) ∧ p (i+1) < p i ∧ p i < 1)
    (hs : ∀ i < k, log (Site.odds (p i)) - log (Site.odds (p (i+1))) = 1/(N:ℝ))
    (hf : ∀ i < k, F (i+1) = next (p (i+1)) (p i) X (F i))
    (hx : ∀ x, |X x| ≤ R)
    (hl : AntExact.Low (finish N (p k) (F k) d))
    (hB : 256*exp 1 ≤ B)
    (ht : AntCut.mass d N ≤ B*((R:ℝ)+1)^6 * Press.scale N R)
    (hD : 0 < D) (hd : (k:ℝ)+2 ≤ D*((R:ℝ)+1)^3) :
    log (sInf (potentials N R)) ≤ N * Press.P ((R:ℝ)/N) + 12*log ((R:ℝ)+1) +
      log (8*D^2*B) := by
  have h0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  refine Press.transport12 hn hr (range (k+2)) _ (pieces N k p X d) hl
    (fun s h' _ => decomposition k p X F d hi h hf s h') h0 hD ?_ ?_
  · have up : (256*exp 1)*((R:ℝ)+1)^6 * Press.scale N R ≤
        B*((R:ℝ)+1)^6 * Press.scale N R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) (exp_pos _).le
    have hc (i : ℕ) (hi : i ≤ k) : p i ≤ pc := by
      induction i with
      | zero => exact hp.le
      | succ i ih => exact (h i hi).2.1.le.trans (ih (by omega))
    intro i hi
    cases i with
    | zero =>
      rw [pieces,hp]
      exact (Press.initial hn hr _ (start_mass N Press.pc_strict_pos hu X hx)).trans up
    | succ i =>
      rw [pieces]
      split
      · exact ht
      · have hj : i < k := by have := mem_range.mp hi; omega
        obtain ⟨ha,hab,hb⟩ := h i hj
        exact (pressure_step hn hr ha hab hb (hc i hj.le) (hs i hj) X hx).trans up
  · simpa using hd

#print axioms decomposition
#print axioms upper
end OpenStep

