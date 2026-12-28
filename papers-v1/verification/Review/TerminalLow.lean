import TerminalJoint
open Finset AntW OpenStep AntAbe AntPair Real Axis
noncomputable section
namespace LastStep
variable {N R : ℕ} {b B : ℝ}

def gain (R : ℕ) (b : ℝ) (s : Shape) := center s * K 0 b (Y R) (mask R s)
lemma mask_clip (R : ℕ) (s : Shape) : mask R (s ∩ box R) = mask R s := by
  funext i
  simp [mask,i.property]

lemma finish_low (hr : N ≤ R) (hb : 0 < b) (hu : b < 1) (F : (Data R → Bool) → ℝ) (h : Good F) :
    AntExact.Low (finish N b F (fix N R (gain R b))) := by
  apply low
  intro d s hs
  have hl : (lhs d s).card ≤ N := (card_insert_le _ _).trans hs
  have hh : (rhs d s).card ≤ N := by
    unfold rhs
    apply (card_insert_le _ _).trans
    rw [AntPot.cardView]
    exact hs
  obtain ⟨he,hg⟩ := transported 0 b d s F h
  rw [endpoint hb hu F _ _ hh,endpoint hb hu F _ _ hl]
  unfold gain
  rw [few_clip (hh.trans hr),few_clip (hl.trans hr),mask_clip,mask_clip,he]
  linear_combination hg + K 0 b (Y R) (mask R (lhs d s)) * center_edge d s

def correction (hn : 1 ≤ N) (R : ℕ) := fix N R (gain R (p N (stop hn R)))
theorem terminal_low (hn : 1 ≤ N) (hr : N ≤ R) :
    AntExact.Low (terminal hn (X R) (correction hn R)) :=
  finish_low hr (sig_mem _).1 (sig_mem _).2 _ (all_steps R N (stop hn R))

theorem bound (hn : 1 ≤ N) (hr : N ≤ R) (hu : pc < 1)
    (hB : 256*exp 1 ≤ B)
    (ht : AntCut.mass (correction hn R) N ≤ B*((R:ℝ)+1)^6 * Press.scale N R) :
    log (sInf (potentials N R)) ≤ N * Press.P ((R:ℝ)/N) + 12*log ((R:ℝ)+1) +
      log (8*(|L|+19)^2*B) :=
  scheduled hn hr hu (X R) (correction hn R) (X_bound R) (terminal_low hn hr) hB ht

#print axioms finish_low
#print axioms terminal_low
#print axioms bound
end LastStep
