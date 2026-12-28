import AxialLaw
open AntCycle AntTrial AntAbe AntBK MeasureTheory Filter Classical Finset
noncomputable section
namespace Axis
def rim (r : ℕ) := offsets r \ offsets (r-1)
theorem memR {r : ℕ} (hr : 0 < r) {x : Plane} : x ∈ rim r ↔ spanBox x = r := by
  rw [rim,mem_sdiff,in_box,in_box]; omega
theorem cardR {r : ℕ} (hr : 0 < r) : (rim r).card = 8*r := by
  have hc (n : ℕ) : (offsets n).card = (2*n+1)*(2*n+1) := by
    simp only [offsets,card_product,Int.card_Icc]
    congr 1 <;> omega
  rw [rim,card_sdiff_of_subset (fun _ h => in_box.mpr ((in_box.mp h).trans (Nat.sub_le _ _))),hc,hc]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
  apply Nat.sub_eq_of_eq_add
  ring
theorem cut {P : Plane → Prop} {a b : Plane} (o : Plane) (r : ℕ) (h : Conn P a b)
    (ha : dist o a ≤ r) (hb : r ≤ dist o b) :
    ∃ z, dist o z = r ∧ Conn (fun i => P i ∧ dist o i ≤ r) a z := by
  induction h with
  | @stay x t => exact ⟨x,by omega,.stay ⟨t,ha⟩⟩
  | @step x y b t e _ ih =>
    by_cases g : dist o x = r
    · exact ⟨x,g,.stay ⟨t,ha⟩⟩
    have he := step_dist o e
    obtain ⟨z,hz,f⟩ := ih (by omega) hb
    exact ⟨z,hz,.step ⟨t,ha⟩ e f⟩
variable (q : Param) (S : Finset Plane) (a : Plane) (r : ℕ)
def ray (w : ↥S → Bool) := ∃ z, dist a z = r ∧ access S a z w
def arm := avg q.p (hit (ray (offsets r) 0 r))
theorem rayUp : Up (ray S a r) := by
  rintro x y h ⟨z,hz,g⟩
  exact ⟨z,hz,accessUp _ _ _ h g⟩
@[simp] theorem selfdist (a : Plane) : dist a a = 0 := by simp [dist,spanBox]
@[simp] theorem zerodist (a : Plane) : dist 0 a = spanBox a := by simp [dist]
theorem rayLe : avg q.p (hit (ray S a r)) ≤ arm q r := by
  let L := S ∪ (offsets r).image (fun i => i+a)
  let e : ↥S → ↥L := fun i => ⟨i,mem_union_left _ i.property⟩
  let f : Offset r → ↥L := fun i => ⟨i.val+a,mem_union_right _ (mem_image_of_mem _ i.property)⟩
  unfold arm
  rw [← marginal q.p _ e (fun i j h => Subtype.ext (congrArg (fun t : ↥L => t.val) h)),
      ← marginal q.p (hit (ray (offsets r) 0 r)) f (fun i j h =>
        Subtype.ext (add_right_cancel (show i.val+a = j.val+a from congrArg (fun t : ↥L => t.val) h)))]
  apply avg_mono q.hp.le q.hu.le
  intro x
  apply hitLe
  rintro ⟨z,hz,t⟩
  obtain ⟨y,hy,g⟩ := cut a r t (by simp) hz.ge
  refine ⟨y-a,by rw [zerodist]; exact hy,?_⟩
  have gg := g.map (Q:=live (offsets r) (fun i => x (f i))) (fun i => i-a)
    (by simp only [Near,Prod.fst_sub,Prod.snd_sub]; intros; omega) (by
      rintro i ⟨⟨hi,hh⟩,hd⟩
      refine ⟨in_box.mpr hd,?_⟩
      have eq : f ⟨i-a,in_box.mpr hd⟩ = e ⟨i,hi⟩ := Subtype.ext (sub_add_cancel _ _)
      exact (congrArg x eq).trans hh)
  simpa [access] using gg
theorem unionLe {ι : Type} (s : Finset ι) (A : Event ↥S) (B : ι → Event ↥S)
    (h : ∀ x, A x → ∃ i ∈ s, B i x) :
    avg q.p (hit A) ≤ ∑ i ∈ s, avg q.p (hit (B i)) := by
  simp_rw [← cylinder_law q.hp.le q.hu.le S]
  apply le_trans _ (measureReal_biUnion_finset_le s (fun i => {w : Plane → Bool | B i (fun j => w j.val)}))
  refine measureReal_mono ?_
  intro w hw
  obtain ⟨i,hi,g⟩ := h _ hw
  exact Set.mem_biUnion hi g
end Axis
#print axioms Axis.rayLe


