import TerminalEval
open Classical Finset AntW AntCycle AntTrial
noncomputable section
namespace LastStep
variable {R : ℕ} {s t : Shape} {x y : Plane}

def board (s : Shape) : World := fun x => decide (x ∈ insert (0:Plane) s)
def comp (s : Shape) : Shape := by
  classical
  exact (insert 0 s).filter (Reach (board s))
def center (s : Shape) := bary (comp s)
def large (R : ℕ) (s : Shape) := ∃ x ∈ comp s, ∃ y ∈ comp s, R ≤ Axis.dist x y

lemma exact_comp (s : Shape) : Exact (board s) (comp s) := by
  intro x
  rw [comp,mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  cases h with
  | start => exact mem_insert_self _ _
  | next _ _ h => simpa [board] using h

lemma comp_le (s : Shape) : (comp s).card ≤ s.card + 1 :=
  (card_filter_le _ _).trans (card_insert_le _ _)

lemma sub_comp (h : s ⊆ t) : comp s ⊆ comp t := by
  intro i hi
  rw [exact_comp] at hi ⊢
  induction hi with
  | start => exact .start
  | next _ hn ho ih =>
    apply ih.next hn
    simp only [board,decide_eq_true_eq] at *
    exact (insert_subset_insert (0:Plane) h) ho

lemma clip (h : ∀ i ∈ comp s, spanBox i ≤ R) : comp (s ∩ box R) = comp s := by
  apply Subset.antisymm (sub_comp inter_subset_left)
  intro i hi
  rw [exact_comp] at hi ⊢
  induction hi with
  | start => exact .start
  | @next x y hx hn ho ih =>
    by_cases he : y = 0
    · rw [he]; exact Reach.start
    apply ih.next hn
    have hm := h y ((exact_comp s y).mpr (hx.next hn ho))
    have hb : y ∈ box R := mem_erase.mpr ⟨he,in_box.mpr hm⟩
    simpa [board,he,hb] using ho

lemma diameter_local (R : ℕ) (s : Shape) :
    large R (s ∩ box R) ↔ large R s := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨x,sub_comp inter_subset_left hx,y,sub_comp inter_subset_left hy,h⟩
  intro h
  by_contra hn
  have hb (i : Plane) (hi : i ∈ comp (s ∩ box R)) : spanBox i < R := by
    by_contra! he
    exact hn ⟨0,(exact_comp _ _).mpr .start,i,hi,by simpa [Axis.dist] using he⟩
  have hp (i : Plane) (hi : Reach (board s) i) : Reach (board (s ∩ box R)) i := by
    induction hi with
    | start => exact .start
    | @next x y hx hxy ho ih =>
      by_cases he : y = 0
      · rw [he];exact .start
      apply ih.next hxy
      have hm := hb x ((exact_comp _ _).mpr ih)
      have hbox : y ∈ box R := mem_erase.mpr ⟨he,in_box.mpr
        ((step_span hxy).trans hm)⟩
      simpa [board,he,hbox] using ho
  obtain ⟨x,hx,y,hy,hle⟩ := h
  exact hn ⟨x,(exact_comp _ _).mpr (hp x ((exact_comp _ _).mp hx)),y,
    (exact_comp _ _).mpr (hp y ((exact_comp _ _).mp hy)),hle⟩

lemma small_clip (h : ¬ large R s) : center (s ∩ box R) = center s := by
  unfold center
  rw [clip]
  intro i hi
  by_contra! he
  exact h ⟨0,(exact_comp _ _).mpr .start,i,hi,by simpa [Axis.dist] using he.le⟩

lemma few_clip (h : s.card ≤ R) : center (s ∩ box R) = center s := by
  unfold center
  rw [clip]
  intro i hi
  have ht := bounded (exact_comp s) ((exact_comp s _).mp hi)
  exact Nat.le_of_lt_succ (ht.trans_le ((comp_le s).trans (Nat.succ_le_succ h)))

lemma center_bound (h : s ⊆ box R) : |center s| ≤ (R:ℝ) := by
  have hp : 0 < ((comp s).card:ℝ) := by exact_mod_cast card_pos_exact (exact_comp s)
  rw [center,bary,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ comp s, (R:ℝ) := by
      apply sum_le_sum
      intro i hi
      obtain hi | hi := mem_insert.mp (mem_filter.mp hi).1
      · simp [hi]
      have hm := in_box.mp (show i ∈ offsets R from (mem_erase.mp (h hi)).2)
      unfold spanBox at hm
      have hh : |i.1| ≤ (R:ℤ) := by rw [← Int.natCast_natAbs]; omega
      exact_mod_cast hh
    _ = _ := by simp [mul_comm]

#print axioms diameter_local
#print axioms small_clip
#print axioms few_clip
#print axioms center_bound
end LastStep

