import JointMin
open AntW
noncomputable section
namespace AntCut
variable {M N D R : ℕ}
def ext (x : Col M D → ℝ) (s : Shape) := if h : s ∈ cols M D then x ⟨s,h⟩ else 0
def cut (N R : ℕ) (x : Col M D → ℝ) (s : Col N R) := ext x s.val
lemma row (x : Col M D → ℝ) (e : Edge) :
    residual x e = (field e:ℝ) + ∑ s ∈ cols M D, (entry e s:ℝ)*ext x s := by
  rw [Finset.sum_subtype (p:=fun s => s ∈ cols M D) (F:=inferInstanceAs (Fintype (Col M D))) (cols M D) (fun _ => Iff.rfl)]
  simp [residual,ext]

lemma larger (s : Shape) (hs : s ∈ cols M D) (hn : s.card ≤ N) (hd : D ≤ R) :
    s ∈ cols N R := by
  obtain ⟨hb,hp,_⟩ := (col_spec _).mp hs
  rw [col_spec]
  refine ⟨?_,hp,hn⟩
  intro z hz
  have h := hb z hz
  exact ⟨h.1,by omega⟩

lemma band (e : Edge) (s : Shape) (h : entry e s ≠ 0) :
    e.2.card ≤ s.card ∧ s.card ≤ e.2.card+1 := by
  obtain ⟨hl,hr⟩ := degree e.1 s
  by_cases hh : right e.1 s = e.2
  · rw [hh] at hr
    split at hr <;> omega
  by_cases hk : left e.1 s = e.2
  · rw [hk] at hl
    split at hl <;> omega
  simp [entry,hh,hk] at h

theorem lowerRow (x : Col M D → ℝ) (hd : D ≤ R) (e : Edge) (hn : e.2.card < N) :
    residual (cut N R x) e = residual x e := by
  rw [row,row]
  apply congrArg ((field e:ℝ)+·)
  trans ∑ s ∈ cols N R ∩ cols M D, (entry e s:ℝ)*ext x s
  · have he : ∀ s ∈ cols N R, ext (cut N R x) s = ext x s := by
      intro s hs; simp [ext,cut,hs]
    refine Eq.trans (Finset.sum_congr rfl (fun s hs => congrArg ((entry e s:ℝ)*·) (he s hs))) ?_
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro s hs hm
    have hk : s ∉ cols M D := fun h => hm (Finset.mem_inter.mpr ⟨hs,h⟩)
    simp [ext,hk]
  apply Finset.sum_subset Finset.inter_subset_right
  intro s hs hm
  by_cases h : entry e s = 0
  · simp [h]
  exact (hm (Finset.mem_inter.mpr ⟨larger s hs (by have := band e s h; omega) hd,hs⟩)).elim

def bySize (M D j : ℕ) := (outputs M D).filter fun e => e.2.card = j
lemma layerSum (x : Col M D → ℝ) (j : ℕ) :
    layer j x = ∑ e ∈ bySize M D j, residual x e ^ 2 := by
  rw [bySize,Finset.sum_filter]
  exact (Finset.sum_subtype (outputs M D) (fun _ => Iff.rfl)
    (fun e => if e.2.card = j then residual x e ^ 2 else 0)).symm

theorem lowerLayer (x : Col M D → ℝ) (hd : D ≤ R) {j : ℕ} (hj : j < N) :
    layer j (cut N R x) = layer j x := by
  rw [layerSum,layerSum]
  let A := bySize N R j ∪ bySize M D j
  have hu {k r : ℕ} (y : Col k r → ℝ) (ha : bySize k r j ⊆ A) :
      (∑ e ∈ bySize k r j, residual y e ^ 2) = ∑ e ∈ A, residual y e ^ 2 := by
    apply Finset.sum_subset ha
    intro e he hn
    have hc : e.2.card = j := by
      rcases Finset.mem_union.mp he with h|h <;> exact (Finset.mem_filter.mp h).2
    rw [outside y e (fun h => hn (Finset.mem_filter.mpr ⟨h,hc⟩)),sq,zero_mul]
  rw [hu _ Finset.subset_union_left,hu x Finset.subset_union_right]
  apply Finset.sum_congr rfl
  intro e he
  have hc : e.2.card = j := by
    rcases Finset.mem_union.mp he with h|h <;> exact (Finset.mem_filter.mp h).2
  rw [lowerRow x hd e (by omega)]
#print axioms lowerLayer
end AntCut
