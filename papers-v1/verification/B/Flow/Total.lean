import Flux
open AntW
noncomputable section
namespace AntFlow
variable {R N j : ℕ} {J : ArrayJ}
open scoped Classical
lemma memClean (s : Shape) :
    s ∈ clean R j ↔ Good R s ∧ s.card = j ∧ ∀ p ∈ s, p.2 ≠ 0 := by
  simp only [clean,Finset.mem_filter,memPool,and_assoc]

def extend (R j : ℕ) (x : ℤ) := (clean R j).image (fun s => insert (x,0) s)
lemma avoid (x : ℤ) {s : Shape} (hs : s ∈ clean R j) : (x,0) ∉ s :=
  fun h => (memClean _ |>.mp hs).2.2 _ h rfl

lemma addEnd (x : ℤ) (hx : x = 0 ∨ x = 1) {s : Shape} (hs : s ∈ clean R j) :
    insert (x,0) s ∈ pool R (j+1) := by
  obtain ⟨⟨hc,hi,hd⟩,hj,h0⟩ := (memClean s).mp hs
  rw [memPool,Finset.card_insert_of_notMem (avoid x hs),hj]
  refine ⟨⟨?_,?_,?_⟩,rfl⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact ⟨hx,by simp⟩
    exact hc p h
  · intro p hp q hq he
    rcases Finset.mem_insert.mp hp with rfl|a <;> rcases Finset.mem_insert.mp hq with rfl|b
    · rfl
    · exact (h0 _ b he.symm).elim
    · exact (h0 _ a he).elim
    exact hi _ a _ b he
  · intro p hp q hq
    rcases Finset.mem_insert.mp hp with rfl|a <;> rcases Finset.mem_insert.mp hq with rfl|b
    · simp
    · have := hc _ b; simp; omega
    · have := hc _ a; simp; omega
    exact hd _ a _ b

lemma partition (R j : ℕ) :
    pool R (j+1) = clean R (j+1) ∪ extend R j 0 ∪ extend R j 1 := by
  ext s
  simp only [Finset.mem_union,extend,Finset.mem_image]
  constructor
  · intro hs
    obtain ⟨⟨hc,hi,hd⟩,hj⟩ := (memPool s).mp hs
    by_cases hn : ∀ p ∈ s, p.2 ≠ 0
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hs,hn⟩))
    push_neg at hn
    obtain ⟨⟨x,y⟩,ha,he⟩ := hn
    change y = 0 at he
    subst y
    have hm : s.erase (x,0) ∈ clean R j := by
      rw [memClean,Finset.card_erase_of_mem ha,hj]
      refine ⟨⟨fun p h => hc _ (Finset.mem_of_mem_erase h),
        fun p h q k => hi _ (Finset.mem_of_mem_erase h) _ (Finset.mem_of_mem_erase k),
        fun p h q k => hd _ (Finset.mem_of_mem_erase h) _ (Finset.mem_of_mem_erase k)⟩,rfl,?_⟩
      intro p h hp
      exact (Finset.mem_erase.mp h).1 (hi p (Finset.mem_of_mem_erase h) _ ha hp)
    have ht := (hc _ ha).1
    change x = 0 ∨ x = 1 at ht
    rcases ht with rfl|rfl
    · exact Or.inl (Or.inr ⟨_,hm,Finset.insert_erase ha⟩)
    exact Or.inr ⟨_,hm,Finset.insert_erase ha⟩
  · rintro ((h|⟨t,h,rfl⟩)|⟨t,h,rfl⟩)
    · exact (Finset.mem_filter.mp h).1
    · exact addEnd _ (Or.inl rfl) h
    exact addEnd _ (Or.inr rfl) h

lemma extMem (x : ℤ) {s : Shape} (hs : s ∈ extend R j x) :
    (x,0) ∈ s ∧ ∀ y : ℤ, y ≠ x → (y,0) ∉ s := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
  refine ⟨Finset.mem_insert_self _ _,?_⟩
  intro y hy
  simp [hy,avoid y ht]

lemma trimClean {s : Shape} (hs : s ∈ clean R j) : trim true s = s := by
  unfold trim
  rw [Finset.erase_eq_of_notMem (show (0:Site) ∉ s from avoid 0 hs),
    Finset.erase_eq_of_notMem (show step true ∉ s from avoid 1 hs)]

lemma sumExt (J : ArrayJ) (R j : ℕ) (x : ℤ) (hx : x = 0 ∨ x = 1) :
    (∑ s ∈ extend R j x, J true (trim true s)) = ∑ s ∈ clean R j, J true s := by
  unfold extend
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro s hs
    congr 1
    rcases hx with rfl|rfl <;> simp [trim,step,show (0:Site) = (0,0) from rfl,avoid 0 hs,avoid 1 hs]
  · intro s hs t ht he
    have := congrArg (fun u : Shape => u.erase (x,0)) he
    simpa [avoid x hs,avoid x ht] using this
theorem total (h:Feasible N R J) (hr:0<R) (hj:j≤N) :
    ∑ t ∈ clean R j, J true t = (-2:ℝ)^j := by
  induction j with
  | zero =>
    have he : clean R 0 = {∅} := by
      ext s
      rw [memClean,Finset.mem_singleton]
      constructor
      · intro ht; exact Finset.card_eq_zero.mp ht.2.1
      rintro rfl
      simp [Good]
    simp [he,h.unit]
  | succ j ih =>
    have ha : Disjoint (clean R (j+1)) (extend R j 0) :=
      Finset.disjoint_left.mpr (fun _ hs ht => avoid 0 hs (extMem 0 ht).1)
    have hb : Disjoint (clean R (j+1) ∪ extend R j 0) (extend R j 1) := by
      rw [Finset.disjoint_left]
      intro s hs ht
      rcases Finset.mem_union.mp hs with hz|hz
      · exact avoid 1 hz (extMem 1 ht).1
      exact (extMem 1 ht).2 0 (by decide) (extMem 0 hz).1
    have hf := flux h hr hj (by omega)
    have hh : (∑ s ∈ clean R (j+1),J true (trim true s)) = ∑ s ∈ clean R (j+1),J true s :=
      Finset.sum_congr rfl fun _ hs => congrArg (J true) (trimClean hs)
    rw [partition,Finset.sum_union hb,Finset.sum_union ha,hh,sumExt _ _ _ _ (Or.inl rfl),
      sumExt _ _ _ _ (Or.inr rfl),ih (by omega)] at hf
    rw [pow_succ]; linarith
#print axioms total
end AntFlow
