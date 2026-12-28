import FullBand
namespace AntCycle
noncomputable section
variable {n k t : ℕ}

theorem cut_strip (hn : 0 < n) (r : ℕ → Plane) (h0 : (r 0).2 = 0)
    (ht : (r t).2 = 2*(n:ℤ)) (hs : ∀ i < t, Near (r i) (r (i+1))) :
    ∃ j ≤ t, (r j).2 = n ∧ ∀ i ≤ t-j, (n:ℤ) ≤ (r (j+i)).2 := by
  have e : ∃ i, i ≤ t ∧ (r (t-i)).2 ≤ (n:ℤ) := ⟨t,le_rfl,by simp [h0]⟩
  let s := Nat.find e
  have hh : s ≤ t ∧ (r (t-s)).2 ≤ (n:ℤ) := Nat.find_spec e
  have h (i : ℕ) (hi : t-s < i) (hi' : i ≤ t) : (n:ℤ) < (r i).2 := by
    by_contra! he
    exact Nat.find_min e (show t-i < s by omega) ⟨by omega,by rwa [Nat.sub_sub_self hi']⟩
  have hl : t-s < t := by
    by_contra! he
    rw [show t-s=t by omega,ht] at hh
    omega
  have hg := h (t-s+1) (by omega) (by omega)
  have hx := hs (t-s) hl
  unfold Near at hx
  have hy : (r (t-s)).2 = n := by omega
  refine ⟨t-s,by omega,hy,?_⟩
  intro i hi
  by_cases hi' : i = 0
  · simp [hi',hy]
  · exact (h _ (by omega) (by omega)).le

def innerMap (hk : 2*n ≤ k) (x : Offset (n-1)) : Offset k :=
  ⟨x.val,(in_offsets _).mpr (((in_offsets _).mp x.property).trans (by omega))⟩
def outerMap (hk : 2*n ≤ k) (x : Shell n) : Offset k :=
  ⟨x.val,(in_offsets _).mpr (((in_offsets _).mp (Finset.mem_filter.mp x.property).1).trans hk)⟩

theorem disjoint_shell (hn : 0 < n) (hk : 2*n ≤ k) :
    Function.Injective (Sum.elim (innerMap hk) (outerMap hk)) := by
  have h (x : Offset (n-1)) (y : Shell n) : innerMap hk x ≠ outerMap hk y := by
    intro e
    have he : x.val = y.val := congrArg (fun x : Offset k => x.val) e
    have hx := (in_offsets _).mp x.property
    have hy : n ≤ spanBox y.val := (Finset.mem_filter.mp y.property).2
    rw [he] at hx
    omega
  rintro (x|x) (y|y) e
  · have he : x.val = y.val := congrArg (fun x : Offset k => x.val) e
    exact congrArg Sum.inl (Subtype.ext he)
  · exact (h x y e).elim
  · exact (h y x e.symm).elim
  · have he : x.val = y.val := congrArg (fun x : Offset k => x.val) e
    exact congrArg Sum.inr (Subtype.ext he)

theorem radial_split (hn : 0 < n) (hk : 2*n ≤ k) {w : Offset k → Bool} (h : radial k w) :
    radial (n-1) (w ∘ innerMap hk) ∧ ¬ blocked n (w ∘ outerMap hk) := by
  obtain ⟨u,r,hz,he,hs,hw⟩ := h
  constructor
  · obtain ⟨v,hv,he',ho⟩ := leave_box (k:=n-1) r u hz (by omega) hs
    refine ⟨v,r,hz,he',fun i hi => hs i (hi.trans_le hv),?_⟩
    intro i hi
    obtain ⟨_,h'⟩ := hw i (hi.trans hv)
    exact ⟨ho i hi,h'⟩
  obtain ⟨t,ht,hb,hbox⟩ := leave_box (k:=2*n) r u hz (by omega) hs
  obtain ⟨d,hd⟩ := pick_face (r t)
  rw [hb,Nat.cast_mul,Nat.cast_ofNat] at hd
  let s := fun i => flipFace d (r i)
  have h0 : (s 0).2 = 0 := by
    rcases d with ⟨i,j⟩
    cases i <;> cases j <;> simp [s,flipFace,hz]
  have hh (i : ℕ) (hi : i < t) : Near (s i) (s (i+1)) := flip_step d (hs i (hi.trans_le ht))
  obtain ⟨j,hj,hj',ha⟩ := cut_strip (t:=t) hn s h0 hd hh
  intro hblocked
  apply hblocked d
  refine ⟨t-j,fun i => s (j+i),by simpa using hj',?_,?_,?_⟩
  · simpa only [Nat.add_sub_of_le hj] using (show (s t).2 = 2*(n:ℤ) from hd)
  · intro i hi
    exact hh (j+i) (by omega)
  · intro i hi
    have hmem : s (j+i) ∈ band n := by
      apply Finset.mem_filter.mpr
      refine ⟨?_,ha i hi⟩
      rw [in_offsets]
      unfold s
      rw [flip_span]
      exact (in_offsets _).mp (hbox _ (by omega))
    obtain ⟨hv,hv'⟩ := hw (j+i) (by omega)
    refine ⟨hmem,?_⟩
    have eq : outerMap hk (bandMap d (⟨s (j+i),hmem⟩ : Band n)) = ⟨r (j+i),hv⟩ :=
      Subtype.ext (flip_twice d _)
    simp only [Function.comp_apply,eq,hv']
end
end AntCycle
#print axioms AntCycle.radial_split

