import FullIndep
namespace AntCycle
noncomputable section
variable {n k : ℕ}
abbrev Face := Bool × Bool

def flipFace (d : Face) (x : Plane) : Plane :=
  match d with
  | (true,true) => x
  | (true,false) => -x
  | (false,true) => (x.2,x.1)
  | (false,false) => (-x.2,-x.1)

theorem flip_twice (d : Face) (x : Plane) : flipFace d (flipFace d x) = x := by
  rcases d with ⟨i,j⟩
  cases i <;> cases j <;> simp [flipFace]

theorem flip_span (d : Face) (x : Plane) : spanBox (flipFace d x) = spanBox x := by
  rcases d with ⟨i,j⟩
  cases i <;> cases j <;> simp [flipFace,spanBox,max_comm]

theorem flip_step (d : Face) {x y : Plane} (h : Near x y) : Near (flipFace d x) (flipFace d y) := by
  rcases d with ⟨i,j⟩
  unfold Near at h
  cases i <;> cases j <;> simp [flipFace,Near] <;> omega

theorem pick_face (x : Plane) : ∃ d : Face, (flipFace d x).2 = (spanBox x:ℤ) := by
  by_cases h : x.1.natAbs ≤ x.2.natAbs
  · by_cases hy : 0 ≤ x.2
    · exact ⟨(true,true),by unfold spanBox; change x.2 = _; omega⟩
    · exact ⟨(true,false),by unfold spanBox; change -x.2 = _; omega⟩
  · by_cases hx : 0 ≤ x.1
    · exact ⟨(false,true),by unfold spanBox; change x.1 = _; omega⟩
    · exact ⟨(false,false),by unfold spanBox; change -x.1 = _; omega⟩

def band (n : ℕ) : Finset Plane := (offsets (2*n)).filter fun z => (n:ℤ) ≤ z.2
abbrev Band (n : ℕ) := ↥(band n)
def shell (n : ℕ) : Finset Plane := (offsets (2*n)).filter fun z => n ≤ spanBox z
abbrev Shell (n : ℕ) := ↥(shell n)
theorem in_offsets (x : Plane) : x ∈ offsets k ↔ spanBox x ≤ k := by
  simp only [offsets,Finset.mem_product,Finset.mem_Icc,spanBox]
  omega

def bandMap (d : Face) (x : Band n) : Shell n :=
  ⟨flipFace d x.val,by
    have hh := x.property
    simp only [band, Finset.mem_filter,in_offsets] at hh
    simp only [shell,Finset.mem_filter,in_offsets,flip_span]
    exact ⟨hh.1,by unfold spanBox; omega⟩⟩

def shortCross (n : ℕ) (w : Band n → Bool) : Prop :=
  ∃ (t : ℕ) (r : ℕ → Plane), (r 0).2 = n ∧ (r t).2 = 2*(n:ℤ) ∧
    (∀ i < t, Near (r i) (r (i+1))) ∧ (∀ i ≤ t, ∃ h : r i ∈ band n, w ⟨r i,h⟩ = true)

def blocked (n : ℕ) (w : Shell n → Bool) := ∀ d : Face, ¬ shortCross n (w ∘ bandMap d)

theorem block_prob {p δ : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hd : 0 ≤ δ)
    (hs : avg p (hit (shortCross n)) ≤ 1-δ) : δ^4 ≤ avg p (hit (blocked n)) := by
  let A := fun (d : Face) (w : Shell n → Bool) => ¬ shortCross n (w ∘ bandMap d)
  have hm (d : Face) : Downward (A d) := by
    intro w z hw hz he
    obtain ⟨t,r,x,y,g,k⟩ := he
    apply hz
    refine ⟨t,r,x,y,g,?_⟩
    intro i hi
    obtain ⟨h,h'⟩ := k i hi
    refine ⟨h,?_⟩
    have h1 := hw (bandMap d (⟨r i,h⟩ : Band n))
    simp only [Function.comp_apply] at h' ⊢
    rw [h'] at h1
    exact le_antisymm (by cases z _ <;> decide) h1
  have ha (d : Face) : δ ≤ avg p (hit (A d)) := by
    have hi : Function.Injective (@bandMap n d) := by
      intro x y e
      have h : flipFace d x.val = flipFace d y.val := congrArg Subtype.val e
      apply Subtype.ext
      simpa only [flip_twice] using congrArg (flipFace d) h
    have e := marginal p (hit (fun w => ¬ shortCross n w)) (bandMap d) hi
    change avg p (hit (A d)) = _ at e
    rw [e,opposite]
    linarith
  have h := all_down hp hu hd A hm ha
  rw [show Fintype.card Face = 4 by simp [Face]] at h
  exact h
end
end AntCycle
#print axioms AntCycle.block_prob
