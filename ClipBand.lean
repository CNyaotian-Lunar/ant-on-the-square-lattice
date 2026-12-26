import ClipUp
namespace Ant.Site
noncomputable section
def upBox (a : ℤ) (i : Point) : Point := (i.1,i.2+a)
theorem clipBand {w h m : ℕ} {ω : Env} {b : Bool} {x y : Point} {a : ℤ}
    (t : trail b (mask (axisBox w h) b ω) x y)
    (l : x.1 = 0) (r : y.1 = w)
    (bounds : ∀ v, trail b (mask (axisBox w h) b ω) x v → a ≤ v.2 ∧ v.2 ≤ a+m) :
    axisCross b w m (ω ∘ upBox a) := by
  let T := upBox (-a)
  let η := mask (axisBox w m) b (ω ∘ upBox a)
  have q (v) (g : trail b (mask (axisBox w h) b ω) x v) : η (T v) = b := by
    obtain ⟨i,j⟩ := rawMark g.last
    have u := bounds v g
    have k : T v ∈ axisBox w m := by
      simp only [T,upBox,axisBox,Finset.mem_product,Finset.mem_Icc] at i ⊢; omega
    simp only [η,mask,if_pos k]
    simpa [T,upBox] using j
  refine ⟨T x,T y,l,r,?_⟩
  clear r
  induction t with
  | start e => exact .start (q _ (.start e))
  | more t d e ih =>
    exact ih.more (by simpa [T,upBox,link,near,adj] using d) (q _ (t.more d e))
theorem windowSplit {w n M : ℕ} {b : Bool} {ω : Env} (hn : 0 < n)
    (h : axisCross b w (M*n) ω) :
    ∃ k : ℕ, k ≤ M ∧
      (axisCross b w (w+n) (ω ∘ upBox (k*n:ℕ)) ∨
       axisCross b w w (ω ∘ upShift ((k+1)*n:ℕ))) := by
  classical
  obtain ⟨x,y,l,r,t⟩ := h
  let P := fun k : ℕ => ∃ v, trail b (mask (axisBox w (M*n)) b ω) x v ∧ v.2 < (((k+1)*n:ℕ):ℤ)
  have e : P M := by
    have q := (rawMark t.last).1
    simp only [axisBox,Finset.mem_product,Finset.mem_Icc] at q
    exact ⟨y,t,by rw [Nat.add_mul,one_mul]; omega⟩
  have z : ∃ k, P k := ⟨_,e⟩
  let k := Nat.find z
  obtain ⟨u,i,j⟩ := Nat.find_spec z
  refine ⟨k,Nat.find_min' z e,?_⟩
  by_cases a : ∃ v, trail b (mask (axisBox w (M*n)) b ω) x v ∧ (((k+1)*n:ℕ):ℤ)+w < v.2
  · obtain ⟨v,g,d⟩ := a
    exact .inr (clipUp (i.rev.join g) j d)
  left
  apply clipBand t l r
  intro v g
  constructor
  · by_cases q : k = 0
    · have m := (rawMark g.last).1
      simpa [q] using (Finset.mem_Icc.mp (Finset.mem_product.mp m).2).1
    by_contra! d
    exact Nat.find_min z (show k-1 < k by omega) ⟨v,g,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩
  · have d : v.2 ≤ (((k+1)*n:ℕ):ℤ)+w := le_of_not_gt (fun u => a ⟨v,g,u⟩)
    rw [Nat.add_mul,one_mul] at d
    omega
#print axioms windowSplit
end
end Ant.Site
