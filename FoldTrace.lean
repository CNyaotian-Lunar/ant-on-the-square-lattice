import FoldBox
namespace Ant.Site
noncomputable section
theorem traceJoin {P : Point → Prop} {L : Point → Point → Prop} {x y z : Point}
    (a : traceOn P L x y) (t : traceOn P L y z) : traceOn P L x z := by
  induction t with
  | start => exact a
  | more _ l e ih => exact ih.more l e
def twiceSet (n : ℕ) (P : Point → Prop) (z : Point) := P z ∨ P (reflectX n z)
theorem folded {n : ℕ} {P : Point → Prop} {b : Bool} {x y : Point}
    (h : traceOn P (link b) x y) (c : y.1 = 16*(n:ℤ)) :
    traceOn (twiceSet n P) (link b) x (reflectX n x) := by
  have a : traceOn (twiceSet n P) (link b) (reflectX n y) (reflectX n x) := by
    clear c
    induction h with
    | start e => exact .start (.inr (by rwa [refTwice]))
    | more _ l e ih => exact ih.pre (.inr (by rwa [refTwice])) (refLink n _ _ (linkRev l))
  have k : reflectX n y = y := by apply Prod.ext <;> simp [reflectX] <;> omega
  rw [k] at a
  exact traceJoin (liftTrace h (fun _ p => .inl p)) a
def topTouch (n : ℕ) (b : Bool) (P : Point → Prop) (ω : Env) :=
  ∃ v i j : Point, v.2 = 17*(n:ℤ) ∧ trail b (mask (wide n) b ω) i v ∧ P j ∧
    (i = j ∨ link b i j)
theorem foldHit {n : ℕ} {P : Point → Prop} {b : Bool} {x y : Point}
    (h : traceOn P (link b) x y) (a : x.1 = 2*(n:ℤ)) (c : y.1 = 16*(n:ℤ))
    (t : ∀ z, P z → 0 ≤ z.2 ∧ z.2 ≤ 17*(n:ℤ))
    {ω : Env} (v : upright n b ω) : topTouch n b P ω ∨ topTouch n b P (ω ∘ reflectX n) := by
  obtain ⟨l,r,u,w,s⟩ := v
  have g : traceOn (fun i => i ∈ wide n ∧ trail b (mask (wide n) b ω) i r) (link b) l r := by
    suffices q : ∀ i, trail b (mask (wide n) b ω) l i → trail b (mask (wide n) b ω) i r →
        traceOn (fun z => z ∈ wide n ∧ trail b (mask (wide n) b ω) z r) (link b) l i from
      q r s (.start s.last)
    intro i p
    induction p with
    | start k => exact fun d => .start ⟨(rawMark k).1,d⟩
    | more p k e ih =>
      intro d
      exact (ih ((trail.more (.start p.last) k e).join d)).more k ⟨(rawMark e).1,d⟩
  obtain ⟨i,j,⟨_,q⟩,z,k⟩ := meetTrace g (folded h c) (by
    rintro i ⟨m,_⟩
    simp only [wide,offBox,Finset.mem_product,Finset.mem_Icc] at m
    simp only [reflectX]; omega) (by
    intro i m; rw [u,w]; exact m.elim (t i) (t (reflectX n i)))
  rcases z with d|d
  · exact .inl ⟨r,i,j,w,q,d,k⟩
  exact .inr ⟨reflectX n r,reflectX n i,reflectX n j,w,refArm q,d,k.imp (congrArg (reflectX n)) (refLink n _ _)⟩
#print axioms foldHit
end
end Ant.Site
