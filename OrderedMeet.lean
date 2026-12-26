import OrderedFlux
namespace Ant.Site
noncomputable section
theorem orderedMeet {P Q : Point → Prop} {x y d e : Point} {b : Bool}
    (h : traceOn P (link b) x y) (g : traceOn Q (link b) d e)
    (a : ∀ u, P u → d.1 ≤ u.1 ∧ e.2 ≤ u.2)
    (t : ∀ v, Q v → x.1 ≤ v.1 ∧ v.2 ≤ y.2) (l : x.2 < d.2) :
    ∃ i j, P i ∧ Q j ∧ (i = j ∨ link b i j) := by
  by_contra z
  have k : traceOn Q (fun i j => near i j 1) d e := by
    clear z a t
    induction g with
    | start u => exact .start u
    | more _ l w ih => exact ih.more (linkNear l) w
  cases b
  · apply orderedFlux (fillTrace h) k _ _ t l
    · rintro i j p q rfl
      rcases p with u|⟨u,v,l,_,m,rfl⟩
      · exact z ⟨_,_,u,q,.inl rfl⟩
      · exact z ⟨_,_,l,q,.inr (by change near u (u.1,v.2) 1; unfold near at *; dsimp; omega)⟩
    · rintro i (u|⟨u,v,l,pv,_,rfl⟩)
      · exact a i u
      · exact ⟨(a u l).1,(a v pv).2⟩
  · exact orderedFlux h k (fun i j p q r => z ⟨i,j,p,q,.inl r⟩) a t l

theorem orderedConnect {s : Finset Point} {b : Bool} {ω : Env} {x y d e : Point}
    (h : trail b (mask s b ω) x y) (g : trail b (mask s b ω) d e)
    (a : ∀ u ∈ s, d.1 ≤ u.1 ∧ e.2 ≤ u.2)
    (t : ∀ v ∈ s, x.1 ≤ v.1 ∧ v.2 ≤ y.2) (m : x.1 = d.1) (l : x.2 ≤ d.2) :
    trail b (mask s b ω) x d := by
  rcases l.eq_or_lt with q|q
  · rw [Prod.ext m q]; exact .start g.rev.last
  obtain ⟨i,j,⟨_,u⟩,⟨_,v⟩,k⟩ := orderedMeet (traceFrom h) (traceFrom g)
    (fun i w => a i w.1) (fun i w => t i w.1) q
  rcases k with rfl|k
  · exact u.join v.rev
  · exact (u.more k v.last).join v.rev
#print axioms orderedConnect
end
end Ant.Site
