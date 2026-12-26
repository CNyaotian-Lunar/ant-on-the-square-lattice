import DarkCritical
namespace Ant.Site
noncomputable section
theorem innerLink {x y : Point} {b : Bool} {ω : Env} {n : ℕ}
    (a : ∀ z ∈ block x n, ω z = b) (m : y ∈ block x n) : trail b ω x y := by
  suffices h : ∀ k : ℕ, ∀ z ∈ block x n, (x.1-z.1).natAbs + (x.2-z.2).natAbs ≤ k →
      trail b ω x z from h _ y m le_rfl
  intro k
  induction k with
  | zero =>
    intro z t l
    have e : x = z := by apply Prod.ext <;> omega
    subst z; exact .start (a x t)
  | succ k ih =>
    intro z t l
    by_cases eq : x = z
    · subst z; exact .start (a x t)
    have d : ∃ w ∈ block x n, (x.1-w.1).natAbs + (x.2-w.2).natAbs ≤ k ∧ adj w z := by
      rw [inBlock] at t
      unfold near at t
      simp only [ne_eq,Prod.ext_iff] at eq
      by_cases i : x.1 < z.1
      · exact ⟨(z.1-1,z.2),by simp only [inBlock,near]; omega,by dsimp; omega,by simp [adj]⟩
      by_cases j : z.1 < x.1
      · exact ⟨(z.1+1,z.2),by simp only [inBlock,near]; omega,by dsimp; omega,by simp [adj]⟩
      by_cases u : x.2 < z.2
      · exact ⟨(z.1,z.2-1),by simp only [inBlock,near]; omega,by dsimp; omega,by simp [adj]⟩
      exact ⟨(z.1,z.2+1),by simp only [inBlock,near]; omega,by dsimp; omega,by simp [adj]⟩
    obtain ⟨w,u,l',r⟩ := d
    exact (ih w u l').more (by cases b; exact linkNear (b := true) r; exact r) (a z t)
theorem bandWired {x : Point} {n : ℕ} {ω : Env} {b : Bool} (h : band b x n ω) : wired b x n ω := by
  obtain ⟨y,m,z,t,r⟩ := h
  let η := splice (block x n) (fun _ => b) ω
  have u : trail b η x y := innerLink (fun i hi => by simp [η,splice,hi]) m
  have v : trail b η y z := t.mono (by intro i l; simp [η,splice,l])
  have q := radTriangle y x z
  have l : radius y x ≤ n := by rw [inBlock] at m; unfold radius near at *; omega
  exact ⟨z,u.join v,by omega⟩
#print axioms bandWired
end
end Ant.Site
