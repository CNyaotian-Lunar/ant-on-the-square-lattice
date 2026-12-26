import IntegrateSlope
namespace Ant
theorem supportInd (T : Finset Point) (P : Field → Prop)
    (base : ∀ s v, s.Nodup → s.toFinset ⊆ T → P (mono s v))
    (add : ∀ f g, P f → P g → P (fun ω => f ω + g ω))
    (sub : ∀ f g, P f → P g → P (fun ω => f ω - g ω))
    (f : Field) (hf : depends T.toList f) : P f := by
  suffices main : ∀ xs : List Point, xs.toFinset ⊆ T → ∀ f, depends xs f → ∀ s : List Point, s.Nodup → s.toFinset ⊆ T → P (mask s f) by
    simpa [mask,lit] using main T.toList (by simp) f hf [] (by simp) (by simp)
  intro xs
  induction xs with
  | nil =>
    intro part f h s hs subS
    have e : mask s f = mono s (f (fun _ => false)) := by
      funext ω
      unfold mask mono
      rw [h ω (fun _ => false) (by simp)]
    rw [e]
    exact base _ _ hs subS
  | cons x xs ih =>
    intro part f h s hs subS
    have px : x ∈ T := part (by simp)
    have tail : xs.toFinset ⊆ T := fun i hi => part (by simp [hi])
    have more : (s.insert x).toFinset ⊆ T := by
      rw [show (s.insert x).toFinset = insert x s.toFinset by ext; simp]
      exact Finset.insert_subset px subS
    let g (b : Bool) : Field := fun ω => f (put ω x b)
    have dep (b : Bool) : depends xs (g b) := by
      intro ω η e
      apply h
      intro y hy
      by_cases u : y = x
      · simp [put,u]
      · simp [put,u,e y ((List.mem_cons.mp hy).resolve_left u)]
    have hd : (s.insert x).Nodup := by
      by_cases u : x ∈ s
      · rwa [List.insert_of_mem u]
      · rw [List.insert_of_not_mem u];exact List.nodup_cons.mpr ⟨u,hs⟩
    have split : mask s f = fun ω => mask s (g false) ω +
        (mask (s.insert x) (g true) ω - mask (s.insert x) (g false) ω) := by
      funext ω
      have e : put ω x (ω x) = ω := by
        funext y;by_cases t : y = x <;> simp [put,t]
      simp only [mask,insLit,g]
      cases b : ω x <;> rw [b] at e <;> simp [e] <;> split <;> omega
    rw [split]
    exact add _ _ (ih tail _ (dep false) _ hs subS) (sub _ _ (ih tail _ (dep true) _ hd more) (ih tail _ (dep false) _ hd more))
#print axioms supportInd
end Ant
