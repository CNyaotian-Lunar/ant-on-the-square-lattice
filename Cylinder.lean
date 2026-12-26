import AntWindows
namespace Ant
def mask (s : List Point) (f : Field) : Field := fun ω => if lit ω s then f ω else 0
theorem monoDepends (s : List Point) (v : Int) : depends s (mono s v) := by
  intro ω η h
  have l : lit ω s = true ↔ lit η s = true := by
    simp only [lit,List.all_eq_true]
    constructor
    · intro g x hx; rw [← h x hx]; exact g x hx
    · intro g x hx; rw [h x hx]; exact g x hx
  simp only [mono,l]

theorem expectMono (p : Rat) (s : List Point) (v : Int) (h : s.Nodup) :
    expect p (mono s v) = (v : Rat) * moment p s := by
  rw [expectEq _ (monoDepends _ _),productLaw _ _ _ h (fun _ h => h)]

theorem cylinderInduction (P : Field → Prop)
    (base : ∀ s v, s.Nodup → P (mono s v))
    (add : ∀ f g, P f → P g → P (fun ω => f ω + g ω))
    (sub : ∀ f g, P f → P g → P (fun ω => f ω - g ω))
    (f : Field) (hf : cyl f) : P f := by
  obtain ⟨xs,h⟩ := hf
  suffices aux : ∀ s : List Point, s.Nodup → P (mask s f) by
    simpa [mask,lit] using aux [] (by simp)
  induction xs generalizing f with
  | nil =>
    intro s hs
    have e : mask s f = mono s (f (fun _ => false)) := by
      funext ω
      unfold mask mono
      rw [h ω (fun _ => false) (by simp)]
    rw [e]
    exact base _ _ hs
  | cons x xs ih =>
    intro s hs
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
    exact add _ _ (ih _ (dep false) _ hs) (sub _ _ (ih _ (dep true) _ hd) (ih _ (dep false) _ hd))
#print axioms cylinderInduction
#print axioms expectMono
end Ant
