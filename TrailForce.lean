import Trail
namespace Ant.Site
open Finset
noncomputable section
def mask (s : Finset Point) (b : Bool) (ω : Env) : Env := fun x => if x ∈ s then ω x else !b
def visits (s : Finset Point) (b : Bool) (x : Point) (k : ℕ) (i : Point) (ω : Env) :=
  ∃ z, radius x z = k ∧ trail b (put (mask s b ω) i b) z i
def mustAsk (s t : Finset Point) (b : Bool) (x : Point) (k : ℕ) (ω : Env) :=
  ∃ i ∈ t, ∀ u, agreesOff t ω u → visits s b x k i u
theorem trailAsk {s t : Finset Point} {b : Bool} {x z y : Point} {k : ℕ} {ω : Env}
    (a : radius x z = k) (h : trail b (mask s b ω) z y) (no : ¬mustAsk s t b x k ω) :
    ∀ u, agreesOff t ω u → trail b (mask s b u) z y := by
  have copy (i : Point) (e : mask s b ω i = b) (w : i ∉ t) (u) (hu : agreesOff t ω u) :
      mask s b u i = b := by simpa [mask,hu i w] using e
  have raised (u : Env) (i j : Point) (e : mask s b u j = b) : put (mask s b u) i b j = b := by
    simp [put,e]
  induction h with
  | start e =>
    by_cases w : z ∈ t
    · exact (no ⟨z,w,fun _ _ => ⟨z,a,.start (by simp [put])⟩⟩).elim
    exact fun u hu => .start (copy z e w u hu)
  | @more v i _ l e ih =>
    by_cases w : i ∈ t
    · exact (no ⟨i,w,fun u hu => ⟨z,a,((ih u hu).mono (raised u i)).more l (by simp [put])⟩⟩).elim
    exact fun u hu => (ih u hu).more l (copy i e w u hu)

def spans (b : Bool) (x : Point) (n : ℕ) (ω : Env) :=
  ∃ y, trail b ω x y ∧ n ≤ radius x y
theorem spanAsk {s t : Finset Point} {b : Bool} {x : Point} {k n : ℕ} {ω η : Env}
    (hk : k ≤ n) (e : agreesOff t ω η)
    (h : spans b x n (mask s b ω)) (d : ¬spans b x n (mask s b η)) :
    mustAsk s t b x k ω := by
  obtain ⟨y,r,m⟩ := h
  obtain ⟨z,a,l,v⟩ := shellSplit r (hk.trans m)
  by_contra no
  exact d ⟨y,(trailAsk a l no η e).rev.join (trailAsk a v no η e),m⟩
#print axioms spanAsk
end
end Ant.Site
