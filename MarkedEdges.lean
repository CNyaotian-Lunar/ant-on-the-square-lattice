import DarkProb
namespace Ant.Site
open Finset
noncomputable section
open Classical
def foot (N : ℕ) := (range N).image (fun j : ℕ => ((j:ℤ),(0:ℤ)))
def mark (N : ℕ) (ω : Env) (y : Point) := ∃ x ∈ foot N, dark ω x y
def line (N : ℕ) (ω : Env) (f : Point → ℤ) (x y : Point) :=
  if mark N ω x ∨ mark N ω y then f y - f x else 0
def sep (N : ℕ) (ω : Env) (f : Point → ℤ) :=
  ∀ x ∈ square N, ∀ y ∈ square N, adj x y → ω x = true → ω y = true → f x = f y

theorem commonLine {N : ℕ} {ω : Env} {f : Point → ℤ} (h : sep N ω f)
    {x y z : Point} (u : x ∈ square N) (v : y ∈ square N) (e : adj x y)
    (m : mark N ω z) (a : near z x 1) (b : near z y 1) :
    line N ω f x y = f y - f x := by
  unfold line
  split
  · rfl
  rename_i t
  obtain ⟨i,hi,r⟩ := m
  have ox : ω x = true := by
    cases c : ω x with
    | true => rfl
    | false => exact False.elim (t (.inl ⟨i,hi,.more r a c⟩))
  have oy : ω y = true := by
    cases c : ω y with
    | true => rfl
    | false => exact False.elim (t (.inr ⟨i,hi,.more r b c⟩))
  rw [h x u y v e ox oy,sub_self]

theorem curl {N : ℕ} {ω : Env} {f : Point → ℤ} (h : sep N ω f)
    (i j : ℕ) (hi : i+1 < N) (hj : j+1 < N) :
    line N ω f (i,j) (i+1,j) + line N ω f (i+1,j) (i+1,j+1) =
    line N ω f (i,j) (i,j+1) + line N ω f (i,j+1) (i+1,j+1) := by
  let P := fun z : Point => (i:ℤ) ≤ z.1 ∧ z.1 ≤ i+1 ∧ (j:ℤ) ≤ z.2 ∧ z.2 ≤ j+1
  by_cases t : ∃ z, P z ∧ mark N ω z
  · obtain ⟨z,hz,m⟩ := t
    have g (x y : Point) (a : P x) (b : P y) (e : adj x y) :
        line N ω f x y = f y - f x := by
      apply commonLine h _ _ e m <;>
        simp only [P,square,mem_product,mem_Ico,near] at * <;> omega
    rw [g (i,j) (i+1,j),g (i+1,j) (i+1,j+1),g (i,j) (i,j+1),g (i,j+1) (i+1,j+1)]
    · ring
    all_goals simp only [P,adj]; omega
  · have g (x : Point) (a : P x) : ¬ mark N ω x := fun b => t ⟨x,a,b⟩
    simp [line,g (i,j) (by unfold P; dsimp; omega),g (i+1,j) (by unfold P; dsimp; omega),
      g (i,j+1) (by unfold P; dsimp; omega),g (i+1,j+1) (by unfold P; dsimp; omega)]
#print axioms curl
end
end Ant.Site
