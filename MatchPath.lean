import SpliceBound
namespace Ant.Site
open Finset
noncomputable section
def near (x y : Point) (n : ℕ) :=
  (x.1-y.1).natAbs ≤ n ∧ (x.2-y.2).natAbs ≤ n
def block (x : Point) (n : ℕ) : Finset Point :=
  Icc (x.1-n) (x.1+n) ×ˢ Icc (x.2-n) (x.2+n)
theorem inBlock (x y : Point) (n : ℕ) : y ∈ block x n ↔ near x y n := by
  simp only [block,mem_product,mem_Icc,near]; omega
theorem blockSize (x : Point) (n : ℕ) : (block x n).card = (2*n+1)^2 := by
  rw [block,card_product,Int.card_Icc,Int.card_Icc,pow_two]
  congr 1 <;> omega

inductive dark (ω : Env) (x : Point) : Point → Prop
| start : ω x = false → dark ω x x
| more {y z : Point} : dark ω x y → near y z 1 → ω z = false → dark ω x z

def longDark (ω : Env) (x : Point) (n : ℕ) :=
  ∃ y, dark ω x y ∧ ¬near x y (n-1)

theorem prefixDark (ω η : Env) (x : Point) (n : ℕ)
    (hn : 0 < n) (e : ∀ z ∈ block x n, ω z = η z) (y : Point) (h : dark ω x y) :
    dark η x y ∨ longDark η x n := by
  induction h with
  | start a =>
    left
    apply dark.start
    rw [← e x ((inBlock _ _ _).mpr (by simp [near]))]
    exact a
  | @more y z _ b c ih =>
    rcases ih with u|v
    · by_cases r : near x y (n-1)
      · have zmem : z ∈ block x n := by
          rw [inBlock]
          unfold near at *
          omega
        exact Or.inl (.more u b ((e z zmem).symm.trans c))
      · exact Or.inr ⟨y,u,r⟩
    · exact Or.inr v
theorem localDark (x : Point) (n : ℕ) (hn : 0 < n) :
    localEvent (fun ω => longDark ω x n) (block x n) := by
  rintro ω η e ⟨y,h,t⟩
  exact (prefixDark ω η x n hn e y h).elim (fun z => ⟨y,z,t⟩) id
#print axioms localDark
end
end Ant.Site
