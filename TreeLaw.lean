import JointSplit
namespace Ant.Site
open Finset
noncomputable section
inductive Reads (p : unitInterval) : Finset Point → Field → (Point → ℝ) → Prop
| leaf {s f r} (fixed : ∀ ω η, f ω = f η) (pos : ∀ y ∈ s, 0 ≤ r y) : Reads p s f r
| node {s f r} (x : Point) (hx : x ∈ s) (root : 1 ≤ r x)
    (a b : Point → ℝ)
    (next : ∀ y ∈ s.erase x, mix p (a y) (b y) ≤ r y)
    (l : Reads p (s.erase x) (pin f x false) a)
    (h : Reads p (s.erase x) (pin f x true) b) : Reads p s f r

def budget (p : unitInterval) (s : Finset Point) (g : Field) (r : Point → ℝ) :=
  ∑ y ∈ s, r y * covAt p g y

theorem budgetPin (p : unitInterval) (x : Point) (s : Finset Point) (r : Point → ℝ)
    {g : Field} (cg : cyl g) :
    mix p (budget p (s.erase x) (pin g x false) r) (budget p (s.erase x) (pin g x true) r)
      = budget p (s.erase x) g r := by
  unfold mix budget
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  rw [covPin p x y cg (mem_erase.mp hy).1]
  ring

theorem budgetNode (p : unitInterval) (x : Point) {s : Finset Point} (hx : x ∈ s)
    {g : Field} (cg : cyl g) (mg : rising g) {r a b : Point → ℝ}
    (root : 1 ≤ r x) (next : ∀ y ∈ s.erase x, mix p (a y) (b y) ≤ r y) :
    covAt p g x + mix p (budget p (s.erase x) g a) (budget p (s.erase x) g b) ≤
      budget p s g r := by
  unfold budget mix
  rw [← add_sum_erase _ _ hx,mul_sum,mul_sum,← sum_add_distrib]
  apply add_le_add (le_mul_of_one_le_left (influenceNonneg p x cg mg) root)
  apply sum_le_sum
  intro y hy
  apply le_trans _ (mul_le_mul_of_nonneg_right (next y hy) (influenceNonneg p y cg mg))
  unfold mix
  exact le_of_eq (by ring)
#print axioms budgetNode
end
end Ant.Site
