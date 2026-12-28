import OpenStep
import Closed12
import TrialLaw
noncomputable section
open Finset AntW AntTrial
namespace OpenStep
variable {N R : ℕ} {a b : ℝ}

def shrinkSet (R : ℕ) (s : Shape) : Finset (Data R) :=
  univ.filter (fun i => i.val ∈ s)

lemma shrink_map (S : Finset (Data R)) :
    shrinkSet R (S.map (Site.labels (box R))) = S := by
  ext i
  simp [shrinkSet, Site.labels]

def layer (N : ℕ) (a : ℝ) (f : (Data R → Bool) → ℝ) (s : Col N R) :=
  Site.coef a f (shrinkSet R s.val)

theorem layer_bound (N : ℕ) (ha : 0 < a) (hu : a < 1) (f : (Data R → Bool) → ℝ) :
    AntCut.mass (layer N a f) N ≤ Press.wt N a * ∑ x, Site.law a x * f x ^ 2 := by
  let g := fun s : Shape => Site.odds a ^ s.card * Site.coef a f (shrinkSet R s) ^ 2
  have h : ∑ s ∈ (box R).powerset, g s = ∑ x, Site.law a x * f x ^ 2 := by
    have hs := Site.changeIndex (Site.labels (box R)) g
    rw [Site.labels_ok] at hs
    rw [← hs]
    simp only [g,shrink_map,card_map]
    rw [← Site.parseval ha hu,Site.inversion ha hu]
  have ho : 0 < Site.odds a := div_pos ha (sub_pos.mpr hu)
  have hi : Press.wt N a = (Site.odds a ^ N)⁻¹ := by
    rw [← inv_pow, Site.odds, inv_div]; rfl
  rw [hi,le_inv_mul_iff₀ (pow_pos ho N),← h]
  unfold AntCut.mass
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (s := (cols N R).filter (fun s => s.card = N)) (t := (box R).powerset)
    (f := g) (fun s hs => (mem_filter.mp (mem_filter.mp hs).1).1) ?_)
  · apply sum_le_sum
    intro s hs
    obtain ⟨h1,h2⟩ := mem_filter.mp hs
    simp [g,h2,AntCut.ext,h1,layer]
  · intro s _ _
    exact mul_nonneg (pow_nonneg ho.le _) (sq_nonneg _)

theorem increment (N : ℕ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (X Y : (Data R → Bool) → ℝ)
    (hx : ∀ x, |X x| ≤ R) (hy : ∀ x, Y x ∈ Set.Icc (0:ℝ) 1) :
    AntCut.mass (layer N a (fun x => X x * K a b Y x)) N ≤
      (R:ℝ)^2 * Press.wt N a * ∑ y, Site.law b y * Y y := by
  apply (layer_bound N ha (hab.trans hb) _).trans
  rw [← push ha.le hab hb Y,mul_comm ((R:ℝ)^2),mul_assoc]
  have hwt : 0 ≤ Press.wt N a :=
    pow_nonneg (div_pos (sub_pos.mpr (hab.trans hb)) ha).le _
  apply mul_le_mul_of_nonneg_left _ hwt
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm ((R:ℝ)^2),mul_pow]
  apply mul_le_mul_of_nonneg_left _ (law_nn ha.le (hab.trans hb) x)
  have hk := rangeK hab hb Y hy x
  exact mul_le_mul (sq_le_sq.mpr ((hx x).trans (le_abs_self _)))
    (by rw [sq];exact mul_le_of_le_one_right hk.1 hk.2) (sq_nonneg _) (sq_nonneg _)

#print axioms layer_bound
#print axioms increment
end OpenStep



