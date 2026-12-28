import Rows
open Finset
noncomputable section
namespace AntBridge
open AntW
variable {N R : ℕ}

def restrict (N R : ℕ) (a : Shape → ℝ) (s : Col N R) : ℝ := a s.val

theorem round_trip (x : Col N R → ℝ) : restrict N R (coeff x) = x := by
  funext s
  simp [restrict, coeff, s.property]

theorem nonempty_agree (a : Shape → ℝ) (S : Shape) (hs : S ≠ ∅) :
    coeff (restrict N R a) S = Site.pad (box R) (Site.truncate N a) S := by
  by_cases h : S ⊆ box R <;> by_cases k : S.card ≤ N <;>
    simp [coeff, cols, restrict, Site.pad, Site.truncate, h, k, hs]

theorem const_cancel (a b : Shape → ℝ) (h : ∀ S, S ≠ ∅ → a S = b S)
    (e : AntW.Site ≃ AntW.Site) (t : ℝ) (S : Shape) :
    Site.residual t 0 e a S = Site.residual t 0 e b S := by
  have hk : Site.keep e a S = Site.keep e b S := by
    by_cases hs : S = ∅
    · simp [hs, Site.keep_zero]
    · unfold Site.keep Site.shift
      rw [h S hs, h _ (by simp [hs])]
  unfold Site.residual Site.drop Site.shift
  rw [hk, h _ (by simp), h _ (by simp)]

theorem restrict_eq (N R j : ℕ) (a : Shape → ℝ) :
    layer j (restrict N R a) =
    ∑ d : Bool, Site.cost (box R) 0 (trans d) (imposed d) (Site.truncate N a) j := by
  rw [layer_eq]
  apply sum_congr rfl
  intro d _
  unfold Site.cost
  rw [padded]
  apply sum_congr rfl
  intro S _
  rw [const_cancel _ _ (nonempty_agree (N:=N) (R:=R) a)]

theorem matrix_bound (hn : 0 < N) (R : ℕ) (a : Shape → ℝ) :
    AntLS.cost (mat N R) wt rhs (restrict N R a) ≤
    8 * (∑ S ∈ powersetCard N (box R), a S ^ 2) +
    (8 : ℝ)^N * ∑ j ∈ range N, ∑ d : Bool,
      Site.cost (box R) 0 (trans d) (imposed d) a j := by
  rw [← convert_cost, energy, restrict_eq]
  apply add_le_add
  · rw [Fintype.sum_bool]
    have h (d : Bool) := Site.cost_top (box R) 0 (trans d) (imposed d) a hn
    exact (add_le_add (h true) (h false)).trans_eq (by ring)
  · apply le_of_eq
    apply congrArg (fun v : ℝ => (8 : ℝ)^N * v)
    apply sum_congr rfl
    intro j hj
    rw [restrict_eq]
    exact sum_congr rfl fun d _ => Site.cost_low _ _ _ _ _ (mem_range.mp hj)

theorem rational_bound (hn : 0 < N) (R : ℕ) :
    ∃ (x : Col N R → ℚ) (q : ℚ), energy (fun j => (x j : ℝ)) = (q : ℝ) ∧
      (∀ y : Col N R → ℝ, (q : ℝ) ≤ energy y) ∧
      ∀ a : Shape → ℝ, (q : ℝ) ≤
        8 * (∑ S ∈ powersetCard N (box R), a S ^ 2) +
        (8 : ℝ)^N * ∑ j ∈ range N, ∑ d : Bool,
          Site.cost (box R) 0 (trans d) (imposed d) a j := by
  obtain ⟨x,q,hx,hq⟩ := rational_W N R
  refine ⟨x,q,hx,hq,fun a => (hq (restrict N R a)).trans ?_⟩
  rw [convert_cost]
  exact matrix_bound hn R a

end AntBridge
