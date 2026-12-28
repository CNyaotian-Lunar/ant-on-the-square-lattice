import FlowLimit
open AntW AntFlow AntConstruct AntMean AntAbe AntPair AntUpper AntRoot Filter Topology
noncomputable section
namespace AntFlowRoot

def Endpoint (b : AntMean.Field) := ∀ t : Shape, ∀ p ∉ t, ∀ d : Bool, ∀ x : Site,
    p = x ∨ p = x+step d →
    input b (L d x) t - input b (U d x) t =
    input b (L d x) (insert p t) - input b (U d x) (insert p t)

lemma endpointFixed {b : AntMean.Field} (hb : Endpoint b) (N : ℕ) : fixed b N := by
  intro t _ p hp f g hf hg
  let F := fun z => input b z t - input b z (insert p t)
  have he (d : Bool) (x : Site) (h : p = x ∨ p = x+step d) : F (L d x) = F (U d x) := by
    unfold F
    linarith [hb t p hp d x h]
  have h₁ : F p = F (p-step false) := he true p (.inl rfl)
  have h₂ : F (p-step true) = F p := he false p (.inl rfl)
  have h₃ : F (p-step true) = F (p-step true-step false) :=
    he true (p-step true) (.inr (sub_add_cancel _ _).symm)
  have hh (z : Site) (hz : Touch p z) : F z = F p := by
    have hc : z = p ∨ z = p-step false ∨ z = p-step true ∨ z = p-step true-step false := by
      have hx := hz true
      have hy := hz false
      simp [axis,Prod.ext_iff,step] at hx hy ⊢
      omega
    rcases hc with rfl|rfl|rfl|rfl
    · rfl
    · exact h₁.symm
    · exact h₂
    exact h₃.symm.trans h₂
  have eq := (hh f hf).trans (hh g hg).symm
  unfold F at eq
  linarith

def Weighted (a : AntMean.Field) (r E : ℝ) :=
  ∀ S : Finset Shape, ∑ t ∈ S, (a t)^2 / r^t.card ≤ E

lemma parsevalTop {a : AntMean.Field} {r E : ℝ} (hr : 0 < r) (h : Weighted a r E) (N : ℕ) :
    TopMass a N (E * r^N) := by
  intro S hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h S) (pow_pos hr N).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t ht
  rw [hs t ht,div_mul_cancel₀ _ (pow_pos hr N).ne']

lemma parsevalControl {a : AntMean.Field} {r E : ℝ} (hr : 0 < r) (h : Weighted a r E) (N : ℕ) :
    Control a N (E * max 1 r ^ N) := by
  intro S hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h S) (by positivity : (0:ℝ) ≤ max 1 r ^ N))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t ht
  have he : r^t.card ≤ max 1 r ^ N :=
    (pow_le_pow_left₀ hr.le (le_max_right 1 r) _).trans
      (pow_le_pow_right₀ (le_max_left 1 r) (hs t ht))
  exact le_trans (div_mul_cancel₀ ((a t)^2) (pow_pos hr t.card).ne').symm.le
    (mul_le_mul_of_nonneg_left he (by positivity))

def ClosedInput (c : ℝ) := ∀ d : ℝ, c < d → d < 1 →
  ∃ A C k : ℝ, 0 < A ∧ 0 < C ∧ 0 < k ∧
    ∃ b : AntMean.Field, b ∅ = 0 ∧ Endpoint b ∧ Weighted b (odds d) A ∧
      ∀ᶠ M : ℕ in atTop, ∃ a : AntMean.Field,
        Local a (M+3) ∧ a ∅ = 0 ∧ Weighted (a-b) (odds d) (C * Real.exp (-k*M))

theorem fromWeighted {c : ℝ} (hc : 0 < c) (h : ClosedInput c) : FaceTail c := by
  intro d hd hu
  obtain ⟨A,C,k,ha,hC,hk,b,_,hb,hw,he⟩ := h d hd hu
  have hr : 0 < odds d := div_pos (hc.trans hd) (sub_pos.mpr hu)
  refine ⟨A,C,k,ha,hC,hk,?_⟩
  filter_upwards [he] with M hh
  obtain ⟨a,hl,hz,hw'⟩ := hh
  intro N _
  refine ⟨a,b,hl,hz,endpointFixed hb N,parsevalTop hr hw N,?_⟩
  rw [mul_right_comm C]
  exact parsevalControl hr hw' N

theorem closedLimit {R : ℕ → ℕ} (ha : Abe pc) (hv : VolumeTail pc) (hr : CriticalRSW)
    (ht : ClosedInput pc) (h : Growth R) :
    Tendsto (root (optimum R)) atTop (𝓝 (pc/(1-pc))) :=
  limit ha hv hr (fromWeighted (by linarith [pc_bounds.1]) ht) h
#print axioms closedLimit
end AntFlowRoot
