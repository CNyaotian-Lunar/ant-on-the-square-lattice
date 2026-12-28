import PotMin
open AntW AntFlow AntPair
noncomputable section
namespace AntMin
variable {N R : ℕ}
abbrev Idx (N R : ℕ) := ↥(rows N R true) ⊕ ↥(rows N R false)
def flowVec (N R : ℕ) (J : ArrayJ) : Idx N R → ℝ
  | .inl t => J true t.val
  | .inr t => J false t.val

lemma flowSq (J : ArrayJ) : ss (flowVec N R J) = cost N R J := by
  rw [ss,Fintype.sum_sum_type,cost]
  exact congrArg₂ (· + ·)
    (Finset.sum_subtype (rows N R true) (fun _ => Iff.rfl) (fun t => J true t ^ 2)).symm
    (Finset.sum_subtype (rows N R false) (fun _ => Iff.rfl) (fun t => J false t ^ 2)).symm

def pJ (l : L) (J : ArrayJ) : ArrayJ := fun d t => (l (J d t):ℝ)
def mJ (q : ℚ) (A B C : ArrayJ) : ArrayJ :=
  fun d t => A d t + (q:ℝ)*(B d t-C d t)
lemma projFlow {J : ArrayJ} (h : Feasible N R J) (l : L) (hl : l 1 = 1) :
    Feasible N R (pJ l J) := by
  constructor
  · simp [pJ,h.unit,hl]
  · intro d t h0 he ht hn
    apply h.localize d t h0 he ht
    intro hz
    exact hn (by simp [pJ,hz])
  intro s hs x
  have e := congrArg l (h.div s hs x)
  rw [map_add,map_add] at e
  simpa only [K,pJ,Rat.cast_add] using congrArg (fun a : ℚ => (a:ℝ)) e

lemma mixFlow {A B C : ArrayJ} (ha : Feasible N R A) (hb : Feasible N R B)
    (hc : Feasible N R C) (q : ℚ) : Feasible N R (mJ q A B C) := by
  constructor
  · simp [mJ,ha.unit,hb.unit,hc.unit]
  · intro d t h0 he ht hn
    by_cases u : A d t = 0
    · by_cases v : B d t = 0
      · apply hc.localize d t h0 he ht
        intro w
        exact hn (by simp [mJ,u,v,w])
      exact hb.localize d t h0 he ht v
    exact ha.localize d t h0 he ht u
  intro s hs x
  have u := ha.div s hs x
  have v := hb.div s hs x
  have w := hc.div s hs x
  unfold K at *
  unfold mJ
  linarith [congrArg (fun r => (q:ℝ)*r) v,congrArg (fun r => (q:ℝ)*r) w]

theorem flow (h : N ≤ R) :
    ∃ (J : ArrayJ) (q : ℚ), (Feasible N R J ∧ J false ∅ = 0) ∧
      (∀ d t, ∃ a : ℚ, J d t = a) ∧ cost N R J = (q:ℝ) ∧ sInf (flows N R) = (q:ℝ) := by
  simp_rw [← flowSq]
  apply attain (fun J => Feasible N R J ∧ J false ∅ = 0) (flowVec N R) (flows N R)
    (fun J => ∀ d t, ∃ a : ℚ, J d t = a) _ (AntConstruct.exists_iff.mpr h)
  · rintro J ⟨hj,hv⟩ l hl
    refine ⟨pJ l J,⟨projFlow hj l hl,by simp [pJ,hv]⟩,fun d t => ⟨l (J d t),rfl⟩,?_⟩
    funext i; cases i <;> rfl
  · rintro A ⟨ha,ua⟩ B ⟨hb,ub⟩ C ⟨hc,uc⟩ q
    refine ⟨mJ q A B C,⟨mixFlow ha hb hc q,by simp [mJ,ua,ub,uc]⟩,?_⟩
    funext i; cases i <;> rfl
  intro r
  simp only [flows,Set.mem_setOf_eq,flowSq,and_assoc]
#print axioms flow
end AntMin
