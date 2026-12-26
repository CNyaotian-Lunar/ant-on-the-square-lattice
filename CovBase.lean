import SupportInd
import ThinBase
namespace Ant.Site
open MeasureTheory Finset
noncomputable section
def meanAt (p : unitInterval) (f : Field) := ∫ u, evalAt p f u ∂law
def litAt (x : Point) (f : Field) : Field := fun ω => if ω x then f ω else 0
def covAt (p : unitInterval) (f : Field) (x : Point) :=
  meanAt p (litAt x f) - p.val * meanAt p f

theorem monoEval (p : unitInterval) (s : List Point) (v : ℤ) :
    meanAt p (mono s v) = p.val^s.toFinset.card * (v:ℝ) := by
  have a : evalAt p (mono s v) = (allOn p s.toFinset).indicator (fun _ => (v:ℝ)) := by
    funext u
    have e : lit (config p u) s = true ↔ u ∈ allOn p s.toFinset := by
      simp [lit,config,List.all_eq_true,allOn,Set.mem_pi]
    by_cases h : u ∈ allOn p s.toFinset <;> simp [evalAt,mono,e,h,Set.indicator]
  rw [meanAt,a,integral_indicator (measurableOn _ _),setIntegral_const,probOn,smul_eq_mul]

theorem monoCov (p : unitInterval) (s : List Point) (v : ℤ) (x : Point) :
    covAt p (mono s v) x = if x ∈ s.toFinset then
      (1-p.val) * p.val^s.toFinset.card * (v:ℝ) else 0 := by
  have e : litAt x (mono s v) = mono (x::s) v := by
    funext ω
    have z : lit ω (x::s) = true ↔ ω x = true ∧ lit ω s = true := by simp [lit,List.all_eq_true]
    unfold litAt mono
    split_ifs <;> grind
  rw [covAt,e,monoEval,monoEval,List.toFinset_cons]
  split
  · rename_i h; rw [insert_eq_of_mem h]; ring
  · rename_i h; rw [card_insert_of_notMem h,pow_succ]; ring

def DerivLaw (T : Finset Point) (f : Field) :=
  ∃ F : ℝ → ℝ, (∀ p : unitInterval, F p.val = meanAt p f) ∧
    ∀ p : unitInterval, ∃ d, HasDerivAt F d p.val ∧
      p.val * (1-p.val) * d = ∑ x ∈ T, covAt p f x

theorem monoDeriv (T : Finset Point) (s : List Point) (v : ℤ) (sub : s.toFinset ⊆ T) :
    DerivLaw T (mono s v) := by
  refine ⟨fun x => x^s.toFinset.card * v,fun p => (monoEval p s v).symm,?_⟩
  intro p
  refine ⟨_,((hasDerivAt_id' p.val).pow s.toFinset.card).mul_const (v:ℝ),?_⟩
  simp only [monoCov,← sum_filter]
  have e : T.filter (fun x => x ∈ s.toFinset) = s.toFinset := by
    ext x; rw [mem_filter]; exact and_iff_right_of_imp (fun h => sub h)
  rw [e,sum_const,nsmul_eq_mul]
  cases s.toFinset.card with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one,pow_succ]; ring
#print axioms monoDeriv
end
end Ant.Site
