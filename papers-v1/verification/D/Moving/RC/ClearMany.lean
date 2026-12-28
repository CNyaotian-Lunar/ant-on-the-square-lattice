import NoBlocks
open Polynomial
noncomputable section
namespace AntPole.Moving
abbrev Bi := Polynomial (Polynomial ℂ)
def sample (P : Bi) (n : ℕ) (x : ℂ) := (P.eval (n:Polynomial ℂ)).eval x
def Test (x : ℕ → ℂ) := ∀ P : Bi, P ≠ 0 → Regular (fun n => sample P n (x n)) 1
lemma clearOne (Q : Polynomial (Rat ℂ)) :
    ∃ d : Polynomial ℂ, d ≠ 0 ∧ ∃ P : Bi, ∀ n : ℕ,
      ι d * Q.eval (n:Rat ℂ) = ι (P.eval (n:Polynomial ℂ)) := by
  induction Q using Polynomial.induction_on' with
  | add Q R hQ hR =>
    obtain ⟨a,ha,P,hP⟩ := hQ
    obtain ⟨b,hb,S,hS⟩ := hR
    refine ⟨a*b,mul_ne_zero ha hb,C b*P+C a*S,fun n => ?_⟩
    rw [map_mul,eval_add,eval_add,eval_mul,eval_mul,eval_C,eval_C,map_add,map_mul,map_mul,← hP,← hS]
    ring
  | monomial i r =>
    obtain ⟨a,d,hd,he⟩ := rep r
    refine ⟨d,hd,monomial i a,fun n => ?_⟩
    rw [eval_monomial,eval_monomial,map_mul,map_pow,map_natCast,← he]
    ring

lemma clearMany (T : Finset ℂ) (Q : ℂ → Polynomial (Rat ℂ)) :
    ∃ d : Polynomial ℂ, d ≠ 0 ∧ ∃ P : ℂ → Bi, ∀ z ∈ T, ∀ n : ℕ,
      ι d * (Q z).eval (n:Rat ℂ) = ι ((P z).eval (n:Polynomial ℂ)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,0,by simp⟩
  | @insert z T hz ih =>
    obtain ⟨a,ha,P,hP⟩ := ih
    obtain ⟨b,hb,S,hS⟩ := clearOne (Q z)
    refine ⟨a*b,mul_ne_zero ha hb,fun i => if i = z then C a*S else C b*P i,?_⟩
    intro i hi n
    dsimp only
    rcases Finset.mem_insert.mp hi with rfl|h
    · rw [if_pos rfl,map_mul,eval_mul,eval_C,map_mul,← hS,mul_assoc]
    · rw [if_neg (show i ≠ z from fun e => hz (e ▸ h)),map_mul,eval_mul,eval_C,map_mul,← hP i h]
      ring
end AntPole.Moving
#print axioms AntPole.Moving.clearMany
