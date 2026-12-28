import Extra
import Rank
noncomputable section
namespace AntPole.Counter
open ResidueRank Polynomial
variable {K : Type*} [Field K]

def sample (K : Type*) [Field K] (m : ℕ) (S : Finset ℕ) (n : ℕ) : Rat K :=
  if n % m ∈ S then ι (numer K n) / ι (denom K n) else 0

lemma away (x : K) (m : ℕ) (S : Finset ℕ) (n : ℕ)
    (hd : (denom K n).eval x ≠ 0) : Reg x (sample K m S n) := by
  unfold sample
  split
  · exact ⟨numer K n,denom K n,hd,div_mul_cancel₀ _ (nz (ne hd))⟩
  · simpa using Reg.poly x 0

variable [CharZero K]

lemma exact_poles (x : K) (m : ℕ) (S : Finset ℕ) (n : ℕ) :
    New (sample K m S) n x ↔ n % m ∈ S ∧ ∃ j ≤ n, x = (point n j : K) := by
  constructor
  · intro h
    have hs : n % m ∈ S := by
      by_contra he
      apply h.1
      rw [sample,if_neg he]
      simpa using Reg.poly x 0
    refine ⟨hs,?_⟩
    by_contra hn
    apply h.1
    apply away
    simp only [denom,eval_prod,eval_sub,eval_X,eval_C]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj he
    exact hn ⟨j,Nat.le_of_lt_succ (Finset.mem_range.mp hj),sub_eq_zero.mp he⟩
  · rintro ⟨hs,j,hj,rfl⟩
    obtain ⟨hd,hn,he⟩ := fresh K hj
    refine ⟨?_,fun l hl => away _ _ _ _ (he l hl)⟩
    rintro ⟨p,q,hq,eq⟩
    have nd : denom K n ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact X_sub_C_ne_zero _
    rw [sample,if_pos hs,div_mul_eq_mul_div] at eq
    have ep : numer K n * q = p * denom K n := by
      apply inj
      rw [map_mul,map_mul]
      exact (div_eq_iff (nz nd)).mp eq
    apply mul_ne_zero hn hq
    rw [← eval_mul, ep,eval_mul,hd,mul_zero]

variable [DecidableEq K]
def points (K : Type*) [Field K] [DecidableEq K] (m : ℕ) (S : Finset ℕ) (n : ℕ) :=
  if n % m ∈ S then (Finset.range (n+1)).image (fun j => (point n j : K)) else ∅

theorem counted (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (m : ℕ) (S : Finset ℕ) (n : ℕ) :
    (∀ x, x ∈ points K m S n ↔ New (sample K m S) n x) ∧
    (points K m S n).card = if n % m ∈ S then n+1 else 0 := by
  constructor
  · intro x
    rw [exact_poles,points]
    split
    · rename_i hs
      simp [hs,eq_comm,Nat.lt_succ_iff]
    · rename_i hs
      simp [hs]
  · rw [points]
    split
    · rw [Finset.card_image_of_injective,Finset.card_range]
      exact fun _ _ h => (unique_point (Nat.cast_injective h)).2
    · rfl

theorem residues (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (m : ℕ) (S : Finset ℕ) (s : ℕ) (hs : s < m) :
    (∀ M : ℕ, ∃ k, M < (points K m S (m*k+s)).card) ↔ s ∈ S := by
  have eq (k : ℕ) : (m*k+s)%m = s := by rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h 0
    by_contra he
    rw [(counted K m S _).2,eq,if_neg he] at hk
    omega
  · intro h M
    refine ⟨M,?_⟩
    rw [(counted K m S _).2,eq,if_pos h]
    have := Nat.le_mul_of_pos_left M (show 0 < m by omega)
    omega
end AntPole.Counter
#print axioms AntPole.Counter.counted
#print axioms AntPole.Counter.residues
