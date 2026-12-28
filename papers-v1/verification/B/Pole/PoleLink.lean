import Pole
import Rank
open Polynomial ResidueRank
noncomputable section
namespace AntPole
variable {K : Type*} [Field K] [CharZero K]
local instance : CharZero (Rat K) where
  cast_injective := by
    intro m n h
    apply Nat.cast_injective (R := K)
    apply (algebraMap K (Rat K)).injective
    simpa only [map_natCast] using h

/-- Polynomial differential expressions in strictly earlier sections. -/
inductive Past (F : ℕ → Rat K) (n : ℕ) : Rat K → Prop
  | poly (p : K[X]) : Past F n (ι p)
  | prev {j : ℕ} (h : j < n) : Past F n (F j)
  | add {f g} : Past F n f → Past F n g → Past F n (f+g)
  | neg {f} : Past F n f → Past F n (-f)
  | mul {f g} : Past F n f → Past F n g → Past F n (f*g)
  | diff {f} : Past F n f → Past F n (D f)

omit [CharZero K] in theorem Past.reg {F : ℕ → Rat K} {n : ℕ} {f : Rat K} {x : K}
    (h : Past F n f) (hp : ∀ j < n, Reg x (F j)) : Reg x f := by
  induction h with
  | poly p => exact Reg.poly x p
  | prev h => exact hp _ h
  | add _ _ h k => exact h.add k
  | neg _ h => exact h.neg
  | mul _ _ h k => exact h.mul k
  | diff _ h => exact h.diff

def New (F : ℕ → Rat K) (n : ℕ) (x : K) :=
  ¬ Reg x (F n) ∧ ∀ j < n, Reg x (F j)

theorem poleRank {I L : Type*} [Fintype I] [Fintype L]
    {J : I → Type*} [∀ i, Fintype (J i)] (sml : SML (Rat K) I)
    {m : ℕ} (hm : 0 < m) {S : Finset ℕ} {v : ∀ i, J i → K} {a : I → Rat K}
    (hv : ∀ i j, (algebraMap K (Rat K) (v i j)) ^ m = a i) (ha : ∀ i, a i ≠ 0)
    (sep : ∀ h : ℕ, 0 < h → Function.Injective (fun i => a i ^ h))
    (rank : ∀ i, Full S (v i)) {P : ∀ i, J i → (Rat K)[X]}
    (F : ℕ → Rat K) (E : ℕ → Finset K) (Z : L → Rat K)
    (c : ℕ → ℕ → Rat K) (B N : ℕ)
    (hun : ∀ s ∈ S, ∀ T : ℕ, ∃ k, T < (E (m*k+s)).card)
    (hp : ∀ n ≥ N, ∀ x ∈ E n, New F n x)
    (hc : ∀ n ≥ N, ∀ b ≤ B, ∃ w, c n b = Comb Z w)
    (hr : ∀ n ≥ N,
      Past F n (∑ b ∈ Finset.range (B+1), c n b * D^[b] (F n)))
    (ht : ∀ n ≥ N, c n B = ResidueRank.seq
      (fun i j => algebraMap K (Rat K) (v i j)) P n) :
    ∀ i j, P i j = 0 := by
  obtain ⟨M,hM⟩ := uniform Z
  apply rankTest sml hm hv ha sep rank (count := fun n => (E n).card)
    (B := M) (N₀ := N) hun
  intro n hn hne
  rw [← ht n hn] at hne
  exact hM _ _ _ _ (hc n hn) hne (fun x hx => (hp n hn x hx).1) (fun x hx => (hr n hn).reg (hp n hn x hx).2)

#check poleRank
#print axioms poleRank
end AntPole



