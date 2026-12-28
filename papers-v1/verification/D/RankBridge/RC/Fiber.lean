import Extra
import Rank
noncomputable section
namespace AntPole.Fourier
open ResidueRank
variable {K : Type*} [Field K] [DecidableEq K]

def classes (T : Finset K) (m : ℕ) := T.image (fun x => x ^ m)
def block (T : Finset K) (m : ℕ) (a : K) := T.filter (fun x => x^m = a)
def RankOK (T : Finset K) (m : ℕ) (S : Finset ℕ) :=
  ∀ a ∈ classes T m, Full S (fun x : ↥(block T m a) => x.val)
def Separated (T : Finset K) (m : ℕ) :=
  ∀ h : ℕ, 0 < h → ∀ a ∈ classes T m, ∀ b ∈ classes T m, a^h = b^h → a = b

variable [CharZero K]
local instance ratChar : CharZero (Rat K) where
  cast_injective := by
    intro m n h
    apply Nat.cast_injective (R := K)
    apply (algebraMap K (Rat K)).injective
    simpa only [map_natCast] using h

theorem annihilate (T : Finset K) (m : ℕ) (S : Finset ℕ)
    (sml : SML (Rat K) ↥(classes T m)) (hm : 0 < m)
    (nzT : ∀ x ∈ T, x ≠ 0) (sep : Separated T m) (rank : RankOK T m S)
    (Q : K → Polynomial (Rat K)) (c : ℕ → Rat K)
    (rep : ∀ n, c n = ∑ x ∈ T, algebraMap K (Rat K) x ^ n * (Q x).eval (n : Rat K))
    (count : ℕ → ℕ) (B N : ℕ) (hun : ∀ s ∈ S, ∀ M : ℕ, ∃ k, M < count (m*k+s))
    (bd : ∀ n ≥ N, c n ≠ 0 → count n ≤ B) : ∀ n, c n = 0 := by
  let I := ↥(classes T m)
  let J := fun a : I => ↥(block T m a.val)
  let v := fun (a : I) (x : J a) => x.val
  let P := fun (a : I) (x : J a) => Q x.val
  let f := algebraMap K (Rat K)
  let u := fun a : I => f a.val
  have hv (a : I) (x : J a) : f (v a x) ^ m = u a := by
    rw [← map_pow]
    exact congrArg f (Finset.mem_filter.mp x.property).2
  have ha (a : I) : u a ≠ 0 := by
    apply (map_ne_zero_iff f f.injective).mpr
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp a.property
    rw [← e]
    exact pow_ne_zero _ (nzT x hx)
  have hs (h : ℕ) (hh : 0 < h) : Function.Injective (fun a : I => u a ^ h) := by
    intro a b e
    apply Subtype.ext
    apply sep h hh a.val a.property b.val b.property
    apply f.injective
    rw [map_pow,map_pow]
    exact e
  have eq (n) : c n = seq (fun a x => f (v a x)) P n := by
    rw [rep, ← Finset.sum_fiberwise_of_maps_to
      (s := T) (t := classes T m) (g := fun x => x^m) (fun _ h => Finset.mem_image_of_mem _ h)]
    unfold seq
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_coe_sort]
    rfl
  have zero := rankTest (v := v) (P := P) (a := u) sml hm hv ha hs
    (fun a => rank a.val a.property) hun (N₀ := N) (B := B)
    (fun n hn e => bd n hn (by rwa [eq]))
  intro n
  rw [eq]
  unfold seq
  simp [zero]
end AntPole.Fourier
#print axioms AntPole.Fourier.annihilate
namespace AntPole.Fourier
open PowerSeries Connect
variable {K γ α β : Type*} [Field K] [DecidableEq K] [CharZero K]
  [DecidableEq γ] [Fintype γ] [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

def leads (m : γ → ℕ) (v : γ → K) (d : ℕ) :=
  (Finset.univ.filter (fun i => m i = d)).image v

attribute [local instance] AntPole.Fourier.ratChar
omit [Fintype β] in
lemma represent (m : γ → ℕ) (u : γ → PowerSeries K)
    (hc : ∀ i, constantCoeff (u i) ≠ 0)
    (ord : α → ℕ) (o : β → ℕ) (F : ℕ → Rat K)
    (p : MvPolynomial (β × γ × α) (PowerSeries (Polynomial K))) (d r : ℕ) (B : β) :
    let T := leads m (fun i => constantCoeff (u i)) d
    let A := extracted m (fun i => constants (u i)) ord o F p d r
    ∃ Q : K → Polynomial (Rat K), ∀ n, A B n =
      ∑ x ∈ T, algebraMap K (Rat K) x ^ n * (Q x).eval (n : Rat K) := by
  intro T A
  let s := (Finset.univ.filter (fun i => m i = d)) ×ˢ (Finset.univ : Finset α)
  let U := fun i => constants (u i)
  let v := Minimal.family (sub m U) ord (jets F o)
  let H := fun j => Truncation.derivAt v (B,j) (MvPolynomial.map embed p)
  let g := fun j : γ × α => constantCoeff (u j.1)
  let P := fun j : γ × α => Polynomial.X ^ ord j.2 *
    Exponential.expansion (H j) (embed (U j.1)) r
  have mem (j : γ × α) (hj : j ∈ s) : g j ∈ T :=
    Finset.mem_image_of_mem _ (Finset.mem_product.mp hj).1
  have ce (j : γ × α) : constantCoeff (embed (U j.1)) = algebraMap K (Rat K) (g j) := by
    unfold U
    rw [← coeff_zero_eq_constantCoeff,embed,coeff_map,constants,coeff_map,coeff_zero_eq_constantCoeff]
    rfl
  refine ⟨fun a => ∑ j ∈ s with g j = a, P j, ?_⟩
  intro n
  unfold A extracted Minimal.grouped
  rw [map_sum,← Finset.sum_fiberwise_of_maps_to (s := s) (t := T) (g := g) mem]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.eval_finset_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hn : constantCoeff (embed (U j.1)) ≠ 0 := by
    rw [ce]
    exact (map_ne_zero_iff _ (algebraMap K (Rat K)).injective).mpr (hc j.1)
  change coeff r (H j * (C ((n : Rat K)^ord j.2) * embed (U j.1)^n)) = _
  rw [mul_left_comm,coeff_C_mul,Exponential.binomial _ _ _ _ hn,ce,(Finset.mem_filter.mp hj).2]
  simp only [P,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X]
  ring
end AntPole.Fourier
#print axioms AntPole.Fourier.represent
