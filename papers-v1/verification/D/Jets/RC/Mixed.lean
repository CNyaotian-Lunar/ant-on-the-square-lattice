import Jets
open PowerSeries JetFormula
noncomputable section
namespace AntPole.Mixed
open Connect
variable {K : Type*} [Field K]

lemma Dadd (f g : Rat K) : D (f+g) = D f + D g := by
  obtain ⟨p,q,hq,he⟩ := rep f
  obtain ⟨u,v,hv,hg⟩ := rep g
  have hf : f * ι (q*v) = ι (p*v) := by rw [map_mul,← mul_assoc,he,map_mul]
  have ht : g * ι (q*v) = ι (u*q) := by rw [map_mul,mul_comm (ι q),← mul_assoc,hg,map_mul]
  have a := rule (f+g) (p*v+u*q) (q*v) (by rw [add_mul,hf,ht,map_add])
  apply mul_right_cancel₀ (nz (mul_ne_zero hq hv))
  rw [add_mul,a,rule _ _ _ hf,rule _ _ _ ht,map_add,map_add]
  ring

lemma Dscalar (f : Rat K) (c : K) : D (f * ι (Polynomial.C c)) = D f * ι (Polynomial.C c) := by
  obtain ⟨p,q,hq,he⟩ := rep f
  apply mul_right_cancel₀ (nz hq)
  rw [rule _ (p * Polynomial.C c) q (by rw [mul_right_comm,he,map_mul]),
    mul_right_comm (D f),rule _ _ _ he,Polynomial.derivative_mul,Polynomial.derivative_C,
    mul_zero,add_zero,map_mul]
  ring

lemma Dsum (f : ℕ → Rat K) (n : ℕ) :
    D (∑ j ∈ Finset.range n, f j) = ∑ j ∈ Finset.range n, D (f j) := by
  induction n with
  | zero =>
    have h := Dscalar (0 : Rat K) 0
    simpa using h
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,Dadd,ih]

def dx (s : PowerSeries (Rat K)) := PowerSeries.mk (fun n => D (coeff n s))

def substituted (g : PowerSeries K) (F : ℕ → Rat K) :=
  jet (embed (constants g)) F 0

lemma dx_substitution (g : PowerSeries K) (F : ℕ → Rat K) :
    dx (substituted g F) = substituted g (fun n => D (F n)) := by
  ext k
  simp only [dx,substituted,jet,coeff_mk,cut,map_sum,Dsum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [piece,pow_zero,one_mul,coeff_C_mul]
  have e : coeff k (embed (constants g) ^ j) = ι (Polynomial.C (coeff k (g^j))) := by
    rw [← map_pow embed,← map_pow constants]
    rfl
  rw [e,Dscalar]

lemma dx_iter (g : PowerSeries K) (F : ℕ → Rat K) (b : ℕ) :
    dx^[b] (substituted g F) = substituted g (fun n => D^[b] (F n)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply',ih,dx_substitution]
    simp only [Function.iterate_succ_apply']

variable {β γ : Type*} [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
  [CharZero K]

def mixed (F : ℕ → Rat K) (g : γ → PowerSeries K) (o : β → ℕ) (N : ℕ)
    (t : β × γ × Fin N) :=
  dy^[t.2.2.val] (dx^[o t.1] (substituted (g t.2.1) F))

set_option maxHeartbeats 1000000 in
theorem independent (F : ℕ → Rat K)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, (g i).order.toNat = (g j).order.toNat →
      (coeff (g i).order.toNat (g i))^h = (coeff (g j).order.toNat (g j))^h →
      coeff (g i).order.toNat (g i) = coeff (g j).order.toNat (g j))
    (E : ℕ → Finset K) (fresh : ∀ k, ∀ a ∈ E k, New F (offset+h*k) a)
    (growth : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (E k).card)
    (p : MvPolynomial (β × γ × Fin N) (PowerSeries (Polynomial K)))
    (he : MvPolynomial.eval (mixed F g o N) (MvPolynomial.map embed p) = 0) : p = 0 := by
  let x := fun b i => jet (embed (constants (g i))) (jets F o b)
  let y := fun b i (n : ℕ) => dy^[n] (dx^[o b] (substituted (g i) F))
  have tr (b i) : Tri.Triangular embed (x b i) (y b i) := by
    have h0 : constantCoeff (constants (g i)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff,constants,coeff_map,coeff_zero_eq_constantCoeff,hz,map_zero]
    have hd : constantCoeff (embed (constants (g i))) = 0 := by
      rw [← coeff_zero_eq_constantCoeff,embed,coeff_map,coeff_zero_eq_constantCoeff,h0,map_zero]
    have hi : constants (g i) ≠ 0 := (map_ne_zero_iff constants
      (PowerSeries.map_injective _ Polynomial.C_injective)).mpr (hn i)
    have hs (a : ℕ) : embed (constants (g i)) * dy (x b i a) =
        embed (dy (constants (g i))) * x b i (a+1) := by
      rw [← dy_map]
      exact step _ hd _ _
    have eq : y b i = (fun n => dy^[n] (x b i 0)) := by
      funext n
      unfold y
      rw [dx_iter]
      rfl
    rw [eq]
    exact Tri.triangular ι _ _ hs hi (dy_ne_zero _ h0 hi)
  apply Tri.change_jets embed N x y tr _ p
  · rw [← MvPolynomial.eval₂_eq_eval_map] at he
    exact he
  · intro q hq
    apply independent_series F g hg hn hz (Fin.val : Fin N → ℕ) Fin.val_injective
      o hb h offset hh nonres E fresh growth q
    rw [← MvPolynomial.eval₂_eq_eval_map]
    exact hq

end AntPole.Mixed
#print axioms AntPole.Mixed.dx_iter
#print axioms AntPole.Mixed.independent

