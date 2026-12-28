import ExtendDiff
noncomputable section
namespace AntPole.Differential
open PowerSeries JetFormula Mixed Bounded
variable {K : Type*} [Field K]
local notation "S" => PowerSeries (Rat K)
local notation "L" => FractionRing (PowerSeries (Rat K))
def partialX : Diff K := ⟨dx,dx_mul,dx_add,dx_mem⟩
def partialY : Diff K := ⟨dy,dy_mul,dy_add,dy_mem⟩
namespace Diff
variable (δ : Diff K)
lemma series_mem (u : S) (hu : u ∈ finiteRing K) : j u ∈ finiteField K :=
  (mem_field _).mpr ⟨0,u,hu,by rw [pow_zero,mul_one]⟩
lemma preserve (z : L) (hz : z ∈ finiteField K) : δ.extD z ∈ finiteField K := by
  obtain ⟨m,u,hu,he⟩ := (mem_field _).mp hz
  let v : S := X^m
  have hv : v ∈ finiteRing K := by
    have h : v = Connect.embed (X^m) := by simp [v,Connect.embed]
    rw [h]
    exact ⟨∅,fun _ _ => Bounded.embedded _⟩
  have eq : z*j v = j u := by rw [show v = X^m from rfl,map_pow]; exact he
  have hn : v ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [(eq_div_iff (nzj hn)).mpr (δ.quotient z u v eq)]
  exact (finiteField K).div_mem ((finiteField K).sub_mem (series_mem _ (δ.closed u hu))
    ((finiteField K).mul_mem hz (series_mem _ (δ.closed v hv)))) (series_mem _ hv)
lemma iter (p : S) (n : ℕ) : δ.extD^[n] (j p) = j (δ.d^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,δ.onSeries,Function.iterate_succ_apply']
lemma commuteExt (ε : Diff K) (h : ∀ u, δ.d (ε.d u) = ε.d (δ.d u)) (z : L) :
    δ.extD (ε.extD z) = ε.extD (δ.extD z) := by
  obtain ⟨p,q,hq,he⟩ := reprF z
  have a := congrArg δ.extD (congrArg ε.extD he)
  have b := congrArg ε.extD (congrArg δ.extD he)
  simp only [ε.extMul,δ.extMul,ε.extAdd,δ.extAdd,ε.onSeries,δ.onSeries,h] at a b
  apply mul_right_cancel₀ (nzj hq)
  linear_combination a - b
end Diff
theorem commuteLaurent (z : L) :
    partialX.extD (partialY.extD z) = partialY.extD (partialX.extD z) :=
  partialX.commuteExt partialY commute z
theorem mixed_eq {β γ : Type*} (F : ℕ → Rat K) (g : γ → PowerSeries K) (o : β → ℕ) (N : ℕ)
    (t : β × γ × Fin N) :
    partialY.extD^[t.2.2.val] (partialX.extD^[o t.1] (j (substituted (g t.2.1) F))) =
      j (mixed F g o N t) := by
  rw [partialX.iter,partialY.iter]
  rfl
theorem fieldClosed (z : L) (hz : z ∈ finiteField K) :
    partialX.extD z ∈ finiteField K ∧ partialY.extD z ∈ finiteField K :=
  ⟨partialX.preserve z hz,partialY.preserve z hz⟩
end AntPole.Differential
#print axioms AntPole.Differential.fieldClosed
#print axioms AntPole.Differential.mixed_eq
#print axioms AntPole.Differential.commuteLaurent
