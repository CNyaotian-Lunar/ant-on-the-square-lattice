import RelOrders
noncomputable section
namespace AntPole.Relative
open PowerSeries JetFormula Mixed Differential
variable {K : Type*} [Field K] [Region K]
local notation "S" => PowerSeries (Rat K)
local notation "L" => FractionRing (PowerSeries (Rat K))
lemma dx_mem (u : PowerSeries (Rat K)) (hu : u ∈ finiteRing K) : dx u ∈ finiteRing K := by
  obtain ⟨s,hs⟩ := hu
  refine ⟨s,fun x hx out k => ?_⟩
  rw [dx,coeff_mk]
  exact (hs x hx out k).diff

lemma dy_mem (u : PowerSeries (Rat K)) (hu : u ∈ finiteRing K) : dy u ∈ finiteRing K := by
  obtain ⟨s,hs⟩ := hu
  refine ⟨s,fun x hx out k => ?_⟩
  rw [dy,coeff_derivative]
  exact (hs x hx out _).mul (by simpa using Reg.poly x ((k : Polynomial K)+1))

variable (δ : Diff K)
lemma series_mem (u : S) (hu : u ∈ finiteRing K) : j u ∈ finiteField K :=
  (mem_field _).mpr ⟨0,u,hu,by rw [pow_zero,mul_one]⟩
lemma preserve (closed : ∀ u ∈ finiteRing K, δ.d u ∈ finiteRing K) (z : L) (hz : z ∈ finiteField K) : δ.extD z ∈ finiteField K := by
  obtain ⟨m,u,hu,he⟩ := (mem_field _).mp hz
  let v : S := X^m
  have hv : v ∈ finiteRing K := by
    have h : v = Connect.embed (X^m) := by simp [v,Connect.embed]
    rw [h]
    exact ⟨∅,fun _ _ _ => Bounded.embedded _⟩
  have eq : z*j v = j u := by rw [show v = X^m from rfl,map_pow]; exact he
  have hn : v ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [(eq_div_iff (Diff.nzj hn)).mpr (δ.quotient z u v eq)]
  exact (finiteField K).div_mem ((finiteField K).sub_mem (series_mem _ (closed u hu))
    ((finiteField K).mul_mem hz (series_mem _ (closed v hv)))) (series_mem _ hv)
theorem fieldClosed (z : L) (hz : z ∈ finiteField K) :
    partialX.extD z ∈ finiteField K ∧ partialY.extD z ∈ finiteField K :=
  ⟨preserve partialX Relative.dx_mem z hz,preserve partialY Relative.dy_mem z hz⟩
end AntPole.Relative
#print axioms AntPole.Relative.fieldClosed
