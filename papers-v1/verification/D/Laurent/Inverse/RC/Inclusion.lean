import Concrete
import Laurent
noncomputable section
namespace AntPole.Bounded
open PowerSeries Connect
variable {K : Type*} [Field K]
lemma embedded_mem (u : PowerSeries (Polynomial K)) : j (embed u) ∈ finiteField K :=
  (mem_field _).mpr ⟨0,embed u,⟨∅,fun _ _ => Bounded.embedded u⟩,by rw [pow_zero,mul_one]⟩
theorem fraction_mem (q : FractionRing (PowerSeries (Polynomial K))) :
    JetField.lift (embed (K:=K)) embed_injective q ∈ finiteField K := by
  obtain ⟨u,v,_,he⟩ := IsFractionRing.div_surjective (A := PowerSeries (Polynomial K)) q
  rw [← he,map_div₀,JetField.lift,IsFractionRing.lift_algebraMap,IsFractionRing.lift_algebraMap]
  exact (finiteField K).div_mem (embedded_mem u) (embedded_mem v)
theorem laurent_mem (L : Type*) [Field L] [Algebra (PowerSeries K) L]
    [IsFractionRing (PowerSeries K) L] (q : Rat L) :
    Laurent.into (K:=K) L q ∈ finiteField K :=
  fraction_mem (Laurent.includeRat K L q)
end AntPole.Bounded
#print axioms AntPole.Bounded.laurent_mem
