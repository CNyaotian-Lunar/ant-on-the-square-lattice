import Construct
open AntW AntFlow
noncomputable section
namespace AntConstruct
def boxN (N : ℕ) : Shape := Finset.Icc (-(N:ℤ)) N ×ˢ Finset.Icc (-(N:ℤ)) N
theorem finiteSupport (N : ℕ) (d : Bool) :
    {s | J N d s ≠ 0}.Finite := by
  apply (boxN N).powerset.finite_toSet.subset
  intro s hs
  change J N d s ≠ 0 at hs
  rw [J] at hs
  split at hs
  · rename_i hc
    apply Finset.mem_powerset.mpr
    intro p hp
    have hb : near N (p-0) := by
      by_contra hn
      exact hs (vanish hc hp (Or.inl rfl) hn)
    rw [sub_zero] at hb
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hb.1,hb.2.1⟩,Finset.mem_Icc.mpr hb.2.2⟩
  exact (hs rfl).elim

def intCoeff (N : ℕ) (d : Bool) (s : Shape) : ℤ :=
  if s.card ≤ N then ∑ t ∈ s.powerset, (-1:ℤ)^t.card * (H t (L d 0) - H t (U d 0)) else 0

theorem integer (N : ℕ) (d : Bool) (s : Shape) : (intCoeff N d s : ℝ) = J N d s := by
  unfold intCoeff J A alt curl
  split <;> push_cast <;> rfl
#print axioms finiteSupport
#print axioms integer
end AntConstruct
