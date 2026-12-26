import FixedRSW
namespace Ant.Site
noncomputable section
def stepBit (x y : ℤ) : ℤ := if x < y then 1 else 0
def flux (u v d : Point) : ℤ := stepBit u.1 d.1 * (stepBit v.2 d.2 - stepBit u.2 d.2)
def turn (u d e : Point) : ℤ :=
  stepBit u.1 (if d.2 < e.2 then d.1 else e.1) * (stepBit u.2 e.2 - stepBit u.2 d.2)
set_option maxHeartbeats 4000000 in
theorem fluxCell {u v d e : Point} (a : adj u v) (b : near d e 1)
    (r : u ≠ d) (s : u ≠ e) (t : v ≠ d) (w : v ≠ e) :
    flux u v d - flux u v e = turn u d e - turn v d e := by
  simp only [ne_eq,Prod.ext_iff,adj,near] at *
  unfold flux turn stepBit
  split_ifs <;> first | omega | (norm_num; omega)
#print axioms fluxCell
end
end Ant.Site
