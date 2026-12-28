import Endpoints12
open Real AntW AntPair Axis Finset AntAbe
noncomputable section
namespace Press
variable {N R : ℕ} {ι : Type*} {D : ℝ}
theorem closed12 (hn : 1 ≤ N) (hr : N ≤ R)
    (I : Finset ι) (x : Col N R → ℝ) (v : ι → Col N R → ℝ)
    (hx : AntExact.Low x)
    (hs : ∀ s ∈ cols N R, s.card = N → AntCut.ext x s = ∑ i ∈ I, AntCut.ext (v i) s)
    (hD : 0 < D)
    (hb : ∀ i ∈ I, AntCut.mass (v i) N ≤ (R:ℝ)^2 * wt N pc ∨
        (∃ p ∈ Set.Ioc 0 pc, AntCut.mass (v i) N ≤
        (R:ℝ)^2 * (exp 1 * wt N p) * condBig R p) ∨
        AntCut.mass (v i) N ≤ (256*exp 1)*((R:ℝ)+1)^6 * scale N R)
    (hd : (I.card:ℝ) ≤ D*((R:ℝ)+1)^3) :
    log (sInf (potentials N R)) ≤ N * P ((R:ℝ)/N) + 12*log ((R:ℝ)+1) +
      log (8*D^2*(256*exp 1)) := by
  refine transport12 hn hr I x v hx hs (by positivity) hD ?_ hd
  intro i hi
  rcases hb i hi with h|⟨p,hp,h⟩|h
  · exact initial hn hr (v i) h
  · exact regular_closed hn hr hp (v i) h
  · exact h
#print axioms closed12
end Press
