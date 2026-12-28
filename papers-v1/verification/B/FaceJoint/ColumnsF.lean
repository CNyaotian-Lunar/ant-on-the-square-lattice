import FaceWalk
open AntW AntFlow AntConstruct
noncomputable section
open AntCut
namespace AntMean
variable {P s u : Shape} {p : Site} {k : ℕ}
def columns (k : ℕ) (u : Shape) : Finset Shape :=
  ((grow k ∅ {0}).filter (fun P => P.card ≤ k)).biUnion fun P =>
    P.biUnion fun p => (influence P).powerset.image fun B =>
      (view (-p) u ∪ B)
theorem count (k : ℕ) (u : Shape) :
    (columns k u).card ≤ 16^k * (k * 2^(k*4)) := by
  let f := (grow k ∅ {0}).filter (fun P => P.card ≤ k)
  have h : f.card ≤ 16^k := (Finset.card_filter_le _ _).trans (growCard _ _ _)
  refine Finset.card_biUnion_le.trans (le_trans (b := ∑ _ ∈ f, k * 2^(k*4)) ?_ ?_)
  · apply Finset.sum_le_sum
    intro P hp
    have hc := (Finset.mem_filter.mp hp).2
    refine Finset.card_biUnion_le.trans (le_trans (b := ∑ _ ∈ P, 2^(k*4)) ?_ ?_)
    · apply Finset.sum_le_sum
      intro p _
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) ((inflSize _).trans (Nat.mul_le_mul_right _ hc))
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h

def termF (P u : Shape) (r : ℝ) (t : Shape) :=
  if part t 0 = P ∧ u ⊆ t then r else 0

lemma activeF (hp : Rooted P) (hc : P.card ≤ k) (hx : p ∈ P) {r : ℝ}
    (hu : u ⊆ s) (h : alt s (termF P u r) ≠ 0) : s ∈ columns k (view p u) := by
  have hb : s \ u ⊆ influence P := by
    intro z hz
    obtain ⟨hz,hn⟩ := Finset.mem_sdiff.mp hz
    by_contra he
    apply h
    apply AntCut.cancel _ hz
    intro t _
    have hh : u ⊆ insert z t ↔ u ⊆ t := by
      refine ⟨fun h x hx => ?_,fun h => h.trans (Finset.subset_insert _ _)⟩
      exact (Finset.mem_insert.mp (h hx)).resolve_left (fun e => hn (e ▸ hx))
    simp only [termF,toggle he,hh]
  exact Finset.mem_biUnion.mpr ⟨P,Finset.mem_filter.mpr ⟨rootMem hp hc,hc⟩,
    Finset.mem_biUnion.mpr ⟨p,hx,Finset.mem_image.mpr ⟨_,Finset.mem_powerset.mpr hb,
      by rw [AntConstruct.back,Finset.union_sdiff_of_subset hu]⟩⟩⟩

def partsF (s : Shape) := s.powerset.image fun t => part t 0
def inputs (s : Shape) := (partsF s).biUnion fun P =>
  P.biUnion fun p => s.powerset.image (view p)
def allowed (s : Shape) (N : ℕ) := (inputs s).filter fun u => s ∈ columns (N*4+1) u
def mass (a : Field) (s : Shape) (N : ℕ) := ∑ u ∈ allowed s N, (a u)^2
lemma sizeAllowed {N : ℕ} (hs : s.card ≤ N) (hu : u ∈ allowed s N) : u.card ≤ N := by
  obtain ⟨_,_,hp⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hu).1
  obtain ⟨p,_,ht0⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ht0
  rw [viewCard]
  exact (Finset.card_le_card (Finset.mem_powerset.mp ht)).trans hs
lemma sizePart {N : ℕ} (hs : s.card ≤ N) (hm : P ∈ partsF s) :
    Rooted P ∧ P.card ≤ N*4+1 ∧ 0 < P.card := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hm
  have := (Finset.card_le_card (Finset.mem_powerset.mp ht)).trans hs
  exact ⟨rootPart t,(partSize _ _).trans (by omega),partPos _ _⟩

lemma singleBound {N : ℕ} (a : Field) (hs : s.card ≤ N) (hm : P ∈ partsF s)
    (hx : p ∈ P) (hu : u ⊆ s) :
    |alt s (termF P u ((-1:ℝ)^u.card * a (view p u)))| ≤ 2^N * Real.sqrt (mass a s N) := by
  by_cases hh : alt s (termF P u ((-1:ℝ)^u.card * a (view p u))) = 0
  · rw [hh,abs_zero]; positivity
  obtain ⟨hp,hc,_⟩ := sizePart hs hm
  have hw : view p u ∈ allowed s N := Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨P,hm,Finset.mem_biUnion.mpr
    ⟨p,hx,Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hu)⟩⟩,activeF hp hc hx hu hh⟩
  have hl : |a (view p u)| ≤ Real.sqrt (mass a s N) := by
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (Finset.single_le_sum
      (f:=fun z => (a z)^2) (fun _ _ => sq_nonneg _) hw)
  have he : s.powerset.card ≤ 2^N := by rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by decide) hs
  rw [show (2:ℝ)^N = ((2^N:ℕ):ℝ) by push_cast; rfl]
  apply absBound (Real.sqrt_nonneg _) he
  intro t _
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,termF]
  split
  · simpa using hl
  rw [abs_zero]; positivity
#print axioms singleBound
end AntMean

