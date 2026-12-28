import Expand
open AntW AntFlow AntConstruct
noncomputable section
namespace AntCut
variable {N D : ℕ} {s P u : Shape} {p y : Site} {d : Bool}

lemma absBound {α : Type} {f : α → ℝ} {z : Finset α} {L : ℝ} {k : ℕ}
    (hl : 0 ≤ L) (hc : z.card ≤ k) (hf : ∀ i ∈ z, |f i| ≤ L) :
    |∑ i ∈ z, f i| ≤ k * L := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hf).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hl

lemma termBound (a : Col N D → ℝ) (hs : s.card ≤ N) (hp : Rooted P)
    (hc : P.card ≤ N+1) (hx : p ∈ P) (hu : u.card < N) (d : Bool) :
    |alt s (term a P p d u)| ≤ 2^N * Real.sqrt (weight a s) := by
  by_cases hh : alt s (term a P p d u) = 0
  · rw [hh,abs_zero]; positivity
  have ht := point a d hu (active hp hc hx (u:=u) (r:=residual a (d,u)) hh)
  have he : s.powerset.card ≤ 2^N := by rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by decide) hs
  have hb := absBound (f:=fun t : Shape => (-1:ℝ)^t.card * term a P p d u t)
    (Real.sqrt_nonneg (weight a s)) he
  rw [show (2:ℝ)^N = ((2^N:ℕ):ℝ) by push_cast; rfl]
  apply hb
  intro t _
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,term]
  split
  · exact ht
  rw [abs_zero]; exact Real.sqrt_nonneg _

def stepBound (a : Col N D → ℝ) (s : Shape) := 2^N * (2^N * Real.sqrt (weight a s))

lemma posEdge (a : Col N D → ℝ) (hs : s.card ≤ N) (hp : Rooted P)
    (hc : P.card ≤ N+1) (ht : P ⊆ insert (0:Site) s) (hx : p ∈ P) (hy : p+step d ∈ P) :
    |G a s P (p+step d) - G a s P p| ≤ stepBound a s := by
  rw [expandEdge a hx hy]
  have hw := winCard hs (ht hx) (ht hy)
  have he : (window p d s).powerset.card ≤ 2^N := by
    rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by decide) hw.le
  have h := absBound (L:=2^N * Real.sqrt (weight a s)) (by positivity) he
    (fun u hu => termBound a hs hp hc hx ((Finset.card_le_card (Finset.mem_powerset.mp hu)).trans_lt hw) d)
  simpa [stepBound] using h

lemma pathBound (f : Site → ℝ) {L : ℝ} (hl : 0 ≤ L) (hw : Walk P 0 y)
    (he : ∀ x ∈ P, ∀ z ∈ P, Adj x z → |f z - f x| ≤ L) :
    |f y - f 0| ≤ (P.card:ℝ) * L := by
  suffices ∃ T ⊆ P, y ∈ T ∧ ∀ x ∈ T, |f x - f 0| ≤ (T.card:ℝ)*L by
    obtain ⟨T,ht,hy,hf⟩ := this
    exact (hf _ hy).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ht)) hl)
  induction hw with
  | start hz => exact ⟨{0},by simpa,by simp,by simpa⟩
  | @next x z h hz ha ih =>
    obtain ⟨T,ht,hx,hf⟩ := ih
    by_cases hm : z ∈ T
    · exact ⟨T,ht,hm,hf⟩
    refine ⟨insert z T,Finset.insert_subset hz ht,Finset.mem_insert_self _ _,?_⟩
    intro v hv
    rw [Finset.card_insert_of_notMem hm,Nat.cast_add,Nat.cast_one]
    rcases Finset.mem_insert.mp hv with rfl|hv
    · linarith [abs_sub_le (f v) (f x) (f 0),he x (ht hx) v hz ha,hf x hx]
    linarith [hf v hv]
#print axioms pathBound
#print axioms posEdge
end AntCut
