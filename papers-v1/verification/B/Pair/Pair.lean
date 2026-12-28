import FlowEnergy
open AntW AntFlow AntExact
noncomputable section
namespace AntPair
open scoped Classical
variable {N D R : ℕ} {J : ArrayJ}

lemma atOrigin (d : Bool) (s : Col N D) :
    K J s.val d 0 = J d (left d s.val) := by
  have hz : (0:Site) ∉ s.val := fun h => ((col_spec _).mp s.property |>.1 _ h).1 rfl
  simp [K,trim,view,left,hz]

lemma incoming (d : Bool) (s : Col N D) :
    K J s.val d (0-step d) = J d (right d s.val) := by
  have hz : (0:Site) ∉ s.val := fun h => ((col_spec _).mp s.property |>.1 _ h).1 rfl
  unfold K trim view right
  congr 1
  ext p
  simp only [Finset.mem_erase,Finset.mem_image,zero_sub,sub_neg_eq_add]
  constructor
  · rintro ⟨_,_,q,hq,rfl⟩
    exact ⟨q,⟨by intro he; subst q; simp_all,hq⟩,rfl⟩
  rintro ⟨q,⟨hn,hq⟩,rfl⟩
  refine ⟨fun e => hz ((add_right_cancel (e.trans (zero_add _).symm)) ▸ hq),
    fun e => hn (eq_neg_of_add_eq_zero_left e),q,hq,rfl⟩

def valJ (J : ArrayJ) (e : Edge) := J e.1 e.2
lemma delta (a : Edge) (ha : a ∈ outputs N D) (J : ArrayJ) :
    (∑ e ∈ outputs N D, (if a = e then (1:ℝ) else 0) * valJ J e) = valJ J a := by
  simp [ite_mul,ha]

lemma column (h : Feasible N R J) (s : Col N D) :
    ∑ e ∈ outputs N D, (entry e s.val : ℝ) * valJ J e = 0 := by
  have eq (e : Edge) (f : Bool → Shape → Shape) :
      ((if f e.1 s.val = e.2 then 1 else 0 : ℚ) : ℝ) =
      (if (true,f true s.val) = e then (1:ℝ) else 0) +
      (if (false,f false s.val) = e then (1:ℝ) else 0) := by
    rcases e with ⟨d,t⟩; cases d <;> simp <;> split <;> simp
  simp only [entry,Rat.cast_sub,eq,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [delta _ (endpoints true s).2,delta _ (endpoints false s).2,
      delta _ (endpoints true s).1,delta _ (endpoints false s).1]
  have hd := h.div s.val ((col_spec _).mp s.property).2.2 0
  rw [atOrigin true s,atOrigin false s,incoming true s,incoming false s] at hd
  exact sub_eq_zero.mpr hd.symm

theorem pairing (h : Feasible N R J) (x : Col N D → ℝ) :
    ∑ e ∈ outputs N D, residual x e * valJ J e = 1 := by
  simp only [residual,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
  have hf : (∑ e ∈ outputs N D, (field e : ℝ) * valJ J e) = 1 := by
    rw [Finset.sum_eq_single_of_mem (true,∅) (show (true,∅) ∈ outputs N D from Finset.mem_insert_self _ _)]
    · simp [field,valJ,h.unit]
    intro e _ hn
    simp [field,hn]
  rw [hf,Finset.sum_comm]
  suffices hh : ∀ s : Col N D, (∑ e ∈ outputs N D, (entry e s.val : ℝ) * x s * valJ J e) = 0 by
    simp [hh]
  intro s
  simp only [mul_right_comm _ (x s),← Finset.sum_mul,column h,zero_mul]
#print axioms pairing
def top (N D : ℕ) := (outputs N D).filter (fun e => e.2.card = N)
theorem topPair (h : Feasible N R J) {x : Col N D → ℝ} (hx : Low x) :
    ∑ e ∈ top N D, residual x e * valJ J e = 1 := by
  rw [← pairing h x]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he hn
  have hlt := (supported (⟨e,he⟩ : Row N D)).1
  have hne : e.2.card ≠ N := fun heq => hn (Finset.mem_filter.mpr ⟨he,heq⟩)
  rw [show residual x e = 0 from hx ⟨e,he⟩ (lt_of_le_of_ne hlt hne),zero_mul]

lemma topEnergy (x : Col N D → ℝ) :
    ∑ e ∈ top N D, residual x e ^ 2 = layer N x := by
  rw [top,Finset.sum_filter]
  exact Finset.sum_subtype (outputs N D) (fun _ => Iff.rfl)
    (fun e => if e.2.card = N then residual x e ^ 2 else 0)

lemma component (h : Feasible N R J) (D : ℕ) (d : Bool) :
    (∑ e ∈ top N D, if e.1 = d then valJ J e ^ 2 else 0) ≤
      ∑ t ∈ rows N R d, J d t ^ 2 := by
  let A := (top N D).filter (fun e => e.1 = d)
  have he : (∑ e ∈ top N D, if e.1 = d then valJ J e ^ 2 else 0) =
      ∑ t ∈ A.image Prod.snd, J d t ^ 2 := by
    rw [← Finset.sum_filter,Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro e he
      simp [valJ,(Finset.mem_filter.mp he).2]
    intro a ha b hb hab
    exact Prod.ext (((Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp hb).2.symm) hab
  rw [he]
  refine le_trans (b := ∑ t ∈ A.image Prod.snd ∩ rows N R d, J d t ^ 2) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => sq_nonneg _))
  apply le_of_eq; symm
  apply Finset.sum_subset Finset.inter_subset_left
  intro t ht hn
  by_cases hz : J d t = 0
  · simp [hz]
  apply False.elim
  apply hn
  refine Finset.mem_inter.mpr ⟨ht,?_⟩
  obtain ⟨⟨a,u⟩,hm,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hm,ha⟩ := Finset.mem_filter.mp hm
  change a = d at ha
  subst a
  obtain ⟨he,hc⟩ := Finset.mem_filter.mp hm
  obtain ⟨hl,hz0,hz1⟩ := supported (⟨(d,u),he⟩ : Row N D)
  have hb := h.localize d u hz0 hz1 hl hz
  rw [rows,Finset.mem_filter,Finset.mem_powerset]
  refine ⟨?_,hc,hz0,hz1,hb⟩
  intro p hp
  obtain ⟨a,b,c,g⟩ := (hb p hp).1
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a,b⟩,Finset.mem_Icc.mpr ⟨c,g⟩⟩

lemma topCost (h : Feasible N R J) (D : ℕ) :
    (∑ e ∈ top N D, valJ J e ^ 2) ≤ cost N R J := by
  refine le_trans ?_ (add_le_add (component h D true) (component h D false))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  cases e.1 <;> simp
theorem product (h : Feasible N R J) {x : Col N D → ℝ} (hx : Low x) :
    1 ≤ layer N x * cost N R J := by
  have hp := topPair h hx
  have hc := topCost h D
  let c := cost N R J
  have hcpos : 0 < c := by
    by_contra! hn
    have hz : (∑ e ∈ top N D, residual x e * valJ J e) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have hh := Finset.single_le_sum (f := fun u => valJ J u ^ 2)
        (fun _ _ => sq_nonneg _) he
      have hzero : valJ J e = 0 := by nlinarith [hh.trans (hc.trans hn)]
      rw [hzero,mul_zero]
    linarith
  have hu : 0 ≤ ∑ e ∈ top N D, (c^2 * residual x e ^ 2 -
      2*c * (residual x e * valJ J e) + valJ J e ^ 2) := by
    apply Finset.sum_nonneg
    intro e _
    nlinarith [sq_nonneg (c * residual x e - valJ J e)]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
      topEnergy,hp] at hu
  apply le_of_mul_le_mul_left _ hcpos
  change (∑ e ∈ top N D, valJ J e ^ 2) ≤ c at hc
  change c * 1 ≤ c * (layer N x * c)
  linarith
#print axioms topPair
#print axioms product
end AntPair
