import Weight
open AntW AntFlow AntConstruct
noncomputable section
namespace AntCut
variable {N D : ℕ} {s t P u : Shape} {p : Site} {d : Bool}
def window (p : Site) (d : Bool) (s : Shape) := trim d (view p (insert 0 s))
lemma winCard (hs : s.card ≤ N) (hx : p ∈ insert (0:Site) s) (hy : p+step d ∈ insert (0:Site) s) :
    (window p d s).card < N := by
  have hz : (0:Site) ∈ view p (insert 0 s) := Finset.mem_image.mpr ⟨p,hx,sub_self _⟩
  have he : step d ∈ (view p (insert 0 s)).erase 0 :=
    Finset.mem_erase.mpr ⟨by cases d <;> simp [step,Prod.ext_iff], Finset.mem_image.mpr ⟨_,hy,by abel⟩⟩
  have h := Finset.card_erase_lt_of_mem he
  have h' := Finset.card_erase_lt_of_mem hz
  rw [AntPot.cardView] at h'
  unfold window trim
  have hc := Finset.card_insert_le (0:Site) s
  omega

lemma winFit (hu : u ⊆ window p d s) : u ⊆ window p d t ↔ view (-p) u ⊆ insert 0 t := by
  constructor
  · intro h
    have hv : u ⊆ view p (insert 0 t) :=
      h.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    simpa only [AntConstruct.back] using viewSub (-p) hv
  intro h
  have hv : u ⊆ view p (insert 0 t) := by
    have he := AntConstruct.back (-p) u
    rw [neg_neg] at he
    simpa only [he] using viewSub p h
  intro z hz
  obtain ⟨h1,h2⟩ := Finset.mem_erase.mp (hu hz)
  exact Finset.mem_erase.mpr ⟨h1,Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h2).1,hv hz⟩⟩

def G (a : Col N D → ℝ) (s P : Shape) (x : Site) :=
  alt s fun t => if comp (insert 0 t) 0 = P then U a (insert 0 t) x else 0

def term (a : Col N D → ℝ) (P : Shape) (p : Site) (d : Bool) (u t : Shape) :=
  if comp (insert 0 t) 0 = P ∧ view (-p) u ⊆ insert 0 t then residual a (d,u) else 0

lemma expandEdge (a : Col N D → ℝ) (hx : p ∈ P) (hy : p+step d ∈ P) (s : Shape) :
    G a s P (p+step d) - G a s P p =
      ∑ u ∈ (window p d s).powerset, alt s (term a P p d u) := by
  unfold G alt
  rw [← Finset.sum_sub_distrib,Finset.sum_comm (s := (window p d s).powerset)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.mul_sum,← mul_sub]
  congr 1
  by_cases he : comp (insert 0 t) 0 = P
  · have hh : P ⊆ insert (0:Site) t := fun y hy' => endMem (memComp.mp (he.symm ▸ hy'))
    simp only [if_true,term,he,true_and]
    rw [sumAt a d (hh hx) (hh hy),← Finset.sum_filter]
    have hf : (window p d s).powerset.filter (fun u => view (-p) u ⊆ insert 0 t) =
        (window p d t).powerset := by
      ext u
      simp only [Finset.mem_filter,Finset.mem_powerset]
      constructor
      · exact fun h => (winFit h.1).mpr h.2
      intro hu
      have hv : view (-p) u ⊆ insert (0:Site) t := (winFit hu).mp hu
      have hw : u ⊆ window p d s := (winFit hu).mpr
        (hv.trans (Finset.insert_subset_insert 0 (Finset.mem_powerset.mp ht)))
      exact ⟨hw,hv⟩
    rw [hf]; rfl
  simp [he,term]
#print axioms expandEdge
end AntCut
