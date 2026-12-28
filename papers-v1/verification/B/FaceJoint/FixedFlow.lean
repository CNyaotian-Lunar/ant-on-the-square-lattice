import RepairFlow
open AntW AntFlow AntConstruct
noncomputable section
namespace AntMean
variable {s t : Shape} {p q f g : Site} {N M R : ℕ} {a : Field}
def input (a : Field) (f : Site) (t : Shape) : ℝ :=
  a (view f t) + if t = ∅ then f.2 else 0
def fixed (a : Field) (N : ℕ) := ∀ t : Shape, t.card < N → ∀ p ∉ t,
  ∀ f g, Touch p f → Touch p g →
  input a f t - input a g t = input a f (insert p t) - input a g (insert p t)

lemma vAlt (a : Field) (s : Shape) (f : Site) : V a s f = alt s (input a f) := by
  have h : (view f s).powerset = s.powerset.image (view f) := by
    ext t
    rw [Finset.mem_powerset,Finset.mem_image]
    constructor
    · intro ht
      have hk := viewSub (-f) ht
      rw [AntConstruct.back] at hk
      exact ⟨_,Finset.mem_powerset.mpr hk,by simpa using AntConstruct.back (-f) t⟩
    rintro ⟨u,hu,rfl⟩
    exact viewSub f (Finset.mem_powerset.mp hu)
  have hi : Function.Injective (view f) :=
    Function.LeftInverse.injective (g:=view (-f)) (AntConstruct.back f)
  unfold V alt input
  rw [h,Finset.sum_image hi.injOn]
  simp [viewCard,mul_add,Finset.sum_add_distrib,add_comm]

lemma vEq (ha : fixed a N) (hs : s.card ≤ N) (hp : p ∈ s)
    (hf : Touch p f) (hg : Touch p g) : V a s f = V a s g := by
  rw [vAlt,vAlt,← Finset.insert_erase hp,insertAlt _ (Finset.notMem_erase _ _),
    insertAlt _ (Finset.notMem_erase _ _)]
  apply Finset.sum_congr rfl
  intro t ht
  have h := Finset.mem_powerset.mp ht
  have hc := (Finset.card_le_card h).trans_lt ((Finset.card_erase_lt_of_mem hp).trans_le hs)
  have e := ha t hc p (fun e => Finset.notMem_erase _ _ (h e)) f g hf hg
  congr 1
  linarith

lemma avgFixed (ha : fixed a N) (hs : s.card ≤ N) (f : Site) : avg a s f = V a s f := by
  have he (g : Site) (hg : Path s f g) : V a s g = V a s f := by
    induction hg with
    | refl => rfl
    | hop _ hz hu hv ih => exact (vEq ha hs hz hv hu).trans ih
  unfold avg
  rw [Finset.sum_congr rfl (fun g hg => he g (memPart.mp hg)),Finset.sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (partPos s f).ne')

open AntCut in
lemma invol (a : Field) (s : Shape) : alt s (fun t => alt t a) = a s := by
  have hh (t : Shape) (ht : t ∈ s.powerset) :
      alt t a = ∑ u ∈ s.powerset, interval u ∅ ((-1:ℝ)^u.card * a u) t := by
    simp only [interval,Finset.disjoint_empty_right,and_true,← Finset.sum_filter]
    have he : s.powerset.filter (fun u => u ⊆ t) = t.powerset := by
      ext u
      simp only [Finset.mem_filter,Finset.mem_powerset]
      exact ⟨And.right,fun h => ⟨h.trans (Finset.mem_powerset.mp ht),h⟩⟩
    rw [he,alt]
  rw [alt,Finset.sum_congr rfl (fun t ht => by rw [hh t ht,Finset.mul_sum]),Finset.sum_comm]
  have h := Finset.sum_congr (s₁ := s.powerset) rfl
    (fun u hu => diagonal (Finset.mem_powerset.mp hu) ((-1:ℝ)^u.card * a u))
  unfold alt at h
  rw [h]
  simp [← mul_assoc,← mul_pow]

def repaired (a : Field) (s : Shape) (f : Site) := alt s (fun t => avg a t f)
theorem preserves (ha : fixed a N) (hs : s.card ≤ N) (f : Site) :
    repaired a s f = input a f s := by
  refine Eq.trans ?_ (invol (input a f) s)
  apply Finset.sum_congr rfl
  intro t ht
  dsimp only
  rw [avgFixed ha ((Finset.card_le_card (Finset.mem_powerset.mp ht)).trans hs),vAlt]

lemma curlRepaired (a : Field) (s : Shape) (d : Bool) :
    coeffM a s d 0 = repaired a s (L d 0) - repaired a s (U d 0) := by
  simp only [coeffM,repaired,alt,curlM,mul_sub,Finset.sum_sub_distrib]
#print axioms preserves
end AntMean

