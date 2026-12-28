import Walk
open AntW AntFlow
noncomputable section
namespace AntCut
variable {N R D : ℕ} {s t : Shape} {p x y : Site}
def evalSet (a : Col N D → ℝ) (s : Shape) := ∑ t ∈ s.powerset, ext a t
def U (a : Col N D → ℝ) (s : Shape) (x : Site) :=
  (x.1:ℝ) + evalSet a (view x s)
def avg (a : Col N D → ℝ) (s : Shape) (x : Site) :=
  (∑ y ∈ comp s x, U a s y) / (comp s x).card
def F (a : Col N D → ℝ) (s : Shape) := avg a (insert 0 s) 0

lemma shiftU (a : Col N D → ℝ) (s : Shape) (x q : Site) :
    U a (view q s) (x-q) = U a s x - (q.1:ℝ) := by
  have h : view (x-q) (view q s) = view x s := by
    simp only [view,Finset.image_image,Function.comp_def]
    congr 1
    funext z; abel
  rw [U,h,U,Prod.fst_sub,Int.cast_sub]; ring

lemma shiftAvg (a : Col N D → ℝ) (hx : x ∈ s) (q : Site) :
    avg a (view q s) (x-q) = avg a s x - (q.1:ℝ) := by
  have hc : (0:ℝ) < (comp s x).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨x,memComp.mpr (.start hx)⟩
  rw [avg,shiftComp,AntPot.cardView,view,Finset.sum_image,avg]
  · simp only [shiftU,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    field_simp
  exact fun _ _ _ _ h => sub_left_inj.mp h

lemma face (a : Col N D → ℝ) (d : Bool) (s : Shape) :
    F a (insert (-step d) (view (step d) s)) =
    F a (insert (step d) s) - ((step d).1:ℝ) := by
  let t := insert (0:Site) (insert (step d) s)
  have hm : step d ∈ t := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hw : Walk t 0 (step d) :=
    .next (.start (Finset.mem_insert_self _ _)) hm ⟨d,Or.inl (zero_add _)⟩
  have hh : avg a t (step d) = avg a t 0 := by unfold avg; rw [sameComp hw]
  have hv : view (step d) t = insert 0 (insert (-step d) (view (step d) s)) := by
    simp [t,view,Finset.insert_comm]
  have h := shiftAvg a hm (step d)
  rw [hv,sub_self,hh] at h
  exact h

lemma extZero (a : Col N D → ℝ) (p : Site) (hp : ¬ (p ≠ 0 ∧ near D p)) (ht : p ∈ t) :
    ext a t = 0 := by
  have hn : t ∉ cols N D := fun h => hp (((col_spec _).mp h).1 p ht)
  simp [ext,hn]

lemma forgetEval (a : Col N D → ℝ) (hp : ¬ (p ≠ 0 ∧ near D p)) (s : Shape) :
    evalSet a s = evalSet a (s.erase p) := by
  symm
  apply Finset.sum_subset (Finset.powerset_mono.mpr (Finset.erase_subset _ _))
  intro t ht hn
  apply extZero a p hp
  by_contra h
  exact hn (Finset.mem_powerset.mpr (fun z hz =>
    Finset.mem_erase.mpr ⟨fun e => h (e ▸ hz),Finset.mem_powerset.mp ht hz⟩))

lemma eraseView (s : Shape) (p x : Site) : (view x s).erase (p-x) = view x (s.erase p) := by
  ext z
  simp only [view,Finset.mem_erase,Finset.mem_image]
  constructor
  · rintro ⟨hn,y,hy,rfl⟩
    exact ⟨y,⟨fun h => hn (by rw [h]),hy⟩,rfl⟩
  rintro ⟨y,⟨hn,hy⟩,rfl⟩
  exact ⟨fun e => hn (sub_left_inj.mp e),y,hy,rfl⟩

lemma forgetF (a : Col N D → ℝ) (hs : s.card ≤ N) (hp : ¬near (D+N) p) :
    F a s = F a (s.erase p) := by
  have hn : ¬near N p := by unfold near at *; omega
  have hz : (0:Site) ≠ p := by rintro rfl; simp [near] at hn
  unfold F avg
  rw [← away hs hn]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  have hg := nearWalk (memComp.mp hx) hs
  have hh : ¬(p-x ≠ 0 ∧ near D (p-x)) := by
    simp only [near,Prod.fst_sub,Prod.snd_sub] at *
    omega
  rw [U,U,forgetEval a hh,eraseView,Finset.erase_insert_of_ne hz]
#print axioms forgetF
lemma atRoot (a : Col N D → ℝ) (s : Shape) : U a (insert 0 s) 0 = evalSet a s := by
  simp [U,view]
  by_cases h : (0:Site) ∈ s
  · rw [Finset.insert_eq_of_mem h]
  rw [forgetEval a (p:=0) (by simp),Finset.erase_insert h]
lemma emptyF (a : Col N D → ℝ) : F a ∅ = 0 := by
  have he : comp {0} 0 = {0} := by
    ext z
    rw [memComp]
    exact ⟨endMem,fun h => by rw [Finset.mem_singleton.mp h]; exact .start (Finset.mem_singleton_self _)⟩
  change avg a {0} 0 = 0
  rw [avg,he,Finset.sum_singleton,show U a {0} 0 = evalSet a ∅ from atRoot a ∅]
  have hn : (∅:Shape) ∉ cols N D := by simp [col_spec]
  simp [evalSet,ext,hn]
end AntCut
