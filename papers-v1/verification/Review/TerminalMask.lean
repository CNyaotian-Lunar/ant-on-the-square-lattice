import TerminalCluster
open Finset AntW AntTrial AntCycle Axis OpenStep
noncomputable section
namespace LastStep
variable {R : ℕ} {s : Shape} {x y : Plane}

def visible (R : ℕ) (s : Shape) := Axis.live (offsets R)
  (fun z => liftBit true (mask R s) (OpenStep.slot z))

lemma vis (R : ℕ) (s : Shape) (x : Plane) :
    visible R s x ↔ board (s ∩ box R) x = true := by
  by_cases h0 : x = 0
  · subst x
    simp [visible,Axis.live,OpenStep.slot,liftBit,board,offsets]
  have he : x ∈ box R ↔ x ∈ offsets R := by change x ∈ (offsets R).erase 0 ↔ _;simp [h0]
  simp only [visible,Axis.live,OpenStep.slot,h0,↓reduceDIte,liftBit,mask,decide_eq_true_eq,
    board,mem_insert,mem_inter,he]
  tauto

lemma connReach {P : Plane → Prop} {w : World} (h : ∀ i, P i ↔ w i = true)
    (ha : Reach w x) (hp : Conn P x y) : Reach w y := by
  induction hp with
  | stay => exact ha
  | step _ hn ht ih => exact ih (ha.next hn ((h _).mp ht.start))

lemma reachConn {P : Plane → Prop} {w : World} (h : ∀ i, P i ↔ w i = true)
    (ho : P 0) (hx : Reach w x) : Conn P 0 x := by
  induction hx with
  | start => exact .stay ho
  | next _ hn ht ih => exact ih.join (.step ih.rev.start hn (.stay ((h _).mpr ht)))

lemma big_mask (R : ℕ) (s : Shape) :
    Press.big R (fun z => liftBit true (mask R s) (OpenStep.slot z)) ↔ large R s := by
  rw [← diameter_local R s]
  have he := vis R s
  have ho : visible R s 0 := (he _).mpr (by simp [board])
  constructor
  · rintro ⟨i,_,hi,j,hij,hj⟩
    have ht := connReach he Reach.start hi
    exact ⟨i,(exact_comp _ _).mpr ht,j,(exact_comp _ _).mpr (connReach he ht hj),hij⟩
  rintro ⟨i,hi,j,hj,hij⟩
  have ht := reachConn he ho ((exact_comp _ _).mp hi)
  have hk := reachConn he ho ((exact_comp _ _).mp hj)
  obtain ⟨hm,_⟩ := ht.rev.start
  exact ⟨i,hm,ht,j,hij,ht.rev.join hk⟩

def readSet (R : ℕ) (x : Data R → Bool) :=
  (univ.filter (fun i : Data R => x i = true)).map (Site.labels (box R))

lemma read_sub (R : ℕ) (x : Data R → Bool) : readSet R x ⊆ box R := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact j.property

lemma read_mask (R : ℕ) (s : Shape) : readSet R (mask R s) = s ∩ box R := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact mem_inter.mpr ⟨of_decide_eq_true (mem_filter.mp hj).2,j.property⟩
  · intro hi
    obtain ⟨hs,hb⟩ := mem_inter.mp hi
    exact mem_map.mpr ⟨⟨i,hb⟩,mem_filter.mpr ⟨mem_univ _,decide_eq_true hs⟩,rfl⟩

def X (R : ℕ) (x : Data R → Bool) := (1-Y R x)*center (readSet R x)

lemma X_bound (R : ℕ) (x : Data R → Bool) : |X R x| ≤ R := by
  unfold X Y hit
  split
  · simp
  · simpa using center_bound (read_sub R x)

lemma Y_mask (R : ℕ) (s : Shape) [Decidable (large R s)] :
    Y R (mask R s) = if large R s then 1 else 0 := by
  unfold Y hit
  simp only [big_mask]

lemma X_mask (R : ℕ) (s : Shape) :
    X R (mask R s) = (1-Y R (mask R s))*center s := by
  classical
  rw [X,read_mask,Y_mask]
  by_cases h : large R s
  · simp [h]
  · rw [small_clip h]

#print axioms big_mask
#print axioms X_bound
#print axioms X_mask
end LastStep

