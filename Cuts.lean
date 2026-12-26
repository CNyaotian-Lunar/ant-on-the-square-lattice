import LevelWidth
namespace Ant.Site
open Finset
noncomputable section
def square (N : ℕ) : Finset Point := Ico (0:ℤ) N ×ˢ Ico (0:ℤ) N
theorem squareCard (N : ℕ) : (square N).card = N*N := by simp [square,Int.card_Ico]

def crosses (N : ℕ) (ω : Env) (D : Finset Point) : Prop :=
  ∀ S : Set Point,
    (∀ x ∈ square N, x.1 = 0 → x ∈ S) →
    (∀ x ∈ square N, x.1 = (N:ℤ)-1 → x ∉ S) →
    ∃ x ∈ square N, ∃ y ∈ square N, x ∈ S ∧ y ∉ S ∧ x ∉ D ∧ y ∉ D ∧
      ω x = true ∧ ω y = true ∧ adj x y
def robust (N : ℕ) (ω : Env) (δ : ℝ) : Prop :=
  ∀ D ⊆ square N, (D.card:ℝ) < δ*N → crosses N ω D

def cutAt (s : Finset Point) (v w : Point → ℤ) (i : ℤ) :=
  s.filter (fun x => i ∈ Ico (v x) (v x + w x))

theorem cutSize {N : ℕ} {ω : Env} {δ : ℝ} (h : robust N ω δ)
    (m : ℤ) (f : Field) (i : ℤ)
    (left : ∀ x ∈ square N, x.1 = 0 → potential m f ω x ≤ i)
    (right : ∀ x ∈ square N, x.1 = (N:ℤ)-1 → i < potential m f ω x) :
    δ*N ≤ ((cutAt (square N) (potential m f ω)
      (fun x => width m f (relative ω x)) i).card : ℝ) := by
  by_contra! l
  obtain ⟨x,hx,y,hy,lx,ry,nx,_,ox,oy,adj'⟩ :=
    h _ (filter_subset _ _) l {x | potential m f ω x ≤ i} left
      (fun x hx ex => not_le.mpr (right x hx ex))
  apply nx
  exact mem_filter.mpr ⟨hx,mem_Ico.mpr ⟨lx,(lt_of_not_ge ry).trans_le
    (rise m f ω x y ox oy adj')⟩⟩

theorem cutTotal (s : Finset Point) (v w : Point → ℤ) (pos : ∀ x, 0 ≤ w x)
    (I : Finset ℤ) :
    (∑ i ∈ I, ((cutAt s v w i).card:ℝ)) ≤ ∑ x ∈ s, (w x:ℝ) := by
  have id (i : ℤ) : ((cutAt s v w i).card:ℝ) =
      ∑ x ∈ s, if i ∈ Ico (v x) (v x + w x) then (1:ℝ) else 0 := by
    simp [← sum_filter,cutAt]
  simp_rw [id]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have sub : I.filter (fun i => i ∈ Ico (v x) (v x + w x)) ⊆ Ico (v x) (v x+w x) :=
    fun _ hx => (mem_filter.mp hx).2
  have e := card_le_card sub
  rw [Int.card_Ico,add_sub_cancel_left] at e
  exact_mod_cast (show ((I.filter (fun i => i ∈ Ico (v x) (v x+w x))).card:ℤ) ≤ w x by
    have := pos x
    omega)
#print axioms cutTotal
#print axioms cutSize
end
end Ant.Site
