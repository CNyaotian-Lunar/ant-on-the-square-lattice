import Cycle
namespace AntCycle
noncomputable section
variable {L : ℕ}

def err (f : V L → ℝ) (e : E L) : ℝ :=
  (if e.2 then 1 else 0) + (f (tip e) - f e.1)
def directed (f : V L → ℝ) (a : Arc L) := (dx a : ℝ) + (f (dst a) - f (src a))
def cost (w : V L → Bool) (f : V L → ℝ) (e : E L) : ℝ :=
  if w e.1 && w (tip e) then err f e ^ 2 else 0
def total [NeZero L] (w : V L → Bool) (f : V L → ℝ) := ∑ e : E L, cost w f e

variable {w : V L → Bool} {u v : V L} {l : List (Arc L)}
theorem lifted (h : Walk w u l v) :
    (shift l : ZMod L) = v.1 - u.1 := by
  have step (a : Arc L) : (dx a : ZMod L) = (dst a).1 - (src a).1 := by
    obtain ⟨⟨p,d⟩,i⟩ := a
    cases d <;> cases i <;> simp [dx,src,dst,tip,unitStep]
  induction l generalizing u with
  | nil => change u = v at h; subst u; simp [shift]
  | cons a l ih =>
    have he : shift (a::l) = dx a + shift l := by simp [shift]
    rw [he, Int.cast_add, step, h.1, ih h.2.2]
    ring

theorem telescope (f : V L → ℝ) (h : Walk w u l v) :
    (l.map (directed f)).sum = (shift l : ℝ) + (f v - f u) := by
  induction l generalizing u with
  | nil => change u = v at h; subst u; simp [shift]
  | cons a l ih =>
    have he : shift (a::l) = dx a + shift l := by simp [shift]
    rw [List.map_cons, List.sum_cons, ih h.2.2, he, Int.cast_add, directed, h.1]
    ring

theorem squares (f : V L → ℝ) (h : Walk w u l v) :
    (l.map (fun a => directed f a ^ 2)).sum = ((l.map Prod.fst).map (cost w f)).sum := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih h.2.2, add_left_inj]
    have ho := h.2.1
    simp only [cost,ho.1,ho.2,Bool.and_self,if_true]
    obtain ⟨⟨p,d⟩,i⟩ := a
    cases d <;> cases i <;> simp [directed,err,src,dst,dx] <;> ring

theorem nonneg (w : V L → Bool) (f : V L → ℝ) (e : E L) : 0 ≤ cost w f e := by
  unfold cost
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem winding_bound [NeZero L] (h : Winding w) (f : V L → ℝ) : 1 ≤ total w f := by
  classical
  obtain ⟨u,l,hw,hs,hv,he⟩ := shortest h
  have hd : (L : ℤ) ∣ shift l := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (by rw [lifted hw, sub_self])
  have hn : L ≤ (shift l).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hs) (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have hcast : (L : ℝ) ≤ |(shift l : ℝ)| := by
    exact_mod_cast (show (L:ℤ) ≤ |shift l| by rw [← Int.natCast_natAbs]; exact_mod_cast hn)
  have hlen : (l.length : ℝ) ≤ (L:ℝ)^2 := by
    have hb := hv.length_le_card
    simp only [V, Fintype.card_prod,ZMod.card,List.length_map] at hb
    rw [sq]
    exact_mod_cast hb
  have hl : l.Nodup := List.Nodup.of_map _ hv
  have hc := Finset.sum_mul_sq_le_sq_mul_sq l.toFinset (fun _ => (1:ℝ)) (directed f)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    List.toFinset_card_of_nodup hl] at hc
  simp only [List.sum_toFinset _ hl, telescope f hw, sub_self,
    add_zero, squares f hw] at hc
  have hsum : ((l.map Prod.fst).map (cost w f)).sum ≤ total w f := by
    rw [← List.sum_toFinset _ he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => nonneg w f e)
  have hsq : (L:ℝ)^2 ≤ (shift l : ℝ)^2 := by
    simpa using pow_le_pow_left₀ (Nat.cast_nonneg L) hcast 2
  have ht : 0 ≤ total w f := Finset.sum_nonneg (fun e _ => nonneg w f e)
  have hp : 0 < (L:ℝ)^2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  exact hsq.trans (hc.trans ((mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hlen ht)))
end
end AntCycle
#print axioms AntCycle.winding_bound
