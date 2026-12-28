import TrialLocal
open Finset AntCycle Classical
noncomputable section
namespace AntTrial
variable {w v : World} {S T : Finset Plane} {R : ℕ}
def bary (S : Finset Plane) : ℝ := (∑ x ∈ S, (x.1:ℝ)) / S.card
def cen (R : ℕ) (w : World) : ℝ := if h : Small w R then bary h.choose else 0

theorem cen_eq (hs : Exact w S) (hl : S.card ≤ R) : cen R w = bary S := by
  have h : Small w R := ⟨S,hs,hl⟩
  rw [cen,dif_pos h,uniq h.choose_spec.1 hs]

theorem cen_local (h : ∀ x ∈ offsets R, x ≠ 0 → w x = v x) :
    cen R w = cen R v := by
  by_cases he : Small w R
  · obtain ⟨S,hs,hl⟩ := he
    rw [cen_eq hs hl,cen_eq (local_exact hs hl h) hl]
  · have he' := mt (local_small h).mpr he
    simp [cen,he,he']

theorem card_pos_exact (hs : Exact w S) : 0 < S.card :=
  card_pos.mpr ⟨0,(hs 0).mpr Reach.start⟩

theorem bary_bound (hs : Exact w S) : |bary S| ≤ (S.card:ℝ) := by
  have h : 0 < (S.card:ℝ) := by exact_mod_cast card_pos_exact hs
  rw [bary,abs_div,abs_of_pos h,div_le_iff₀ h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ S, (S.card:ℝ) := by
      apply sum_le_sum
      intro x hx
      have hb := bounded hs ((hs x).mp hx)
      unfold spanBox at hb
      have hh : |x.1| ≤ (S.card:ℤ) := by rw [← Int.natCast_natAbs]; omega
      exact_mod_cast hh
    _ = _ := by simp

def move (z : Plane) := Equiv.subRight z

theorem exact_view {z : Plane} (hn : Near 0 z) (h0 : w 0 = true) (hz : w z = true) :
    Exact (view w z) (S.map (move z).toEmbedding) ↔ Exact w S := by
  have he (x : Plane) : x ∈ S.map (move z).toEmbedding ↔ x+z ∈ S := by
    rw [mem_map_equiv]
    rfl
  constructor
  · intro h x
    have e := h (x-z)
    rw [he,reach_view hn h0 hz,sub_add_cancel] at e
    exact e
  · intro h x
    rw [he,reach_view hn h0 hz,h]

theorem small_view {z : Plane} (hn : Near 0 z) (h0 : w 0 = true) (hz : w z = true) :
    Small (view w z) R ↔ Small w R := by
  constructor
  · rintro ⟨T,ht,hl⟩
    let S := T.map (move z).symm.toEmbedding
    have e : S.map (move z).toEmbedding = T := by
      ext x
      simp [S]
    refine ⟨S,(exact_view hn h0 hz).mp (by rwa [e]),?_⟩
    simpa [S] using hl
  · rintro ⟨S,hs,hl⟩
    exact ⟨_,(exact_view hn h0 hz).mpr hs,by simpa using hl⟩

theorem cancel_view {z : Plane} (hn : Near 0 z) (h0 : w 0 = true) (hz : w z = true)
    (hs : Small w R) : (z.1:ℝ) + (cen R (view w z) - cen R w) = 0 := by
  obtain ⟨S,h,hl⟩ := hs
  rw [cen_eq h hl,cen_eq ((exact_view hn h0 hz).mpr h) (by simpa using hl)]
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos_exact h
  simp only [bary,card_map,sum_map]
  have e (x : Plane) : (((move z).toEmbedding x).1:ℝ) = (x.1:ℝ) - z.1 := by
    change ((x.1-z.1:ℤ):ℝ) = _
    rw [Int.cast_sub]
  simp only [e,sum_sub_distrib,sum_const,nsmul_eq_mul]
  field_simp
  ring
end AntTrial
#print axioms AntTrial.cancel_view
#print axioms AntTrial.bary_bound
