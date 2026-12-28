import TrialActual
open AntCycle
namespace AntAbe
abbrev Square (n : ℕ) := AntCycle.Site n false
variable {n : ℕ}
def emb (x : Square n) := proj (n+1) x.val

def adjacent (x y : Square n) :=
  ∃ d : Bool, y.val = x.val + dir d ∨ x.val = y.val + dir d

def crossing (w : Square n → Bool) (l : List (Square n)) : Prop :=
  ∃ x t, l = x :: t ∧ x.val.1 = 0 ∧ ((x::t).getLast (by simp)).val.1 = n ∧
    l.IsChain adjacent ∧ ∀ y ∈ l, w y = true

def disjointCrossings (η : ℝ) (n : ℕ) (w : Square n → Bool) :=
  ∃ paths : List (List (Square n)), η * n ≤ (paths.length:ℝ) ∧
    (∀ l ∈ paths, crossing w l) ∧ paths.flatten.Nodup

theorem coord (x : Square n) :
    ((emb x).1.val:ℤ) = x.val.1 ∧ ((emb x).2.val:ℤ) = x.val.2 := by
  have h (a : ℤ) (ha : 0 ≤ a) (hb : a ≤ n) : ((a:ZMod (n+1)).val:ℤ) = a := by
    have he : (a:ZMod (n+1)) = (a.toNat:ZMod (n+1)) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg ha]
    rw [he,ZMod.val_natCast_of_lt (by omega),Int.toNat_of_nonneg ha]
  obtain ⟨a,b,c,d⟩ := panel_spec x
  simp at b
  exact ⟨h _ a b,h _ c d⟩

theorem emb_inj (n : ℕ) : Function.Injective (@emb n) := by
  intro x y h
  apply Subtype.ext
  exact Prod.ext (by rw [← (coord x).1,h,(coord y).1]) (by rw [← (coord x).2,h,(coord y).2])

theorem flat_of_step {x y : Square n} {d : Bool} (h : y.val = x.val + dir d) :
    tip (emb x,d) = emb y ∧ ∀ b, flat ((emb x,d),b) := by
  have he : tip (emb x,d) = emb y := by unfold emb; rw [h,proj_dir]
  refine ⟨he,fun b => ?_⟩
  change (tip (emb x,d)).1.val = (emb x).1.val + (if d then 1 else 0) ∧
    (tip (emb x,d)).2.val = (emb x).2.val + (if d then 0 else 1)
  rw [he]
  have h₁ := (coord y).1
  have h₂ := (coord y).2
  have hx := coord x
  rw [h] at h₁ h₂
  cases d <;> simp only [dir,Bool.false_eq_true,if_true,if_false,Prod.fst_add,Prod.snd_add] at h₁ h₂ ⊢ <;> omega

def covered (l : List (Square n)) (e : E (n+1)) :=
  e.1 ∈ l.map emb ∧ tip e ∈ l.map emb

theorem edge {x y : Square n} {w : V (n+1) → Bool}
    (h : adjacent x y) (hx : w (emb x) = true) (hy : w (emb y) = true) :
    ∃ a : Arc (n+1), src a = emb x ∧ dst a = emb y ∧ opened w a.1 ∧ flat a := by
  obtain ⟨d,h|h⟩ := h
  · obtain ⟨e,hf⟩ := flat_of_step h
    exact ⟨((emb x,d),true),rfl,e,⟨hx,by rw [e]; exact hy⟩,hf true⟩
  · obtain ⟨e,hf⟩ := flat_of_step h
    exact ⟨((emb y,d),false),e,rfl,⟨hy,by rw [e]; exact hx⟩,hf false⟩
end AntAbe
#print axioms AntAbe.edge
