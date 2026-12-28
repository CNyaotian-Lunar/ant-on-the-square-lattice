import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace AntCycle

abbrev V (L : ℕ) := ZMod L × ZMod L
abbrev E (L : ℕ) := V L × Bool
abbrev Arc (L : ℕ) := E L × Bool
variable {L : ℕ}
def unitStep (d : Bool) : V L := if d then (1,0) else (0,1)
def tip (e : E L) : V L := e.1 + unitStep e.2
def src (a : Arc L) : V L := if a.2 then a.1.1 else tip a.1
def dst (a : Arc L) : V L := if a.2 then tip a.1 else a.1.1
def dx (a : Arc L) : ℤ := if a.1.2 then (if a.2 then 1 else -1) else 0
def shift (l : List (Arc L)) := (l.map dx).sum
def opened (w : V L → Bool) (e : E L) : Prop := w e.1 = true ∧ w (tip e) = true

def Walk (w : V L → Bool) (u : V L) : List (Arc L) → V L → Prop
  | [], v => u = v
  | a :: l, v => src a = u ∧ opened w a.1 ∧ Walk w (dst a) l v

variable {w : V L → Bool} {u v : V L} {l : List (Arc L)}

theorem join {a b : List (Arc L)} {z : V L}
    (h : Walk w u a z) (k : Walk w z b v) : Walk w u (a++b) v := by
  induction a generalizing u with
  | nil => change u = z at h; subst u; exact k
  | cons e a ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem cut {a b : List (Arc L)} (h : Walk w u (a++b) v) :
    ∃ z, Walk w u a z ∧ Walk w z b v := by
  induction a generalizing u with
  | nil => exact ⟨u,rfl,h⟩
  | cons e a ih =>
    obtain ⟨z,hz,hb⟩ := ih h.2.2
    exact ⟨z,⟨h.1,h.2.1,hz⟩,hb⟩

theorem repeat_map {α β : Type*} (f : α → β) (l : List α) (h : ¬ (l.map f).Nodup) :
    ∃ a b c x y, l = a ++ (x :: (b ++ (y :: c))) ∧ f x = f y := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons, not_and_or, not_not] at h
    rcases h with hx | ht
    · obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
      obtain ⟨b,c,rfl⟩ := List.append_of_mem hy
      exact ⟨[],b,c,x,y,rfl,he.symm⟩
    · obtain ⟨a,b,c,y,z,rfl,he⟩ := ih ht
      exact ⟨x::a,b,c,y,z,rfl,he⟩

def Winding (w : V L → Bool) := ∃ u l, Walk w u l u ∧ shift l ≠ 0

theorem shortest (h : Winding w) :
    ∃ u l, Walk w u l u ∧ shift l ≠ 0 ∧ (l.map src).Nodup ∧ (l.map Prod.fst).Nodup := by
  classical
  let P := fun n : ℕ => ∃ u l, Walk w u l u ∧ shift l ≠ 0 ∧ l.length = n
  have hex : ∃ n, P n := by
    obtain ⟨u,l,hl,hs⟩ := h
    exact ⟨_,u,l,hl,hs,rfl⟩
  obtain ⟨u,l,hl,hs,he⟩ := Nat.find_spec hex
  have zero : ∀ {v} {k : List (Arc L)}, Walk w v k v → k.length < l.length → shift k = 0 := by
    intro v k hk hlt
    by_contra hn
    exact Nat.find_min hex (he ▸ hlt) ⟨v,k,hk,hn,rfl⟩
  refine ⟨u,l,hl,hs,?_⟩
  have hv : (l.map src).Nodup := by
    by_contra hn
    obtain ⟨a,b,c,x,y,rfl,hxy⟩ := repeat_map src l hn
    obtain ⟨z,ha,hx⟩ := cut hl
    obtain ⟨t,hb,hy⟩ := cut hx.2.2
    have hz : t = z := hy.1.symm.trans (hxy.symm.trans hx.1)
    subst t
    have h1 : Walk w z (x::b) z := ⟨hx.1,hx.2.1,hb⟩
    have hz1 := zero h1 (by simp; omega)
    have hz2 := zero (join hy ha) (by simp; omega)
    simp [shift] at hz1 hz2 hs
    omega
  refine ⟨hv,?_⟩
  by_contra hn
  obtain ⟨a,b,c,x,y,rfl,hxy⟩ := repeat_map Prod.fst l hn
  obtain ⟨z,ha,hx⟩ := cut hl
  obtain ⟨t,hb,hy⟩ := cut hx.2.2
  have hne : src x ≠ src y := by
    intro heq
    simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at hv
    exact hv.2.1.1 (by simp [heq])
  have rev : src x = dst y ∧ src y = dst x ∧ dx x + dx y = 0 := by
    obtain ⟨e,i⟩ := x
    obtain ⟨f,j⟩ := y
    change e = f at hxy
    subst f
    cases i <;> cases j <;> simp [src,dst,dx] at hne ⊢ <;> split <;> simp
  have ht : t = dst x := hy.1.symm.trans rev.2.1
  have hz : dst y = z := rev.1.symm.trans hx.1
  rw [ht] at hb
  have hc := hy.2.2
  rw [hz] at hc
  have hz1 := zero hb (by simp; omega)
  have hz2 := zero (join hc ha) (by simp; omega)
  have heq := rev.2.2
  simp [shift] at hz1 hz2 hs
  omega

end AntCycle
#print axioms AntCycle.shortest
