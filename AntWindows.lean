import Std

-- Correlation

namespace Ant
-- Finite variation estimate. a i represents a_{i+1} in common units.
def total (a : Nat → Nat) : Nat → Nat
| 0 => 0
| n+1 => total a n + a n

def jumps (a : Nat → Nat) (i : Nat) : Nat :=
  let x := (i+1)*a i
  let y := (i+2)*a (i+1)
  (x-y)+(y-x)

theorem variation (a : Nat → Nat) (h : ∀ i, a (i+1) ≤ a i) (n : Nat) :
    total (jumps a) n + a 0 + (n+1)*a n ≤ 2 * total a (n+1) := by
  induction n with
  | zero => simp [total]; omega
  | succ n ih =>
    have m := Nat.mul_le_mul_left (n+1) (h n)
    conv => lhs; lhs; lhs; rw [total]
    conv => rhs; rhs; rw [total]
    unfold jumps at *
    simp only [Nat.succ_mul] at *
    omega

-- Signed weights, including negative contributions
def mass {α : Type} (xs : List α) (f : α → Int) : Int :=
  (xs.map f).sum

theorem marked {α : Type} (xs : List α) (weight : α → Int)
    (mark : α → Nat → Bool) (k : Nat) (positions : List Nat)
    (count : ∀ x ∈ xs, mass positions (fun i => if mark x i then 1 else 0) = k)
    (slice : Int)
    (uniform : ∀ i ∈ positions, mass xs (fun x => if mark x i then weight x else 0) = slice) :
    (k : Int) * mass xs weight = (positions.length : Int) * slice := by
  have swap : ∀ ys : List α,
      (∀ x ∈ ys, mass positions (fun i => if mark x i then 1 else 0) = k) →
      (k : Int) * mass ys weight =
        mass positions (fun i => mass ys (fun x => if mark x i then weight x else 0)) := by
    intro ys hy
    induction ys with
    | nil =>
      clear count uniform hy
      simp [mass]
      induction positions with
      | nil => rfl
      | cons i ps ih => simp only [List.map_cons, List.sum_cons, Int.zero_add]; exact ih
    | cons x ys ih =>
      have hx := hy x (by simp)
      have ht := ih (fun y h => hy y (by simp [h]))
      change (k : Int) * (weight x + mass ys weight) = _
      rw [Int.mul_add, ht, ← hx]
      clear hx hy count uniform ht ih
      induction positions with
      | nil => simp [mass]
      | cons i ps hi =>
        simp only [mass, List.map_cons, List.sum_cons, Int.add_mul] at *
        split <;> simp_all <;> omega
  rw [swap xs count]
  clear swap count
  induction positions with
  | nil => simp [mass]
  | cons i ps ih =>
    have hi := uniform i (by simp)
    have hp := ih (fun j hj => uniform j (by simp [hj]))
    simp only [mass, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, Int.add_mul, Int.one_mul] at *
    omega
#print axioms variation
#print axioms marked
end Ant
namespace Ant
inductive Direction where
  | east | west | north | south
  deriving DecidableEq, Repr
inductive Letter where
  | idle | add (d : Direction) | shift (d : Direction) | reset
  deriving DecidableEq, Repr
open Direction Letter
abbrev Point := Int × Int
def step : Direction → Point
  | east => (1,0)
  | west => (-1,0)
  | north => (0,1)
  | south => (0,-1)
def origin : Point := (0,0)
def seed : List Point := [origin,step east]
structure State where
  pts : List Point := seed
  v : Int := 1
  m : Nat := 0
  k : Nat := 0
  deriving Repr, DecidableEq

def action (s : State) : Letter → State
  | idle => { s with v := 8*s.v }
  | add d => { s with pts := s.pts.insert (step d), v := -s.v }
  | shift d =>
    let f := fun (x : Point) => (x.1+(step d).1,x.2+(step d).2)
    { s with pts := (s.pts.map f).insert origin }
  | reset =>
    let a : Int := if step east ∈ s.pts then 1 else 0
    let b : Int := if step west ∈ s.pts then 1 else 0
    { pts := seed, v := 2*s.v*(a-b), m := s.m+(s.pts.length-2), k := s.k+1 }

def evalWord (w : List Letter) : State := w.foldl action {}
def cyclic (w : List Letter) : State :=
  let i := w.idxOf reset + 1
  evalWord (w.drop i ++ w.take i)
def letters : List Letter := [idle,add east,add west,add north,add south,
  shift east,shift west,shift north,shift south,reset]
def words : Nat → List (List Letter)
  | 0 => [[]]
  | n+1 => (words n).flatMap (fun w => letters.map (fun x => x::w))
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n
def value (w : List Letter) : Rat :=
  if w.head? = some idle ∨ reset ∉ w then 0 else
  let s := cyclic w
  (s.v : Rat) * fac s.m * fac s.k / (8^w.length * fac (s.m+s.k+1))
def term (n : Nat) : Rat := (words n).foldl (fun a w => a + value w) 0
#eval (List.range 5).map (fun n => term (n+1))
set_option maxRecDepth 10000 in
theorem first : term 1 = 1/8 := by decide +kernel

-- Each additional idle multiplies the weight by 8. Adding east negates it.
def simple : List Bool → List Letter
  | [] => []
  | b::bs => (if b then idle else add east) :: simple bs

def amp : List Bool → Int
  | [] => 1
  | b::bs => (if b then 8 else -1)*amp bs

theorem simple_run (bs : List Bool) (v : Int) :
    (simple bs).foldl action {v := v} = {v := v * amp bs} := by
  induction bs generalizing v with
  | nil => simp [simple, amp]
  | cons b bs ih =>
    cases b
    · change (simple bs).foldl action {v := -v} = {v := v * (-1 * amp bs)}
      rw [ih, ← Int.mul_assoc, Int.mul_neg_one]
    · change (simple bs).foldl action {v := 8*v} = {v := v * (8 * amp bs)}
      rw [ih, ← Int.mul_assoc, Int.mul_comm 8 v]

theorem reset_family (bs : List Bool) :
    evalWord (simple bs ++ [reset]) = {v := 2*amp bs, k := 1} := by
  unfold evalWord
  rw [List.foldl_append, simple_run]
  simp [action, seed, origin, step]
#print axioms first
#print axioms reset_family
end Ant
namespace Ant
open Letter
def binary : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (binary n).map (true :: ·) ++ (binary n).map (false :: ·)

def magnitude (bs : List Bool) : Nat := (evalWord (simple bs ++ [reset])).v.natAbs

theorem mag (bs : List Bool) : magnitude bs = 2 * (amp bs).natAbs := by
  simp [magnitude, reset_family, Int.natAbs_mul]

theorem sum_cat (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem absolute_mass (n : Nat) :
    ((binary n).map magnitude).sum = 2 * 9^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (xs : List (List Bool)) :
        ((xs.map (true :: ·) ++ xs.map (false :: ·)).map magnitude).sum =
        9 * (xs.map magnitude).sum := by
      induction xs with
      | nil => rfl
      | cons b bs hb =>
        simp only [List.map_append, sum_cat, List.map_cons,
          List.sum_cons, mag, amp, Int.natAbs_mul] at *
        change 2 * (8 * (amp b).natAbs) + _ + (2 * (1 * (amp b).natAbs) + _) = _
        omega
    rw [binary, h, ih, Nat.pow_succ]
    simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem absolute_lower (n : Nat) :
    2*8^n ≤ ((binary n).map magnitude).sum := by
  rw [absolute_mass]
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide) n)

#print axioms absolute_mass
#print axioms absolute_lower
end Ant
namespace Ant
open Letter Direction
def embed (bs : List Bool) := reset :: simple bs

theorem unique_code {a b : List Bool} (h : embed a = embed b) : a = b := by
  unfold embed at h
  have hh := (List.cons.inj h).2
  clear h
  induction a generalizing b with
  | nil => cases b <;> simp_all [simple]
  | cons x xs ih =>
    cases b with
    | nil => simp [simple] at hh
    | cons y ys =>
      cases x <;> cases y <;> simp [simple] at hh <;> rw [ih hh]

theorem run (bs : List Bool) : cyclic (embed bs) = {v := 2*amp bs, k := 1} := by
  change evalWord (simple bs ++ [reset]) = _
  exact reset_family bs

theorem size (bs : List Bool) : (embed bs).length = bs.length + 1 := by
  suffices (simple bs).length = bs.length by simp [embed,this]
  induction bs <;> simp_all [simple]

def signed (bs : List Bool) : Int := (cyclic (embed bs)).v

theorem catInt (a b : List Int) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

theorem signed_mass (n : Nat) :
    ((binary n).map signed).sum = 2 * (7 : Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (xs : List (List Bool)) :
        ((xs.map (true :: ·) ++ xs.map (false :: ·)).map signed).sum =
        7 * (xs.map signed).sum := by
      induction xs with
      | nil => rfl
      | cons b bs hb =>
        simp only [List.map_append, catInt, List.map_cons,
          List.sum_cons, signed, run, amp, if_true, Bool.false_eq_true, if_false] at *
        omega
    rw [binary, h, ih, Int.pow_succ]
    simp only [Int.mul_comm, Int.mul_left_comm]

#print axioms unique_code
#print axioms run
#print axioms size
#print axioms signed_mass
end Ant
namespace Ant
open Letter Direction
theorem distinctMap {α β : Type} (f : α → β) (h : ∀ {x y}, f x = f y → x = y)
    (xs : List α) (hd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro he
    obtain ⟨z,hz,hf⟩ := List.mem_map.mp he
    exact hx ((h hf) ▸ hz)

theorem binary_distinct (n : Nat) : (binary n).Nodup := by
  induction n with
  | zero => simp [binary]
  | succ n ih =>
    rw [binary, List.nodup_append]
    refine ⟨distinctMap _ (fun h => (List.cons.inj h).2) _ ih,
      distinctMap _ (fun h => (List.cons.inj h).2) _ ih, ?_⟩
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    simp

theorem included (n : Nat) :
    ((binary n).map embed).Nodup ∧
    ∀ w ∈ (binary n).map embed, w ∈ words (n+1) ∧ w.head? ≠ some idle ∧ reset ∈ w := by
  refine ⟨distinctMap embed unique_code _ (binary_distinct n), ?_⟩
  intro w hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
  refine ⟨?_, by simp [embed], by simp [embed]⟩
  have hh : simple a ∈ words n := by
    clear hw
    induction n generalizing a with
    | zero => simp [binary] at ha; subst a; simp [simple,words]
    | succ n ih =>
      rw [binary, List.mem_append] at ha
      rw [words, List.mem_flatMap]
      rcases ha with h|h <;> obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      · exact ⟨simple b, ih b hb, List.mem_map.mpr ⟨idle, by decide, rfl⟩⟩
      · exact ⟨simple b, ih b hb, List.mem_map.mpr ⟨add east, by decide, rfl⟩⟩
  rw [words, List.mem_flatMap]
  exact ⟨simple a,hh,List.mem_map.mpr ⟨reset,by decide,rfl⟩⟩
#print axioms included
end Ant
namespace Ant
open Letter
def norm (x : Rat) := if x < 0 then -x else x
def cost (w : List Letter) := norm (value w)
def layer (n : Nat) := ((words n).map cost).sum

theorem cost_pos (w : List Letter) : 0 ≤ cost w := by
  unfold cost norm
  split <;> grind

theorem posSum (xs : List (List Letter)) : 0 ≤ (xs.map cost).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih => exact Rat.add_nonneg (cost_pos x) ih

theorem eqSum {xs ys : List (List Letter)} (h : xs.Perm ys) :
    (xs.map cost).sum = (ys.map cost).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons, ih]
  | swap => simp only [List.map_cons,List.sum_cons]; grind
  | trans _ _ a b => exact a.trans b

theorem subSum (xs ys : List (List Letter)) (hd : xs.Nodup)
    (hs : ∀ w ∈ xs, w ∈ ys) : (xs.map cost).sum ≤ (ys.map cost).sum := by
  induction xs generalizing ys with
  | nil => exact posSum ys
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hd
    have h := hs x (by simp)
    rw [eqSum (List.perm_cons_erase h), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    apply Rat.add_le_add_left.mpr
    apply ih _ ht
    intro w hw
    have he : w ≠ x := by intro e; subst w; contradiction
    exact (List.mem_erase_of_ne he).mpr (hs w (by simp [hw]))

theorem fixed_cost (bs : List Bool) :
    cost (embed bs) = (magnitude bs : Rat) * ((8:Rat)^(bs.length+1)*2)⁻¹ := by
  unfold cost value
  rw [if_neg (by simp [embed]), run, size]
  change norm (((↑(2*amp bs) : Rat)*1*1)/(8^(bs.length+1)*2)) = _
  rw [Rat.mul_one,Rat.mul_one,Rat.div_def]
  unfold magnitude
  rw [reset_family]
  change _ = (((2 * amp bs).natAbs : Nat) : Rat) * _
  generalize 2 * amp bs = z
  have hc : 0 < ((8:Rat)^(bs.length+1)*2)⁻¹ :=
    Rat.inv_pos.mpr (Rat.mul_pos (Rat.pow_pos (by decide)) (by decide))
  unfold norm
  by_cases hz : 0 ≤ z
  · have e := Int.natAbs_of_nonneg hz
    rw [← e, Rat.intCast_natCast]
    have : 0 ≤ (z.natAbs : Rat) * ((8:Rat)^(bs.length+1)*2)⁻¹ :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hc)
    simp only [Int.natAbs_natCast]
    split <;> grind
  · have e : z = -(z.natAbs : Int) := by omega
    rw [e, Rat.intCast_neg, Rat.intCast_natCast,Rat.neg_mul]
    have : 0 ≤ (z.natAbs : Rat) * ((8:Rat)^(bs.length+1)*2)⁻¹ :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hc)
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    split <;> grind
theorem binary_len (n : Nat) (bs : List Bool) (h : bs ∈ binary n) : bs.length = n := by
  induction n generalizing bs with
  | zero => simp [binary] at h; subst bs; rfl
  | succ n ih =>
    rw [binary,List.mem_append] at h
    rcases h with h|h <;> obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h <;> simp [ih a ha]

theorem subtotal (n : Nat) :
    (((binary n).map embed).map cost).sum =
    ((2 * 9^n : Nat) : Rat) * ((8:Rat)^(n+1)*2)⁻¹ := by
  rw [← absolute_mass n]
  have aux (xs : List (List Bool)) (h : ∀ b ∈ xs, b.length = n) :
      ((xs.map embed).map cost).sum =
      ((xs.map magnitude).sum : Rat) * ((8:Rat)^(n+1)*2)⁻¹ := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.map_cons,List.sum_cons,fixed_cost,h b (by simp),
        ih (fun a ha => h a (by simp [ha])), Rat.natCast_add, Rat.add_mul]
  exact aux _ (binary_len n)

theorem layer_lower (n : Nat) : (1:Rat)/8 ≤ layer (n+1) := by
  obtain ⟨hd,hs⟩ := included n
  apply Rat.le_trans _ (subSum _ _ hd (fun w hw => (hs w hw).1))
  rw [subtotal]
  have h : 0 < (8:Rat)^(n+1)*2 := Rat.mul_pos (Rat.pow_pos (by decide)) (by decide)
  have eq : (1:Rat)/8 * (8^(n+1)*2) = ((2 * 8^n : Nat) : Rat) := by
    rw [Rat.natCast_mul,Rat.natCast_pow, Rat.pow_succ]
    change (1:Rat)/8 * (8^n * 8 * 2) = 2 * 8^n
    grind
  have l : (1:Rat)/8 * (8^(n+1)*2) ≤ ((2 * 9^n : Nat) : Rat) := by
    rw [eq, Rat.natCast_le_natCast]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have hh := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt (Rat.inv_pos.mpr h))
  rw [← Rat.div_def, Rat.mul_div_cancel (by grind)] at hh
  exact hh

def absPartial : Nat → Rat
  | 0 => 0
  | n+1 => absPartial n + layer (n+1)

theorem linear_lower (n : Nat) : (n:Rat) * (1/8) ≤ absPartial n := by
  induction n with
  | zero => simp [absPartial]; exact Rat.le_refl
  | succ n ih =>
    rw [absPartial, Rat.natCast_add,Rat.add_mul]
    have h := layer_lower n
    change (n:Rat)*(1/8) + 1*(1/8) ≤ _
    grind
#print axioms fixed_cost
#print axioms subtotal
#print axioms layer_lower
#print axioms linear_lower
theorem unbounded (q : Rat) : ∃ n, q < absPartial n := by
  let m := q.num.natAbs
  have base : q * (q.den : Rat) = (q.num : Rat) := by
    have e := Rat.num_divInt_den q
    rw [Rat.divInt_eq_div,Rat.intCast_natCast] at e
    have hd := Rat.natCast_pos.mpr q.den_pos
    calc
      _ = ((q.num : Rat) / (q.den : Rat)) * (q.den : Rat) := congrArg (fun x => x * (q.den : Rat)) e.symm
      _ = _ := Rat.div_mul_cancel (by grind)
  have upper : q ≤ (m : Rat) := by
    have l : q.num ≤ (m : Int) := by unfold m; omega
    have u := Rat.intCast_le_intCast.mpr l
    rw [Rat.intCast_natCast] at u
    have h : (1 : Rat) ≤ (q.den : Rat) := Rat.natCast_le_natCast.mpr q.den_pos
    have hn : 0 ≤ (m : Rat) := Rat.natCast_nonneg
    rcases (Rat.le_total : q ≤ 0 ∨ 0 ≤ q) with hq|hq
    · exact Rat.le_trans hq hn
    · have h' := Rat.mul_le_mul_of_nonneg_left h hq
      rw [Rat.mul_one,base] at h'
      exact Rat.le_trans h' u
  refine ⟨(m+1)*8, ?_⟩
  have hh := linear_lower ((m+1)*8)
  rw [Rat.natCast_mul, Rat.natCast_add] at hh
  change ((m : Rat) + 1)*8*(1/8) ≤ _ at hh
  rw [Rat.mul_assoc, show (8:Rat)*(1/8) = 1 by decide +kernel, Rat.mul_one] at hh
  grind
#print axioms unbounded
end Ant
namespace Ant
open Letter
def combine (s t : State) : State :=
  {pts := t.pts, v := s.v*t.v, m := s.m+t.m, k := s.k+t.k}
theorem actComb (s t : State) (c : Letter) :
    action (combine s t) c = combine s (action t c) := by
  cases c <;> simp [action,combine,Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Nat.add_assoc]
theorem foldComb (s t : State) (w : List Letter) :
    w.foldl action (combine s t) = combine s (w.foldl action t) := by
  induction w generalizing t with
  | nil => rfl
  | cons c w ih => simp only [List.foldl_cons, actComb, ih]
theorem afterReset (x : List Letter) : (evalWord (x++[reset])).pts = seed := by
  simp [evalWord,List.foldl_append,action]
theorem splitReset (x y : List Letter) :
    evalWord ((x++[reset])++y) = combine (evalWord (x++[reset])) (evalWord y) := by
  have h : combine (evalWord (x++[reset])) {} = evalWord (x++[reset]) := by
    simp [combine, ← afterReset x]
  unfold evalWord at *
  rw [List.foldl_append, ← foldComb, h]
theorem firstCut (x y : List Letter) (h : reset ∉ x) :
    cyclic (x++reset::y) = evalWord (y++x++[reset]) := by
  have hi : (x++reset::y).idxOf reset = x.length := by
    induction x with
    | nil => simp
    | cons a x ih =>
      simp at h
      simp [List.idxOf_cons,show (a == reset) = false by simpa using Ne.symm h.1,ih h.2]
  unfold cyclic
  rw [hi]
  have hh : x++reset::y = (x++[reset])++y := by simp
  rw [hh,show x.length+1=(x++[reset]).length by simp]
  dsimp only
  rw [List.take_left,List.drop_left,List.append_assoc]
theorem decompose (x : List Letter) (hx : reset ∈ x) :
    ∃ a b : List Letter, x = a++reset::b ∧ reset ∉ a := by
  induction x with
  | nil => simp at hx
  | cons t ts ih =>
    by_cases h : t = reset
    · exact ⟨[],ts,by simp [h]⟩
    obtain ⟨a,b,e,f⟩ := ih (by simpa [Ne.symm h] using hx)
    exact ⟨t::a,b,by simp [e,Ne.symm h,f]⟩
theorem anyCut (x y : List Letter) :
    cyclic (x++reset::y) = evalWord (y++x++[reset]) := by
  by_cases h : reset ∈ x
  · obtain ⟨a,b,rfl,ha⟩ := decompose x h
    rw [show (a++reset::b)++reset::y = a++reset::(b++reset::y) by simp,
      firstCut _ _ ha,
      show (b++reset::y)++a++[reset] = (b++[reset])++(y++a++[reset]) by simp,
      show y++(a++reset::b)++[reset] = (y++a++[reset])++(b++[reset]) by simp,
      splitReset,splitReset]
    simp only [combine, afterReset, Int.mul_comm, Nat.add_comm]
  exact firstCut x y h
#print axioms anyCut
theorem rotateAt (x y : List Letter) (h : reset ∈ x++y) :
    cyclic (x++y) = cyclic (y++x) := by
  simp only [List.mem_append] at h
  rcases h with hx|hy
  · obtain ⟨a,b,rfl,_⟩ := decompose x hx
    rw [show (a++reset::b)++y = a++reset::(b++y) by simp,
        show y++(a++reset::b) = (y++a)++reset::b by simp, anyCut,anyCut]
    simp
  · obtain ⟨a,b,rfl,_⟩ := decompose y hy
    rw [show (a++reset::b)++x = a++reset::(b++x) by simp,
        show x++(a++reset::b) = (x++a)++reset::b by simp, anyCut,anyCut]
    simp
#print axioms rotateAt
theorem exhaustive (n : Nat) (w : List Letter) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons t w =>
      have ht : t ∈ letters := by
        cases t with
        | add d | shift d => cases d <;> decide
        | _ => decide
      simp [words,ih]
      constructor
      · rintro ⟨a,h,_,_,_,rfl⟩
        exact h
      · exact fun h => ⟨w,h,t,ht,rfl,rfl⟩
theorem distinctWords (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    generalize words n = xs at *
    induction xs with
    | nil => simp
    | cons x xs hi =>
      rw [List.nodup_cons] at ih
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨distinctMap _ (by simp) _ (by decide), hi ih.2, ?_⟩
      intro a ha b hb he
      simp only [List.mem_flatMap,List.mem_map] at ha hb
      obtain ⟨u,_,rfl⟩ := ha
      obtain ⟨v,hv,t,_,rfl⟩ := hb
      cases he
      exact ih.1 hv
#print axioms exhaustive
#print axioms distinctWords
end Ant
namespace Ant
open Letter
abbrev Word := List Letter
def turn : Word → Word
| [] => []
| a::w => w++[a]
theorem turns (n : Nat) : ((words n).map turn).Perm (words n) := by

  have inv (w : Word) : (turn (turn w).reverse).reverse = w := by
    cases w <;> simp [turn]
  have l (w : Word) : (turn w).length = w.length := by cases w <;> simp [turn]
  have inj {x y : Word} (h : turn x = turn y) : x = y := by
    simpa only [inv] using congrArg (fun w : Word => (turn w.reverse).reverse) h
  rw [List.perm_iff_count]
  intro w
  have m : w ∈ (words n).map turn ↔ w ∈ words n := by
    simp only [List.mem_map,exhaustive]
    constructor
    · rintro ⟨x,h,rfl⟩
      exact (l x).trans h
    · intro h
      refine ⟨(turn w.reverse).reverse,by simp [l,h],?_⟩
      simpa using congrArg List.reverse (inv w.reverse)
  rw [(distinctMap turn inj _ (distinctWords n)).count, (distinctWords n).count]
  simp only [m]
theorem permMass {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → Int) :
    mass xs f = mass ys f := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [mass] at *; omega
  | swap => simp [mass]; omega
  | trans _ _ ih jh => exact ih.trans jh
def pointed (f : Word → Int) (i : Nat) (w : Word) : Int :=
  if w[i]? = some reset then f w else 0
theorem slices (f : Word → Int) (hf : ∀ w, reset ∈ w → f (turn w) = f w)
    (n i : Nat) (hi : i < n) :
    mass (words n) (pointed f i) = mass (words n) (pointed f 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih (by omega), ← permMass (turns n) (pointed f i)]
    unfold mass
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro w hw
    rw [exhaustive] at hw
    cases w with
    | nil => simp at hw; omega
    | cons a w =>
      simp only [List.length_cons] at hw
      have lt : i < w.length := by omega
      simp only [pointed,Function.comp_apply,List.getElem?_cons_succ,turn,
        List.getElem?_append_left lt]
      split
      · rename_i h
        have hm : reset ∈ w := List.mem_of_getElem? h
        exact (hf (a::w) (by simp [hm])).symm
      · rfl
def fixed (n k : Nat) := (words n).filter (fun w => w.count reset == k)
theorem countMarks (w : Word) :
    mass (List.range w.length) (fun i => if w[i]? = some reset then 1 else 0) =
      (w.count reset : Int) := by
  induction w with
  | nil => simp [mass]
  | cons a w ih =>
    simp only [List.length_cons,List.range_succ_eq_map,List.count_cons,mass,List.map_cons,
      List.map_map,Function.comp_def,List.getElem?_cons_succ,List.sum_cons] at *
    by_cases h : a = reset <;> simp [h,ih] <;> omega
theorem reduceFixed (n k : Nat) (f : Word → Int) :
    mass (fixed n k) f =
    mass (words n) (fun w => if w.count reset = k then f w else 0) := by
  unfold fixed mass
  generalize words n = xs
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases h : x.count reset = k <;> simp [h,ih]
#print axioms slices
theorem cyclicMark (n k i : Nat) (hi : i < n) (g : State → Int) :
    (k : Int) * mass (fixed n k) (fun w => g (cyclic w)) =
    (n : Int) * mass (fixed n k) (pointed (fun w => g (cyclic w)) i) := by
  let f := fun w : Word => if w.count reset = k then g (cyclic w) else 0
  have hf : ∀ w, reset ∈ w → f (turn w) = f w := by
    intro w hw
    cases w with
    | nil => rfl
    | cons a w =>
      have hr := rotateAt [a] w hw
      have hc : (w++[a]).count reset = (a::w).count reset := by
        simp [List.count_cons,List.count_append]
      simp only [f,turn,hc,← hr]
      rfl
  have ms (j : Nat) :
      mass (fixed n k) (pointed (fun w => g (cyclic w)) j) =
      mass (words n) (pointed f j) := by
    rw [reduceFixed]
    apply congrArg (mass (words n))
    funext w
    unfold pointed f
    by_cases h : w.count reset = k <;> simp [h]
  have hm := marked (fixed n k) (fun w => g (cyclic w))
    (fun w j => decide (w[j]? = some reset)) k (List.range n)
  have ct : ∀ w ∈ fixed n k, mass (List.range n)
      (fun j => if decide (w[j]? = some reset) then 1 else 0) = (k : Int) := by
    intro w hw
    simp [fixed,exhaustive] at hw
    simpa [hw.1,hw.2] using countMarks w
  have hu : ∀ j ∈ List.range n, mass (fixed n k)
      (fun w => if decide (w[j]? = some reset) then g (cyclic w) else 0) =
      mass (fixed n k) (pointed (fun w => g (cyclic w)) i) := by
    intro j hj
    simp only [decide_eq_true_eq]
    change mass (fixed n k) (pointed (fun w => g (cyclic w)) j) = _
    rw [ms,ms,slices f hf n j (List.mem_range.mp hj),slices f hf n i hi]
  simpa using hm ct _ hu
#print axioms cyclicMark
end Ant
namespace Ant
open Letter
def raw (w : Word) : Rat :=
  if reset ∉ w then 0 else
  let s := cyclic w
  (s.v : Rat) * fac s.m * fac s.k / (8^w.length * fac (s.m+s.k+1))
def whole (n : Nat) : Rat := ((words n).map raw).sum
theorem idleRaw (w : Word) : raw (idle::w) = raw w := by
  by_cases h : reset ∈ w
  · obtain ⟨a,b,rfl,_⟩ := decompose w h
    have e : cyclic (idle::(a++reset::b)) = combine {v:=8} (cyclic (a++reset::b)) := by
      rw [← List.cons_append,anyCut,anyCut]
      have eq : b++(idle::a)++[reset] = b++(idle::(a++[reset])) := by simp
      rw [eq, List.append_assoc]
      unfold evalWord
      rw [List.foldl_append,List.foldl_append,List.foldl_cons]
      have c (s : State) : action s idle = combine {v:=8} s := by
        simp [action,combine]
      rw [c,foldComb]
    simp only [raw,e,combine,List.length_cons,Rat.intCast_mul,Rat.pow_succ]
    simp only [List.mem_cons,List.mem_append, or_true,true_or,not_true_eq_false,ite_false]
    rw [Rat.div_def,Rat.div_def,Rat.inv_mul_rev,Rat.inv_mul_rev,Rat.inv_mul_rev]
    grind
  · simp [raw,h]
theorem rawValue (w : Word) :
    raw w = value w + (if w.head? = some idle then raw w else 0) := by
  by_cases h : w.head? = some idle <;> simp [value,raw,h,Rat.zero_add,Rat.add_zero]
theorem plusSum (xs : List Word) (f g : Word → Rat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; grind
theorem idleMass (xs : List Word) :
    ((xs.flatMap (fun w => letters.map (fun x => x::w))).map
      (fun w => if w.head? = some idle then raw w else 0)).sum = (xs.map raw).sum := by
  induction xs with
  | nil => simp
  | cons w xs ih =>
    rw [List.flatMap_cons,List.map_append]
    simp [letters,idleRaw,Rat.zero_add] at *
    exact congrArg (raw w + ·) ih
theorem evalSum (xs : List Word) (a : Rat) :
    xs.foldl (fun b w => b + value w) a = a + (xs.map value).sum := by
  induction xs generalizing a with
  | nil => simp [Rat.add_zero]
  | cons x xs ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,Rat.add_assoc]
theorem diff (n : Nat) : whole (n+1) = term (n+1) + whole n := by
  unfold whole term
  rw [evalSum,Rat.zero_add]
  conv => lhs; arg 1; arg 1; rw [funext rawValue]
  rw [plusSum,words,idleMass]
def signedPartial : Nat → Rat
| 0 => 0
| n+1 => signedPartial n + term (n+1)
theorem telescopes (n : Nat) : signedPartial n = whole n := by
  induction n with
  | zero => simp [signedPartial,whole,words,raw,Rat.add_zero]
  | succ n ih => rw [signedPartial,ih,diff,Rat.add_comm]
#print axioms telescopes
end Ant
namespace Ant
open Letter Direction
def valid (xs : List Point) := xs.Nodup ∧ origin ∈ xs ∧ 2 ≤ xs.length
theorem seedValid : valid seed := by unfold valid; decide
theorem insertValid (xs : List Point) (x : Point) (hd : xs.Nodup)
    (ho : origin ∈ xs ∨ origin = x) (hl : 2 ≤ xs.length) :
    valid (xs.insert x) := by
  unfold valid
  by_cases h : x ∈ xs
  · rw [List.insert_of_mem h]
    exact ⟨hd,ho.elim id (fun e => e.symm ▸ h),hl⟩
  · rw [List.insert_of_not_mem h]
    rw [List.nodup_cons,List.mem_cons,List.length_cons]
    exact ⟨⟨h,hd⟩,ho.symm,by omega⟩
theorem preserved (s : State) (hs : valid s.pts) (c : Letter) : valid (action s c).pts := by
  cases c with
  | idle => exact hs
  | reset => exact seedValid
  | add d => exact insertValid _ _ hs.1 (.inl hs.2.1) hs.2.2
  | shift d =>
    apply insertValid
    · apply distinctMap _ _ _ hs.1
      intro x y h
      simp at h
      exact Prod.ext h.1 h.2
    · exact .inr rfl
    · simpa using hs.2.2
theorem stateFacts (w : Word) (s : State) (hs : valid s.pts) :
    valid (w.foldl action s).pts ∧ (w.foldl action s).k = s.k + w.count reset := by
  induction w generalizing s with
  | nil => simp [hs]
  | cons a w ih =>
    rw [List.foldl_cons,List.count_cons]
    obtain ⟨h,e⟩ := ih _ (preserved s hs a)
    refine ⟨h,?_⟩
    rw [e]
    cases a <;> simp [action,Nat.add_comm,Nat.add_left_comm]
theorem cyclicFacts (w : Word) :
    valid (cyclic w).pts ∧ (cyclic w).k = w.count reset := by
  let i := w.idxOf reset + 1
  have h := stateFacts (w.drop i ++ w.take i) {} seedValid
  have eq : (w.drop i ++ w.take i).count reset = w.count reset := by
    rw [List.count_append,Nat.add_comm,← List.count_append,List.take_append_drop]
  rw [eq] at h
  exact ⟨h.1,h.2.trans (Nat.zero_add _)⟩
def moment (p : Rat) (xs : List Point) := p ^ xs.length
theorem resetIdentity (p : Rat) (s : State) (hs : valid s.pts) :
    -2 * (s.v : Rat) * (moment p (s.pts.insert (step west)) -
      moment p (s.pts.insert (step east))) =
    ((action s reset).v : Rat) * (1-p) * p^(s.pts.length-2) * p^2 := by
  have e : p^s.pts.length = p^(s.pts.length-2) * p^2 := by
    conv => lhs; rw [← Nat.sub_add_cancel hs.2.2,Rat.pow_succ,Rat.pow_succ]
    grind
  by_cases a : step east ∈ s.pts <;> by_cases b : step west ∈ s.pts <;>
    simp [moment,action,a,b,Rat.intCast_mul,
      Rat.pow_succ,e] <;> grind
#print axioms cyclicFacts
#print axioms resetIdentity
abbrev Env := Point → Bool
def lit (ω : Env) (xs : List Point) := xs.all ω
def tr (ω : Env) (d : Direction) : Env :=
  fun x => ω (x.1+(step d).1,x.2+(step d).2)
def move (ω : Env) (d : Direction) : Env :=
  if ω origin && ω (step d) then tr ω d else ω
def obs (s : State) (ω : Env) : Int := if lit ω s.pts then s.v else 0
theorem insLit (ω : Env) (xs : List Point) (x : Point) :
    lit ω (xs.insert x) = (ω x && lit ω xs) := by
  by_cases h : x ∈ xs
  · rw [List.insert_of_mem h]
    by_cases t : lit ω xs = true
    · have q := List.all_eq_true.mp t x h
      simp [q,t]
    · simp [t]
  · rw [List.insert_of_not_mem h]
    rfl
theorem oneDirection (s : State) (hs : valid s.pts) (ω : Env) (d : Direction) :
    obs s (move ω d) = obs s ω + obs (action s (add d)) ω +
      obs (action s (shift d)) ω := by
  have sh : lit ω (action s (shift d)).pts = (ω origin && lit (tr ω d) s.pts) := by
    simp only [action,insLit]
    simp only [lit,List.all_map]
    rfl
  have z : lit ω s.pts = true → ω origin = true :=
    fun h => List.all_eq_true.mp h origin hs.2.1
  have v : lit (tr ω d) s.pts = true → ω (step d) = true := by
    intro h
    have q := List.all_eq_true.mp h origin hs.2.1
    simpa [tr,origin] using q
  unfold obs
  rw [sh]
  simp only [action,insLit,move]
  split <;> grind
#print axioms oneDirection
def ordinary := letters.take 9
def walk8 (f : Env → Int) (ω : Env) :=
  4*f ω + f (move ω east) + f (move ω west) + f (move ω north) + f (move ω south)
theorem stepExpansion (s : State) (hs : valid s.pts) (ω : Env) :
    walk8 (obs s) ω = mass ordinary (fun a => obs (action s a) ω) := by
  have it : obs (action s idle) ω = 8 * obs s ω := by
    simp only [obs,action]; split <;> omega
  unfold walk8
  rw [oneDirection s hs ω east,oneDirection s hs ω west,
    oneDirection s hs ω north,oneDirection s hs ω south]
  change _ = mass [idle,add east,add west,add north,add south,
    shift east,shift west,shift north,shift south] _
  simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,it]
  omega
#print axioms stepExpansion
end Ant
namespace Ant
open Letter Direction
def trajectories : Nat → List Word
| 0 => [[]]
| n+1 => (trajectories n).flatMap (fun w => ordinary.map (fun a => w ++ [a]))
def walkN (f : Env → Int) : Nat → Env → Int
| 0 => f
| n+1 => walk8 (walkN f n)
theorem iterate (s : State) (hs : valid s.pts) (n : Nat) :
    walkN (obs s) n = fun ω =>
      mass (trajectories n) (fun w => obs (w.foldl action s) ω) := by
  induction n with
  | zero => funext ω; simp [walkN,mass,trajectories]
  | succ n ih =>
    rw [walkN,ih,trajectories]
    funext ω
    generalize trajectories n = xs
    induction xs with
    | nil => simp [walk8,mass]
    | cons w xs hx =>
      have hw := stepExpansion (w.foldl action s) (stateFacts w s hs).1 ω
      simp only [walk8,mass,List.flatMap_cons,List.map_append,catInt,List.map_map,
        Function.comp_def,List.foldl_append,List.foldl_cons,List.foldl_nil,
        List.map_cons,List.sum_cons] at hx hw ⊢
      omega
theorem allOrdinary (n : Nat) (w : Word) :
    w ∈ trajectories n ↔ w.length = n ∧ reset ∉ w := by
  induction n generalizing w with
  | zero => simp [trajectories]; intro h; simp [h]
  | succ n ih =>
    rw [trajectories,List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      have ne : reset ≠ a := by intro e; subst a; revert ha; decide
      obtain ⟨hl,hn⟩ := (ih x).mp hx
      simp [hl,hn,ne]
    · rintro ⟨hl,hn⟩
      cases h : w.reverse with
      | nil => simp at h; simp [h] at hl
      | cons a x =>
        have e : w = x.reverse ++ [a] := by simpa using congrArg List.reverse h
        rw [e] at hl hn ⊢
        simp at hl hn
        have ha : a ∈ ordinary := by
          have t := hn.2
          cases a with
          | reset => contradiction
          | add d | shift d => cases d <;> decide
          | idle => decide
        exact ⟨x.reverse,(ih _).mpr (by simp [hl,hn.1]),List.mem_map.mpr ⟨a,ha,rfl⟩⟩
#print axioms iterate
#print axioms allOrdinary
end Ant
namespace Ant
def put (ω : Env) (x : Point) (b : Bool) : Env := fun y => if y = x then b else ω y
def avg (p : Rat) : List Point → (Env → Int) → Rat
| [], f => (f (fun _ => false) : Rat)
| x::xs, f => p * avg p xs (fun ω => f (put ω x true)) +
    (1-p) * avg p xs (fun ω => f (put ω x false))
def mono (s : List Point) (v : Int) (ω : Env) : Int := if lit ω s then v else 0
theorem monoPut (s : List Point) (v : Int) (x : Point) (b : Bool) (ω : Env)
    (hd : s.Nodup) :
    mono s v (put ω x b) = mono (s.erase x) (if x ∈ s ∧ b = false then 0 else v) ω := by
  have h : lit (put ω x b) s = true ↔ (x ∈ s → b = true) ∧ lit ω (s.erase x) = true := by
    simp only [lit,List.all_eq_true,put]
    constructor
    · intro t
      constructor
      · intro hx; simpa using t x hx
      · intro y hy
        have ne : y ≠ x := by intro e; subst y; exact hd.not_mem_erase hy
        simpa [ne] using t y (List.mem_of_mem_erase hy)
    · rintro ⟨t,u⟩ y hy
      by_cases e : y = x
      · subst y; simp [t hy]
      · simp [e,u y ((List.mem_erase_of_ne e).mpr hy)]
  unfold mono
  simp only [h]
  grind
theorem productLaw (p : Rat) (xs s : List Point) (hd : s.Nodup)
    (hs : ∀ y ∈ s, y ∈ xs) (v : Int) :
    avg p xs (mono s v) = (v : Rat) * moment p s := by
  induction xs generalizing s v with
  | nil =>
    have e : s = [] := List.eq_nil_iff_forall_not_mem.mpr (fun y h => List.not_mem_nil (hs y h))
    subst s
    simp [avg,mono,lit,moment,Rat.mul_one]
  | cons x xs ih =>
    have t : ∀ y ∈ s.erase x, y ∈ xs := by
      intro y hy
      have m := List.mem_cons.mp (hs y (List.mem_of_mem_erase hy))
      exact m.resolve_left (by intro e; subst y; exact hd.not_mem_erase hy)
    have a (b : Bool) : (fun ω => mono s v (put ω x b)) =
        mono (s.erase x) (if x ∈ s ∧ b = false then 0 else v) :=
      funext (fun ω => monoPut s v x b ω hd)
    rw [avg,a,a,ih _ (hd.erase x) t,ih _ (hd.erase x) t]
    by_cases h : x ∈ s
    · have e : moment p s = moment p (s.erase x) * p := by
        unfold moment
        rw [← Rat.pow_succ, List.length_erase_of_mem h]
        have l := List.length_pos_of_mem h
        rw [Nat.sub_add_cancel l]
      simp [h,e]; grind
    · simp [h,List.erase_of_not_mem h]; grind
#print axioms productLaw
theorem linearAvg (p : Rat) (xs : List Point) (f g : Env → Int) (a b : Int) :
    avg p xs (fun ω => a * f ω + b * g ω) =
      (a : Rat) * avg p xs f + (b : Rat) * avg p xs g := by
  induction xs generalizing f g with
  | nil => simp [avg,Rat.intCast_add,Rat.intCast_mul]
  | cons x xs ih =>
    simp only [avg]
    rw [ih (fun ω => f (put ω x true)) (fun ω => g (put ω x true)),
        ih (fun ω => f (put ω x false)) (fun ω => g (put ω x false))]
    grind
def flux (ω : Env) : Int :=
  (if ω origin && ω (step Direction.west) then 1 else 0) -
  (if ω origin && ω (step Direction.east) then 1 else 0)
open Direction Letter
theorem fluxId (s : State) (h : valid s.pts) (ω : Env) :
    -2 * flux ω * obs s ω =
      -2 * mono (s.pts.insert (step west)) s.v ω +
       2 * mono (s.pts.insert (step east)) s.v ω := by
  have z : lit ω s.pts = true → ω origin = true :=
    fun t => List.all_eq_true.mp t origin h.2.1
  simp only [obs,mono,insLit,flux]
  grind
#print axioms fluxId
end Ant
namespace Ant
open Direction Letter
def sites (w : Word) :=
  ((evalWord w).pts.insert (step west)) ++ ((evalWord w).pts.insert (step east))
def domain (n : Nat) := (trajectories n).flatMap sites
def factor (p : Rat) (w : Word) : Rat :=
  let s := evalWord w
  ((action s reset).v : Rat) * (1-p) * p^(s.pts.length-2) * p^2
theorem fluxAvg (p : Rat) (xs : List Point) (w : Word) (hw : ∀ y ∈ sites w, y ∈ xs) :
    avg p xs (fun ω => -2 * flux ω * obs (evalWord w) ω) = factor p w := by
  have hv : valid (evalWord w).pts := (stateFacts w {} seedValid).1
  have hd (d : Direction) : ((evalWord w).pts.insert (step d)).Nodup :=
    (insertValid _ _ hv.1 (.inl hv.2.1) hv.2.2).1
  simp only [fluxId _ hv]
  rw [linearAvg,productLaw _ _ _ (hd west) (fun y hy => hw y (List.mem_append.mpr (.inl hy))),
    productLaw _ _ _ (hd east) (fun y hy => hw y (List.mem_append.mpr (.inr hy)))]
  unfold factor
  have hh := resetIdentity p (evalWord w) hv
  grind
theorem segment (p : Rat) (n : Nat) :
    avg p (domain n) (fun ω => -2 * flux ω * walkN (obs {}) n ω) =
      ((trajectories n).map (factor p)).sum := by
  rw [iterate _ seedValid]
  have sub : ∀ w ∈ trajectories n, ∀ y ∈ sites w, y ∈ domain n :=
    fun w hw y hy => List.mem_flatMap.mpr ⟨w,hw,hy⟩
  generalize trajectories n = ws at *
  induction ws with
  | nil =>
    have zero (xs : List Point) : avg p xs (fun _ => 0) = 0 := by
      induction xs with
      | nil => simp [avg]
      | cons x xs ih => simp [avg,ih,Rat.mul_zero,Rat.add_zero]
    simp [mass,zero]
  | cons w ws ih =>
    have h := fluxAvg p (domain n) w (sub w (by simp))
    have t := ih (fun v hv => sub v (by simp [hv]))
    rw [List.map_cons,List.sum_cons,← h,← t]
    let f := fun ω => -2 * flux ω * obs (evalWord w) ω
    let g := fun ω => -2 * flux ω * mass ws (fun u => obs (evalWord u) ω)
    have e := linearAvg p (domain n) f g 1 1
    simp only [Int.one_mul,Rat.intCast_one,Rat.one_mul] at e
    simp only [mass,List.map_cons,List.sum_cons,Int.mul_add,evalWord] at *
    exact e
#print axioms segment
end Ant
namespace Ant
-- Exact polynomial integration by expanding (1-X)^k via repeated subtraction.
def integral : Nat → Nat → Rat
| m, 0 => 1 / ((m:Rat)+1)
| m, k+1 => integral m k - integral (m+1) k
def fact (m : Nat) : Rat := (fac m : Rat)
theorem fs (m : Nat) : fact (m+1) = ((m:Rat)+1)*fact m := by
  simp [fact,fac,Rat.natCast_mul,Rat.natCast_add]
theorem fnz (m : Nat) : fact m ≠ 0 := by
  have h : 0 < fac m := by
    induction m with
    | zero => decide
    | succ m ih => exact Nat.mul_pos (Nat.succ_pos m) ih
  unfold fact
  have e : (0:Rat) < (fac m : Rat) := by
    change ((0:Nat):Rat) < (fac m : Rat)
    rw [Rat.natCast_lt_natCast]
    exact h
  exact Rat.ne_of_gt e
theorem intClear (m k : Nat) :
    integral m k * fact (m+k+1) = fact m * fact k := by
  induction k generalizing m with
  | zero =>
    rw [integral,Nat.add_zero,fs,← Rat.mul_assoc,Rat.div_mul_cancel]
    · have e : fact 0 = 1 := by decide +kernel
      rw [e,Rat.mul_one,Rat.one_mul]
    · have e := fnz (m+1)
      rw [fs] at e
      intro h; rw [h,Rat.zero_mul] at e; contradiction
  | succ k ih =>
    have u := ih m
    have v := ih (m+1)
    rw [show m+1+k+1=m+(k+1)+1 by omega,fs m] at v
    have sm (a b c : Rat) : (a-b)*c = a*c-b*c := by grind
    rw [integral,sm,v,show m+(k+1)+1=(m+k+1)+1 by omega,
      fs (m+k+1),fs k,Rat.natCast_add,Rat.natCast_add]
    grind
theorem beta (m k : Nat) :
    integral m k = fact m * fact k / fact (m+k+1) := by
  rw [← intClear, Rat.mul_div_cancel (fnz _)]
theorem integralWord (w : Word) (hr : Letter.reset ∈ w) :
    raw w = (cyclic w).v * integral (cyclic w).m (cyclic w).k / 8^w.length := by
  simp only [raw,hr,not_true_eq_false,ite_false,beta,fact,Rat.div_def,Rat.inv_mul_rev]
  grind
#print axioms integralWord
end Ant
namespace Ant
open Direction Letter
def flipX (x : Point) : Point := (-x.1,x.2)
def reflEnv (ω : Env) : Env := fun x => ω (flipX x)
def pairSites : List Point → List Point
| [] => []
| x::xs => x :: flipX x :: pairSites xs
theorem invol (x : Point) : flipX (flipX x) = x := by simp [flipX]
theorem flipPut (ω : Env) (x : Point) (b : Bool) :
    reflEnv (put ω x b) = put (reflEnv ω) (flipX x) b := by
  funext y
  have e : flipX y = x ↔ y = flipX x := by
    constructor <;> intro h
    · rw [← h,invol]
    · rw [h,invol]
  simp [reflEnv,put,e]
theorem commutePut (ω : Env) (x y : Point) (h : x ≠ y) (a b : Bool) :
    put (put ω x a) y b = put (put ω y b) x a := by
  funext z
  unfold put
  grind
theorem reflAvg (p : Rat) (xs : List Point) (f : Env → Int) :
    avg p (pairSites xs) (fun ω => f (reflEnv ω)) = avg p (pairSites xs) f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairSites,avg,flipPut,invol]
    have a (b c : Bool) :
        avg p (pairSites xs) (fun ω => f (put (put (reflEnv ω) x c) (flipX x) b)) =
        avg p (pairSites xs) (fun ω => f (put (put ω x c) (flipX x) b)) :=
      ih (fun ω => f (put (put ω x c) (flipX x) b))
    simp only [a]
    by_cases e : x = flipX x
    · simp only [← e]
    · simp only [commutePut _ x _ e]
      grind
def reflD : Direction → Direction
| east => west
| west => east
| north => north
| south => south
theorem reflectMove (ω : Env) (d : Direction) :
    move (reflEnv ω) d = reflEnv (move ω (reflD d)) := by
  have h : flipX (step d) = step (reflD d) := by cases d <;> decide
  have h0 : flipX origin = origin := by decide
  have u : tr (reflEnv ω) d = reflEnv (tr ω (reflD d)) := by
    funext x
    simp only [tr,reflEnv,← h,flipX]
    congr 2
    omega
  unfold move
  rw [show reflEnv ω origin = ω origin by simp [reflEnv,h0],
      show reflEnv ω (step d) = ω (step (reflD d)) by simp [reflEnv,h],u]
  split <;> rfl
#print axioms reflAvg
#print axioms reflectMove
end Ant
namespace Ant
open Direction Letter
theorem generalSegment (p : Rat) (n : Nat) (ds : List Point) (subd : ∀ y ∈ domain n, y ∈ ds) :
    avg p ds (fun ω => -2 * flux ω * walkN (obs {}) n ω) =
      ((trajectories n).map (factor p)).sum := by
  rw [iterate _ seedValid]
  have sub : ∀ w ∈ trajectories n, ∀ y ∈ sites w, y ∈ ds :=
    fun w hw y hy => subd y (List.mem_flatMap.mpr ⟨w,hw,hy⟩)
  generalize trajectories n = ws at *
  induction ws with
  | nil =>
    have zero (xs : List Point) : avg p xs (fun _ => 0) = 0 := by
      induction xs with
      | nil => simp [avg]
      | cons x xs ih => simp [avg,ih,Rat.mul_zero,Rat.add_zero]
    simp [mass,zero]
  | cons w ws ih =>
    have h := fluxAvg p ds w (sub w (by simp))
    have t := ih (fun v hv => sub v (by simp [hv]))
    rw [List.map_cons,List.sum_cons,← h,← t]
    let f := fun ω => -2 * flux ω * obs (evalWord w) ω
    let g := fun ω => -2 * flux ω * mass ws (fun u => obs (evalWord u) ω)
    have e := linearAvg p ds f g 1 1
    simp only [Int.one_mul,Rat.intCast_one,Rat.one_mul] at e
    simp only [mass,List.map_cons,List.sum_cons,Int.mul_add,evalWord] at *
    exact e

theorem walkFlux (n : Nat) (ω : Env) :
    walkN flux n ω = walkN (obs {}) n (reflEnv ω) - walkN (obs {}) n ω := by
  induction n generalizing ω with
  | zero =>
    have e : flipX (step east) = step west := by decide
    have z : flipX origin = origin := by decide
    simp [walkN,flux,obs,lit,seed,reflEnv,e,z]
  | succ n ih =>
    simp only [walkN,walk8,ih,reflectMove,reflD]
    omega
theorem swapFlux (ω : Env) : flux (reflEnv ω) = -flux ω := by
  have e : flipX (step east) = step west := by decide
  have w : flipX (step west) = step east := by decide
  have z : flipX origin = origin := by decide
  simp [flux,reflEnv,e,w,z]
  omega
theorem correlation (p : Rat) (n : Nat) :
    avg p (pairSites (domain n)) (fun ω => flux ω * walkN flux n ω) =
      ((trajectories n).map (factor p)).sum := by
  have inc (xs : List Point) (y : Point) (hy : y ∈ xs) : y ∈ pairSites xs := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rcases List.mem_cons.mp hy with h|h
      · simp [pairSites,h]
      · simp [pairSites,ih h]
  rw [← generalSegment p n _ (inc (domain n))]
  let f := fun ω => flux ω * walkN (obs {}) n ω
  have a : (fun ω => flux ω * walkN flux n ω) =
      (fun ω => (-1) * f (reflEnv ω) + (-1) * f ω) := by
    funext ω
    simp only [f,swapFlux,walkFlux]
    grind
  have b : (fun ω => -2 * flux ω * walkN (obs {}) n ω) =
      (fun ω => (-1) * f ω + (-1) * f ω) := by
    funext ω
    unfold f
    grind
  rw [a,b,linearAvg,linearAvg,reflAvg]
#print axioms correlation
end Ant


-- Stationary

namespace Ant
open Direction
abbrev Field := Env → Int
def depends (s : List Point) (f : Field) : Prop :=
  ∀ ω η, (∀ y ∈ s, ω y = η y) → f ω = f η
def cyl (f : Field) := ∃ s, depends s f
theorem repeatSite (p : Rat) (x : Point) (xs : List Point) (h : x ∈ xs) (f : Field) :
    avg p (x::xs) f = avg p xs f := by
  induction xs generalizing f with
  | nil => contradiction
  | cons y ys ih =>
    by_cases e : x = y
    · subst y
      have t (ω : Env) (a b : Bool) : put (put ω x a) x b = put ω x b := by
        funext z; by_cases h : z = x <;> simp [put,h]
      simp only [avg,t]
      grind
    · have u : x ∈ ys := (List.mem_cons.mp h).resolve_left e
      have sw : avg p (x::y::ys) f = avg p (y::x::ys) f := by
        simp only [avg,commutePut _ _ _ e]
        grind
      rw [sw]
      simp only [avg] at *
      have a := ih u (fun ω => f (put ω y true))
      have b := ih u (fun ω => f (put ω y false))
      rw [a,b]
theorem restrictAvg (p : Rat) (s t : List Point) (f : Field) (hf : depends s f)
    (sub : ∀ y ∈ s, y ∈ t) : avg p t f = avg p s f := by
  induction s generalizing f with
  | nil =>
    have e : f = fun _ => f (fun _ => false) := funext (fun ω => hf _ _ (by simp))
    rw [e]
    clear hf sub e
    induction t with
    | nil => rfl
    | cons y ys ih =>
      simp only [avg] at *
      grind
  | cons x xs ih =>
    have d (b : Bool) : depends xs (fun ω => f (put ω x b)) := by
      intro ω η he
      apply hf
      intro y hy
      by_cases h : y = x
      · simp [put,h]
      · simp [put,h,he y ((List.mem_cons.mp hy).resolve_left h)]
    have tsub : ∀ y ∈ xs, y ∈ t := fun y h => sub y (by simp [h])
    rw [← repeatSite p x t (sub x (by simp)) f,avg,avg,ih _ (d true) tsub,ih _ (d false) tsub]
noncomputable def expect (p : Rat) (f : Field) : Rat := by
  classical
  exact if h : cyl f then avg p (Classical.choose h) f else 0
theorem expectEq (p : Rat) {s : List Point} {f : Field} (h : depends s f) :
    expect p f = avg p s f := by
  have u : cyl f := ⟨s,h⟩
  unfold expect
  rw [dif_pos u]
  let t := Classical.choose u
  exact (restrictAvg p t (t++s) f (Classical.choose_spec u)
    (fun y hy => by simp [hy])).symm.trans
      (restrictAvg p s (t++s) f h (fun y hy => by simp [hy]))
theorem cylPair {f g : Field} (hf : cyl f) (hg : cyl g) (F : Int → Int → Int) :
    cyl (fun ω => F (f ω) (g ω)) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨s++t,?_⟩
  intro ω η h
  dsimp only
  rw [hs ω η (fun y hy => h y (by simp [hy])),ht ω η (fun y hy => h y (by simp [hy]))]
theorem expectLin (p : Rat) {f g : Field} (hf : cyl f) (hg : cyl g) (a b : Int) :
    expect p (fun ω => a*f ω+b*g ω) = (a:Rat)*expect p f+(b:Rat)*expect p g := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  have u : depends (s++t) f := fun ω η h => hs ω η (fun y hy => h y (by simp [hy]))
  have v : depends (s++t) g := fun ω η h => ht ω η (fun y hy => h y (by simp [hy]))
  have d : depends (s++t) (fun ω => a*f ω+b*g ω) := by
    intro ω η h; dsimp only; rw [u ω η h,v ω η h]
  rw [expectEq p d,expectEq p u,expectEq p v,linearAvg]
theorem changeCoords (p : Rat) (r : Point → Point)
    (hr : ∀ x y, r x = r y → x = y) {f : Field} (hf : cyl f) :
    expect p (fun ω => f (ω ∘ r)) = expect p f := by
  obtain ⟨s,h⟩ := hf
  have d : depends (s.map r) (fun ω => f (ω ∘ r)) := by
    intro ω η he; apply h; intro y hy; exact he (r y) (List.mem_map.mpr ⟨y,hy,rfl⟩)
  rw [expectEq p d,expectEq p h]
  clear h d
  have e (ω : Env) (x : Point) (b : Bool) :
      (put ω (r x) b) ∘ r = put (ω ∘ r) x b := by
    funext y
    have t : r y = r x ↔ y = x := ⟨hr y x,fun h => h ▸ rfl⟩
    simp [put,t]
  induction s generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,avg,e]
    rw [@ih (fun ω => f (put ω x true)),@ih (fun ω => f (put ω x false))]
#print axioms changeCoords
def opp : Direction → Direction
| east => west
| west => east
| north => south
| south => north
def gate (d : Direction) (ω : Env) : Int := if ω origin && ω (step d) then 1 else 0
theorem gateC (d : Direction) : cyl (gate d) := by
  refine ⟨[origin,step d],?_⟩
  intro ω η he
  simp [gate,he origin (by simp),he (step d) (by simp)]
theorem mulC {f g : Field} (hf : cyl f) (hg : cyl g) : cyl (fun ω => f ω*g ω) :=
  cylPair hf hg (· * ·)
theorem sumC {f g : Field} (hf : cyl f) (hg : cyl g) : cyl (fun ω => f ω+g ω) :=
  cylPair hf hg (· + ·)
theorem scaleC (k : Int) {f : Field} (hf : cyl f) : cyl (fun ω => k*f ω) :=
  cylPair hf hf (fun a _ => k*a)
theorem diffC {f g : Field} (hf : cyl f) (hg : cyl g) : cyl (fun ω => f ω-g ω) :=
  cylPair hf hg (· - ·)
theorem fluxC : cyl flux := diffC (gateC west) (gateC east)
theorem moveC (d : Direction) {f : Field} (hf : cyl f) : cyl (fun ω => f (move ω d)) := by
  obtain ⟨s,h⟩ := hf
  let r := fun x : Point => (x.1+(step d).1,x.2+(step d).2)
  refine ⟨origin :: step d :: (s ++ s.map r),?_⟩
  intro ω η he
  apply h
  intro y hy
  simp only [move,he origin (by simp),he (step d) (by simp)]
  split
  · exact he (r y) (by simp [List.mem_map.mpr (show ∃ z ∈ s, r z = r y from ⟨y,hy,rfl⟩)])
  · exact he y (by simp [hy])
theorem balance (p : Rat) (d : Direction) {f : Field} (hf : cyl f) :
    expect p (fun ω => gate d ω * f (move ω d)) =
    expect p (fun ω => gate (opp d) ω * f ω) := by
  let r := fun x : Point => (x.1+(step d).1,x.2+(step d).2)
  have inj (x y : Point) (e : r x = r y) : x = y := by
    simp [r] at e; exact Prod.ext e.1 e.2
  rw [← changeCoords p r inj (mulC (gateC (opp d)) hf)]
  apply congrArg (expect p)
  funext ω
  have e : r (step (opp d)) = origin := by cases d <;> decide +kernel
  have z : r origin = step d := by simp [r,origin]
  change gate d ω * f (move ω d) = gate (opp d) (ω ∘ r) * f (tr ω d)
  simp only [gate,Function.comp_apply,e,z,move]
  split <;> grind
#print axioms balance
theorem esum (p : Rat) {f g : Field} (hf : cyl f) (hg : cyl g) :
    expect p (fun ω => f ω + g ω) = expect p f + expect p g := by
  simpa only [Int.one_mul,Rat.intCast_one,Rat.one_mul] using expectLin p hf hg 1 1
theorem ediff (p : Rat) {f g : Field} (hf : cyl f) (hg : cyl g) :
    expect p (fun ω => f ω - g ω) = expect p f - expect p g := by
  have h := expectLin p hf hg 1 (-1)
  simp only [Int.one_mul,Int.neg_mul,Rat.intCast_one,Rat.one_mul,Int.sub_eq_add_neg] at *
  grind
theorem escale (p : Rat) (a : Int) {f : Field} (hf : cyl f) :
    expect p (fun ω => a * f ω) = (a : Rat)*expect p f := by
  simpa only [Int.zero_mul,Int.add_zero,Rat.intCast_zero,Rat.zero_mul,Rat.add_zero]
    using expectLin p hf hf a 0
theorem eMove (p : Rat) (d : Direction) {f : Field} (hf : cyl f) :
    expect p (fun ω => f (move ω d)) =
    expect p f + expect p (fun ω => gate (opp d) ω * f ω) -
      expect p (fun ω => gate d ω * f ω) := by
  have e : (fun ω => f (move ω d)) = (fun ω => f ω + gate d ω * f (move ω d) -
        gate d ω * f ω) := by
    funext ω
    simp only [gate,move]; split <;> grind
  have a := mulC (gateC d) (moveC d hf)
  rw [e,ediff p (sumC hf a) (mulC (gateC d) hf),esum p hf a,balance p d hf]
theorem walkC {f : Field} (hf : cyl f) : cyl (walk8 f) :=
  sumC (sumC (sumC (sumC (scaleC 4 hf) (moveC east hf)) (moveC west hf))
    (moveC north hf)) (moveC south hf)
theorem stationary (p : Rat) {f : Field} (hf : cyl f) :
    expect p (walk8 f) = 8 * expect p f := by
  unfold walk8
  have a := scaleC 4 hf
  have b := sumC a (moveC east hf)
  have c := sumC b (moveC west hf)
  have d := sumC c (moveC north hf)
  rw [esum p d (moveC south hf),esum p c (moveC north hf),
    esum p b (moveC west hf),esum p a (moveC east hf),escale p 4 hf,
    eMove p east hf,eMove p west hf,eMove p north hf,eMove p south hf]
  simp only [opp]; grind
#print axioms stationary
theorem walkNC {f : Field} (hf : cyl f) (n : Nat) : cyl (walkN f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact walkC ih
theorem corrE (p : Rat) (n : Nat) :
    expect p (fun ω => flux ω * walkN flux n ω) =
      ((trajectories n).map (factor p)).sum := by
  have oc : cyl (obs {}) := by
    refine ⟨seed,?_⟩
    intro ω η h
    simp [obs,lit,seed,h origin (by simp [seed]),h (step east) (by simp [seed])]
  have hc : cyl (fun ω => -2 * flux ω * walkN (obs {}) n ω) :=
    mulC (scaleC (-2) fluxC) (walkNC oc n)
  obtain ⟨ds,hd⟩ := hc
  rw [← generalSegment p n (ds++domain n) (fun y h => by simp [h]),
    restrictAvg p ds _ _ hd (fun y h => by simp [h]),← expectEq p hd]
  let f := fun ω => flux ω * walkN (obs {}) n ω
  have a : (fun ω => flux ω * walkN flux n ω) =
      (fun ω => (-1) * f (reflEnv ω) + (-1) * f ω) := by
    funext ω
    simp only [f,swapFlux,walkFlux]
    grind
  have b : (fun ω => -2 * flux ω * walkN (obs {}) n ω) =
      (fun ω => (-1) * f ω + (-1) * f ω) := by
    funext ω
    unfold f
    grind
  have cf : cyl f := mulC fluxC (walkNC oc n)
  have cr : cyl (fun ω => f (reflEnv ω)) := by
    obtain ⟨xs,hx⟩ := cf
    refine ⟨xs.map flipX,?_⟩
    intro ω η h
    apply hx
    exact fun y hy => h _ (List.mem_map.mpr ⟨y,hy,rfl⟩)
  have r : expect p (fun ω => f (reflEnv ω)) = expect p f :=
    changeCoords p flipX (fun x y h => by simpa only [invol] using congrArg flipX h) cf
  rw [a,b,expectLin p cr cf,expectLin p cf cf,r]

#print axioms corrE
end Ant


-- MSD

namespace Ant
open Direction
def drift : Nat → Field
| 0 => fun _ => 0
| n+1 => fun ω => walk8 (drift n) ω - (8:Int)^n * flux ω
def crossTerm (f : Field) : Field := fun ω =>
  gate east ω * f (move ω east) - gate west ω * f (move ω west)
def sqStep : Field := fun ω => gate east ω + gate west ω
def sq : Nat → Field
| 0 => fun _ => 0
| n+1 => fun ω => walk8 (sq n) ω + 2 * crossTerm (drift n) ω + (8:Int)^n * sqStep ω
theorem driftC (n : Nat) : cyl (drift n) := by
  induction n with
  | zero => exact ⟨[],fun _ _ _ => rfl⟩
  | succ n ih => exact diffC (walkC ih) (scaleC _ fluxC)
theorem crossC {f : Field} (h : cyl f) : cyl (crossTerm f) :=
  diffC (mulC (gateC east) (moveC east h)) (mulC (gateC west) (moveC west h))
theorem stepC : cyl sqStep := sumC (gateC east) (gateC west)
theorem sqC (n : Nat) : cyl (sq n) := by
  induction n with
  | zero => exact ⟨[],fun _ _ _ => rfl⟩
  | succ n ih => exact sumC (sumC (walkC ih) (scaleC 2 (crossC (driftC n)))) (scaleC _ stepC)
theorem crossE (p : Rat) {f : Field} (h : cyl f) :
    expect p (crossTerm f) = expect p (fun ω => flux ω * f ω) := by
  have e : (fun ω => flux ω * f ω) =
      (fun ω => gate west ω * f ω - gate east ω * f ω) := by
    funext ω; change (gate west ω - gate east ω)*f ω = _; grind
  unfold crossTerm
  rw [e,ediff p (mulC (gateC east) (moveC east h)) (mulC (gateC west) (moveC west h)),
    balance p east h,balance p west h,ediff p (mulC (gateC west) h) (mulC (gateC east) h)]
  rfl
theorem driftDiff (n : Nat) (ω : Env) :
    drift (n+1) ω = 8 * drift n ω - walkN flux n ω := by
  induction n generalizing ω with
  | zero => simp [drift,walk8,walkN]
  | succ n ih =>
    rw [drift,walkN]
    unfold walk8
    conv => lhs; simp only [ih]
    rw [drift]
    simp only [walk8,Int.pow_succ]
    grind
noncomputable def Y (p : Rat) (n : Nat) := expect p (sq n)
noncomputable def XJ (p : Rat) (n : Nat) := expect p (fun ω => flux ω * drift n ω)
theorem yRec (p : Rat) (n : Nat) :
    Y p (n+1) = 8 * Y p n + 2 * XJ p n + (8:Rat)^n * expect p sqStep := by
  unfold Y XJ
  rw [sq,esum p (sumC (walkC (sqC n)) (scaleC 2 (crossC (driftC n)))) (scaleC _ stepC),
      esum p (walkC (sqC n)) (scaleC 2 (crossC (driftC n))),
      escale p 2 (crossC (driftC n)),escale p _ stepC,stationary p (sqC n),crossE p (driftC n)]
  rw [Rat.intCast_pow]
  rfl
theorem xRec (p : Rat) (n : Nat) :
    XJ p (n+1) = 8 * XJ p n - ((trajectories n).map (factor p)).sum := by
  have e : (fun ω => flux ω * drift (n+1) ω) =
      (fun ω => 8 * (flux ω * drift n ω) - flux ω * walkN flux n ω) := by
    funext ω; rw [driftDiff]; grind
  unfold XJ
  have h := mulC fluxC (driftC n)
  rw [e,ediff p (scaleC 8 h) (mulC fluxC (walkNC fluxC n)),escale p 8 h,corrE]
  rfl
theorem second (p : Rat) (n : Nat) :
    Y p (n+2) - 16 * Y p (n+1) + 64 * Y p n =
      -2 * ((trajectories n).map (factor p)).sum := by
  rw [yRec p (n+1),yRec p n,xRec,Rat.pow_succ]; grind
#print axioms second
noncomputable def msd (p : Rat) (n : Nat) := Y p n / 8^n
theorem scaleMSD (p : Rat) (n : Nat) : msd p n * 8^n = Y p n :=
  Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))
theorem normalization (p : Rat) (n : Nat) :
    4 * (2 * msd p (n+1) - msd p n - msd p (n+2)) * 8^(n+1) =
      ((trajectories n).map (factor p)).sum := by
  have e := second p n
  rw [← scaleMSD p (n+2),← scaleMSD p (n+1),← scaleMSD p n] at e
  rw [Rat.pow_succ _ (n+1),Rat.pow_succ _ n] at e
  rw [Rat.pow_succ]
  grind
#print axioms normalization
-- Sum the terminal squared abscissa over the eight equally weighted proposals.
def paths : Nat → Int → Env → Int
| 0, x, _ => x*x
| n+1, x, ω =>
  4 * paths n x ω +
  paths n (x + gate east ω) (move ω east) +
  paths n (x - gate west ω) (move ω west) +
  paths n x (move ω north) + paths n x (move ω south)
theorem pathSquares (n : Nat) (x : Int) (ω : Env) :
    paths n x ω = 8^n * x*x + 2*x*drift n ω + sq n ω := by
  induction n generalizing x ω with
  | zero => simp [paths,drift,sq]
  | succ n ih =>
    have idemp (d : Direction) : gate d ω * gate d ω = gate d ω := by
      unfold gate; split <;> decide
    have u := idemp east
    have v := idemp west
    have e : flux ω = gate west ω - gate east ω := rfl
    rw [paths,drift,sq]
    simp only [ih,walk8,crossTerm,sqStep,e,Int.pow_succ]
    grind
theorem pathMSD (p : Rat) (n : Nat) :
    msd p n = expect p (paths n 0) / 8^n := by
  have e : paths n 0 = sq n := by funext ω; simp [pathSquares]
  rw [e]; rfl
def unscaled (p : Rat) (w : Word) :=
  let s := evalWord w
  ((action s Letter.reset).v : Rat) * (1-p) * p^(s.pts.length-2)
theorem extractP (p : Rat) (xs : List Word) :
    (xs.map (factor p)).sum = (xs.map (unscaled p)).sum * p^2 := by
  induction xs with
  | nil => simp [Rat.zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Rat.add_mul]
    rfl
noncomputable def renewal (p : Rat) (n : Nat) :=
  4 * (2 * msd p (n+1) - msd p n - msd p (n+2)) / p^2
theorem renewalWord (p : Rat) (hp : 0 < p) (n : Nat) :
    renewal p n = ((trajectories n).map (unscaled p)).sum / 8^(n+1) := by
  have e := normalization p n
  rw [extractP] at e
  have h8 : (8:Rat)^(n+1) ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  have h2 : p^2 ≠ 0 := Rat.ne_of_gt (Rat.pow_pos hp)
  have m := congrArg (fun a : Rat => a * ((8:Rat)^(n+1))⁻¹ * (p^2)⁻¹) e
  dsimp only at m
  rw [Rat.mul_assoc _ ((8:Rat)^(n+1)),Rat.mul_inv_cancel _ h8,Rat.mul_one] at m
  unfold renewal
  rw [Rat.div_def,m,Rat.div_def]
  have h := Rat.mul_inv_cancel _ h2
  grind
#print axioms pathMSD
#print axioms renewalWord
end Ant


-- Blocks

namespace Ant
open Letter
theorem flatDistinct {α β : Type} (xs : List α) (f : α → List β)
    (hx : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hu : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ f x, z ∈ f y → x = y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hf x (by simp),ih hx.2 (fun y h => hf y (by simp [h]))
      (fun y hy z hz => hu y (by simp [hy]) z (by simp [hz])),?_⟩
    intro z hz t ht e
    subst t
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp ht
    exact hx.1 ((hu x (by simp) y (by simp [hy]) z hz h).symm ▸ hy)
theorem trajND (n : Nat) : (trajectories n).Nodup := by
  induction n with
  | zero => simp [trajectories]
  | succ n ih =>
    rw [trajectories]
    apply flatDistinct _ _ ih
    · intro w _
      apply distinctMap _ _ _ (by decide)
      intro x y e
      simpa using e
    · intro x _ y _ z hx hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,e⟩ := List.mem_map.mp hy
      have t := congrArg List.reverse e
      simp at t
      exact t.2.symm
def glue (w v : Word) : Word := w ++ reset :: v
theorem glueInj {a b u v : Word} (ha : reset ∉ a) (hb : reset ∉ b)
    (e : glue a u = glue b v) : a = b ∧ u = v := by
  unfold glue at e
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using e
    | cons t b => simp at e hb; exact False.elim (hb.1 e.1)
  | cons x a ih =>
    cases b with
    | nil => simp at ha e; exact False.elim (ha.1 e.1.symm)
    | cons y b =>
      simp at ha hb e
      obtain ⟨q,r⟩ := ih ha.2 hb.2 e.2
      simp [q,r,e.1]
def blocks : Nat → Nat → List Word
| 0,n => if n = 0 then [[]] else []
| k+1,n => (List.range n).flatMap (fun i =>
    (trajectories i).flatMap (fun w => (blocks k (n-(i+1))).map (glue w)))
def terminal (w : Word) := w = [] ∨ ∃ u : Word, w = u ++ [reset]
theorem termGlue (x y : Word) : terminal (glue x y) ↔ terminal y := by
  have t (w : Word) : terminal w ↔ w = [] ∨ ∃ u, w.reverse = reset :: u := by
    unfold terminal
    apply or_congr (Iff.rfl)
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨u.reverse,by simp⟩
    · rintro ⟨u,e⟩; exact ⟨u.reverse,by simpa using congrArg List.reverse e⟩
  rw [t,t]
  cases h : y.reverse with
  | nil => simp at h; simp [glue,h]
  | cons a l =>
    have e : y ≠ [] := by intro u; simp [u] at h
    simp [glue,h,e]
#print axioms trajND
theorem blockSpec (k n : Nat) (w : Word) :
    w ∈ blocks k n ↔ w.length = n ∧ w.count reset = k ∧ terminal w := by
  induction k generalizing n w with
  | zero =>
    rw [blocks]
    constructor
    · split <;> simp_all [terminal]
    · rintro ⟨h,c,hz|⟨x,hx⟩⟩
      · simp_all
      · simp [hx,List.count_append] at c
  | succ k ih =>
    rw [blocks,List.mem_flatMap]
    constructor
    · rintro ⟨i,hi,u⟩
      obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp u
      obtain ⟨y,hby,rfl⟩ := List.mem_map.mp hy
      obtain ⟨xl,xr⟩ := (allOrdinary i x).mp hx
      obtain ⟨yl,yr,yt⟩ := (ih _ _).mp hby
      rw [termGlue]
      rw [List.mem_range] at hi
      simp [glue,xl,yl,yr,yt,List.count_append,List.count_eq_zero_of_not_mem xr]
      omega
    · rintro ⟨l,c,t⟩
      have hw : reset ∈ w := by
        apply Classical.byContradiction
        intro a
        rw [List.count_eq_zero_of_not_mem a] at c
        omega
      obtain ⟨x,y,e,hx⟩ := decompose w hw
      change w = glue x y at e
      subst w
      rw [termGlue] at t
      simp [glue,List.count_append,List.count_eq_zero_of_not_mem hx] at l c
      refine ⟨x.length,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
        ⟨x,(allOrdinary _ _).mpr ⟨rfl,hx⟩,List.mem_map.mpr ⟨y,?_,rfl⟩⟩⟩
      exact (ih _ _).mpr ⟨by omega,c,t⟩
theorem blockND (k n : Nat) : (blocks k n).Nodup := by
  induction k generalizing n with
  | zero => rw [blocks]; split <;> simp
  | succ k ih =>
    rw [blocks]
    apply flatDistinct _ _ List.nodup_range
    · intro i _
      apply flatDistinct _ _ (trajND i)
      · intro w hw
        apply distinctMap _ _ _ (ih _)
        intro u v e
        simpa [glue] using e
      · intro x hx y hy z hz ht
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
        obtain ⟨v,_,e⟩ := List.mem_map.mp ht
        exact (glueInj ((allOrdinary _ _).mp hx).2 ((allOrdinary _ _).mp hy).2 e.symm).1
    · intro i _ j _ z hz ht
      obtain ⟨x,hx,hzz⟩ := List.mem_flatMap.mp hz
      obtain ⟨y,hy,htt⟩ := List.mem_flatMap.mp ht
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hzz
      obtain ⟨v,_,e⟩ := List.mem_map.mp htt
      obtain ⟨l,h⟩ := (allOrdinary _ _).mp hx
      obtain ⟨m,r⟩ := (allOrdinary _ _).mp hy
      exact l.symm.trans ((congrArg List.length (glueInj h r e.symm).1).trans m)
#print axioms blockSpec
#print axioms blockND
end Ant


-- Convolution

namespace Ant
open Letter
def qsum {α : Type} (xs : List α) (f : α → Rat) := (xs.map f).sum
theorem qCong {α : Type} (xs : List α) {f g : α → Rat} (h : ∀ x ∈ xs, f x = g x) :
    qsum xs f = qsum xs g := congrArg List.sum (List.map_congr_left h)
theorem qCat (xs ys : List Rat) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp [Rat.zero_add]
  | cons x xs ih => simp [ih,Rat.add_assoc]
theorem qFlat {α β : Type} (xs : List α) (f : α → List β) (g : β → Rat) :
    qsum (xs.flatMap f) g = qsum xs (fun x => qsum (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [qsum,List.flatMap_cons,List.map_append,qCat,List.map_cons,List.sum_cons] at *
    rw [ih]
theorem qScale {α : Type} (xs : List α) (f : α → Rat) (q : Rat) :
    qsum xs (fun x => q * f x) = q * qsum xs f := by
  induction xs with
  | nil => simp [qsum,Rat.mul_zero]
  | cons x xs ih => simp only [qsum,List.map_cons,List.sum_cons,Rat.mul_add] at *; rw [ih]
theorem powPlus (p : Rat) (a b : Nat) : p^(a+b) = p^a * p^b := by
  induction b with
  | zero => simp [Rat.mul_one]
  | succ b ih => rw [← Nat.add_assoc,Rat.pow_succ,ih,Rat.pow_succ p b,Rat.mul_assoc]
def wt (p : Rat) (s : State) (n : Nat) := (s.v:Rat)*p^s.m*(1-p)^s.k / 8^n
def linearWord (p : Rat) (w : Word) := wt p (evalWord w) w.length
theorem noReset (w : Word) (h : reset ∉ w) (s : State) :
    (w.foldl action s).m = s.m ∧ (w.foldl action s).k = s.k := by
  induction w generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    simp at h
    cases a with
    | reset => simp at h
    | _ => exact ih h.2 (action s _)
theorem multiplicative (p : Rat) (x y : Word) (h : reset ∉ x) :
    linearWord p (glue x y) = unscaled p x / 8^(x.length+1) * linearWord p y := by
  have t : evalWord (x++[reset]) = action (evalWord x) reset := by
    simp [evalWord,List.foldl_append]
  have u : (evalWord x).m = 0 ∧ (evalWord x).k = 0 := noReset x h {}
  have e : glue x y = (x++[reset])++y := by simp [glue]
  unfold linearWord wt
  rw [e,splitReset,t,List.length_append,List.length_append]
  simp only [combine,unscaled,action,u.1,u.2,Nat.zero_add,List.length_singleton,
    Rat.intCast_mul,powPlus,Rat.div_def,Rat.inv_mul_rev]
  grind
#print axioms multiplicative
def powerCoeff (r : Nat → Rat) : Nat → Nat → Rat
| 0,n => if n = 0 then 1 else 0
| k+1,n => qsum (List.range n) (fun i => r i * powerCoeff r k (n-(i+1)))
theorem convolution (p : Rat) (hp : 0 < p) (k n : Nat) :
    qsum (blocks k n) (linearWord p) = powerCoeff (renewal p) k n := by
  induction k generalizing n with
  | zero =>
    rw [blocks,powerCoeff]
    split
    · simp [qsum,linearWord,wt,evalWord,Rat.mul_one,Rat.add_zero,Rat.div_def]; decide +kernel
    · rfl
  | succ k ih =>
    rw [blocks,powerCoeff,qFlat]
    apply qCong
    intro i _
    dsimp only
    rw [qFlat,renewalWord p hp,← ih]
    let t := blocks k (n-(i+1))
    let d := qsum t (linearWord p)
    have eq (w : Word) (hw : w ∈ trajectories i) :
        qsum (t.map (glue w)) (linearWord p) =
          (d * ((8:Rat)^(i+1))⁻¹) * unscaled p w := by
      have h := (allOrdinary i w).mp hw
      unfold qsum
      rw [List.map_map]
      change qsum t (fun y => linearWord p (glue w y)) = _
      simp only [multiplicative p w _ h.2,h.1]
      rw [qScale,Rat.div_def]
      change _ * d = _
      grind
    rw [qCong _ eq,qScale,Rat.div_def]
    unfold d t qsum
    grind
#print axioms convolution
end Ant


-- Marking

namespace Ant
open Letter
theorem qPerm {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → Rat) :
    qsum xs f = qsum ys f := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [qsum] at *; grind
  | swap => simp [qsum]; grind
  | trans _ _ ih jh => exact ih.trans jh
def qPoint (f : Word → Rat) (i : Nat) (w : Word) : Rat :=
  if w[i]? = some reset then f w else 0
theorem qSlices (f : Word → Rat) (hf : ∀ w, reset ∈ w → f (turn w) = f w)
    (n i : Nat) (hi : i < n) :
    qsum (words n) (qPoint f i) = qsum (words n) (qPoint f 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih (by omega), ← qPerm (turns n) (qPoint f i)]
    unfold qsum
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro w hw
    rw [exhaustive] at hw
    cases w with
    | nil => simp at hw; omega
    | cons a w =>
      simp only [List.length_cons] at hw
      have lt : i < w.length := by omega
      simp only [qPoint,Function.comp_apply,List.getElem?_cons_succ,turn,
        List.getElem?_append_left lt]
      split
      · rename_i h
        have hm : reset ∈ w := List.mem_of_getElem? h
        exact (hf (a::w) (by simp [hm])).symm
      · rfl

theorem qAdd {α : Type} (xs : List α) (f g : α → Rat) :
    qsum xs (fun a => f a + g a) = qsum xs f + qsum xs g := by
  induction xs with
  | nil => simp [qsum,Rat.add_zero]
  | cons x xs ih => simp only [qsum,List.map_cons,List.sum_cons] at *; grind
theorem qConst {α : Type} (xs : List α) (v : Rat) :
    qsum xs (fun _ => v) = (xs.length:Rat)*v := by
  induction xs with
  | nil => simp [qsum,Rat.zero_mul]
  | cons x xs ih =>
    simp only [qsum,List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add] at *
    grind
theorem qSwap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    qsum xs (fun x => qsum ys (f x)) = qsum ys (fun y => qsum xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = qsum ys (fun _ => 0)
    rw [qConst,Rat.mul_zero]
  | cons x xs ih =>
    change qsum ys (f x) + qsum xs _ =
      qsum ys (fun y => f x y + qsum xs (fun a => f a y))
    rw [qAdd,ih]
theorem qCount (w : Word) (v : Rat) :
    qsum (List.range w.length) (fun i => if w[i]? = some reset then v else 0) =
      (w.count reset : Rat)*v := by
  induction w with
  | nil => simp [qsum,Rat.zero_mul]
  | cons a w ih =>
    simp only [List.length_cons,List.range_succ_eq_map,List.count_cons,qsum,List.map_cons,
      List.map_map,Function.comp_def,List.getElem?_cons_succ,List.sum_cons] at *
    by_cases h : a = reset <;> simp [h,ih,Rat.natCast_add] <;> grind
theorem qFilter {α : Type} (xs : List α) (pr : α → Bool) (f : α → Rat) :
    qsum (xs.filter pr) f = qsum xs (fun w => if pr w then f w else 0) := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    cases h : pr w <;> simp [qsum,h,Rat.zero_add] at * <;> grind
#print axioms qSlices
def circuit (p : Rat) (w : Word) := wt p (cyclic w) w.length
def component (p : Rat) (k : Nat) (w : Word) :=
  if w.count reset = k then circuit p w else 0
theorem componentInv (p : Rat) (k : Nat) (w : Word) (h : reset ∈ w) :
    component p k (turn w) = component p k w := by
  cases w with
  | nil => rfl
  | cons a w =>
    have e : cyclic (a::w) = cyclic (w++[a]) := rotateAt [a] w h
    have t : (w++[a]).count reset = (a::w).count reset := by simp [List.count_append,List.count_cons]
    simp only [component,circuit,turn,t,e,List.length_append,List.length_cons,List.length_nil]
theorem markWeight (p : Rat) (k n : Nat) (hn : 0 < n) :
    (k:Rat)*qsum (words n) (component p k) =
      (n:Rat)*qsum (words n) (qPoint (component p k) (n-1)) := by
  let f := component p k
  let a := fun w i => qPoint f i w
  have u (w : Word) (hw : w ∈ words n) :
      (k:Rat) * f w = qsum (List.range n) (a w) := by
    have e := qCount w (f w)
    rw [(exhaustive _ _).mp hw] at e
    change _ = qsum (List.range n) (fun i => if w[i]? = some reset then f w else 0)
    rw [e]
    by_cases h : w.count reset = k
    · rw [h]
    · simp [f,component,h,Rat.mul_zero]
  have t (i : Nat) (hi : i ∈ List.range n) :
      qsum (words n) (fun w => a w i) = qsum (words n) (qPoint f (n-1)) := by
    exact (qSlices f (componentInv p k) n i (List.mem_range.mp hi)).trans
      (qSlices f (componentInv p k) n (n-1) (by omega)).symm
  rw [← qScale,qCong _ u,qSwap,qCong _ t,qConst,List.length_range]
theorem lastReset (w : Word) (n : Nat) (l : w.length = n) (h : 0 < n) :
    w[n-1]? = some reset ↔ terminal w := by
  cases e : w.reverse with
  | nil => simp at e; simp [e] at l; omega
  | cons a x =>
    have t : w = x.reverse ++ [a] := by simpa using congrArg List.reverse e
    have d : n-1 = x.reverse.length := by rw [t,List.length_append] at l; simp at l; simp; omega
    have m : w[n-1]? = some a := by rw [t,d,List.getElem?_append_right (by omega)];simp
    rw [m]
    constructor
    · intro he; exact Or.inr ⟨x.reverse,by simpa [Option.some.inj he] using t⟩
    · rintro (he|⟨y,hy⟩)
      · simp [he] at l; omega
      · rw [hy] at e; simp at e; exact congrArg some e.1.symm
#print axioms markWeight
#print axioms lastReset
theorem lastSlice (p : Rat) (k n : Nat) (hn : 0 < n) :
    qsum (words n) (qPoint (component p k) (n-1)) = qsum (blocks k n) (linearWord p) := by
  let pr := fun w : Word => decide (w.count reset = k ∧ w[n-1]? = some reset)
  have e : ((words n).filter pr).Perm (blocks k n) := by
    rw [List.perm_iff_count]
    intro w
    have nd := List.Nodup.sublist (List.filter_sublist (p:=pr)) (distinctWords n)
    rw [nd.count,(blockND k n).count]
    have eq : w ∈ (words n).filter pr ↔ w ∈ blocks k n := by
      simp only [List.mem_filter,exhaustive,pr,decide_eq_true_eq,blockSpec]
      by_cases h : w.length = n
      · rw [lastReset w n h hn]
      · simp [h]
    simp only [eq]
  rw [← qPerm e,qFilter]
  apply qCong
  intro w hw
  have h := (exhaustive n w).mp hw
  by_cases t : w[n-1]? = some reset
  · have u : cyclic w = evalWord w := by
      rcases (lastReset w n h hn).mp t with ht|⟨y,rfl⟩
      · simp [ht] at h; omega
      · exact anyCut y []
    simp [qPoint,component,circuit,linearWord,pr,t,u]
  · simp [qPoint,pr,t]
theorem logPiece (p : Rat) (hp : 0 < p) (k n : Nat) (hk : 0 < k) (hn : 0 < n) :
    qsum (words n) (component p k) =
      (n:Rat) * powerCoeff (renewal p) k n / (k:Rat) := by
  have e := markWeight p k n hn
  rw [lastSlice p k n hn,convolution p hp,Rat.mul_comm] at e
  have u : (k:Rat) ≠ 0 := Rat.ne_of_gt (show ((0:Nat):Rat) < (k:Rat) from
    Rat.natCast_lt_natCast.mpr hk)
  rw [← e,Rat.mul_div_cancel u]
#print axioms logPiece
end Ant


-- LogSeries

namespace Ant
open Letter
noncomputable def dLog (p : Rat) (n : Nat) : Rat :=
  qsum (List.range n) (fun i => (n:Rat) * powerCoeff (renewal p) (i+1) n / ((i+1 : Nat):Rat))
def polyWord (w : Word) (p : Rat) := if reset ∈ w then circuit p w else 0
theorem pickOne (n j : Nat) (v : Rat) :
    qsum (List.range n) (fun i => if j = i+1 then v else 0) =
      if 0 < j ∧ j ≤ n then v else 0 := by
  induction n with
  | zero => simp [qsum]; omega
  | succ n ih =>
    unfold qsum at *
    rw [List.range_succ,List.map_append,qCat,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    split <;> split <;> split <;> first | omega | grind
theorem dExpansion (p : Rat) (hp : 0 < p) (n : Nat) :
    dLog p n = qsum (words n) (fun w => polyWord w p) := by
  have e (i : Nat) (hi : i ∈ List.range n) :
      (n:Rat)*powerCoeff (renewal p) (i+1) n / ((i+1:Nat):Rat) =
        qsum (words n) (component p (i+1)) :=
    (logPiece p hp _ _ (Nat.succ_pos _) (Nat.lt_of_le_of_lt (Nat.zero_le _) (List.mem_range.mp hi))).symm
  unfold dLog
  rw [qCong _ e,qSwap]
  apply qCong
  intro w hw
  dsimp only [component,polyWord]
  rw [pickOne]
  have u := List.count_le_length (a:=reset) (l:=w)
  rw [(exhaustive _ _).mp hw] at u
  simp [u,List.count_pos_iff]
#print axioms dExpansion
end Ant


-- Integral

namespace Ant
abbrev Coefs := List Rat
def ev : Coefs → Rat → Rat
| [],_ => 0
| a::t,x => a+x*ev t x
def area : Coefs → Nat → Rat
| [],_ => 0
| a::t,j => a / ((j:Rat)+1) + area t (j+1)
def quotient (b : Rat) : Coefs → Coefs
| [] => []
| [_] => []
| _::c::t => ev (c::t) b :: quotient b (c::t)
theorem divDiff (s : Coefs) (b x : Rat) :
    ev s x - ev s b = (x-b) * ev (quotient b s) x := by
  induction s with
  | nil => simp [ev,quotient]; grind
  | cons a s ih =>
    cases s with
    | nil => simp [ev,quotient]; grind
    | cons c s =>
      rw [quotient]
      simp only [ev] at *
      grind
theorem shorter (a b : Rat) (s : Coefs) :
    (quotient b (a::s)).length = s.length := by
  induction s generalizing a with
  | nil => rfl
  | cons x s ih => rw [quotient,List.length_cons,ih]; rfl
theorem zeroEverywhere (n : Nat) (s : Coefs) (hs : s.length ≤ n) (b : Rat)
    (hz : ∀ x : Rat, b < x → ev s x = 0) : ∀ x : Rat, ev s x = 0 := by
  induction n generalizing s b with
  | zero => simp at hs; subst s; intro x; rfl
  | succ n ih =>
    cases s with
    | nil => intro x; rfl
    | cons a s =>
      let c := b+1
      have hc : b < c := by unfold c; grind
      have he := hz c hc
      have small : (quotient c (a::s)).length ≤ n := by rw [shorter];simp at hs;exact hs
      have eq (x : Rat) (h : c < x) : ev (quotient c (a::s)) x = 0 := by
        have e := divDiff (a::s) c x
        rw [hz x (by grind),he] at e
        have hh : x-c ≠ 0 := by grind
        have u := Rat.inv_mul_cancel _ hh
        grind
      intro x
      have e := divDiff (a::s) c x
      rw [ih _ small c eq x,he] at e
      grind
#print axioms zeroEverywhere
theorem areaZero (s : Coefs) (h : ∀ x : Rat, 0 < x → ev s x = 0)
    (j : Nat) : area s j = 0 := by
  induction s generalizing j with
  | nil => rfl
  | cons a s ih =>
    have u := zeroEverywhere _ _ (Nat.le_refl _) _ h 0
    simp [ev,Rat.zero_mul,Rat.add_zero] at u
    subst a
    have q (x : Rat) (hx : 0 < x) : ev s x = 0 := by
      have e := h x hx
      rw [ev] at e
      have t := Rat.inv_mul_cancel _ (Rat.ne_of_gt hx)
      grind
    rw [area,ih q,Rat.div_def,Rat.zero_mul,Rat.add_zero]
def plus : Coefs → Coefs → Coefs
| [], ys => ys
| x::xs, [] => x::xs
| x::xs, y::ys => (x+y)::plus xs ys
def smul (a : Rat) (xs : Coefs) := xs.map (fun x => a*x)
theorem evalPlus (xs ys : Coefs) (x : Rat) : ev (plus xs ys) x = ev xs x + ev ys x := by
  induction xs generalizing ys with
  | nil => simp [plus,ev,Rat.zero_add]
  | cons a xs ih =>
    cases ys with
    | nil => simp [plus,ev,Rat.add_zero]
    | cons b ys => simp only [plus,ev,ih]; grind
theorem areaPlus (xs ys : Coefs) (j : Nat) : area (plus xs ys) j = area xs j + area ys j := by
  induction xs generalizing ys j with
  | nil => simp [plus,area,Rat.zero_add]
  | cons a xs ih =>
    cases ys with
    | nil => simp [plus,area,Rat.add_zero]
    | cons b ys => simp only [plus,area,ih,Rat.div_def]; grind
theorem evalScale (a : Rat) (xs : Coefs) (x : Rat) : ev (smul a xs) x = a * ev xs x := by
  induction xs with
  | nil => simp [smul,ev,Rat.mul_zero]
  | cons b xs ih => simp only [smul,List.map_cons,ev] at *; grind
theorem areaScale (a : Rat) (xs : Coefs) (j : Nat) : area (smul a xs) j = a * area xs j := by
  induction xs generalizing j with
  | nil => simp [smul,area,Rat.mul_zero]
  | cons b xs ih =>
    simp only [smul,List.map_cons,area,Rat.div_def] at *
    rw [ih]; grind
theorem areaUnique (s t : Coefs) (h : ∀ x : Rat, 0 < x → ev s x = ev t x) :
    area s 0 = area t 0 := by
  have u := areaZero (plus s (smul (-1) t)) (by
    intro x hx
    rw [evalPlus,evalScale,h x hx]; grind) 0
  rw [areaPlus,areaScale] at u
  grind
#print axioms areaUnique
end Ant


-- Finite

namespace Ant
open Letter
def compPoly : Nat → Coefs
| 0 => [1]
| k+1 => plus (compPoly k) (smul (-1) (0::compPoly k))
def raiseX : Nat → Coefs → Coefs
| 0,s => s
| m+1,s => 0::raiseX m s
theorem evComp (p : Rat) (k : Nat) : ev (compPoly k) p = (1-p)^k := by
  induction k with
  | zero => simp [compPoly,ev,Rat.mul_zero,Rat.add_zero]
  | succ k ih => rw [compPoly,evalPlus,evalScale,ev,ih,Rat.pow_succ];grind
theorem areaComp (m k : Nat) : area (compPoly k) m = integral m k := by
  induction k generalizing m with
  | zero => simp [compPoly,area,integral,Rat.add_zero]
  | succ k ih =>
    rw [compPoly,areaPlus,areaScale,area,ih,ih,integral,Rat.div_def,Rat.zero_mul]
    grind
theorem evRaise (p : Rat) (m : Nat) (s : Coefs) :
    ev (raiseX m s) p = p^m * ev s p := by
  induction m with
  | zero => simp [raiseX,Rat.one_mul]
  | succ m ih => rw [raiseX,ev,ih,Rat.pow_succ];grind
theorem areaRaise (j m : Nat) (s : Coefs) :
    area (raiseX m s) j = area s (j+m) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [raiseX,area,ih,Rat.div_def,Rat.zero_mul,Rat.zero_add,show j+1+m=j+(m+1) by omega]
def polyOf (w : Word) : Coefs :=
  if reset ∈ w then
    smul ((cyclic w).v / (8:Rat)^w.length) (raiseX (cyclic w).m (compPoly (cyclic w).k))
  else []
theorem evWord (p : Rat) (w : Word) : ev (polyOf w) p = polyWord w p := by
  unfold polyOf polyWord
  split
  · rw [evalScale,evRaise,evComp]
    simp only [circuit,wt,Rat.div_def];grind
  · rfl
theorem areaWord (w : Word) : area (polyOf w) 0 = raw w := by
  unfold polyOf
  split
  · rename_i h
    rw [areaScale,areaRaise,Nat.zero_add,areaComp,integralWord w h]
    simp only [Rat.div_def];grind
  · rename_i h; simp [raw,h,area]
def combined : List Word → Coefs
| [] => []
| w::ws => plus (polyOf w) (combined ws)
theorem evCombined (p : Rat) (ws : List Word) :
    ev (combined ws) p = qsum ws (fun w => polyWord w p) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [combined,evalPlus,evWord,ih];rfl
theorem areaCombined (ws : List Word) : area (combined ws) 0 = qsum ws raw := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [combined,areaPlus,areaWord,ih];rfl
def represents (n : Nat) (s : Coefs) := ∀ p : Rat, 0 < p → ev s p = dLog p n
theorem existsPoly (n : Nat) : represents n (combined (words n)) := by
  intro p h
  rw [evCombined,dExpansion p h]
theorem partialIdentity (n : Nat) (s : Coefs) (h : represents n s) :
    area s 0 = signedPartial n := by
  rw [areaUnique s (combined (words n)) (fun p hp => (h p hp).trans (existsPoly n p hp).symm),
      areaCombined,telescopes]
  rfl
theorem finiteIdentity (n : Nat) (s t : Coefs) (hs : represents n s) (ht : represents (n+1) t) :
    term (n+1) = area t 0 - area s 0 := by
  rw [partialIdentity _ _ hs,partialIdentity _ _ ht,signedPartial]
  grind
#print axioms existsPoly
#print axioms partialIdentity
#print axioms finiteIdentity
end Ant


-- Variation

namespace Ant.BV
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
def times (a : R) : Nat → R
| 0 => 0
| n+1 => times a n + a
def small (f : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n ≥ N, f n < ε
def tends (f : Nat → R) (c : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n ≥ N, c-ε < f n ∧ f n < c+ε
structure Profile (a t : Nat → R) : Prop where
  pos : ∀ n, 0 ≤ a n
  mono : ∀ n, a (n+1) ≤ a n
  tail : ∀ n, t n = a n + t (n+1)
  bound : ∀ n, 0 ≤ t n
  vanishes : small t
theorem monotoneTimes (a b : R) (h : a ≤ b) (n : Nat) :
    times a n ≤ times b n := by
  induction n with
  | zero => simp [times]; grind
  | succ n ih => simp only [times]; grind
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem timesAdd (a : R) (m n : Nat) :
    times a (m+n) = times a m + times a n := by
  induction n with
  | zero => rw [Nat.add_zero,times]; grind
  | succ n ih => rw [← Nat.add_assoc]; simp only [times,ih]; grind
def err (a : Nat → R) (n : Nat) := times (a n) (n+1)
def reserve (a t : Nat → R) (n : Nat) := err a n + t (n+1)+t (n+1)
theorem variationStep {a t : Nat → R} (h : Profile a t) (n : Nat) :
    let delta := err a (n+1) - err a n
    let budget := reserve a t n - reserve a t (n+1)
    (-budget ≤ delta ∧ delta ≤ budget) := by
  have m := monotoneTimes _ _ (h.mono n) (n+1)
  have ht := h.tail (n+1)
  have u := h.pos (n+1)
  have e : err a (n+1) = times (a (n+1)) (n+1) + a (n+1) := rfl
  change times (a (n+1)) (n+1) ≤ err a n at m
  unfold reserve
  grind
#print axioms variationStep
theorem copiesMono (x : R) (hx : 0 ≤ x) (m n : Nat) (h : m ≤ n) :
    times x m ≤ times x n := by
  induction n with
  | zero => have t : m = 0 := by omega
            subst m; grind
  | succ n ih =>
    by_cases e : m = n+1
    · rw [e]; grind
    · have q := ih (by omega)
      conv => rhs; rw [times]
      grind
theorem portion {a t : Nat → R} (h : Profile a t) (b l : Nat) :
    times (a (b+l)) (l+1) + t (b+l+1) ≤ t b := by
  induction l with
  | zero =>
    have e := h.tail b
    simp only [Nat.add_zero,times]; grind
  | succ l ih =>
    have e := h.tail (b+l+1)
    have m := monotoneTimes _ _ (h.mono (b+l)) (l+1)
    rw [← Nat.add_assoc b l 1]
    rw [times]
    grind
theorem estimate {a t : Nat → R} (h : Profile a t) (n : Nat) :
    0 ≤ err a n ∧ err a n ≤ reserve a t n ∧
    reserve a t n ≤ t (n/2)+t (n/2) := by
  let b := n/2
  let l := n-b
  have q := portion h b l
  rw [show b+l=n by unfold l b;omega] at q
  have m := copiesMono _ (h.pos n) (n+1) ((l+1)+(l+1)) (by unfold l b; omega)
  rw [timesAdd _ (l+1) (l+1)] at m
  have u := copiesMono _ (h.pos n) 0 (n+1) (Nat.zero_le _)
  rw [times] at u
  have r := h.bound (n+1)
  unfold reserve err
  unfold b at q
  grind
variable [DecidableLE R]
def variation (f : Nat → R) : Nat → R
| 0 => 0
| n+1 => variation f n + (if f n ≤ f (n+1) then f (n+1)-f n else f n-f (n+1))
def absoluteCauchy (f : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n ≥ N, ∀ m ≥ n,
    0 ≤ variation f m - variation f n ∧ variation f m - variation f n < ε
theorem residual {f a b t u : Nat → R} {c : R}
    (ha : Profile a t) (hb : Profile b u)
    (hf : ∀ n, f n = c + err a n - err b n) (n m : Nat) (h : n ≤ m) :
    0 ≤ variation f m - variation f n ∧
    variation f m - variation f n + (reserve a t m + reserve b u m) ≤
      reserve a t n + reserve b u n := by
  induction m with
  | zero =>
    have e : n = 0 := by omega
    subst n; grind
  | succ m ih =>
    by_cases e : n = m+1
    · subst n; grind
    have z := ih (by omega)
    have x := variationStep ha m
    have y := variationStep hb m
    have q := hf m
    have r := hf (m+1)
    rw [variation]
    split <;> grind
theorem convergence {f a b t u : Nat → R} {c : R}
    (ha : Profile a t) (hb : Profile b u)
    (hf : ∀ n, f n = c + err a n - err b n)
    (dense : ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ δ+δ+δ+δ < ε) :
    tends f c ∧ absoluteCauchy f := by
  have shrinking : small (fun n => reserve a t n + reserve b u n) := by
    intro ε he
    obtain ⟨δ,hd,hl⟩ := dense ε he
    obtain ⟨N,hN⟩ := ha.vanishes δ hd
    obtain ⟨M,hM⟩ := hb.vanishes δ hd
    refine ⟨2*(N+M),?_⟩
    intro n hn
    have x := hN (n/2) (by omega)
    have y := hM (n/2) (by omega)
    have i := estimate ha n
    have j := estimate hb n
    grind
  constructor
  · intro ε he
    obtain ⟨N,hN⟩ := shrinking ε he
    refine ⟨N,?_⟩
    intro n hn
    have x := hN n hn
    have i := estimate ha n
    have j := estimate hb n
    rw [hf]
    grind
  · intro ε he
    obtain ⟨N,hN⟩ := shrinking ε he
    refine ⟨N,?_⟩
    intro n hn m hm
    have x := hN n hn
    have i := estimate ha m
    have j := estimate hb m
    have z := residual ha hb hf n m hm
    grind
#print axioms convergence
def ps (a : Nat → R) : Nat → R
| 0 => 0
| n+1 => ps a n + a n
def increasing (f : Nat → R) := ∀ n, f n ≤ f (n+1)
def bounded (f : Nat → R) := ∃ C, ∀ n, f n ≤ C
def complete (R : Type) [CommRing R] [LE R] [LT R] :=
  ∀ f : Nat → R, increasing f → bounded f → ∃ c : R, tends f c
omit [DecidableLE R] in
theorem upwards {f : Nat → R} (h : increasing f) (n m : Nat) (hn : n ≤ m) :
    f n ≤ f m := by
  induction m with
  | zero =>
    have e : n = 0 := by omega
    subst n; grind
  | succ m ih =>
    by_cases e : n = m+1
    · subst n; grind
    have u := ih (by omega)
    have v := h m
    grind
omit [DecidableLE R] in
theorem profileOfBound (hc : complete R) (a : Nat → R)
    (hp : ∀ n, 0 ≤ a n) (hm : ∀ n, a (n+1) ≤ a n) (h : bounded (ps a)) :
    ∃ t, Profile a t := by
  have inc : increasing (ps a) := by
    intro n; have q := hp n; rw [ps]; grind
  obtain ⟨c,lim⟩ := hc _ inc h
  refine ⟨fun n => c - ps a n,hp,hm,?_,?_,?_⟩
  · intro n; rw [ps]; grind
  · intro n
    apply Classical.byContradiction
    intro hh
    have q : 0 < ps a n - c := by grind
    obtain ⟨m,e⟩ := lim _ q
    have x := e (n+m) (by omega)
    have y := upwards inc n (n+m) (by omega)
    grind
  · intro ε he
    obtain ⟨m,e⟩ := lim ε he
    refine ⟨m,?_⟩
    intro n hn
    have x := e n hn
    grind
theorem absoluteLimit {f a b t u : Nat → R} {c : R}
    (ha : Profile a t) (hb : Profile b u)
    (hf : ∀ n, f n = c + err a n - err b n)
    (hc : complete R) : ∃ L, tends (variation f) L := by
  apply hc
  · intro n
    have x := (residual ha hb hf n (n+1) (by omega)).1
    grind
  · refine ⟨reserve a t 0 + reserve b u 0,?_⟩
    intro n
    have h := (residual ha hb hf 0 n (Nat.zero_le _)).2
    rw [variation] at h
    have x := estimate ha n
    have y := estimate hb n
    grind
#print axioms profileOfBound
#print axioms absoluteLimit
end Ant.BV


-- Transfer


namespace Ant.BV
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] [DecidableLE R]
def mag (x : R) := if 0 ≤ x then x else -x
def massThrough (ι : Rat → R) : Nat → R
| 0 => 0
| n+1 => massThrough ι n + mag (ι (term (n+1)))
theorem toJump (x y z u v : R) (h : y = x + z) :
    u + v + mag z = u + (v + (if x ≤ y then y-x else x-y)) := by
  unfold mag
  split <;> split <;> grind
theorem shiftMass (ι : Rat → R) (plusMap : ∀ x y, ι (x+y) = ι x + ι y) (n : Nat) :
    massThrough ι (n+1) = mag (ι (term 1)) +
      variation (fun i => ι (signedPartial (i+1))) n := by
  induction n with
  | zero => rw [massThrough,massThrough,variation];grind
  | succ n ih =>
    rw [massThrough,ih,variation]
    exact toJump _ _ _ _ _ (plusMap (signedPartial (n+1)) (term (n+2)))
omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] [DecidableLE R] in
theorem limitShift (f : Nat → R) (c : R) (h : tends (fun n => f (n+1)) c) :
    tends f c := by
  intro ε he
  obtain ⟨N,t⟩ := h ε he
  refine ⟨N+1,?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact t n (by omega)
structure Inputs (ι : Rat → R) (c : R) (a b : Nat → R) : Prop where
  positiveA : ∀ n, 0 ≤ a n
  positiveB : ∀ n, 0 ≤ b n
  decreasingA : ∀ n, a (n+1) ≤ a n
  decreasingB : ∀ n, b (n+1) ≤ b n
  finiteA : bounded (ps a)
  finiteB : bounded (ps b)
  decomposition : ∀ n s, represents (n+1) s →
    ι (area s 0) = c + err a n - err b n
theorem conditional (ι : Rat → R) (plusMap : ∀ x y, ι (x+y) = ι x + ι y)
    (hc : complete R) (dense : ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ δ+δ+δ+δ < ε)
    (c : R) (a b : Nat → R) (h : Inputs ι c a b) :
    tends (fun n => ι (signedPartial n)) c ∧ ∃ L, tends (massThrough ι) L := by
  obtain ⟨t,ha⟩ := profileOfBound hc a h.positiveA h.decreasingA h.finiteA
  obtain ⟨u,hb⟩ := profileOfBound hc b h.positiveB h.decreasingB h.finiteB
  let f := fun i => ι (signedPartial (i+1))
  have hf (n : Nat) : f n = c + err a n - err b n := by
    have e := h.decomposition n _ (existsPoly (n+1))
    rw [partialIdentity _ _ (existsPoly (n+1))] at e
    exact e
  constructor
  · exact limitShift _ _ (convergence ha hb hf dense).1
  · obtain ⟨L,l⟩ := absoluteLimit ha hb hf hc
    refine ⟨mag (ι (term 1)) + L,limitShift _ _ ?_⟩
    intro ε he
    obtain ⟨N,e⟩ := l ε he
    refine ⟨N,?_⟩
    intro n hn
    dsimp only
    rw [shiftMass ι plusMap]
    have q := e n hn
    unfold f at q
    grind
#print axioms conditional
end Ant.BV


-- Spectral

namespace Ant.BV
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
def unit (f : R → R) : Prop := ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x ∧ f x ≤ 1
def basis (n : Nat) (x : R) : R := x^n
def kernel (n : Nat) (x : R) : R := basis n x - basis (n+1) x
theorem pm (n : Nat) (x : R) (h : 0 ≤ x) (l : x ≤ 1) :
    0 ≤ basis (n+1) x ∧ basis (n+1) x ≤ basis n x ∧ basis n x ≤ 1 := by
  induction n with
  | zero => simp [basis];grind
  | succ n ih =>
    have q : basis (n+2) x = basis (n+1) x * x := by unfold basis; grind
    have e := ih.1
    have r := ih.2
    have u := OrderedRing.mul_nonneg e h
    have v := OrderedRing.mul_le_mul_of_nonneg_left l e
    grind
theorem basisUnit (n : Nat) : unit (basis n : R → R) := by
  intro x a b
  have h := pm n x a b
  grind
theorem kernelUnit (n : Nat) : unit (kernel n : R → R) := by
  intro x a b
  have h := pm n x a b
  unfold kernel
  grind
theorem kernelDecrease (n : Nat) (x : R) (h : 0 ≤ x) (l : x ≤ 1) :
    kernel (n+1) x ≤ kernel n x := by
  have q : kernel (n+1) x = kernel n x * x := by
    unfold kernel basis
    grind
  have t := (kernelUnit n x h l).1
  have v := OrderedRing.mul_le_mul_of_nonneg_left l t
  grind
#print axioms kernelDecrease
-- Only test nonnegative functions bounded by 1 on [0,1].
-- No assumption of integrability for arbitrary unbounded functions.
def test (f : R → R) := ∃ n : Nat, f = basis n ∨ f = kernel n
structure Functional (R : Type) [CommRing R] [LE R] where
  apply : (R → R) → R
  pos : ∀ f, test f → unit f → 0 ≤ apply f
  mono : ∀ f g, test f → test g → unit f → unit g →
    (∀ x, 0 ≤ x → x ≤ 1 → f x ≤ g x) → apply f ≤ apply g
  split : ∀ f g h, test f → test g → test h → unit f → unit g → unit h →
    (∀ x, 0 ≤ x → x ≤ 1 → f x = g x + h x) → apply f = apply g + apply h
def coeff (L : Functional R) (n : Nat) := L.apply (kernel n)
theorem coeffPos (L : Functional R) (n : Nat) : 0 ≤ coeff L n :=
  L.pos _ ⟨n,.inr rfl⟩ (kernelUnit n)
theorem coeffMono (L : Functional R) (n : Nat) : coeff L (n+1) ≤ coeff L n :=
  L.mono _ _ ⟨n+1,.inr rfl⟩ ⟨n,.inr rfl⟩ (kernelUnit _) (kernelUnit _) (kernelDecrease n)
theorem coeffSum (L : Functional R) (n : Nat) :
    ps (coeff L) n + L.apply (basis n) = L.apply (basis 0) := by
  induction n with
  | zero => rw [ps];grind
  | succ n ih =>
    have e := L.split _ _ _ ⟨n,.inl rfl⟩ ⟨n,.inr rfl⟩ ⟨n+1,.inl rfl⟩ (basisUnit n) (kernelUnit n) (basisUnit (n+1))
      (by intro x _ _;unfold kernel;grind)
    rw [ps]
    unfold coeff at *
    grind
theorem coeffBound (L : Functional R) : bounded (ps (coeff L)) := by
  refine ⟨L.apply (basis 0),?_⟩
  intro n
  have e := coeffSum L n
  have t := L.pos _ ⟨n,.inl rfl⟩ (basisUnit n)
  grind
#print axioms coeffBound
variable [DecidableLE R]
structure Embedding (R : Type) [CommRing R] [LE R] [LT R] where
  toR : Rat → R
  zero : toR 0 = 0
  one : toR 1 = 1
  add : ∀ x y, toR (x+y) = toR x + toR y
  mul : ∀ x y, toR (x*y) = toR x * toR y
  strict : ∀ x y, x < y → toR x < toR y
theorem fromSpectrum (ι : Embedding R)
    (hc : complete R) (dense : ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ δ+δ+δ+δ < ε)
    (c : R) (upper lower : Functional R)
    (spec : ∀ n s, represents (n+1) s →
      ι.toR (area s 0) = c + times (upper.apply (kernel n)) (n+1)
                           - times (lower.apply (kernel n)) (n+1)) :
    tends (fun n => ι.toR (signedPartial n)) c ∧ ∃ L, tends (massThrough ι.toR) L :=
  conditional ι.toR ι.add hc dense c (coeff upper) (coeff lower)
    ⟨coeffPos upper,coeffPos lower,coeffMono upper,coeffMono lower,
      coeffBound upper,coeffBound lower,spec⟩
#print axioms fromSpectrum
end Ant.BV


-- Lowest

namespace Ant
open Direction Letter
def minusSeed : List Point := [step west,origin]
def shape (s : State) := s.pts = seed ∨ s.pts = minusSeed ∨ 2 < s.pts.length
def prize (s : State) : Int := if s.pts.length = 2 then (action s reset).v else 0
theorem grows (s : State) (a : Letter) (ha : a ∈ ordinary) :
    s.pts.length ≤ (action s a).pts.length := by
  cases a with
  | reset => exact False.elim ((show reset ∉ ordinary by decide) ha)
  | idle => exact Nat.le_refl _
  | add d => simp only [action,List.length_insert]; omega
  | shift d => simp only [action,List.length_insert,List.length_map]; omega
theorem shaped (s : State) (hs : shape s) (a : Letter) (ha : a ∈ ordinary) :
    shape (action s a) := by
  rcases hs with h|h|h
  · cases a with
    | add d | shift d => cases d <;> simp only [shape,action,h] <;> decide +kernel
    | _ => simp only [shape,action,h] <;> decide +kernel
  · cases a with
    | add d | shift d => cases d <;> simp only [shape,action,h] <;> decide +kernel
    | _ => simp only [shape,action,h] <;> decide +kernel
  · exact Or.inr (Or.inr (Nat.lt_of_lt_of_le h (grows s a ha)))
theorem shapeWord (w : Word) (hw : reset ∉ w) (s : State) (hs : shape s) :
    shape (w.foldl action s) := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih =>
    simp at hw
    have t : a ∈ ordinary := by
      cases a with
      | reset => exact False.elim (hw.1 rfl)
      | add d | shift d => cases d <;> decide
      | idle => decide
    exact ih hw.2 _ (shaped s hs a t)
theorem timesPrize (s t : State) : prize (combine s t) = s.v * prize t := by
  unfold prize
  simp only [combine,action]
  split <;> grind
theorem localSix (s : State) (hs : shape s) :
    mass ordinary (fun a => prize (action s a)) = 6*prize s := by
  by_cases l : 2 < s.pts.length
  · have h (a : Letter) (ha : a ∈ ordinary) : prize (action s a) = 0 := by
      have t := grows s a ha
      simp [prize,show (action s a).pts.length ≠ 2 by omega]
    unfold mass
    rw [List.map_congr_left (g:=fun _ => (0:Int)) h]
    have eq : (ordinary.map (fun _ => (0:Int))).sum = 0 := by decide +kernel
    simp [eq,prize,show s.pts.length ≠ 2 by omega]
  let t : State := {pts:=s.pts}
  have e : s = combine s t := by simp [combine,t]
  have u (a : Letter) : prize (action s a) = s.v * prize (action t a) := by
    rw [← timesPrize,← actComb,← e]
  have v : prize s = s.v * prize t := by rw [← timesPrize,← e]
  have sum (xs : List Letter) :
      mass xs (fun a => prize (action s a)) = s.v * mass xs (fun a => prize (action t a)) := by
    induction xs with
    | nil => simp [mass]
    | cons a xs ih =>
      simp only [mass,List.map_cons,List.sum_cons,u,Int.mul_add] at *
      rw [ih]
  have k : mass ordinary (fun a => prize (action t a)) = 6 * prize t := by
    unfold t
    rcases hs with h|h|h
    · rw [h]; decide +kernel
    · rw [h]; decide +kernel
    · contradiction
  rw [sum,k,v]; grind
#print axioms localSix
theorem fullPrize (n : Nat) :
    mass (trajectories n) (fun w => prize (evalWord w)) = 2*6^n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have q (xs : List Word) (h : ∀ w ∈ xs, reset ∉ w) :
        mass (xs.flatMap (fun w => ordinary.map (fun a => w ++ [a])))
          (fun w => prize (evalWord w)) = 6 * mass xs (fun w => prize (evalWord w)) := by
      induction xs with
      | nil => simp [mass]
      | cons w xs ih =>
        have t := ih (fun v hv => h v (by simp [hv]))
        have e := localSix (evalWord w) (shapeWord w (h w (by simp)) {} (.inl rfl))
        simp only [mass,List.flatMap_cons,List.map_append,catInt,List.map_map,
          Function.comp_def,evalWord,List.foldl_append,List.foldl_cons,List.foldl_nil,
          List.map_cons,List.sum_cons] at e t ⊢
        rw [e,t]; grind
    rw [trajectories,q _ (fun w hw => ((allOrdinary _ _).mp hw).2),ih,Int.pow_succ]
    grind
theorem singleZero (n : Nat) :
    qsum (trajectories n) (unscaled 0) = 2*6^n := by
  have e (w : Word) : unscaled 0 w = (prize (evalWord w) : Rat) := by
    have h : 2 ≤ (evalWord w).pts.length := (stateFacts w {} seedValid).1.2.2
    by_cases a : (evalWord w).pts.length = 2
    · simp [unscaled,prize,a,Rat.mul_one];grind
    · have b : (evalWord w).pts.length-2 = ((evalWord w).pts.length-3)+1 := by omega
      simp [unscaled,prize,a,b,Rat.pow_succ,Rat.mul_zero]
  have t (xs : List Word) : qsum xs (unscaled 0) =
      (mass xs (fun w => prize (evalWord w)) : Rat) := by
    induction xs with
    | nil => simp [mass,qsum]
    | cons w xs ih =>
      simp only [mass,qsum,List.map_cons,List.sum_cons,Rat.intCast_add,e] at *
      rw [ih]
  rw [t,fullPrize,Rat.intCast_mul,Rat.intCast_pow]
  rfl
#print axioms singleZero
end Ant


-- Edge

namespace Ant
def edgeR (i : Nat) := (2:Rat)*6^i / 8^(i+1)
theorem edgeVal (i : Nat) :
    edgeR i = ((trajectories i).map (unscaled 0)).sum / 8^(i+1) := by
  change _ = qsum _ _ / _
  rw [singleZero];rfl
theorem edgePower (k n : Nat) :
    qsum (blocks k n) (linearWord 0) = powerCoeff (edgeR) k n := by
  induction k generalizing n with
  | zero =>
    rw [blocks,powerCoeff]
    split
    · simp [qsum,linearWord,wt,evalWord,Rat.mul_one,Rat.add_zero,Rat.div_def]; decide +kernel
    · rfl
  | succ k ih =>
    rw [blocks,powerCoeff,qFlat]
    apply qCong
    intro i _
    dsimp only
    rw [qFlat,edgeVal,← ih]
    let t := blocks k (n-(i+1))
    let d := qsum t (linearWord 0)
    have eq (w : Word) (hw : w ∈ trajectories i) :
        qsum (t.map (glue w)) (linearWord 0) =
          (d * ((8:Rat)^(i+1))⁻¹) * unscaled 0 w := by
      have h := (allOrdinary i w).mp hw
      unfold qsum
      rw [List.map_map]
      change qsum t (fun y => linearWord 0 (glue w y)) = _
      simp only [multiplicative 0 w _ h.2,h.1]
      rw [qScale,Rat.div_def]
      change _ * d = _
      grind
    rw [qCong _ eq,qScale,Rat.div_def]
    unfold d t qsum
    grind

def P0 := powerCoeff edgeR
theorem ratioStep (i : Nat) : edgeR (i+1) = (3/4)*edgeR i := by
  unfold edgeR
  rw [Rat.pow_succ (6:Rat),Rat.pow_succ (8:Rat) (i+1)]
  simp only [Rat.div_def,Rat.inv_mul_rev]
  have h : (8:Rat)⁻¹ * 6 = 3*(4:Rat)⁻¹ := by decide +kernel
  grind
theorem recP (k n : Nat) :
    P0 (k+1) (n+1) = (1/4)*P0 k n + (3/4)*P0 (k+1) n := by
  unfold P0
  rw [powerCoeff,powerCoeff,List.range_succ_eq_map]
  have t : edgeR 0 = 1/4 := by decide +kernel
  simp only [qsum,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
    Nat.succ_sub_succ_eq_sub,Nat.sub_zero,t,ratioStep]
  rw [← show ∀ (l : List Nat) (f : Nat → Rat), qsum l (fun i => 3/4*f i) =
    3/4 * (l.map f).sum from fun l f => qScale l f (3/4)]
  simp [qsum,Rat.mul_assoc]
#print axioms recP
theorem pBase (n : Nat) : P0 0 n = if n = 0 then 1 else 0 := rfl
theorem outP (n k : Nat) (h : n < k) : P0 k n = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [recP,ih k (by omega),ih (k+1) (by omega)]
      grind
theorem adjacent (n k : Nat) :
    ((n:Rat) - k)*P0 k n = 3*(k:Rat)*P0 (k+1) n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp;grind
    | succ k => rw [outP _ _ (by omega),outP _ _ (by omega)];grind
  | succ n ih =>
    cases k with
    | zero => simp [pBase]
    | succ k =>
      have a := ih k
      have b := ih (k+1)
      rw [recP k n,recP (k+1) n]
      simp only [Rat.natCast_add] at *
      grind
theorem singleP (n : Nat) : P0 1 (n+1) = edgeR n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [recP 0 _,pBase,ih,ratioStep]
    simp; grind
#print axioms adjacent
theorem qHead (n : Nat) (f : Nat → Rat) :
    qsum (List.range (n+1)) f = f 0 + qsum (List.range n) (fun i => f (i+1)) := by
  simp only [qsum,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,
    List.sum_cons]
theorem qFoot (n : Nat) (f : Nat → Rat) :
    qsum (List.range (n+1)) f = qsum (List.range n) f + f n := by
  simp only [qsum,List.range_succ,List.map_append,qCat,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Rat.add_zero]
theorem slide (n : Nat) (f : Nat → Rat) :
    qsum (List.range n) (fun i => f (i+1)) = qsum (List.range n) f + f n - f 0 := by
  have e := (qHead n f).symm.trans (qFoot n f)
  grind
theorem pTotal (n : Nat) :
    qsum (List.range (n+1)) (fun i => P0 (i+1) (n+1)) = 1/4 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have e (i : Nat) (_ : i ∈ List.range (n+2)) := recP i (n+1)
    rw [qCong _ e,qAdd,qScale,qScale]
    rw [qHead (n+1) (fun i => P0 i (n+1)),
      qFoot (n+1) (fun i => P0 (i+1) (n+1)),ih,pBase,outP (n+1) (n+2) (by omega)]
    simp;grind
theorem edgeMarked (n k : Nat) :
    qsum (words (n+1)) (component 0 (k+1)) = P0 (k+1) (n+1) + 3*P0 (k+2) (n+1) := by
  have e := markWeight 0 (k+1) (n+1) (by omega)
  rw [lastSlice _ _ _ (by omega),edgePower] at e
  have hu := adjacent (n+1) (k+1)
  have t : ((k+1:Nat):Rat) ≠ 0 := Rat.ne_of_gt
    (show ((0:Nat):Rat) < ((k+1:Nat):Rat) from Rat.natCast_lt_natCast.mpr (by omega))
  have zz := Rat.inv_mul_cancel _ t
  change ((k+1:Nat):Rat)*_ = ((n+1:Nat):Rat)*P0 (k+1) (n+1) at e
  grind
#print axioms edgeMarked
theorem edgeD (n : Nat) :
    ev (combined (words (n+1))) 0 = 1 - 3 * edgeR n := by
  have decomp (w : Word) (hw : w ∈ words (n+1)) :
      polyWord w 0 = qsum (List.range (n+1)) (fun i => component 0 (i+1) w) := by
    unfold component polyWord
    rw [pickOne]
    have r := List.count_le_length (a:=Letter.reset) (l:=w)
    rw [(exhaustive _ _).mp hw] at r
    simp [r,List.count_pos_iff]
  rw [evCombined,qCong _ decomp,qSwap]
  have m (i : Nat) (_ : i ∈ List.range (n+1)) := edgeMarked n i
  rw [qCong _ m,qAdd,qScale]
  have x := slide (n+1) (fun i => P0 (i+1) (n+1))
  rw [pTotal,singleP,outP (n+1) (n+2) (by omega)] at x
  rw [pTotal,x]
  grind
def deltaPoly (n : Nat) := plus (combined (words (n+1))) (smul (-1) (combined (words n)))
theorem edgeDelta (n : Nat) : ev (deltaPoly n) 0 = edgeR n := by
  unfold deltaPoly
  rw [evalPlus,evalScale,edgeD]
  cases n with
  | zero =>
    have u : ev (combined (words 0)) 0 = 0 := by
      rw [evCombined]
      simp [qsum,words,polyWord,Rat.add_zero]
    rw [u]
    have e : edgeR 0 = 1/4 := by decide +kernel
    rw [e];grind
  | succ n => rw [edgeD,ratioStep]; grind
theorem constantAll (n : Nat) :
    ev (deltaPoly n) 0 * 8^(n+1) = (2:Rat)*6^n := by
  rw [edgeDelta,edgeR,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))]
theorem nonzeroConstant (n : Nat) : 0 < ev (deltaPoly n) 0 := by
  rw [edgeDelta,edgeR,Rat.div_def]
  exact Rat.mul_pos (Rat.mul_pos (by decide) (Rat.pow_pos (by decide)))
    (Rat.inv_pos.mpr (Rat.pow_pos (by decide)))
theorem integratedDelta (n : Nat) : area (deltaPoly n) 0 = term (n+1) := by
  unfold deltaPoly
  rw [areaPlus,areaScale,finiteIdentity n _ _ (existsPoly _) (existsPoly _)]
  grind
#print axioms constantAll
#print axioms nonzeroConstant
#print axioms integratedDelta
end Ant


-- Windows

namespace Ant.BV
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
def windows (a : Nat → R) : Prop :=
  ∃ C : R, ∀ N : Nat, ∃ L : Functional R, L.apply (basis 0) ≤ C ∧
    ∀ i < N, a i = coeff L i
theorem windowFacts (a : Nat → R) (ha : windows a) :
    (∀ i, 0 ≤ a i) ∧ (∀ i, a (i+1) ≤ a i) ∧ bounded (ps a) := by
  obtain ⟨C,h⟩ := ha
  refine ⟨?_,?_,C,?_⟩
  · intro i
    obtain ⟨L,_,e⟩ := h (i+1)
    rw [e i (by omega)]
    exact coeffPos L i
  · intro i
    obtain ⟨L,_,e⟩ := h (i+2)
    rw [e i (by omega),e (i+1) (by omega)]
    exact coeffMono L i
  · intro N
    obtain ⟨L,l,e⟩ := h N
    have eq (k : Nat) (hk : k ≤ N) : ps a k = ps (coeff L) k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [ps,ps,ih (by omega),e k (by omega)]
    rw [eq N (by omega)]
    have b := coeffSum L N
    have p := L.pos _ ⟨N,.inl rfl⟩ (basisUnit N)
    grind
variable [DecidableLE R]
theorem fromWindows (ι : Embedding R)
    (hc : complete R) (dense : ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ δ+δ+δ+δ < ε)
    (c : R) (a b : Nat → R) (ha : windows a) (hb : windows b)
    (spec : ∀ n s, represents (n+1) s →
      ι.toR (area s 0) = c + err a n - err b n) :
    tends (fun n => ι.toR (signedPartial n)) c ∧ ∃ L, tends (massThrough ι.toR) L := by
  obtain ⟨u,v,w⟩ := windowFacts a ha
  obtain ⟨x,y,z⟩ := windowFacts b hb
  exact conditional ι.toR ι.add hc dense c a b ⟨u,x,v,y,w,z,spec⟩
#print axioms fromWindows
end Ant.BV


#print axioms Ant.finiteIdentity
#print axioms Ant.pathMSD
#print axioms Ant.unbounded
#print axioms Ant.BV.fromSpectrum
#print axioms Ant.constantAll
#print axioms Ant.nonzeroConstant
#print axioms Ant.integratedDelta
#print axioms Ant.BV.fromWindows
