import TorusBound
namespace AntCycle
noncomputable section
variable {n L : ℕ}

def flat (a : Arc L) : Prop :=
  (tip a.1).1.val = a.1.1.1.val + (if a.1.2 then 1 else 0) ∧
  (tip a.1).2.val = a.1.1.2.val + (if a.1.2 then 0 else 1)

def leftRight (w : V (n+1) → Bool) (l : List (Arc (n+1))) : Prop :=
  ∃ u v : V (n+1), u.1.val = 0 ∧ v.1.val = n ∧ Walk w u l v ∧ ∀ a ∈ l, flat a

def channels (η : ℝ) (n : ℕ) (w : V (n+1) → Bool) : Prop :=
  ∃ paths : List (List (Arc (n+1))), η * n ≤ (paths.length:ℝ) ∧
    (∀ l ∈ paths, leftRight w l) ∧ (paths.flatten.map Prod.fst).Nodup

theorem flat_shift {w : V L → Bool} {u v : V L} {l : List (Arc L)}
    (hw : Walk w u l v) (hf : ∀ a ∈ l, flat a) :
    shift l = (v.1.val:ℤ) - (u.1.val:ℤ) := by
  induction l generalizing u with
  | nil => change u = v at hw; subst u; simp [shift]
  | cons a l ih =>
    have ha := (hf a (by simp)).1
    have he : dx a = ((dst a).1.val:ℤ) - ((src a).1.val:ℤ) := by
      unfold dx dst src
      cases h : a.2 <;> cases h' : a.1.2 <;> simp [h'] at ha ⊢ <;> omega
    rw [show shift (a::l) = dx a + shift l by simp [shift],he,hw.1,
      ih hw.2.2 (fun b hb => hf b (by simp [hb]))]
    ring

theorem stack {w : V (n+1) → Bool} {ps : List (List (Arc (n+1)))}
    (hw : ∀ l ∈ ps, leftRight w l) {M : ℝ} {f : V (n+1) → ℝ} (hm : ∀ x, |f x| ≤ M) :
    (ps.length:ℝ) * ((n:ℝ)-2*M) ≤ (ps.flatten.map (directed f)).sum ∧
    (ps.flatten.map (fun a => directed f a ^ 2)).sum =
      ((ps.flatten.map Prod.fst).map (cost w f)).sum := by
  induction ps with
  | nil => simp
  | cons l ps ih =>
    obtain ⟨u,v,hx,hy,h,hf⟩ := hw l (by simp)
    obtain ⟨h1,h2⟩ := ih (fun t ht => hw t (by simp [ht]))
    have he : shift l = n := by rw [flat_shift h hf,hx,hy]; simp
    simp only [List.flatten_cons,List.map_append,List.sum_append,List.length_cons,Nat.cast_add,
      Nat.cast_one,telescope f h,squares f h,h2,he,Int.cast_natCast,and_true]
    linarith [(abs_le.mp (hm u)).2,(abs_le.mp (hm v)).1]

theorem channel_energy {w : V (n+1) → Bool} {η M : ℝ} (hη : 0 ≤ η)
    (hw : channels η n w) (hn : 2*M ≤ (n:ℝ)) {f : V (n+1) → ℝ} (hm : ∀ x, |f x| ≤ M) :
    (η * n * ((n:ℝ)-2*M))^2 ≤ 2*((n:ℝ)+1)^2 * total w f := by
  obtain ⟨ps,hp,hc,he⟩ := hw
  obtain ⟨h1,h2⟩ := stack hc hm
  have h3 := (mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hn)).trans h1
  have hsq := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg hη (Nat.cast_nonneg n)) (sub_nonneg.mpr hn)) h3 2
  have hl := List.Nodup.of_map _ he
  have hs := Finset.sum_mul_sq_le_sq_mul_sq ps.flatten.toFinset (fun _ => (1:ℝ)) (directed f)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,List.toFinset_card_of_nodup hl] at hs
  simp only [
    List.sum_toFinset _ hl,h2] at hs
  have hlen : (ps.flatten.length:ℝ) ≤ 2*((n:ℝ)+1)^2 := by
    have h := he.length_le_card
    simp only [E,V,Fintype.card_prod,ZMod.card,List.length_map,Fintype.card_bool] at h
    rw [sq,mul_comm 2]
    exact_mod_cast h
  have hs' : ((ps.flatten.map Prod.fst).map (cost w f)).sum ≤ total w f := by
    rw [← List.sum_toFinset _ he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => nonneg w f e)
  have ht : 0 ≤ total w f := Finset.sum_nonneg (fun e _ => nonneg w f e)
  exact hsq.trans (hs.trans ((mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hlen ht)))
end
end AntCycle
#print axioms AntCycle.channel_energy

