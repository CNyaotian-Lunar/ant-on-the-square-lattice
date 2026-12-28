import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
noncomputable section
open Filter Topology
namespace AntMoving
variable {I : Type*}

def wave (s : Finset I) (z c : I → ℂ) (n : ℕ) := ∑ i ∈ s, c i * z i ^ n

lemma step [DecidableEq I] {s : Finset I} (z c : I → ℂ) {u : I} (hu : u ∈ s) (n : ℕ) :
    wave (s.erase u) z (fun i => c i * (z i - z u)) n =
    wave s z c (n+1) - z u * wave s z c n := by
  unfold wave
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [← Finset.sum_erase_add _ (fun i => c i * z i ^ (n+1) - z u * (c i * z i ^ n)) hu]
  have hz : c u * z u ^ (n+1) - z u * (c u * z u ^ n) = 0 := by rw [pow_succ]; ring
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem isolate {z : I → ℂ} (unit : ∀ i, ‖z i‖ = 1) (sep : Function.Injective z)
    (N : ℕ → ℕ) (s : Finset I) (c : I → ℂ)
    (h : ∀ j < s.card, Tendsto (fun k => wave s z c (N k + j)) atTop (𝓝 0)) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    intro i hi
    by_cases hex : ∃ u ∈ s, u ≠ i
    · obtain ⟨u,hu,hui⟩ := hex
      have hh : ∀ j < (s.erase u).card, Tendsto
          (fun k => wave (s.erase u) z (fun l => c l * (z l - z u)) (N k + j)) atTop (𝓝 0) := by
        intro j hj
        rw [Finset.card_erase_of_mem hu] at hj
        have ht := (h (j+1) (by omega)).sub ((h j (by omega)).const_mul (z u))
        simpa only [step z c hu,← Nat.add_assoc,mul_zero,sub_zero] using ht
      have eq := ih _ (Finset.erase_ssubset hu) _ hh i (Finset.mem_erase.mpr ⟨hui.symm,hi⟩)
      exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr (sep.ne hui.symm))
    · have hs : s = {i} := by
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx => by_contra fun hn => hex ⟨x,hx,hn⟩,fun hx => hx.symm ▸ hi⟩
      subst s
      have ht := (h 0 (by simp)).norm
      have hl : Tendsto (fun _ : ℕ => ‖c i‖) atTop (𝓝 (0:ℝ)) := by
        simpa [wave,norm_mul,norm_pow,unit] using ht
      exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hl)


theorem blocks {s : Finset I} {q : ℕ} (size : s.card ≤ q)
    {z c : I → ℂ} (unit : ∀ i, ‖z i‖ = 1) (sep : Function.Injective z)
    (N : ℕ → ℕ)
    (h : ∀ j < q, Tendsto (fun k => wave s z c (N k + j)) atTop (𝓝 0)) :
    ∀ i ∈ s, c i = 0 :=
  isolate unit sep N s c (fun j hj => h j (hj.trans_le size))

theorem onSet {s : Finset I} {q : ℕ} (size : s.card ≤ q)
    {z c : I → ℂ} (unit : ∀ i, ‖z i‖ = 1) (sep : Function.Injective z)
    {J : Set ℕ} (starts : {n : ℕ | ∀ j < q, n+j ∈ J}.Infinite)
    (h : Tendsto (wave s z c) (atTop ⊓ 𝓟 J) (𝓝 0)) :
    ∀ i ∈ s, c i = 0 := by
  choose N hJ hN using starts.exists_gt
  apply blocks size unit sep N
  intro j hj
  apply h.comp (f := fun k => N k + j)
  apply tendsto_inf.mpr
  refine ⟨tendsto_atTop_mono (fun k => (hN k).le.trans (Nat.le_add_right (N k) j)) tendsto_id,?_⟩
  exact tendsto_principal.mpr (Eventually.of_forall fun k => hJ k j hj)

#check blocks
#check onSet
#print axioms onSet
end AntMoving

namespace AntMoving

/-- One offset is insufficient for two phases. -/
theorem shortBlock :
    ∃ z c : Bool → ℂ, Function.Injective z ∧ (∀ i, ‖z i‖ = 1) ∧ c true ≠ 0 ∧
      ∀ n : ℕ, wave Finset.univ z c (2*n) = 0 ∧ wave Finset.univ z c (2*n+1) = 2 := by
  let z : Bool → ℂ := fun i => if i then 1 else -1
  refine ⟨z,z,?_,?_,by simp [z],?_⟩
  · intro i j hij
    cases i <;> cases j <;> norm_num [z] at *
  · intro i
    cases i <;> simp [z]
  · intro n
    norm_num [wave,z,pow_succ,pow_mul]

#print axioms shortBlock
end AntMoving
