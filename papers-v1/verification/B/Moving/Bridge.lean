import Moving
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.FieldSimp
open Filter Topology
noncomputable section
namespace AntMoving
variable {I : Type*}

lemma small {z : ℂ} (m : ℤ) (hz : ‖z‖ < 1 ∨ (‖z‖ = 1 ∧ m < 0)) :
    Tendsto (fun n : ℕ => (n:ℂ)^m * z^n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_mul,norm_zpow,Complex.norm_natCast,norm_pow]
  have neg (h : m < 0) : Tendsto (fun n : ℕ => (n:ℝ)^m) atTop (𝓝 0) :=
    (tendsto_zpow_atTop_zero h).comp tendsto_natCast_atTop_atTop
  rcases hz with h|⟨h,hneg⟩
  · by_cases hm : m < 0
    · simpa using (neg hm).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) h)
    · lift m to ℕ using le_of_not_gt hm
      simpa using tendsto_pow_const_mul_const_pow_of_lt_one m (norm_nonneg z) h
  · simpa [h] using neg hneg

lemma decay {z c : ℂ} {m k : ℤ} {A : ℕ → ℂ}
    (h : Tendsto (fun n : ℕ => (n:ℂ)^m * A n) atTop (𝓝 c))
    (hz : ‖z‖ < 1 ∨ (‖z‖ = 1 ∧ k < m)) :
    Tendsto (fun n : ℕ => (n:ℂ)^k * A n * z^n) atTop (𝓝 0) := by
  have hl := (small (k-m) (z:=z) (by simpa using hz)).mul h
  rw [zero_mul] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [zpow_sub₀ hn']
  field_simp

lemma leading {z c : ℂ} {k : ℤ} {A : ℕ → ℂ}
    (h : Tendsto (fun n : ℕ => (n:ℂ)^k * A n) atTop (𝓝 c)) (hz : ‖z‖ = 1) :
    Tendsto (fun n : ℕ => c*z^n - (n:ℂ)^k * A n * z^n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [← sub_mul,norm_mul,norm_pow,hz,one_pow,mul_one,sub_self,norm_zero] using
    (tendsto_const_nhds (x:=c) |>.sub h).norm

theorem obstruction {s : Finset I} (hs : s.Nonempty) {q : ℕ} (size : s.card ≤ q)
    {J : Set ℕ} (starts : {n : ℕ | ∀ j < q, n+j ∈ J}.Infinite)
    (b c : I → ℂ) (m : I → ℤ) (A : I → ℕ → ℂ)
    (sep : Set.InjOn b s) (base : ∀ i ∈ s, b i ≠ 0) (nz : ∀ i ∈ s, c i ≠ 0)
    (laurent : ∀ i ∈ s, Tendsto (fun n : ℕ => (n:ℂ)^(m i) * A i n) atTop (𝓝 (c i)))
    (eq : ∀ᶠ n in atTop ⊓ 𝓟 J, ∑ i ∈ s, A i n * b i ^ n = 0) : False := by
  classical
  obtain ⟨u,hu,hmax⟩ := s.exists_max_image (fun i => ‖b i‖) hs
  let R := ‖b u‖
  have hr : 0 < R := norm_pos_iff.mpr (base u hu)
  have hr' : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let t := s.filter fun i => ‖b i‖ = R
  obtain ⟨v,hv,hmin⟩ := t.exists_min_image m ⟨u,Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
  let k := m v
  let main := fun i => ‖b i‖ = R ∧ m i = k
  let d := s.filter main
  have hd : v ∈ d := Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2,rfl⟩
  let z := fun i => b i / (R:ℂ)
  have unit (i : I) (hi : ‖b i‖ = R) : ‖z i‖ = 1 := by
    simp only [z,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hi,div_self hr.ne']
  let err := fun i (n : ℕ) =>
    (if main i then c i * z i ^ n else 0) - (n:ℂ)^k * A i n * z i ^ n
  have he : ∀ i ∈ s, Tendsto (err i) atTop (𝓝 0) := by
    intro i hi
    by_cases hl : main i
    · simp only [err,if_pos hl]
      rw [← hl.2]
      exact leading (laurent i hi) (unit i hl.1)
    · simp only [err,if_neg hl,zero_sub]
      have hsmall : ‖z i‖ < 1 ∨ (‖z i‖ = 1 ∧ k < m i) := by
        rcases lt_or_eq_of_le (hmax i hi) with hm|hm
        · left
          simp only [z,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_lt_one hr]
          exact hm
        · exact Or.inr ⟨unit i hm,lt_of_le_of_ne (hmin i (Finset.mem_filter.mpr ⟨hi,hm⟩))
            (fun h => hl ⟨hm,h.symm⟩)⟩
      simpa using (decay (laurent i hi) hsmall).neg
  have hsum := tendsto_finset_sum (f := err) (a := fun _ => 0) s he
  rw [Finset.sum_const_zero] at hsum
  have hw : Tendsto (wave d z c) (atTop ⊓ 𝓟 J) (𝓝 0) := by
    apply (hsum.mono_left inf_le_left).congr'
    filter_upwards [eq] with n hn
    simp only [err,Finset.sum_sub_distrib,wave,d,Finset.sum_filter]
    have heq : ∑ i ∈ s, (n:ℂ)^k * A i n * z i ^ n = 0 := by
      calc
        _ = (n:ℂ)^k * (∑ i ∈ s, A i n * b i ^ n) / (R:ℂ)^n := by
          rw [Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          unfold z
          rw [div_pow]
          ring
        _ = 0 := by rw [hn,mul_zero,zero_div]
    rw [heq,sub_zero]
  have hsub : d ⊆ s := Finset.filter_subset _ _
  have hw' : Tendsto (wave d.attach (fun i => z i.val) (fun i => c i.val))
      (atTop ⊓ 𝓟 J) (𝓝 0) := by
    apply hw.congr'
    exact Eventually.of_forall fun n => (Finset.sum_attach d (fun i => c i * z i ^ n)).symm
  have hinj : Function.Injective (fun i : d => z i.val) := by
    intro i j hij
    apply Subtype.ext
    exact sep (hsub i.property) (hsub j.property) ((div_left_inj' hr').mp hij)
  have hz := onSet (s := d.attach) (by rw [Finset.card_attach]; exact (Finset.card_le_card hsub).trans size)
    (fun i => unit i.val (Finset.mem_filter.mp i.property).2.1) hinj starts hw'
  exact nz v (hsub hd) (hz ⟨v,hd⟩ (Finset.mem_attach _ _))

#check obstruction
#print axioms obstruction
end AntMoving

