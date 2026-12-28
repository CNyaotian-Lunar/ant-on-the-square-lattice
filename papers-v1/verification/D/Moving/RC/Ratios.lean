import SparseOrders
open Filter Topology
noncomputable section
namespace AntPole.Moving
def ratio (f : ℕ → ℂ) (n : ℕ) := f (n+1) / f n
def Regular (f : ℕ → ℂ) (a : ℂ) := Tendsto (ratio f) atTop (𝓝 a)

lemma nz {f : ℕ → ℂ} {a : ℂ} (ha : a ≠ 0) (hf : Regular f a) :
    ∀ᶠ n in atTop, f n ≠ 0 := by
  have he : ∀ᶠ n in atTop, ratio f n ≠ 0 := hf.eventually (isOpen_ne.mem_nhds ha)
  filter_upwards [he] with n h hn
  exact h (by simp [ratio,hn])

lemma mulFactor {f c : ℕ → ℂ} {a b : ℂ} (hf : Regular f a)
    (hc : Tendsto c atTop (𝓝 b)) (hb : b ≠ 0) :
    Regular (fun n => f n * c n) a := by
  have h1 := hc.comp (tendsto_add_atTop_nat 1)
  have h := Tendsto.mul hf (h1.div hc hb)
  rw [div_self hb,mul_one] at h
  exact h.congr' (Eventually.of_forall fun n => by
    simp only [ratio,Pi.div_apply,Function.comp_apply,div_eq_mul_inv,mul_inv_rev]
    ring)

def cut (g f : ℕ → ℂ) (n : ℕ) := f (n+1) - ratio g n * f n
lemma step {f g : ℕ → ℂ} {a b : ℂ} (hf : Regular f a) (hg : Regular g b)
    (ha : a ≠ 0) (hab : a ≠ b) : Regular (cut g f) a := by
  have he : cut g f =ᶠ[atTop] (fun n => f n * (ratio f n - ratio g n)) := by
    filter_upwards [nz ha hf] with n hn
    unfold cut
    rw [mul_sub,show f n * ratio f n = f (n+1) by unfold ratio; field_simp,mul_comm (f n)]
  have h1 := he.comp_tendsto (tendsto_add_atTop_nat 1)
  apply Tendsto.congr' _ (mulFactor hf (Tendsto.sub hf hg) (sub_ne_zero.mpr hab))
  filter_upwards [he,h1] with n hn hs
  exact congrArg₂ (· / ·) hs.symm hn.symm
end AntPole.Moving
#print axioms AntPole.Moving.step
