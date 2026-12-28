import ClosedLink
open AntW AntTrial AntMean AntConstruct AntFace AntFlow
noncomputable section
namespace AntClosed
open scoped Classical
variable {w v : World} {f g z x : Site} {s : Shape} {M : ℕ}
def Good (w : World) (M : ℕ) := ∃ s : Shape, active w 0 = ↑s ∧ s.card ≤ M
def psi (w : World) := if h : (active w 0).Finite then avg 0 h.toFinset 0 else 0
def truncPsi (M : ℕ) (w : World) := if Good w M then psi w else 0
lemma psiEq (ha : active w 0 = ↑s) : psi w = avg 0 s 0 := by
  have h : (active w 0).Finite := ha.symm ▸ s.finite_toSet
  have he : h.toFinset = s := by ext; simp [ha]
  rw [psi,dif_pos h,he]
lemma boundPsi (h : Good w M) : |psi w| ≤ (M:ℝ)+1 := by
  obtain ⟨s,ha,hc⟩ := h
  have hp : (0:ℝ) < (part s 0).card := by exact_mod_cast partPos s 0
  rw [psiEq ha,avg,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm _ ((part s 0).card:ℝ)]
  apply AntCut.absBound (by positivity) le_rfl
  intro g hg
  have hh := distance (memPart.mp hg) (reflTouch 0)
  simp [near] at hh
  simp [V,alt]
  have hb : |g.2| ≤ (M:ℤ)+1 := by rw [abs_le];omega
  exact_mod_cast hb
lemma heightEq (ha : active w f = ↑s) : height psi f w = avg 0 s f := by
  have he := activeMove ha f
  rw [sub_self] at he
  have hh := avgMove 0 s f f
  rw [sub_self] at hh
  rw [AntFace.height,psiEq he,hh,sub_add_cancel]
lemma atSeal (ha : (active w f).Finite) (hz : w z = false) (hf : Touch z f) (hg : Touch z g) :
    height psi f w = height psi g w := by
  have he : active w f = ↑ha.toFinset := by simp
  have h := same (Link.via .start hz hf hg)
  rw [heightEq he,heightEq (h.symm.trans he)]
  exact avgJoin (by simp;exact ⟨hz,f,.start,hf⟩) hf hg

def Region (M : ℕ) := Finset.Icc (-(M:ℤ)) (M:ℤ) ×ˢ Finset.Icc (-(M:ℤ)) (M:ℤ)
lemma region : z ∈ Region M ↔ near M z := by simp [Region,near,and_assoc]
lemma accessible (ha : active w 0 = ↑s) (hc : s.card ≤ M)
    (h : Link w 0 g) (ht : Touch z g) : z ∈ Region (M+3) := by
  have hh := distance (activePath ha h) (reflTouch 0)
  have hx := ht true
  have hy := ht false
  rw [region]
  simp [near,axis] at *
  omega
lemma transfer (ha : active w 0 = ↑s) (hc : s.card ≤ M)
    (he : ∀ z ∈ Region (M+3), w z = v z) : active v 0 = ↑s := by
  have h (g : Site) : Link w 0 g ↔ Link v 0 g := by
    constructor
    · intro h
      induction h with
      | start => exact .start
      | via h hz hu hv ih => exact .via ih ((he _ (accessible ha hc h hu)).symm.trans hz) hu hv
    intro h
    induction h with
    | start => exact .start
    | via _ hz hu hv ih => exact .via ih ((he _ (accessible ha hc ih hu)).trans hz) hu hv
  apply Eq.trans _ ha
  ext z
  constructor
  · rintro ⟨hz,g,hg,ht⟩
    have hw := (h g).mpr hg
    exact ⟨(he _ (accessible ha hc hw ht)).trans hz,g,hw,ht⟩
  rintro ⟨hz,g,hg,ht⟩
  exact ⟨(he _ (accessible ha hc hg ht)).symm.trans hz,g,(h g).mp hg,ht⟩
lemma localGood (he : ∀ z ∈ Region (M+3), w z = v z) : Good w M ↔ Good v M :=
  ⟨fun ⟨s,ha,hc⟩ => ⟨s,transfer ha hc he,hc⟩,
   fun ⟨s,ha,hc⟩ => ⟨s,transfer ha hc (fun z h => (he z h).symm),hc⟩⟩
lemma cylinder (M : ℕ) : Cylinder (M+3) (truncPsi M) := by
  let W := Region (M+3)
  let F := fun x => truncPsi M (Site.extendOpen (Site.labels W) x)
  refine ⟨W,fun _ h => region.mp h,F,?_⟩
  funext w
  let v := Site.extendOpen (Site.labels W) (restrictW W w)
  have he : ∀ z ∈ W, w z = v z := fun z hz =>
    ((Site.labels W).injective.extend_apply (restrictW W w) (fun _ => true) ⟨z,hz⟩).symm
  change truncPsi M w = truncPsi M v
  rw [truncPsi,truncPsi,← localGood he]
  split
  next h =>
    obtain ⟨s,ha,hc⟩ := h
    rw [psiEq ha,psiEq (transfer ha hc he)]
  rfl
#print axioms cylinder
#print axioms atSeal
end AntClosed

