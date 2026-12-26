import Band
namespace Ant.Site
open Finset
noncomputable section
def meshAt (k n : ℕ) := (block origin k).image (fun z => (z.1*(n:ℤ),z.2*(n:ℤ)))
def mesh := meshAt 40
theorem meshSize (n : ℕ) : (mesh n).card ≤ 6561 :=
  card_image_le.trans (by rw [blockSize]; decide)
theorem meshCoord {n : ℕ} (hn : 0 < n) (z : ℤ) (a : z.natAbs ≤ 40*n) :
    ∃ k : ℤ, k.natAbs ≤ 40 ∧ (k*n-z).natAbs ≤ n := by
  have t : (0:ℤ) < n := by omega
  have u : z / (n:ℤ) < 41 := (Int.ediv_lt_iff_lt_mul t).mpr (by omega)
  have l : -40 ≤ z / (n:ℤ) := (Int.le_ediv_iff_mul_le t).mpr (by omega)
  have r := Int.emod_nonneg z t.ne'
  have s := Int.emod_lt_of_pos z t
  have m := Int.emod_add_mul_ediv z (n:ℤ)
  rw [mul_comm] at m
  exact ⟨_,show (z/(n:ℤ)).natAbs ≤ 40 by omega,by omega⟩
theorem meshIdx (i j : ℤ) (k : ℕ) (r : i.natAbs ≤ k) (t : j.natAbs ≤ k) :
    (i,j) ∈ block origin k := by rw [inBlock]; simp [near,origin,r,t]
theorem meshMem (n : ℕ) (z : Point) (k : ℕ) (h : z ∈ block origin k) :
    (z.1*(n:ℤ),z.2*(n:ℤ)) ∈ meshAt k n := by
  unfold meshAt
  exact mem_image_of_mem _ h
theorem meshExact (n : ℕ) (i j : ℤ) (k : ℕ) (r : i.natAbs ≤ k) (t : j.natAbs ≤ k) :
    (i*(n:ℤ),j*(n:ℤ)) ∈ meshAt k n := meshMem n (i,j) k (meshIdx i j k r t)
attribute [local irreducible] meshAt
theorem meshCover {n : ℕ} (hn : 0 < n) {z : Point} (a : radius origin z ≤ 40*n) :
    ∃ y ∈ mesh n, z ∈ block y n := by
  simp only [radius,origin] at a
  obtain ⟨i,r,l⟩ := meshCoord hn z.1 (by omega)
  obtain ⟨j,t,u⟩ := meshCoord hn z.2 (by omega)
  refine ⟨(i*(n:ℤ),j*(n:ℤ)),?_,?_⟩
  · unfold mesh
    exact meshExact n i j 40 r t
  · simp only [inBlock,near]; exact ⟨l,u⟩
#print axioms meshCover
end
end Ant.Site
