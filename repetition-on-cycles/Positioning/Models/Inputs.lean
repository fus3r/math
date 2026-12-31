import Positioning.Models.Concrete

/-! Private inputs and their core orbits, in the ambient group. -/
namespace Multiplicity.Models
open Layers Subgroup Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G K E A F J I L : Type} [Group G] [Group K] {κ : K →* G} {U : Subgroup G}
  {a : I → G} {H : I → Subgroup G}

structure Spans (κ : K →* G) (U : Subgroup G) (a : I → G) (H : I → Subgroup G) : Prop where
  mem : ∀ i, a i ∈ H i
  small : ∀ i, H i ≤ U
  stable : ∀ i k, κ k ∈ normalizer (H i : Set G)
  whole : ∀ i, H i ≤ rotations κ (a i)
  pair : ∀ i j, i ≠ j → H i ⊔ H j ≤ rotations κ ((a i)⁻¹ * a j)
  backwards : ∀ i j, i ≠ j → a i ∈ rotations κ (a i * (a j)⁻¹)

theorem rotates_le {x : G} {D : Subgroup G}
    (hd : ∀ k, κ k ∈ normalizer (D : Set G)) (hx : x ∈ D) :
    rotations κ x ≤ D := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨k,rfl⟩
  exact (mem_normalizer_iff.mp (hd k) x).mp hx

theorem rotates_mem {x y : G} (hy : y ∈ rotations κ x) (g : K) :
    MulAut.conj (κ g) y ∈ rotations κ x := by
  induction hy using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨b,rfl⟩ := hy
    change conj G (κ g) (conj G (κ b) x) ∈ _
    rw [← Layers.act,← map_mul]
    exact Subgroup.subset_closure (Set.mem_range_self _)
  | one => rw [map_one]; apply Subgroup.one_mem
  | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact Subgroup.mul_mem _ h₁ h₂
  | inv _ _ h => rw [map_inv]; exact Subgroup.inv_mem _ h

theorem rotates_conj (κ : K →* G) (x : G) (k : K) :
    rotations κ (MulAut.conj (κ k) x) = rotations κ x := by
  have he (y : G) (g : K) :
      rotations κ (MulAut.conj (κ g) y) ≤ rotations κ y := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨b,rfl⟩
    exact rotates_mem (Subgroup.subset_closure (Set.mem_range_self g)) b
  have hh := he (MulAut.conj (κ k) x) k⁻¹
  rw [← MulAut.mul_apply,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one,MulAut.one_apply] at hh
  exact le_antisymm (he _ _) hh

open Words Frames SemidirectProduct
variable {N B T : Type} [Fintype N] [DecidableEq N] [DecidableEq T]
  [Finite T] [Fintype I] {p m : ℕ} [Fact p.Prime] [Fintype B] [DecidableEq B]

def localPart (m : ℕ) (N : Type) (p : ℕ) [Fact p.Prime] [Fintype N] [DecidableEq N]
    (i : T) : Subgroup (Total m T N p) :=
  (localGroup m N p i).map (embed m T N p)

theorem spans {S : Finset (Op A B)} {P : Params A B I N (ZMod p)}
    (hP : Rule m S P) (hs : 1 ∈ S) (label : I → T) :
    Spans (root m T (B × N) p) (privatePart m (B × N) p label)
      (fun i => embed m T (B × N) p (sample m P label i)) (fun i => localPart m (B × N) p (label i)) where
  mem i := mem_map_of_mem _ (entry_mem _ _)
  small i := map_mono (local_le (mem_image_of_mem _ (mem_univ i)))
  stable i := normalizes (fun g _ h => rotate_local g h)
  whole i := by
    rw [root,embed,rotates_inl]
    exact map_mono (hP.whole hs label i)
  pair i j h := by
    rw [← map_inv,← map_mul,root,embed,rotates_inl,localPart,localPart,← Subgroup.map_sup]
    exact map_mono (hP.two hs label h)
  backwards i j h := by
    rw [← map_inv,← map_mul,root,embed,rotates_inl]
    exact mem_map_of_mem _ (hP.reversed hs label h)

end
end Multiplicity.Models

