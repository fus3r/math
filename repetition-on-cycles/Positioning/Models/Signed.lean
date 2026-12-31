import Positioning.Models.Inputs

/-! Signed walk on a repeated sample, keeping the duplicate index
separate. Negative letters pass through the inverse core shift. -/
namespace Multiplicity.Models
open Layers Subgroup Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G K E A F J I L : Type} [Group G] [Group K] {κ : K →* G} {U : Subgroup G}
  {a : I → G} {H : I → Subgroup G}

abbrev Base (A F : Type) := (A × Bool) × F
abbrev Picks (A F J L : Type) := ((A × F) × J) ⊕ (L × Bool)
abbrev Idx (A F J : Type) := Base A F × J

def pos (i : Idx A F J) : (A × F) × J := ((i.1.1.1,i.1.2),i.2)

def flip (A F J : Type) : Equiv.Perm (Idx A F J) where
  toFun i := (((i.1.1.1,!i.1.1.2),i.1.2),i.2)
  invFun i := (((i.1.1.1,!i.1.1.2),i.1.2),i.2)
  left_inv _ := by simp
  right_inv _ := by simp

variable (κ : K →* G) (s : A × F → K) (u : Picks A F J L → G)

def shift (b : Base A F) : K :=
  if b.1.2 then s (b.1.1,b.2) else (s (b.1.1,b.2))⁻¹

def part (i : Idx A F J) : G :=
  if i.1.1.2 then u (.inl (pos i)) else MulAut.conj (κ (shift s i.1)) (u (.inl (pos i)))⁻¹

def step (i : Idx A F J) : G := part κ s u i * κ (shift s i.1)

theorem shift_flip (i : Idx A F J) :
    shift s (flip A F J i).1 = (shift s i.1)⁻¹ := by
  rcases i with ⟨⟨⟨b,_|_⟩,f⟩,j⟩ <;> simp [flip,shift]

theorem step_flip (i : Idx A F J) :
    step κ s u (flip A F J i) = (step κ s u i)⁻¹ := by
  rcases i with ⟨⟨⟨b,_|_⟩,f⟩,j⟩ <;>
    simp [step,flip,part,shift,pos,mul_assoc]

variable {κ u} {D : Picks A F J L → Subgroup G} (h : Spans κ U u D)
include h

theorem Spans.part_mem (i : Idx A F J) : part κ s u i ∈ D (.inl (pos i)) := by
  rw [part]; split
  · exact h.mem _
  · exact (mem_normalizer_iff.mp (h.stable _ _) _).mp ((D _).inv_mem (h.mem _))

theorem Spans.sep (b : Base A F) (i j : J) (hij : i ≠ j) :
    part κ s u (b,i) ∈ rotations κ ((part κ s u (b,i))⁻¹ * part κ s u (b,j)) := by
  have hn : (Sum.inl (pos (b,i)) : Picks A F J L) ≠ .inl (pos (b,j)) :=
    fun he => hij (congrArg Prod.snd (Sum.inl.inj he))
  simp only [part]
  split
  · exact (le_sup_left.trans (h.pair _ _ hn)) (h.mem _)
  · rw [← map_inv,inv_inv,← map_mul,rotates_conj]
    exact rotates_mem (Subgroup.inv_mem _ (h.backwards _ _ hn)) _

variable [Fintype K] [Fintype A] [Nonempty A] [Fintype F] [Nonempty F]
  [Fintype J] [Nonempty J] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {π : Rep G E} {p d n r : ℕ} {ε : ℝ} {X : Type} [Fintype X]

theorem Spans.bound (S : Stage p d n r κ U π)
    (he : 0 ≤ ε) (hm : Mixing (fun i : Idx A F J => shift s i.1) ε)
    (ρ : G →* Equiv.Perm X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    flow (fun i => ρ (step κ s u i)) f (fun x y =>
       ¬Fixed (ρ.comp κ) x ∨ ¬Fixed (ρ.comp κ) y) ≤
      loss ε (1/p) (Family.rate J ε p) (Layers.support f).card * mass f :=
  finite_bound ρ (shift s) (part κ s u) S.stable S.short S.rigid
    (fun i => h.small _ (h.part_mem s i)) (h.sep s) he hm S.prime S.byPrime
    (flip A F J) (step_flip κ s u) f hf

end
end Multiplicity.Models

