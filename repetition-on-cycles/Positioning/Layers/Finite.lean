import Positioning.Layers.Bound
import Positioning.Layers.Transition

/-!
The finite form of the bad-summand estimate, before taking any limit
of the prime. The support size is charged once, independently of the
height and number of filtration blocks.
-/
namespace Multiplicity.Layers
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X Y I D K : Type*}

variable {G : Type*} [Group G] [Group K]

variable {B J : Type*} {κ : K →* G} {A : Chain κ}

namespace Family

variable (W : Family A B J) (ρ : G →* Equiv.Perm X)

variable [Fintype B] [Nonempty B] [Fintype J] [Nonempty J] [Fintype K] [Fintype X]
    {ε : ℝ} {p : ℕ}

theorem rises_bound (he : 0 ≤ ε) (hs : Mixing W.core ε) (hp : p.Prime) (hk : ByPrime K p)
    (x : X) :
    (𝔼 i, flag (rises (A.height ρ) x (W.moves ρ i x))) ≤ rate J ε p := by
  by_cases hh : ∃ i, rises (A.height ρ) x (W.moves ρ i x)
  · obtain ⟨i,hi⟩ := hh
    have hu := A.max_height ρ (W.moves ρ i x)
    unfold rises at hi
    refine le_trans ?_ (W.transition ρ he hs hp hk (x := x) rfl (by omega) (W.moves ρ i x))
    refine expect_le_expect fun j _ => ?_
    by_cases hj : rises (A.height ρ) x (W.moves ρ j x)
    · rw [flag_true hj]
      unfold moves step
      rw [flag_true (A.rise_target ρ (j := W.core j) (k := W.core i)
        (W.inside j) (W.inside i) hj hi)]
    · rw [flag_false hj]
      unfold flag
      split <;> norm_num
  · push Not at hh
    simp only [flag_false (hh _),Fintype.expect_const]
    unfold rate; positivity

theorem block (he : 0 ≤ ε) (hs : Mixing W.core ε) (hp : p.Prime) (hk : ByPrime K p)
    (t : Fin (A.h+2) × Set X) (ht : t.1.val ≤ A.h) :
    Block (W.moves ρ) W.core (fun x => A.label ρ x = t) (Chain.onKeys (κ := κ) ρ)
      (A.cell ρ t.1.val) (A.key ρ t.1.val) (1/p) (rate J ε p) where
  transition x y hx _ := W.transition ρ he hs hp hk ((A.label_iff ρ).mp hx).1.symm ht y
  cells i x y _ _ _ _ := by
    unfold moves
    rw [← A.transport,← A.transport]
    exact (sets ρ _).injective.eq_iff
  small x y hx hy hn := by
    obtain ⟨he,hx'⟩ := (A.label_iff ρ).mp hx
    have hy' := ((A.label_iff ρ).mp hy).2
    exact prime_sparse hp hk _ (A.key_moved ρ (A.moved ρ he.symm ht) (hx'.trans hy'.symm) hn)
  displace i x y _ _ _ _ _ := A.key_map ρ _ _ _ (W.inside i) _

theorem bound [Fintype G] (he : 0 ≤ ε) (hs : Mixing W.core ε)
    (hp : p.Prime) (hk : ByPrime K p) (rev : Equiv.Perm (B × J))
    (hi : ∀ i, W.step (rev i) = (W.step i)⁻¹) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    flow (W.moves ρ) f (fun x y => ¬Fixed (ρ.comp κ) x ∨ ¬Fixed (ρ.comp κ) y) ≤
      loss ε (1/p) (rate J ε p) (support f).card * mass f := by
  refine bad_bound _ _ (A.height ρ) hf rev (fun i => by rw [moves,hi,map_inv]; rfl)
    he hs (by positivity) (A.label ρ) (fun t => t.1.val ≤ A.h) _
    (Chain.onKeys (κ := κ) ρ) (fun t => A.cell ρ t.1.val) (fun t => A.key ρ t.1.val)
    (W.block ρ he hs hp hk) ?_ (W.rises_bound ρ he hs hp hk)
  intro i x hb hh
  constructor
  · change A.height ρ x ≤ A.h
    rcases hb with hx | hy
    · exact A.active ρ hx
    · rw [hh]; exact A.active ρ hy
  · apply (A.label_iff ρ).mpr
    refine ⟨hh,?_⟩
    change A.parent ρ (A.height ρ (W.moves ρ i x)) x =
      A.parent ρ (A.height ρ (W.moves ρ i x)) (W.moves ρ i x)
    exact (A.same_parent ρ (W.inside i) hh.ge le_rfl).symm

end Family

end
end Multiplicity.Layers

