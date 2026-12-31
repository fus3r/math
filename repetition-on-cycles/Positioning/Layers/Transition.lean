import Positioning.Layers.Duplicates
import Positioning.Layers.Point
import Positioning.Layers.Prime

/-! Conditional on the base generator, either there is a pure core
match or at most one duplicate can make the transition. -/
namespace Multiplicity.Layers
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X Y I D K : Type*}

variable {G : Type*} [Group G] [Group K]

variable {B J : Type*} {κ : K →* G} {A : Chain κ}

structure Family (A : Chain κ) (B J : Type*) where
  s : B → K
  a : B × J → G
  inside : ∀ i, a i ∈ A.N 0
  separate : ∀ b j k, j ≠ k → a (b,j) ∈ rotations κ ((a (b,j))⁻¹*a (b,k))

namespace Family

variable (W : Family A B J) (ρ : G →* Equiv.Perm X)

def core (i : B × J) := W.s i.1

def step (i : B × J) := W.a i * κ (W.core i)

def moves (i : B × J) := ρ (W.step i)

theorem multiple {x y : X} {r : ℕ} (hr : r = A.height ρ x) (b : B) {j k : J}
    (hne : j ≠ k) (hj : A.cell ρ r (W.moves ρ (b,j) x) = A.cell ρ r y)
    (hk : A.cell ρ r (W.moves ρ (b,k) x) = A.cell ρ r y) :
    sets ρ (κ (W.s b)) (A.cell ρ r x) = A.cell ρ r y := by
  have he := hj.trans hk.symm
  simp only [moves,step,core,act] at he hj
  rw [A.transport]
  refine Eq.trans ?_ hj
  exact (A.duplicate ρ (W.inside _) (W.inside _) (fun l hl =>
    A.core_still ρ (A.smaller ρ (by omega)) _) (W.separate b j k hne) he).symm

variable [Fintype B] [Nonempty B] [Fintype J] [Nonempty J]

omit [Fintype B] [Nonempty B] in
theorem one_base {x : X} {r : ℕ} (hr : r = A.height ρ x) (b : B) (y : X) :
    (𝔼 j, flag (A.cell ρ r (W.moves ρ (b,j) x) = A.cell ρ r y)) ≤
      flag (sets ρ (κ (W.s b)) (A.cell ρ r x) = A.cell ρ r y) + 1/Fintype.card J := by
  by_cases hh : sets ρ (κ (W.s b)) (A.cell ρ r x) = A.cell ρ r y
  · rw [flag_true hh]
    refine le_trans (expect_le univ_nonempty (a := (1:ℝ)) ?_) (le_add_of_nonneg_right (by positivity))
    intro j _
    unfold flag
    split <;> norm_num
  rw [flag_false hh,zero_add]
  apply unique_flag
  intro j k hj hk
  by_contra hn
  exact hh (W.multiple ρ hr b hn hj hk)

variable [Fintype K] [Fintype X] {ε : ℝ} {p : ℕ}

def rate (J : Type*) [Fintype J] (ε : ℝ) (p : ℕ) :=
  (ε + 2*(1/p))*2 + 1/Fintype.card J

theorem transition (he : 0 ≤ ε) (hs : Mixing W.core ε) (hp : p.Prime) (hk : ByPrime K p)
    {x : X} {r : ℕ} (hr : r = A.height ρ x) (hb : r ≤ A.h) (y : X) :
    (𝔼 i, flag (A.cell ρ r (W.moves ρ i x) = A.cell ρ r y)) ≤ rate J ε p := by
  have h := point_bound he hs (by positivity : 0 ≤ (1:ℝ)/p)
    (prime_sparse hp hk _ (A.moved ρ hr hb)) (A.cell ρ r y)
  unfold rate
  refine le_trans ?_ (add_le_add_left h (1/(Fintype.card J:ℝ)))
  rw [← univ_product_univ,expect_product,expect_product]
  simp only [core,MonoidHom.comp_apply,Fintype.expect_const]
  rw [← Fintype.expect_const (ι := B) (1/(Fintype.card J:ℝ)),← expect_add_distrib]
  exact expect_le_expect fun b _ => W.one_base ρ hr b y

end Family

end
end Multiplicity.Layers

