import Positioning.Script.Change
import Positioning.Models.Stabilizer

/-! A specialization law in the ambient group. It only tests subgroups
normalized by the core. It does not impose any normality requirement
on the private subgroups in the ambient group. -/
namespace Multiplicity.Script
open Models Stack Finset
open Frames (Op Pattern)
open scoped BigOperators Classical
noncomputable section

variable {A B M J L I G H : Type} [Group G] [Group H] {k : ℕ}

variable {K X : Type} [Group K] (κ : K →* G) (θ : Op A B →* K)
    (v : I → G) (opts : I → Set G) (S : Finset (Op A B))

def spin (r : Option K) (x : G) : G :=
  match r with
  | none => 1
  | some g => moved (κ g) x

def inputs (D : Pattern A B I X) (j : X) := moved (κ (θ (D.op j))) (v (D.label j))

def Law : Prop :=
  ∀ {X : Type} [Fintype X] (D : Pattern A B I X), (∀ j, D.op j ∈ S) →
    ∀ (r : X → Option K), (∀ i j, Frames.key D i = Frames.key D j → r i = r j) →
    ∀ (y : X → G), (∀ j, (Frames.Isolated D j ∧ y j ∈ opts (D.label j)) ∨
      y j = spin κ (r j) (inputs κ θ v D j)) →
    ∀ (D₀ : Subgroup G), Good κ D₀ → ∀ w : FreeGroup X,
      FreeGroup.lift (inputs κ θ v D) w ∈ D₀ → FreeGroup.lift y w ∈ D₀

theorem lift_map (φ : G →* H) (u : I → G) (w : FreeGroup I) :
    φ (FreeGroup.lift u w) = FreeGroup.lift (fun j => φ (u j)) w := by
  suffices hh : φ.comp (FreeGroup.lift u) = FreeGroup.lift (fun j => φ (u j)) from
    DFunLike.congr_fun hh w
  exact FreeGroup.ext_hom _ _ (by intro j; simp)

theorem lift_link {x y : I → G} (active : I → Prop) (φ : H →* G)
    (u v : Subtype active → H) (hx : ∀ i, φ (u i) = x i.val)
    (hy : ∀ i, φ (v i) = y i.val) (hz : ∀ i, ¬active i → x i = 1 ∧ y i = 1)
    (h : ∀ w, φ (FreeGroup.lift u w) = 1 → φ (FreeGroup.lift v w) = 1) : Linked x y := by
  let f := (φ.comp (FreeGroup.lift u)).prod (φ.comp (FreeGroup.lift v))
  refine ⟨f.range,?_,?_⟩
  · intro j
    by_cases hj : active j
    · refine ⟨FreeGroup.of ⟨j,hj⟩,?_⟩
      simp only [f,MonoidHom.prod_apply,MonoidHom.comp_apply,FreeGroup.lift_apply_of,hx,hy]
    rw [(hz _ hj).1,(hz _ hj).2]
    exact f.range.one_mem
  · rintro z ⟨w,hw⟩
    exact (congrArg Prod.snd hw).symm.trans (h w (congrArg Prod.fst hw))

end
end Multiplicity.Script

