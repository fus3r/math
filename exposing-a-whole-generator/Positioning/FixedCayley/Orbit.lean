import Positioning.FixedCayley.Gram
import Positioning.FixedCayley.Family
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Schur's lemma for the average of a traceless operator over a block.
This also gives the Gram law of its conjugation orbit. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Module

variable {G : Type} [Group G]

namespace Block
variable (W : Block G)

def action : G →* Op W.E where
  toFun := op W.rep
  map_one' := by ext x; simp [op]
  map_mul' := by intro x y;ext v;simp [op]

theorem action_star (g : G) : star (W.action g) = W.action g⁻¹ :=
  (inv_eq_adjoint W.unitary g).symm

def orbit (X : Op W.E) (g : G) := W.action g * X * W.action g⁻¹

theorem action_cancel (g : G) : W.action g * W.action g⁻¹ = 1 := by
  rw [← map_mul,mul_inv_cancel,map_one]

theorem cancel_action (g : G) : W.action g⁻¹ * W.action g = 1 := by
  rw [← map_mul,inv_mul_cancel,map_one]

theorem orbit_mul (X : Op W.E) (g h : G) :
    W.orbit (W.orbit X h) g = W.orbit X (g*h) := by
  simp only [orbit,mul_inv_rev,map_mul,mul_assoc]

theorem orbit_one (X : Op W.E) : W.orbit X 1 = X := by simp [orbit]

theorem orbit_star (X : Op W.E) (g : G) : star (W.orbit X g) = W.orbit (star X) g := by
  rw [orbit,star_mul,star_mul,action_star,action_star,inv_inv,← mul_assoc,orbit]

theorem orbit_tr (X : Op W.E) (g : G) : tr (W.orbit X g) = tr X := by
  rw [orbit,tr_cycle,W.cancel_action,one_mul]

theorem orbit_pair (X Z : Op W.E) (g : G) :
    tr (W.orbit X g * Z) = tr (X * W.orbit Z g⁻¹) := by
  rw [orbit,orbit,inv_inv]
  simp only [mul_assoc]
  rw [tr_mul (W.action g)]
  simp only [mul_assoc]

theorem intertwiner {T : Op W.E} (h : ∀ g, W.action g * T = T * W.action g) :
    ∃ c : ℂ, T = c • 1 := by
  have := W.irreducible
  let L : W.rep.IntertwiningMap W.rep :=
    ⟨T.toLinearMap,fun g => LinearMap.ext fun x => congrArg (fun A : Op W.E => A x) (h g).symm⟩
  obtain ⟨c,hc⟩ :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 L
  rw [Representation.IntertwiningMap.algebraMap_apply] at hc
  exact ⟨c,ContinuousLinearMap.ext fun x =>
    congrArg (fun F : W.rep.IntertwiningMap W.rep => F x) hc.symm⟩

variable [Fintype G]

theorem orbit_zero {X : Op W.E} (hx : tr X = 0) : ∑ g, W.orbit X g = 0 := by
  let T := ∑ g, W.orbit X g
  have he (h : G) : W.orbit T h = T := by
    have hh := Fintype.sum_equiv (Equiv.mulLeft h)
      (fun g => W.orbit (W.orbit X g) h) (W.orbit X) (W.orbit_mul X h)
    simpa only [orbit,T,mul_sum,Finset.sum_mul] using hh
  have hc (g : G) : W.action g * T = T * W.action g := by
    have hh := congrArg (fun A => A * W.action g) (he g)
    simpa only [orbit,mul_assoc,W.cancel_action,mul_one] using hh
  obtain ⟨c,hd⟩ := W.intertwiner hc
  have hz : tr T = 0 := by simp [T,tr_sum,W.orbit_tr,hx]
  rw [hd,tr_smul,tr_one] at hz
  have hn : (finrank ℂ W.E:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr W.dim_pos.ne'
  change T = 0
  rw [hd,(mul_eq_zero.mp hz).resolve_right hn,zero_smul]

def kernel (X : Op W.E) (g : G) := tr (star X * W.orbit X g)

theorem gram {X : Op W.E} (hx : tr X = 0) : GramLaw (W.orbit X) (W.kernel X) := by
  refine ⟨W.orbit_zero hx,?_⟩
  intro g h
  rw [kernel,W.orbit_star,W.orbit_pair,W.orbit_mul]
end Block

end
end FixedCayley
