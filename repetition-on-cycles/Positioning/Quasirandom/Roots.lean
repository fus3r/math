import Positioning.Quasirandom.Dilate
import Positioning.Expansion.Mass

/-! Any nontrivial subrepresentation contains a vector with
nontrivial character on some row subgroup. -/
namespace Multiplicity.Quasirandom
open Expansion Elimination Finset Matrix Module
open ZMod (stdAddChar injective_stdAddChar)
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {N : Type} [Fintype N] [DecidableEq N] {p : ℕ} [Fact p.Prime]

variable (π : Unitary (SL N (ZMod p)) E)

theorem row_moved {x : E} (h : ¬ ∀ g, π g x = x) :
    ∃ i j : N, ∃ hij : i ≠ j, ∃ v : ZMod p, π (row hij v) x ≠ x := by
  by_contra! hh
  apply h
  intro g
  obtain ⟨l,hlen,hl,rfl⟩ := factor g
  clear hlen
  induction l with
  | nil => rw [List.prod_nil,map_one]; rfl
  | cons a l ih =>
    rw [List.prod_cons,Expansion.action,ih (fun u hu => hl _ (List.mem_cons_of_mem _ hu))]
    obtain ⟨i,j,hij,v,rfl⟩ := hl a (List.mem_cons_self ..)
    exact hh i j hij v

theorem nonzero_band {W G : Type} [AddCommGroup W] [Group G] [Fintype W]
    [Module (ZMod p) W] (U : Abelian W G) (ρ : Unitary G E) {v : W} {x : E}
    (h : ρ (U.map v) x ≠ x) :
    ∃ ℓ : Dual (ZMod p) W, ℓ v ≠ 0 ∧ U.band ρ ℓ x ≠ 0 := by
  by_contra! hh
  apply h
  rw [← U.sum_band (p := p) ρ x,map_sum]
  refine sum_congr rfl fun ℓ _ => ?_
  by_cases he : ℓ v = 0
  · rw [U.mode,he,AddChar.map_zero_eq_one,one_smul]
  rw [hh ℓ he,map_zero]

theorem eigen_band {W G : Type} [AddCommGroup W] [Group G] [Fintype W]
    [Module (ZMod p) W] (U : Abelian W G) (ρ : Unitary G E)
    {A : E →ₗ[ℂ] E} (ha : ∀ g x, A (ρ g x) = ρ g (A x))
    {x : E} {a : ℂ} (hx : A x = a • x) (ℓ : Dual (ZMod p) W) :
    A (U.band ρ ℓ x) = a • U.band ρ ℓ x := by
  rw [Abelian.band,map_smul,map_sum,smul_comm a,Finset.smul_sum (r := a)]
  apply congrArg (_ • ·)
  apply sum_congr rfl
  intro v _
  rw [map_smul,ha,hx,map_smul,smul_comm a]

theorem character {x : E} (h : ¬ ∀ g, π g x = x)
    {A : E →ₗ[ℂ] E} (ha : ∀ g y, A (π g y) = π g (A y))
    {a : ℂ} (hx : A x = a • x) :
    ∃ i j : N, ∃ hij : i ≠ j, ∃ v c : ZMod p, c ≠ 0 ∧ ∃ z : E, ‖z‖ = 1 ∧
      A z = a • z ∧ ∀ t : ZMod p, π (row hij (t*v)) z = stdAddChar (t*c) • z := by
  obtain ⟨i,j,hij,v,hv⟩ := row_moved π h
  let U : Abelian (ZMod p) (SL N (ZMod p)) := root hij
  obtain ⟨ℓ,hl,hz⟩ := nonzero_band (p := p) U π (v := v) (x := x) hv
  let z := U.band π ℓ x
  let c : ℂ := (‖z‖ : ℂ)⁻¹
  refine ⟨i,j,hij,v,ℓ v,hl,c • z,?_,?_,?_⟩
  · rw [norm_smul,show ‖c‖ = ‖z‖⁻¹ by simp [c],inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  · rw [map_smul,eigen_band U π ha hx,smul_comm a]
  · intro t
    change π (U.map (t • v)) (c • U.band π ℓ x) = _
    rw [map_smul,U.mode,map_smul,smul_eq_mul,smul_comm c]

end
end Multiplicity.Quasirandom

