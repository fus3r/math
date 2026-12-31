import Positioning.LocalMix.Phase

/-! The squared coefficient is represented on the Cartesian square. -/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open ZMod AddChar
variable (ρ : G →* Equiv.Perm X)

def diag : G →* Equiv.Perm (X × X) where
  toFun g := (ρ g).prodCongr (ρ g)
  map_one' := by
    apply Equiv.Perm.ext; rintro ⟨x,y⟩; simp
  map_mul' := by
    intro g h
    apply Equiv.Perm.ext; rintro ⟨x,y⟩; simp

def lift (v : X → ℂ) : X × X → ℂ := fun z => v z.1 * conj (v z.2)

theorem shift_lift (g : G) (v : X → ℂ) :
    shift (diag ρ) g (lift v) = lift (shift ρ g v) := rfl

theorem lift_phase (j : ZMod p) (v : X → ℂ) : lift (stdAddChar j • v) = lift v := by
  funext z
  simp only [lift,Pi.smul_apply,smul_eq_mul,map_mul]
  rw [mul_mul_mul_comm,Complex.mul_conj',norm_apply,Complex.ofReal_one,one_pow,one_mul]

theorem Acts.diag {ρ : G →* Equiv.Perm X} {g : G} {v : X → ℂ} {j : ZMod p}
    (h : Acts ρ g v (stdAddChar j)) : Acts (diag ρ) g (lift v) 1 := by
  intro t
  rw [shift_lift,shift_lift,h,lift_phase,one_smul]

variable [Fintype X]

theorem pair_lift (v w : X → ℂ) : pair (lift v) (lift w) = ((‖pair v w‖^2:ℝ):ℂ) := by
  rw [Complex.ofReal_pow,← Complex.conj_mul']
  simp only [pair,lift,Fintype.sum_prod_type,map_sum,map_mul,Complex.conj_conj,sum_mul,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem mass_lift (v : X → ℂ) : mass (lift v) = mass v ^ 2 := by
  apply Complex.ofReal_injective
  rw [← pair_self,pair_lift,pair_self,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_pos _)]

theorem coeff_lift (v : X → ℂ) (g : G) :
    coeff (diag ρ) (lift v) g = ((‖coeff ρ v g‖^2:ℝ):ℂ) := by
  rw [coeff,shift_lift,pair_lift]; rfl

end
end Multiplicity.LocalMix
