import Positioning.FixedCayley.Forward
import Positioning.FixedCayley.Poly

/-! The two orientations of each edge at the root and their common
range projection. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

def sector (j : ℕ) := mask (j,true) + mask (j,false)
def outward (j : ℕ) := forward (j,true) + forward (j,false)

theorem branch_decomp (j : ℕ) : branch j = outward j + star (outward j) := by
  change shift (symbol (j,true)) + shift (symbol (j,true))⁻¹ = _
  rw [symbol_inv,shift_decomp,shift_decomp,opposite_twice,outward,star_add]
  change forward (j,true) + star (forward (j,false)) +
    (forward (j,false) + star (forward (j,true))) = _
  abel

theorem branch_sa (j : ℕ) : IsSelfAdjoint (branch j) := by
  rw [branch_decomp,isSelfAdjoint_iff,star_add,star_star,add_comm]

theorem branch_norm (j : ℕ) : ‖branch j‖ ≤ 2 :=
  (norm_add_le_of_le (shift_norm _) (shift_norm _)).trans (by norm_num)

theorem sector_sa (j : ℕ) : IsSelfAdjoint (sector j) :=
  (mask_sa _).add (mask_sa _)

theorem sector_sq (j : ℕ) : sector j * sector j = sector j := by
  simp only [sector,add_mul,mul_add,mask_sq,mask_orth (show (j,true) ≠ (j,false) by simp),
    mask_orth (show (j,false) ≠ (j,true) by simp),zero_add,add_zero]

theorem sector_root (j : ℕ) : sector j root = 0 := by
  rw [sector,add_apply,mask_root,mask_root,zero_add]

theorem sector_orth {i j : ℕ} (h : i ≠ j) : sector i * sector j = 0 := by
  have he (b c : Bool) : (i,b) ≠ (j,c) := fun h' => h (congrArg Prod.fst h')
  simp only [sector,add_mul,mul_add,mask_orth (he _ _),zero_add]

theorem sector_outward (j : ℕ) : sector j * outward j = outward j := by
  simp only [sector,outward,add_mul,mul_add,mask_forward,
    mask_forward_orth (show (j,true) ≠ (j,false) by simp),
    mask_forward_orth (show (j,false) ≠ (j,true) by simp),zero_add,add_zero]

theorem sector_outward_orth {i j : ℕ} (h : i ≠ j) : sector i * outward j = 0 := by
  rw [← sector_outward j,← mul_assoc,sector_orth h,zero_mul]

theorem outward_star_self (j : ℕ) :
    star (outward j) * outward j = (1 + 1) - sector j := by
  simp only [outward,star_add,add_mul,mul_add,forward_star_self,
    forward_star_orth (show (j,true) ≠ (j,false) by simp),
    forward_star_orth (show (j,false) ≠ (j,true) by simp),opposite, Bool.not_true,
    Bool.not_false,sector]
  abel

theorem outward_star_orth {i j : ℕ} (h : i ≠ j) :
    star (outward i) * outward j = 0 := by
  have he (b c : Bool) : (i,b) ≠ (j,c) := fun h' => h (congrArg Prod.fst h')
  simp only [outward,star_add,add_mul,mul_add,forward_star_orth (he _ _),zero_add]

theorem outward_star_root (j : ℕ) : star (outward j) root = 0 := by
  rw [outward,star_add,add_apply,forward_star_root,forward_star_root,zero_add]

theorem outward_energy (j : ℕ) (x : Tree) :
    ‖outward j x‖^2 = 2*‖x‖^2 - form (sector j) x := by
  rw [← star_energy,outward_star_self,form_sub,form_add,form_one,two_mul]

theorem outward_bound (j : ℕ) (x : Tree) :
    |form (outward j) x| ≤ ‖outward j x‖ * ‖sector j x‖ := by
  have he : pair (outward j x) (sector j x) = form (outward j) x := by
    rw [← adj_pair (sector_sa _),← mul_apply_eq_comp,sector_outward]; rfl
  rw [← he]
  exact abs_pair_le _ _

end
end FixedCayley
