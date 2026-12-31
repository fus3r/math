import Positioning.Expansion.Words

/-! Simultaneous shears from a fixed column coordinate. The induced
action on frequencies changes only the target coordinate. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open Words
variable {p : ℕ} [Fact p.Prime] {I N : Type} [Fintype I] [DecidableEq I]
    [Fintype N] [DecidableEq N]

def spread (j : I) (r : Column I N p) (v : Column I N p) : Column I N p :=
  fun i => v i + r i * v j

def shear (j : I) (r : Column I N p) (h : r j = 0) : Column I N p ≃ₗ[ZMod p] Column I N p where
  toFun := spread j r
  invFun := spread j (-r)
  left_inv v := by funext i; simp [spread,h]
  right_inv v := by funext i; simp [spread,h]
  map_add' u v := by funext i; simp only [spread,Pi.add_apply,Matrix.mul_add]; abel
  map_smul' c v := by funext i; simp [spread,smul_add]

def mask (j : I) (u : Mat N (ZMod p)) (s : I → Bool) : Column I N p :=
  fun i => if i ≠ j ∧ s i then (4:ℕ) • u else 0

def modify (j : I) (u : Mat N (ZMod p)) (s : I → Bool) : Column I N p ≃ₗ[ZMod p] Column I N p :=
  shear j (mask j u s) (by simp [mask])

omit [Fintype I] in
theorem unchanged (j : I) (u : Mat N (ZMod p)) (s : I → Bool) (ℓ : Freq I N p) {k : I}
    (hk : k ≠ j) (v : Mat N (ZMod p)) :
    (modify j u s).dualMap ℓ (Pi.single k v) = ℓ (Pi.single k v) := by
  rw [LinearEquiv.dualMap_apply]
  apply congrArg ℓ
  funext a
  simp [modify,shear,spread,Pi.single_eq_of_ne hk.symm]

omit [Fintype I] in
theorem difference {i j : I} (h : i ≠ j) (u : Mat N (ZMod p)) (s : I → Bool)
    (ℓ : Freq I N p) (v : Mat N (ZMod p)) :
    (modify j u (Function.update s i true)).dualMap ℓ (Pi.single j v) =
      (modify j u (Function.update s i false)).dualMap ℓ (Pi.single j v) +
        (4:ℕ) • ℓ (Pi.single i (u*v)) := by
  rw [LinearEquiv.dualMap_apply,LinearEquiv.dualMap_apply,← map_nsmul,← map_add]
  apply congrArg ℓ
  funext k
  by_cases hk : k = i
  · subst k
    simp [modify,shear,spread,mask,h,mul_assoc]
  simp [modify,shear,spread,mask,Function.update_of_ne hk,Pi.single_eq_of_ne hk]

end
end Multiplicity.Expansion

