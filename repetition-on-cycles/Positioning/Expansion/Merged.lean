import Positioning.Expansion.Count

/-! Simultaneously vary the parameters one, X and Y. This gives
the same one-half success probability with a single distribution
of shear matrices, enough to use six blocks. -/
namespace Multiplicity.Expansion.Six
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section

open Layers (flag flag_true flag_false)
open Words
variable {p : ℕ} [Fact p.Prime] {I N : Type} [Fintype I] [DecidableEq I]
    [Fintype N] [DecidableEq N]

abbrev Bits (I : Type) := Option Bool × I → Bool

def merged (X : Bool → Mat N (ZMod p)) (j : I) (s : Bits I) : Column I N p :=
  ∑ a, mask j (Frames.coeff X a) (fun k => s (a,k))

omit [Fintype I] [Fintype N] in
theorem merged_zero (X : Bool → Mat N (ZMod p)) (j : I) (s : Bits I) :
    merged X j s j = 0 := by simp [merged,Finset.sum_apply,mask]

def change (X : Bool → Mat N (ZMod p)) (j : I) (s : Bits I) :=
  shear j (merged X j s) (merged_zero _ _ _)

def Hit (X : Bool → Mat N (ZMod p)) (j : I) (s : Bits I) (ℓ : Freq I N p) :=
  Win X j ((change X j s).dualMap ℓ)

variable {X : Bool → Mat N (ZMod p)} {ℓ : Freq I N p} {i j : I} {a : Option Bool}

omit [Fintype I] in
theorem merged_flip (h : i ≠ j) (X : Bool → Mat N (ZMod p)) (s : Bits I) (a : Option Bool) :
    merged X j (Function.update s (a,i) true) = merged X j (Function.update s (a,i) false) +
      Pi.single i ((4:ℕ) • Frames.coeff X a) := by
  funext k
  rw [merged,merged,Finset.sum_apply,Pi.add_apply,Finset.sum_apply]
  by_cases hk : k = i
  · subst k
    rw [Pi.single_eq_same,← sub_eq_iff_eq_add',← sum_sub_distrib,
      sum_eq_single_of_mem a (mem_univ _)]
    · simp [mask,h]
    intro b _ hb
    have hh : (b,i) ≠ (a,i) := by simp [hb]
    simp [mask,Function.update_of_ne hh]
  rw [Pi.single_eq_of_ne hk,add_zero]
  apply sum_congr rfl
  intro b _
  have hh : (b,k) ≠ (a,i) := by simp [hk]
  simp [mask,Function.update_of_ne hh]

omit [Fintype I] in
theorem unchanged (X : Bool → Mat N (ZMod p)) (j : I) (s : Bits I) (ℓ : Freq I N p)
    {k : I} (hk : k ≠ j) (v : Mat N (ZMod p)) :
    (change X j s).dualMap ℓ (Pi.single k v) = ℓ (Pi.single k v) := by
  rw [LinearEquiv.dualMap_apply]
  apply congrArg ℓ
  funext b
  simp [change,shear,spread,Pi.single_eq_of_ne hk.symm]

omit [Fintype I] in
theorem difference (h : i ≠ j) (X : Bool → Mat N (ZMod p)) (a : Option Bool) (s : Bits I)
    (ℓ : Freq I N p) (v : Mat N (ZMod p)) :
    (change X j (Function.update s (a,i) true)).dualMap ℓ (Pi.single j v) =
      (change X j (Function.update s (a,i) false)).dualMap ℓ (Pi.single j v) +
        (4:ℕ) • ℓ (Pi.single i (Frames.coeff X a * v)) := by
  rw [LinearEquiv.dualMap_apply,LinearEquiv.dualMap_apply,← map_nsmul,← map_add]
  apply congrArg ℓ
  funext k
  simp only [change,shear,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,spread,
    Pi.add_apply,merged_flip h,Matrix.add_mul,Pi.single_eq_same,Pi.smul_apply]
  by_cases hk : k = i
  · subst k
    simp [add_assoc,mul_assoc]
  simp [Pi.single_eq_of_ne hk]

end
end Multiplicity.Expansion.Six

