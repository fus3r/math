import Positioning.FixedCayley.Polynomial
import Positioning.FixedCayley.Hilbert
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! The free spectral edge is below the clipping threshold. A single
real polynomial therefore approximates the ordinary free resolvent
and all the finite clipped inverses on a high probability event. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Polynomial Ring
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Op E} {M ε z w : ℝ}

theorem cfc_invClip (hA : IsSelfAdjoint A) (hw : 0 < w) (h : Upper A (z-w)) :
    cfc (invClip z w) A = inverse (gap z A) := by
  have he (x : ℝ) (hx : x ∈ spectrum ℝ A) : w ≤ z-x := by linarith [h.spectrum_le hx]
  calc
    _ = cfc (fun x : ℝ => (z-x)⁻¹) A := cfc_congr fun x hx => by
      rw [invClip,max_eq_right (he x hx)]
    _ = inverse (cfc (fun x : ℝ => z-x) A) :=
      cfc_inv (fun x => z-x) A (fun x hx => (hw.trans_le (he x hx)).ne')
        (continuous_const.sub continuous_id).continuousOn hA
    _ = _ := by
      rw [show (fun x : ℝ => z-x) = (fun x => z - id x) by rfl,
        cfc_sub (fun _ => z) id A,cfc_id ℝ A hA,cfc_const z A hA,
        Algebra.algebraMap_eq_smul_one,gap]

theorem free_approx (hA : IsSelfAdjoint A)
    (hw : 0 < w) (he : 0 ≤ ε) (hM : ‖A‖ ≤ M) (h : Upper A (z-w)) {q : Polynomial ℝ}
    (hq : ∀ x ∈ Set.Icc (-M) M, |q.eval x - invClip z w x| < ε) :
    ‖inverse (gap z A) - aeval A q‖ ≤ ε := by
  rw [← cfc_invClip hA hw h,← cfc_polynomial q A hA,
    ← cfc_sub _ _ A (continuous_invClip z hw).continuousOn q.continuous.continuousOn]
  apply norm_cfc_le he
  intro x hx
  have hb : ‖x‖ ≤ ‖A‖ := IsometricContinuousFunctionalCalculus.norm_spectrum_le A hx hA
  rw [Real.norm_eq_abs] at hb
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact (hq _ (abs_le.mp (hb.trans hM))).le

variable {n : ℕ} {X : FieldOp n} {F : TreeOp}

theorem Coupled.clipped_inverse (hc : Coupled X F)
    (hX : ∀ t i, IsSelfAdjoint (X t i)) (hF : IsSelfAdjoint F)
    (hw : 0 < w) (h : Upper F (z-w)) :
    Coupled (invField (clipped hX z w)) (inverse (gap z F)) := by
  obtain ⟨M,_,hf,hx⟩ := hc.both
  apply Approx.limit
  intro ε he
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn (-M) M (invClip z w)
    (continuous_invClip z hw).continuousOn ε he
  exact ⟨_,_,hc.polynomial q,hx.mono fun t ht i => finite_approx (hX t i) hw he.le (ht i) hq,
    fun _ => free_approx hF hw he.le hf h hq⟩

theorem Coupled.gap_inverse (hc : Coupled X F)
    (hX : ∀ t i, IsSelfAdjoint (X t i)) (hF : IsSelfAdjoint F)
    (hw : 0 < w) (h : Upper F (z-w)) (ha : ∀ᶠ t in draws n, ∀ i, Upper (X t i) (z-w)) :
    Coupled (invField (z • (1 : FieldOp n) - X)) (inverse (gap z F)) := by
  apply Approx.limit
  intro ε he
  refine ⟨_,_,hc.clipped_inverse hX hF hw h,?_,fun _ => by rw [sub_self,norm_zero];exact he.le⟩
  filter_upwards [ha] with t ht i
  change ‖inverse (gap z (X t i)) - inverse (clip (hX t i) z w)‖ ≤ ε
  rw [clip_eq_gap _ (ht i),sub_self,norm_zero]; exact he.le

end
end FixedCayley
