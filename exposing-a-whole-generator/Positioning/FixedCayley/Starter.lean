import Positioning.FixedCayley.Feedback
import Positioning.FixedCayley.Test

/-! The centered single-generator correction and its modulus of continuity
are uniform in the old sample and the block. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {n : ℕ} {a b g : ℝ} {U V A W : Op E}

theorem starter_norm (hg : 0 ≤ g) (hg' : g ≤ 1) (hW : ‖W‖ ≤ 1/2) :
    ‖starter W g‖ ≤ 2 := by
  have hs := green_scale hg hg' hW
  exact half_bound (starter_eq (half_unit hs)) (hW.trans (by norm_num)) hs

theorem starter_lip (hA : ‖A‖ ≤ 2) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (ha : |a| ≤ 1/8) (hb : |b| ≤ 1/8) :
    ‖starter (insertOp A g a) g - starter (insertOp A g b) g‖ ≤ 27*|a-b| := by
  have hu := insert_norm hA hg hg' ha
  have hv := insert_norm hA hg hg' hb
  have hg1 : ‖g • (1 : Op E)‖ ≤ 1 := (norm_scalar _).trans ((abs_of_nonneg hg).le.trans hg')
  have hl := starter_left (half_unit (green_scale hg hg' hv))
  have hr := starter_right (half_unit (green_scale hg hg' hu))
  rw [resolvent_change hl hr]
  exact (norm_prod (norm_prod (norm_add_le_of_le op_one_le (norm_prod
      (starter_norm hg hg' hv) hg1)) (insert_lip hA hg hg' ha hb))
      (norm_add_le_of_le op_one_le (norm_prod hg1 (starter_norm hg hg' hu)))).trans_eq (by ring)

def invField (X : FieldOp n) : FieldOp n := fun t i => inverse (X t i)
def freshTerm (n : ℕ) (g a : ℝ) : FieldOp (n+1) :=
  fun t i => insertOp (nextLetter n t i) g a
def freshStart (n : ℕ) (g a : ℝ) : FieldOp (n+1) :=
  fun t i => starter (freshTerm n g a t i) g

theorem next_norm (n : ℕ) (t : Draw (n+1)) (i : Index t.1) :
    ‖nextLetter n t i‖ ≤ 2 := letter_norm (block t.1 i).unitary _

theorem freshTerm_sa (n : ℕ) (g a : ℝ) (t : Draw (n+1)) (i : Index t.1) :
    IsSelfAdjoint (freshTerm n g a t i) :=
  ((IsSelfAdjoint.all a).smul (letter_sa _ _)).sub
    ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))

theorem freshTerm_norm (n : ℕ) (hg : 0 ≤ g) (hg' : g ≤ 1) (ha : |a| ≤ 1/8)
    (t : Draw (n+1)) (i : Index t.1) : ‖freshTerm n g a t i‖ ≤ 1/2 :=
  insert_norm (next_norm n t i) hg hg' ha

theorem freshStart_lip (n : ℕ) (hg : 0 ≤ g) (hg' : g ≤ 1) (ha : |a| ≤ 1/8) (hb : |b| ≤ 1/8)
    (t : Draw (n+1)) (i : Index t.1) :
    ‖freshStart n g a t i - freshStart n g b t i‖ ≤ 27*|a-b| :=
  starter_lip (next_norm n t i) hg hg' ha hb

theorem wordOp_mul (n : ℕ) (u v : Word) (t : Draw n) (i : Index t.1) :
    wordOp n u t i * wordOp n v t i = wordOp n (u*v) t i := by rw [map_mul]; rfl

theorem freshStart_supported (n : ℕ) (hg : 0 ≤ g) (hg' : g ≤ 1) (ha : |a| ≤ 1/8) :
    Supported (Outer n) (freshStart n g a) := by
  have he : freshStart n g a = (a*(1-ratio (g*a)^2)) •
      (wordRay (n+1) (FreeGroup.of n) (ratio (g*a)) +
        wordRay (n+1) (FreeGroup.of n)⁻¹ (ratio (g*a))) := by
    funext t i
    unfold freshStart freshTerm
    rw [nextLetter_eq,Pi.add_apply,Pi.add_apply]
    apply poisson_identity (wordOp_norm _ _ _ _) (wordOp_norm _ _ _ _) _ _ hg hg' ha
    · rw [wordOp_mul,inv_mul_cancel,map_one]; rfl
    · rw [wordOp_mul,mul_inv_cancel,map_one]; rfl
  rw [he]
  exact (supported_rays n (ratio_scale hg hg' ha)).smul _

end
end FixedCayley
