import Positioning.FixedCayley.Starter
import Positioning.FixedCayley.Continuation

/-! Reduction of the walk step to positivity on the whole space and
a simultaneous approximation to the old clipped inverse. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {n : ℕ} {u z g w ℓ c : ℝ} {D : FieldOp n} {X : FieldOp n}

def Bulk (D : FieldOp n) (u g w : ℝ) : Prop :=
  ∀ a : ℝ, |a| ≤ |u| → ∀ᶠ t in draws (n+1), ∀ i,
    Lower (prior D t i - freshTerm n g a t i) (w/2)

theorem Bulk.weaken {v : ℝ} (h : Bulk D u g w) (hv : |v| ≤ |u|) : Bulk D v g w :=
  fun a ha => h a (ha.trans hv)

theorem Bulk.support (hb : Bulk D u g w) (hD : ∀ t i, IsSelfAdjoint (D t i))
    (hI : ∀ t i, IsUnit (D t i)) (hw : 0 < w)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hu : |u| ≤ 1/8)
    (hQ : Supported (OldPart n) (invField D - g • (1 : FieldOp n))) :
    Supported (Outer n) (corr (prior D) (freshTerm n g u)) := by
  let T (a : ℝ) := corr (prior D) (freshTerm n g a)
  have hsa (a : ℝ) (t : Draw (n+1)) (i : Index t.1) :
      IsSelfAdjoint (prior D t i - freshTerm n g a t i) :=
    (hD (past t) i).sub (freshTerm_sa _ _ _ _ _)
  have hp := half_pos hw
  apply continue_outer T (freshStart n g) _ (hQ.lift fun _ h => h.1)
  · funext t i
    change correction (prior D t i) (insertOp (nextLetter n t i) g 0) = 0
    rw [insertOp,beta_zero,zero_smul,zero_smul,sub_zero,
      correction_expand (by rw [sub_zero]; exact hI (past t) i),zero_mul,zero_mul,zero_add]
  · exact fun _ ha => freshStart_supported _ hg hg' (ha.trans hu)
  · exact fun _ _ ha hb t i => freshStart_lip _ hg hg' (hb.trans hu) (ha.trans hu) t i
  · refine ⟨1/2+1/2*(w/2)⁻¹*(1/2),by positivity,fun a ha => ?_⟩
    filter_upwards [hb a ha] with t ht i
    have hu' := freshTerm_norm n hg hg' (ha.trans hu) t i
    unfold T corr
    rw [correction_expand (lower_unit (hsa a t i) hp (ht i))]
    exact norm_add_le_of_le hu'
      (norm_prod (norm_prod hu' (inverse_bound (hsa a t i) hp (ht i))) hu')
  intro a ha
  filter_upwards [hb a ha] with t ht i
  have hi := lower_unit (hsa a t i) hp (ht i)
  have hs := half_unit (green_scale hg hg' (freshTerm_norm n hg hg' (ha.trans hu) t i))
  have hd : IsUnit (prior D t i) := hI (past t) i
  exact ⟨correction_start_left hd hi hs,correction_start_right hd hi hs⟩

theorem Bulk.transfer {Y : FieldOp (n+1)} {z' : ℝ}
    (hX : ∀ t i, IsSelfAdjoint (X t i)) (hw : 0 < w) (hl : 0 < ℓ)
    (hm : Mixing c) (hg : 0 ≤ g) (hg' : g ≤ 1) (hu : |u| ≤ 1/8)
    (hQ : Supported (OldPart n) (invField (clipped hX z w) - g • (1 : FieldOp n)))
    (hb : Bulk (clipped hX z w) u g w)
    (hY : Y = prior X + u • nextLetter n) (hz : z + increment u ≤ z') :
    Transfer X Y z z' w ℓ c := by
  have ht := hb.support (fun t i => clip_sa (hX t i) _ _)
    (fun t i => clip_unit (hX t i) _ hw) hw hg hg' hu hQ
  obtain ⟨B,hc,he⟩ := (ht.mono (Q := Fresh n) fun _ h => h.fresh).choose hm (half_pos hl)
  apply transfer_of_test (W := freshTerm n g u) hX hw hl hc
  filter_upwards [hb u le_rfl,he] with t hu' he' i
  refine ⟨freshTerm_sa _ _ _ _ _,?_,hu' i,upper_of_norm (he' i)⟩
  rw [hY,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,freshTerm,insertOp,
    add_sub_add_left_eq_sub,sub_sub_cancel]
  intro x
  rw [form_smul,form_one]
  exact mul_le_mul_of_nonneg_right ((beta_le_increment hg hg' u).trans (by linarith)) (sq_nonneg _)

theorem bulk_move {a : Weights} {x : ℝ} {F : TreeOp}
    (hw : 0 < w) (hl : 0 < ℓ) (hm : Mixing c) (hu : |a n| ≤ 1/8)
    (hF : Approx True (Uses n)
      (invField (clipped (pathOp_sa a n) (wall a n + x) w)) F)
    (hg : 0 ≤ mean F) (hg' : mean F ≤ 1)
    (hb : Bulk (clipped (pathOp_sa a n) (wall a n + x) w) (a n) (mean F) w) :
    Move a n x w ℓ c := by
  apply transfer_walk
  apply Bulk.transfer (pathOp_sa a n) hw hl hm hg hg' hu hF.center.forget hb (pathOp_step a n)
  rw [wall_succ]; linarith

end
end FixedCayley
