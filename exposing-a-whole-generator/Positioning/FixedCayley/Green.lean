import Positioning.FixedCayley.Window
import Positioning.FixedCayley.WalkStep

/-! Exact subcritical root value and a uniform lower bound for all
shorter displacements, for both signs of the common weight. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {k n : ℕ} {u δ z z' b x : ℝ} {I : Finset ℕ}
theorem treeEdge_const (I : Finset ℕ) (hk : 2 ≤ k) (hu : |u| = light k) :
    treeEdge I (fun _ => u) = barrier k I.card := by
  rw [treeEdge,barrier,Finset.sum_const,nsmul_eq_mul,increment_light hk hu]

theorem freeSum_upper (I : Finset ℕ) (hk : 2 ≤ k) (hu : |u| = light k) :
    Upper (freeSum I (fun _ => u)) (barrier k I.card) := by
  rw [← treeEdge_const I hk hu]
  intro y
  exact (le_abs_self _).trans ((le_add_of_nonneg_right (sq_nonneg _)).trans (freeSum_root _ _ _))

theorem Window.green (h : Window k u δ) (hn : I.card ≤ k) :
    mean (inverse (gap (edgeAt u (1-δ) I.card) (freeSum I (fun _ => u)))) = 1-δ := by
  refine radial_mean h.tpos (h.subcritical hn) ?_
  exact (gap_lower (freeSum_upper I h.two h.scale) _).unit
    (by linarith [h.lower hn,pow_pos h.pos 2])

theorem green_antitone {A : TreeOp} (hA : IsSelfAdjoint A) (ha : Upper A b)
    (hz : b < z) (hz' : z ≤ z') :
    mean (inverse (gap z' A)) ≤ mean (inverse (gap z A)) := by
  let v := inverse (gap z' A) root
  have hh := adj_compare (adj_gap hA z) (gap_lower ha z) (sub_pos.mpr hz) v root
  have hf : form (gap z' A) v = pair root v := by
    rw [form_pair]
    exact congrArg (fun x => pair x v)
      (unit_apply_inverse ((gap_lower ha z').unit (sub_pos.mpr (hz.trans_le hz'))) root)
  have he : form (gap z A) v ≤ form (gap z' A) v := by
    rw [form_gap,form_gap]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hz' (sq_nonneg _)) le_rfl
  change pair v root ≤ _
  rw [pair_comm v,mean]
  linarith

theorem Window.walkGreen_lower (h : Window k u δ) (hn : n ≤ k)
    (hx : 0 < x) (hx' : x ≤ δ^2/2) : 1-δ ≤ walkGreen (fun _ => u) n x := by
  have he := h.green (I := range n) (by rwa [card_range])
  rw [card_range] at he
  rw [walkGreen,wall_const h.two h.scale,← he]
  exact green_antitone (treeWalk_sa _ _)
    ((wall_const h.two h.scale n) ▸ treeWalk_upper (fun _ => u) n)
    (by linarith) (by linarith [h.lower hn])

end
end FixedCayley
