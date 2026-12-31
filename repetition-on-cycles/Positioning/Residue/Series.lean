import Positioning.Residue.Layer
import Positioning.Residue.Walk

/-! The series for one slot contains only that slot and the fixed
sample, independently of the number of other slots. -/
namespace Multiplicity.Residue
open Filter Topology Subgroup Finset Models Ultra
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Models.Tower
variable {T : Tower}

namespace Region
variable (R : Region T)
variable {A M J L : Type} [Fintype A] [Fintype M] [Fintype J] {ε : ℝ}
  (W : Sample T A M J L ε)

variable {d : ℕ} (H : Local W d)

include H in
theorem mult_mem (i : ℕ) (l : L) (j : Idx A M J) : (R.mult W i j).val ∈ H.group i l :=
  H.sample i l _ (R.take_in W ((W.spans i).part_mem _ j))

theorem old_mem (i : ℕ) (l : L) : (R.oldAt W i l).val ∈ H.group i l := by
  rw [oldAt]
  split
  · rw [Subgroup.coe_mul,Subgroup.coe_inv]
    apply Subgroup.mul_mem
    · exact (H.group i l).inv_mem (H.old i l false (R.take_in W ((W.spans i).mem _)))
    exact H.old i l true (R.take_in W ((W.spans i).mem _))
  exact Subgroup.one_mem _

def series (i : ℕ) : Series (R.walkAt W i) ((R.bundle W).old i) d where
  layer l n := image _ _ ((H.group i l).lowerCentralSeries n)
  stable l n b j := by
    apply image_preserves
    apply layer_normalizes
    rw [full,Subgroup.coe_mul]
    exact Subgroup.mul_mem _ (Subgroup.le_normalizer (R.mult_mem W H i l _)) (H.stable _ _ _)
  start l := by
    rw [Subgroup.lowerCentralSeries_zero]
    exact mem_image (R.old_mem W H i l)
  duplicates l b j k := by
    change reduce (R.full W i (b,j)) * (reduce (R.full W i (b,k)))⁻¹ ∈ _
    rw [Subgroup.lowerCentralSeries_zero,← map_inv,← map_mul,full,full,mul_inv_rev,← mul_assoc,
      mul_inv_cancel_right]
    exact mem_image ((H.group i l).mul_mem (R.mult_mem W H i l (b,j))
      ((H.group i l).inv_mem (R.mult_mem W H i l (b,k))))
  central l n x hx y hy := by
    rw [Subgroup.lowerCentralSeries_zero] at hy
    exact image_central _ _ hx hy
  ends l n hn := by
    have hh := (H.group i l).lowerCentralSeries_antitone hn
    rw [H.stops] at hh
    rw [eq_bot_iff.mpr hh,image_bot]

theorem short [Fintype L] [Nonempty L] (H : Local W d) : (R.trial W).Short d :=
  (R.bundle W).short R.rep (R.series W H)

end Region

end
end Multiplicity.Residue


