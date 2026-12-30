import Positioning.FixedCayley.Probability

/-! Elementary counting estimates for finite fibres. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {X Y : Type} [Fintype Y] {s : Finset X} {d : ℕ}

theorem card_by_fibers (s : Finset X) (f : X → Y) [DecidableEq Y]
    (h : ∀ y, (s.filter fun x => f x = y).card ≤ d) :
    s.card ≤ d * Fintype.card Y := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
  simpa only [sum_const,card_univ,smul_eq_mul,Nat.mul_comm] using
    sum_le_sum (s := univ) (fun y _ => h y)

theorem weighted_fibers (s : Finset X) (f : X → Y) [DecidableEq Y]
    (h : ∀ y, (s.filter fun x => f x = y).card ≤ d)
    (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) :
    ∑ x ∈ s, w (f x) ≤ (d:ℝ) * ∑ y, w y := by
  rw [← sum_fiberwise_of_maps_to' (s := s) (t := univ) (g := f) (fun _ _ => mem_univ _) w,mul_sum]
  apply sum_le_sum
  intro y _
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h y)) (hw y)

theorem fiber_from_point (h : ∀ x ∈ s, s.card ≤ d) : s.card ≤ d := by
  rcases s.eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,card_empty];omega
  · exact h x hx

end
end FixedCayley
