import Positioning.FixedCayley.Chart

/-! Uniform density comparison between the affine coordinates
and the group. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem card_by_partial_inverse (P : X → Prop) [DecidablePred P]
    (f : X → Y) (g : Y → X) (h : ∀ x, ¬P x → g (f x) = x) :
    Fintype.card X ≤ Fintype.card Y + (univ.filter P).card := by
  have he := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ] at he
  have hi : (univ.filter fun x => ¬P x).card ≤ Fintype.card Y := by
    refine le_trans (card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) ?_) (by simp)
    intro x hx y hy hb
    exact (h x (mem_filter.mp hx).2).symm.trans ((congrArg g hb).trans (h y (mem_filter.mp hy).2))
  omega

theorem sl_lower (p : Prime) : (p:ℕ)^3 ≤ 2*Fintype.card (SL p) := by
  have he := card_by_partial_inverse (fun t : Parameters p => t.2.2 = 0)
    pack unpack (fun _ => unpack_pack)
  rw [parameters_card] at he
  have hh : 2*(p:ℕ)^2 ≤ (p:ℕ)^3 := by
    rw [pow_succ' _ 2]
    exact Nat.mul_le_mul_right _ p.property.two_le
  have := chart_zero_card p
  omega

theorem sl_upper (p : Prime) : Fintype.card (SL p) ≤ 2*(p:ℕ)^3 := by
  have he := card_by_partial_inverse (fun g : SL p => g 0 1 = 0)
    unpack pack (fun _ => pack_unpack)
  rw [parameters_card] at he
  have hh : (p:ℕ)^2 ≤ (p:ℕ)^3 := Nat.pow_le_pow_right p.property.pos (by decide)
  have := miss_card p
  omega

theorem sl_upper_real (p : Prime) : (Fintype.card (SL p):ℝ) ≤ 2*size p^3 := by
  unfold size;exact_mod_cast sl_upper p

theorem chart_ratio (p : Prime) :
    (Fintype.card (Parameters p):ℝ) ≤ 2*(Fintype.card (SL p):ℝ) := by
  rw [parameters_card]
  exact_mod_cast sl_lower p

theorem fraction_card (P : X → Prop) [DecidablePred P] :
    fraction P = ((univ.filter P).card : ℝ) / Fintype.card X := by
  rw [fraction]
  congr 3
  ext; simp

theorem chart_miss (p : Prime) :
    fraction (fun g : SL p => g 0 1 = 0) ≤ 2/size p := by
  have hc : (size p)^3 ≤ 2*(Fintype.card (SL p):ℝ) := by
    unfold size;exact_mod_cast sl_lower p
  have hd : 0 < (Fintype.card (SL p):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh : ((univ.filter fun g : SL p => g 0 1 = 0).card : ℝ) ≤ (size p)^2 := by
    unfold size;exact_mod_cast miss_card p
  rw [fraction_card,div_le_div_iff₀ hd (size_pos p)]
  refine le_trans (mul_le_mul_of_nonneg_right hh (size_pos p).le) ?_
  linarith

end
end FixedCayley
