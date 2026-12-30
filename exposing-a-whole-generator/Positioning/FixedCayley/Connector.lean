import Positioning.FixedCayley.TwoVariables

/-! Products of consecutive leading terms across a fixed old matrix.
With equal directions the connector is a quadratic, otherwise a
nonzero linear polynomial in one direction or a nonzero constant. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {p : Prime} {x y u : Fp p} {H : SL p} {b c : Bool}

theorem join_unique (hx : joinValue x H u = 0) (hy : joinValue y H u = 0) : x = y := by
  unfold joinValue at hx hy
  have hn : H 0 0 + H 0 1*u ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_sub,neg_eq_zero] at hx
    have hh : (1:Fp p) = 0 := by
      linear_combination H 1 1 * he - H 0 1 * hx - sl_det H
    exact one_ne_zero hh
  exact mul_right_cancel₀ hn ((sub_eq_zero.mp hx).trans (sub_eq_zero.mp hy).symm)

theorem join_quadratic (H : SL p) :
    TopCoeff 2 (H 0 1) (fun u => joinValue u H u) := by
  have line (i : Fin 2) : TopCoeff 1 (H i 1) (fun u => H i 0 + H i 1*u) := by
    simpa using ((TopCoeff.const (H i 0)).raise (by decide : 0 < 1)).add
      ((TopCoeff.const (H i 1)).mul TopCoeff.var)
  simpa only [one_mul,sub_zero,id,joinValue] using
    (TopCoeff.var.mul (line 0)).sub ((line 1).raise (by decide : 1 < 2))

def sideOffset (b : Bool) (x : Fp p) : Parameters p :=
  bif b then (x,0,0) else (0,x,0)

theorem sideOffset_add (t : Parameters p) (b : Bool) (x : Fp p) :
    side (t+sideOffset b x) b = side t b+x ∧
    side (t+sideOffset b x) (!b) = side t (!b) := by
  cases b <;> simp [sideOffset,side]

theorem join_rare (h : b = c ∨ H 0 1 ≠ 0) :
    fraction (fun t : Parameters p => joinValue (side t (!b)) H (side t c) = 0) ≤ 2/size p := by
  by_cases he : (!b) = c
  · have hb : b ≠ c := by rw [← he]; exact (Bool.not_ne_self _).symm
    rw [he,side_uniform c (fun u => joinValue u H u = 0)]
    simpa using (join_quadratic H).rare (h.resolve_left hb)
  have he' : b = c := by cases b <;> cases c <;> simp_all
  subst c
  refine le_trans (b := 1/size p) ?_ (div_le_div_of_nonneg_right (by norm_num) (size_pos p).le)
  refine sweep_le _ (fun x : Fp p => Equiv.addRight (sideOffset (!b) x)) ?_
  intro t
  apply rare_unique
  intro x y hx hy
  have eq (z : Fp p) :
      joinValue (side (t+sideOffset (!b) z) (!b)) H (side (t+sideOffset (!b) z) b) =
      joinValue (side t (!b)+z) H (side t b) := by
    obtain ⟨hl,hr⟩ := sideOffset_add t (!b) z
    rw [Bool.not_not] at hr;rw [hl,hr]
  exact add_left_cancel (join_unique ((eq x).symm.trans hx) ((eq y).symm.trans hy))

theorem same_side_rare (p : Prime) (b : Bool) :
    fraction (fun t : Parameters p × Parameters p => side t.1 b = side t.2 b) ≤ 1/size p := by
  refine sweep_le _ (fun x : Fp p => Equiv.prodCongr (Equiv.addRight (sideOffset b x))
    (Equiv.refl _)) ?_
  intro t
  apply rare_unique
  intro x y hx hy
  exact add_left_cancel (((sideOffset_add t.1 b x).1.symm.trans hx).trans
    (hy.symm.trans (sideOffset_add t.1 b y).1))

end
end FixedCayley
