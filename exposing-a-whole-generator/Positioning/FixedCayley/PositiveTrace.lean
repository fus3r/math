import Positioning.FixedCayley.AuxFree

/-! A sharper positive trace estimate without taking operator square
roots. Squaring a selfadjoint contraction would at least double any
excess over the unit bound, whereas all its powers remain contractions. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring Real

variable {n : ℕ} {X Y : FieldOp n} {B C : TreeOp} {L : ℝ}

theorem mean_double (hc : Lower C 0) (hs : IsSelfAdjoint C) (hb : IsSelfAdjoint B)
    (hx : Coupled X B) (hy : Coupled Y C) :
    2*mean (C*B) ≤ mean C + mean (C*(B*B)) := by
  have he := hc (root - B root)
  simp only [zero_mul,form_pair,map_sub,pair_sub_left,pair_sub_right] at he
  rw [adj_flip hs root (B root)] at he
  have hz : mean (C*(B*B)) = pair (C (B root)) (B root) := by
    rw [← mul_assoc,← hx.cyclic (hy.prod hx),mean,form_pair,mul_apply_eq_comp,
      mul_apply_eq_comp,adj_pair hb]
  rw [hz,mean,mean,form_pair,form_pair,mul_apply_eq_comp]
  linarith

theorem positive_trace_unit (hc : Lower C 0) (hs : IsSelfAdjoint C) (hb : IsSelfAdjoint B)
    (hx : Coupled X B) (hy : Coupled Y C) (hn : ‖B‖ ≤ 1) (hm : mean C ≤ 1) :
    mean (C*B) ≤ 1 := by
  by_contra! h
  let d := mean (C*B)-1
  have hd : 0 < d := sub_pos.mpr h
  have hi (j : ℕ) : ∃ Z : FieldOp n, ∃ D : TreeOp, Coupled Z D ∧ IsSelfAdjoint D ∧
      ‖D‖ ≤ 1 ∧ 1 + ((j:ℝ)+1)*d ≤ mean (C*D) := by
    induction j with
    | zero => exact ⟨_,_,hx,hb,hn,by unfold d;push_cast;linarith⟩
    | succ j ih =>
      obtain ⟨Z,D,hz,hh,hu,he⟩ := ih
      refine ⟨_,_,hz.prod hz,?_,(norm_prod hu hu).trans_eq (one_mul _),?_⟩
      · rw [isSelfAdjoint_iff,star_mul,hh.star_eq]
      · have hh' := mean_double hc hs hh hz hy
        rw [Nat.cast_succ]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hd.le]
  obtain ⟨j,hj⟩ := exists_nat_gt (‖C‖/d)
  obtain ⟨_,D,-,-,hn',he⟩ := hi j
  have hu := (le_abs_self _).trans ((mean_bound _).trans (norm_prod (le_refl ‖C‖) hn'))
  linarith [(div_lt_iff₀ hd).mp hj]

theorem positive_trace (hc : Lower C 0) (hs : IsSelfAdjoint C) (hb : IsSelfAdjoint B)
    (hx : Coupled X B) (hy : Coupled Y C) (hl : 0 < L) (hn : ‖B‖ ≤ L)
    (hm : mean C ≤ 1) : mean (C*B) ≤ L := by
  have hh : ‖L⁻¹ • B‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl),inv_mul_le_iff₀ hl,mul_one]
    exact hn
  have he := positive_trace_unit hc hs (tree_smul_sa hb L⁻¹) (hx.smul _) hy hh hm
  rw [mul_smul_comm,mean_smul,inv_mul_le_iff₀ hl,mul_one] at he
  exact he

theorem extra_cap : ∀ᶠ k : ℕ in atTop, 4*(auxCap k)^2 ≤ (√(auxWidth k))⁻¹ := by
  filter_upwards [mag_escape 4 (by norm_num : (81/10000:ℝ)*2 < 53/2000)] with k h
  rw [auxWidth_sqrt,auxCap,mag_pow,Nat.cast_ofNat];exact h

theorem Auxiliary.variance_mean {k : ℕ} {u x : ℝ} (h : Auxiliary k) (hu : |u| = light k)
    (hn : n ≤ k) (hx : auxWidth k ≤ x) (hcap : 4*(auxCap k)^2 ≤ (√(auxWidth k))⁻¹) :
    mean (freeRes k u n * branch 0 * freeC k u n x * branch 0 * freeRes k u n)
      ≤ (√(auxWidth k))⁻¹ := by
  have hR := (h.subRes_even hu hn).coupled
  have hA := (special_odd n).coupled
  have hC := (h.c_even hu hn hx).coupled
  rw [mul_assoc (freeRes k u n * branch 0) _ (branch 0),
    mul_assoc (freeRes k u n * branch 0), (hR.prod hA).cyclic ((hC.prod hA).prod hR)]
  have he := gap_lower (h.free_root hu hn).upper (auxLevel k n+x)
  have hp : 0 < auxLevel k n+x-auxLevel k n := by linarith [h.scale.wpos]
  have hs : IsSelfAdjoint (freeC k u n x) := adj_inv (adj_gap (freeAux_sa _ _ _) _)
  have ht := (hA.prod hR).prod (hR.prod hA)
  have hb : IsSelfAdjoint (branch 0 * freeRes k u n * (freeRes k u n * branch 0)) := by
    rw [isSelfAdjoint_iff,star_mul,star_mul,star_mul,(branch_sa _).star_eq,(freeRes_sa _ _ _).star_eq]
  have hr := h.freeRes_norm hu hn
  have hc : ‖branch 0 * freeRes k u n * (freeRes k u n * branch 0)‖ ≤ 4*(auxCap k)^2 :=
    (norm_prod (norm_prod (branch_norm _) hr) (norm_prod hr (branch_norm _))).trans_eq (by ring)
  have hl := h.scale.lpos
  have hv := positive_trace (he.inv_nonneg hp) hs hb ht hC (by positivity) hc (h.c_mean hu hn hx)
  simpa only [mul_assoc,freeC] using hv.trans hcap

end
end FixedCayley
