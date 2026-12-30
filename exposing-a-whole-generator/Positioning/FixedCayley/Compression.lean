import Positioning.FixedCayley.Parity
import Positioning.FixedCayley.Branches

/-! A function of the light letters compresses to its root expectation
on the cone of words beginning with the distinguished generator. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n : ℕ} {u : Word} {X : FieldOp n} {F : TreeOp}

theorem avoid_head (hu : Avoids u) (hne : u ≠ 1) {w : Word} {b : Bool}
    (hw : w.toWord.head? = some (0,b)) (c : Bool) :
    (u⁻¹*w).toWord.head? ≠ some (0,c) := by
  have he : (u⁻¹*w).toWord = (u⁻¹).toWord ++ w.toWord := by
    apply word_append
    intro i hi j hj
    have hj' : j = (0,b) := Option.some.inj (hj.symm.trans hw)
    rw [hj']
    exact hu.inv _ (List.mem_of_mem_getLast? hi)
  have hn := mt FreeGroup.toWord_eq_nil_iff.mp (inv_ne_one.mpr hne)
  intro h
  rw [he,List.head?_append,List.head?_eq_some_head hn] at h
  apply hu.inv (0,c) _ rfl
  apply List.mem_of_mem_head?
  rw [List.head?_eq_some_head hn]
  exact h

theorem mask_avoid (hu : Avoids u) (hne : u ≠ 1) (b c : Bool) :
    mask (0,b)*shift u*mask (0,c) = 0 := by
  ext x w
  rw [mul_apply_eq_comp,mul_apply_eq_comp,mask_apply,shift_apply,mask_apply]
  by_cases hw : w.toWord.head? = some (0,b)
  · rw [ite_eq_left hw,ite_eq_right (avoid_head hu hne hw c)];rfl
  · rw [ite_eq_right hw];rfl

theorem sector_avoid (hu : Avoids u) :
    sector 0 * shift u * sector 0 = mean (shift u) • sector 0 := by
  by_cases hn : u = 1
  · rw [hn,map_one,mean_one,mul_one,one_smul,sector_sq]
  simp only [sector,mean_shift,ite_eq_right hn,zero_smul,add_mul,mul_add,mask_avoid hu hn,add_zero]

theorem Poly.compress (h : Poly (Away n) X F) :
    sector 0 * F * sector 0 = mean F • sector 0 := by
  induction h with
  | zero => simp
  | atom w hw => exact sector_avoid hw.2
  | add _ _ h₁ h₂ => rw [mean_add,add_smul,mul_add,add_mul,h₁,h₂]
  | smul a _ ih => rw [mul_smul_comm,smul_mul_assoc,ih,mean_smul,mul_smul]

theorem sector_norm (j : ℕ) : ‖sector j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h := proj_complement (sector_sa j) (sector_sq j) x
  rw [proj_form (sector_sa j) (sector_sq j)] at h
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  linarith [sq_nonneg ‖x-sector j x‖]

theorem compress_away (h : Approx True (Away n) X F) :
    sector 0 * F * sector 0 = mean F • sector 0 := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨_,G,hg,-,hf⟩ := h _ (half_pos he)
  have h₁ := norm_prod (norm_prod (sector_norm 0) (hf trivial)) (sector_norm 0)
  have h₂ : ‖(mean F-mean G) • sector 0‖ ≤ ε/2 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sector_norm _)).trans
      ((mean_diff F G).trans (hf trivial))
  have hh := norm_sub_le_of_le h₁ h₂
  rw [mul_sub,sub_mul,hg.compress,sub_smul,sub_sub_sub_cancel_right] at hh
  exact hh.trans (by linarith)

end
end FixedCayley
