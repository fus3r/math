import Positioning.FixedCayley.Coupling

/-! Functional calculus with a prescribed multiplicatively closed support.
This records extra symmetries of the old words in the free model. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Polynomial Ring

structure Language (P : Word → Prop) : Prop where
  one : P 1
  mul : ∀ u v, P u → P v → P (u*v)

variable {n : ℕ} {X : FieldOp n} {F : TreeOp} {P : Word → Prop} {z w : ℝ}

theorem Approx.substitute (h : Approx True P X F) (hp : Language P) (q : Polynomial ℝ) :
    Approx True P (polyField X q) (aeval F q) := by
  induction q using Polynomial.induction_on' with
  | add p q h₁ h₂ =>
    have he : polyField X (p+q) = polyField X p + polyField X q := by
      funext t i
      rw [polyField,map_add]; rfl
    rw [he,map_add]
    exact h₁.add h₂
  | monomial j a =>
    have he : polyField X (monomial j a) = a • X^j := by
      funext t i
      rw [polyField,aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
        Pi.smul_apply,Pi.smul_apply,Pi.pow_apply,Pi.pow_apply]
    have hj : Approx True P (X^j) (F^j) := by
      clear he
      induction j with
      | zero => rw [pow_zero,pow_zero]; exact (Poly.one hp.one).approx
      | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul h hp.mul
    rw [he,aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    exact hj.smul a

theorem Approx.clip_inv (hc : Approx True P X F) (hp : Language P)
    (hX : ∀ t i, IsSelfAdjoint (X t i)) (hF : IsSelfAdjoint F)
    (hw : 0 < w) (h : Upper F (z-w)) :
    Approx True P (invField (clipped hX z w)) (inverse (gap z F)) := by
  obtain ⟨M,_,hf,hx⟩ := hc.both
  apply Approx.limit
  intro ε he
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn (-M) M (invClip z w)
    (continuous_invClip z hw).continuousOn ε he
  exact ⟨_,_,hc.substitute hp q,hx.mono fun t ht i => finite_approx (hX t i) hw he.le (ht i) hq,
    fun _ => free_approx hF hw he.le hf h hq⟩

theorem Approx.gap_inv (hc : Approx True P X F) (hp : Language P)
    (hX : ∀ t i, IsSelfAdjoint (X t i)) (hF : IsSelfAdjoint F)
    (hw : 0 < w) (h : Upper F (z-w)) (ha : ∀ᶠ t in draws n, ∀ i, Upper (X t i) (z-w)) :
    Approx True P (invField (z • (1 : FieldOp n) - X)) (inverse (gap z F)) := by
  apply Approx.limit
  intro ε he
  refine ⟨_,_,hc.clip_inv hp hX hF hw h,?_,fun _ => by rw [sub_self,norm_zero];exact he.le⟩
  filter_upwards [ha] with t ht i
  change ‖inverse (gap z (X t i)) - inverse (clip (hX t i) z w)‖ ≤ ε
  rw [clip_eq_gap _ (ht i),sub_self,norm_zero]; exact he.le

theorem Approx.mean_zero (hc : Approx True P X F) (hp : ¬P 1) : mean F = 0 := by
  have he {Y : FieldOp n} {G : TreeOp} (h : Poly P Y G) : mean G = 0 := by
    induction h with
    | zero => exact FixedCayley.mean_zero
    | atom w hw => rw [mean_shift,ite_eq_right (show w ≠ 1 from fun he => hp (he ▸ hw))]
    | add _ _ h₁ h₂ => rw [mean_add,h₁,h₂,add_zero]
    | smul _ _ ih => rw [mean_smul,ih,mul_zero]
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨_,G,hg,-,hf⟩ := hc _ hε
  simpa only [he hg,sub_zero,zero_add] using (mean_diff F G).trans (hf trivial)

end
end FixedCayley
