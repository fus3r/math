import Positioning.FixedCayley.Approx

/-! Supported operators, contraction iteration, and cyclicity after closure. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n : ℕ} {P Q R : Word → Prop} {X Y : FieldOp n} {F G : TreeOp}

theorem Poly.supported (h : Poly P X F) : Supported P X :=
  ⟨_,h.approx⟩

theorem Supported.bounded (h : Supported P X) : Bounded X := h.choose_spec.bounded

theorem Supported.mono (h : Supported P X) (hp : ∀ w, P w → Q w) : Supported Q X :=
  ⟨_,h.choose_spec.mono hp⟩

theorem Supported.lift (h : Supported P X) (hp : ∀ w, P w → Uses n w) :
    Supported P (prior X) := ⟨_,h.choose_spec.lift hp⟩

theorem Supported.add (h : Supported P X) (h' : Supported P Y) :
    Supported P (X+Y) := ⟨_,h.choose_spec.add h'.choose_spec⟩

theorem Supported.sub (h : Supported P X) (h' : Supported P Y) :
    Supported P (X-Y) := ⟨_,h.choose_spec.sub h'.choose_spec⟩

theorem Supported.smul (h : Supported P X) (r : ℝ) :
    Supported P (r • X) := ⟨_,h.choose_spec.smul r⟩

theorem Supported.mul (h : Supported P X) (h' : Supported Q Y)
    (hp : ∀ u v, P u → Q v → R (u*v)) : Supported R (X*Y) :=
  ⟨_,h.choose_spec.mul h'.choose_spec hp⟩

theorem Supported.join {X Y Z : FieldOp (n+1)}
    (h : Supported (Outer n) X) (h' : Supported (OldPart n) Y) (h'' : Supported (Outer n) Z) :
    Supported (Outer n) (X*Y*Z) := by
  let S : Word → Prop := fun w => ∃ u v, Outer n u ∧ OldPart n v ∧ w = u*v
  have hs : Supported S (X*Y) := h.mul h' fun u v hu hv => ⟨u,v,hu,hv,rfl⟩
  apply hs.mul h''
  rintro _ _ ⟨u,v,hu,hv,rfl⟩ hw
  exact outer_join hu hv hw

theorem Supported.of_close
    (h : ∀ ε : ℝ, 0 < ε → ∃ Y, Supported P Y ∧ Close X Y ε) : Supported P X := by
  refine ⟨0,Approx.limit ?_⟩
  intro ε he
  obtain ⟨_,⟨_,hu⟩,hc⟩ := h _ he
  exact ⟨_,_,hu,hc,False.elim⟩

theorem Supported.choose {X : FieldOp (n+1)} {c ε : ℝ}
    (h : Supported (Fresh n) X) (hm : Mixing c) (he : 0 < ε) :
    ∃ B, Controlled B c ∧ Close X B ε := by
  obtain ⟨_,_,hp,hc,-⟩ := h.choose_spec _ he
  exact ⟨_,hp.controlled hm,hc⟩

theorem Supported.contract {A B : FieldOp n}
    (hb : Bounded X) (h : ∀ᶠ t in draws n, ∀ i,
      X t i = A t i + B t i * X t i ∧ ‖B t i‖ ≤ 1/2)
    (step : ∀ Y : FieldOp n, Supported P Y → Supported P (A+B*Y)) :
    Supported P X := by
  obtain ⟨M,hm,hM⟩ := hb
  have hi (j : ℕ) : ∃ Y, Supported P Y ∧ Close X Y ((1/2)^j*M) := by
    induction j with
    | zero =>
      refine ⟨0,Poly.zero.supported,?_⟩
      simp only [pow_zero,one_mul,Close,Pi.zero_apply,sub_zero]
      exact hM
    | succ j ih =>
      obtain ⟨Y,hy,hc⟩ := ih
      refine ⟨_,step _ hy,?_⟩
      filter_upwards [h,hc] with t ht hu i
      rw [Pi.add_apply,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,(ht i).1,add_sub_add_left_eq_sub,
        ← mul_sub,pow_succ',mul_assoc]
      exact norm_prod (ht i).2 (hu i)
  apply Supported.of_close
  intro ε he
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (div_pos he hm) (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨Y,hy,hc⟩ := hi j
  exact ⟨_,hy,hc.weaken ((lt_div_iff₀ hm).mp hj).le⟩

theorem Approx.cyclic (h : Approx True P X F) (h' : Approx True Q Y G) :
    mean (F*G) = mean (G*F) := by
  have hz : |mean (F*G) - mean (G*F)| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε he
    let d := min 1 (ε/2/(‖F‖+‖G‖+1))
    have hd : 0 < d := by unfold d; positivity
    have hd' : d ≤ 1 := min_le_left _ _
    have he' : d*(‖F‖+‖G‖+1) ≤ ε/2 :=
      (le_div_iff₀ (by positivity : 0 < ‖F‖+‖G‖+1)).mp (min_le_right _ _)
    obtain ⟨_,U,hu,-,hs⟩ := h _ hd
    obtain ⟨_,V,hv,-,ht⟩ := h' _ hd
    have h₁ := (mean_diff _ _).trans ((norm_difference_prod (le_refl ‖F‖) (le_refl ‖G‖)
      (hs trivial) (ht trivial) hd').trans he')
    rw [add_comm ‖F‖ ‖G‖] at he'
    have h₂ := (mean_diff _ _).trans ((norm_difference_prod (le_refl ‖G‖) (le_refl ‖F‖)
      (ht trivial) (hs trivial) hd').trans he')
    rw [hu.cyclic hv] at h₁
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2],
      by linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1]⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

end
end FixedCayley
