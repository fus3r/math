import Positioning.FixedCayley.Poly

/-! Uniform approximation across the blocks on events whose probability
tends to one. The event is allowed to depend on the requested precision. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n : ℕ} {a b d : ℝ} {X Y U V : FieldOp n}

theorem op_one_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ‖(1 : Op E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le

theorem norm_prod {A : Type} [NormedRing A] {x y : A}
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x*y‖ ≤ a*b :=
  (norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem norm_scaled {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {x : A}
    (hx : ‖x‖ ≤ a) (r : ℝ) : ‖r • x‖ ≤ |r| * a := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem norm_scalar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : ℝ) :
    ‖x • (1 : Op E)‖ ≤ |x| := (norm_scaled op_one_le x).trans_eq (mul_one _)

theorem norm_difference_prod {A : Type} [NormedRing A] {x y u v : A}
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (hu : ‖x-u‖ ≤ d) (hv : ‖y-v‖ ≤ d) (hd : d ≤ 1) :
    ‖x*y-u*v‖ ≤ d*(a+b+1) := by
  have he : ‖v‖ ≤ 1+b :=
    (norm_le_norm_sub_add v y).trans (add_le_add ((norm_sub_rev _ _).le.trans (hv.trans hd)) hy)
  rw [show x*y-u*v = x*(y-v)+(x-u)*v by rw [mul_sub,sub_mul,sub_add_sub_cancel]]
  exact (norm_add_le_of_le (norm_prod hx hv) (norm_prod hu he)).trans_eq (by ring)

theorem Bounded.add (hx : Bounded X) (hy : Bounded Y) : Bounded (X+Y) := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,hb,hy⟩ := hy
  exact ⟨a+b,by positivity,(hx.and hy).mono fun _ h i => norm_add_le_of_le (h.1 i) (h.2 i)⟩

theorem Bounded.sub (hx : Bounded X) (hy : Bounded Y) : Bounded (X-Y) := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,hb,hy⟩ := hy
  exact ⟨a+b,by positivity,(hx.and hy).mono fun _ h i => norm_sub_le_of_le (h.1 i) (h.2 i)⟩

theorem Bounded.mul (hx : Bounded X) (hy : Bounded Y) : Bounded (X*Y) := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,hb,hy⟩ := hy
  exact ⟨a*b,by positivity,(hx.and hy).mono fun _ h i => norm_prod (h.1 i) (h.2 i)⟩

theorem Bounded.smul (hx : Bounded X) (x : ℝ) : Bounded (x • X) := by
  obtain ⟨a,_,hx⟩ := hx
  exact Bounded.of_le (M := |x| * a) (hx.mono fun _ h i => norm_scaled (h i) _)

theorem Close.weaken (h : Close X Y a) (hab : a ≤ b) : Close X Y b :=
  h.mono fun _ ht i => (ht i).trans hab

theorem Close.trans (h : Close X Y a) (h' : Close Y U b) : Close X U (a+b) := by
  filter_upwards [h,h'] with t ht hu i
  rw [← sub_add_sub_cancel (X t i) (Y t i) (U t i)]
  exact norm_add_le_of_le (ht i) (hu i)

theorem Close.add (h : Close X Y a) (h' : Close U V b) : Close (X+U) (Y+V) (a+b) := by
  filter_upwards [h,h'] with t ht hu i
  simp only [Pi.add_apply,add_sub_add_comm]
  exact norm_add_le_of_le (ht i) (hu i)

theorem Close.sub (h : Close X Y a) (h' : Close U V b) : Close (X-U) (Y-V) (a+b) := by
  filter_upwards [h,h'] with t ht hu i
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm]
  exact norm_sub_le_of_le (ht i) (hu i)

theorem Close.smul (h : Close X Y a) (r : ℝ) : Close (r • X) (r • Y) (|r| * a) := by
  filter_upwards [h] with t ht i
  simp only [Pi.smul_apply,← smul_sub]
  exact norm_scaled (ht i) r

theorem Close.mul (h : Close X U d) (h' : Close Y V d)
    (hx : ∀ᶠ t in draws n, ∀ i, ‖X t i‖ ≤ a) (hy : ∀ᶠ t in draws n, ∀ i, ‖Y t i‖ ≤ b)
    (hd : d ≤ 1) : Close (X*Y) (U*V) (d*(a+b+1)) := by
  filter_upwards [h,h',hx,hy] with t ht hu h₁ h₂ i
  exact norm_difference_prod (h₁ i) (h₂ i) (ht i) (hu i) hd

theorem Close.bounded (h : Close X Y a) (hy : Bounded Y) : Bounded X := by
  obtain ⟨b,_,hb⟩ := hy
  refine Bounded.of_le (M := a+b) ?_
  filter_upwards [h,hb] with t ht hu i
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (ht i) (hu i))

theorem Poly.bounded {P : Word → Prop} {F : TreeOp} (h : Poly P X F) : Bounded X := by
  induction h with
  | zero => exact Bounded.of_le (M := 0) (Eventually.of_forall fun _ _ => norm_zero.le)
  | atom w _ => exact wordOp_bounded _ _
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul x _ ih => exact ih.smul x

end
end FixedCayley
