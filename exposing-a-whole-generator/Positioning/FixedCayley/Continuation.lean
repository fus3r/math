import Positioning.FixedCayley.Feedback

/-! Continuation on a finite mesh. The high probability inequalities only
have to hold for each fixed parameter, so a finite mesh suffices even
when the exceptional sets depend on that parameter. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n : ℕ} {u : ℝ}

theorem by_mesh {P : ℝ → Prop} {d : ℝ} (hd : 0 < d) (h0 : P 0)
    (step : ∀ a b, |a| ≤ |u| → |b| ≤ |u| → |b-a| ≤ d → P a → P b) : P u := by
  have h (j : ℕ) (b : ℝ) (hb : |b| ≤ |u|) (hj : |b| ≤ j*d) : P b := by
    induction j generalizing b with
    | zero =>
      rw [Nat.cast_zero,zero_mul,abs_nonpos_iff] at hj
      rwa [hj]
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at hj
      by_cases hs : |b| ≤ d
      · exact step 0 b (by simp) hb (by simpa) h0
      by_cases hpos : 0 ≤ b
      · rw [abs_of_nonneg hpos] at hs hb hj
        have hle : |b-d| ≤ |u| := abs_le.mpr (by constructor <;> linarith)
        exact step (b-d) b hle (by rwa [abs_of_nonneg hpos])
          (by rw [sub_sub_cancel,abs_of_pos hd])
          (ih _ hle (abs_le.mpr (by constructor <;> linarith)))
      · rw [abs_of_neg (not_le.mp hpos)] at hs hb hj
        have hle : |b+d| ≤ |u| := abs_le.mpr (by constructor <;> linarith)
        exact step (b+d) b hle (by rwa [abs_of_neg (not_le.mp hpos)])
          (by rw [sub_add_cancel_left,abs_neg,abs_of_pos hd])
          (ih _ hle (abs_le.mpr (by constructor <;> linarith)))
  obtain ⟨j,hj⟩ := exists_nat_gt (|u|/d)
  exact h j _ le_rfl ((div_lt_iff₀ hd).mp hj).le

theorem continue_outer (T S : ℝ → FieldOp (n+1)) (Q : FieldOp (n+1))
    (hQ : Supported (OldPart n) Q)
    (h0 : T 0 = 0)
    (hs : ∀ a, |a| ≤ |u| → Supported (Outer n) (S a))
    (hl : ∀ a b, |a| ≤ |u| → |b| ≤ |u| → ∀ t i, ‖S b t i - S a t i‖ ≤ 27*|b-a|)
    (hM : ∃ M : ℝ, 0 < M ∧ ∀ a, |a| ≤ |u| →
      ∀ᶠ t in draws (n+1), ∀ i, ‖T a t i‖ ≤ M)
    (he : ∀ a, |a| ≤ |u| → ∀ᶠ t in draws (n+1), ∀ i,
      T a t i = S a t i + T a t i * Q t i * S a t i ∧
      T a t i = S a t i + S a t i * Q t i * T a t i) :
    Supported (Outer n) (T u) := by
  obtain ⟨M,hm,hM⟩ := hM
  obtain ⟨N,hn,hN⟩ := hQ.bounded
  let d := (1/2)/((1+M*N)*27*N)
  have hd : 0 < d := by unfold d; positivity
  apply by_mesh (P := fun a => Supported (Outer n) (T a)) hd
  · rw [h0]; exact Poly.zero.supported
  intro a b ha hb hab ht
  let Z := S b - S a
  let V := Z + T a * Q * Z
  have hz : Supported (Outer n) Z := (hs b hb).sub (hs a ha)
  have hv : Supported (Outer n) V := hz.add (ht.join hQ hz)
  apply Supported.contract (A := T a + V) (B := V*Q) ⟨M,hm,hM b hb⟩
  · filter_upwards [he a ha,he b hb,hM a ha,hN] with t hs₁ hs₂ hu hq i
    refine ⟨feedback (hs₁ i).1 (hs₂ i).2,?_⟩
    have hc := hl a b ha hb t i
    refine (norm_prod (norm_add_le_of_le hc (norm_prod (norm_prod (hu i) (hq i)) hc)) (hq i)).trans ?_
    have hb' : |b-a| * ((1+M*N)*27*N) ≤ 1/2 := (le_div_iff₀ (by positivity)).mp hab
    linarith
  intro Y hy
  exact (ht.add hv).add (hv.join hQ hy)

end
end FixedCayley
