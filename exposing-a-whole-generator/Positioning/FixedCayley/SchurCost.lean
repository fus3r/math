import Positioning.FixedCayley.Schur

/-! The ordinary step pays the squared Hilbert-Schmidt norm of the
compressed approximant. Only an upper form error on the compression is
needed. The approximant need not be self-adjoint. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Module
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A B W P : Op E} {z w ℓ : ℝ}

theorem hs2_charge (V : Submodule ℂ E) (B : Op E) (hl : 0 < ℓ)
    (h : ∀ x ∈ V, ‖x‖ = 1 → ℓ ≤ form B x) :
    (finrank ℂ V : ℝ) ≤ hs2 B / ℓ^2 := by
  let e := stdOrthonormalBasis ℂ V
  let v : Dim V → E := fun i => (e i).val
  have hn (i : Dim V) : ‖v i‖ = 1 := e.norm_eq_one i
  have ho : Orthonormal ℂ v := by
    refine ⟨hn, ?_⟩
    exact fun i j hij => e.orthonormal.inner_eq_zero hij
  rw [le_div_iff₀ (by positivity)]
  have he : (finrank ℂ V : ℝ) * ℓ^2 = ∑ _ : Dim V, ℓ^2 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [he]
  refine le_trans (sum_le_sum fun i _ => ?_) (hs2_ortho B ho)
  apply pow_le_pow_left₀ hl.le
  refine (h _ (e i).property (hn i)).trans ?_
  rw [form_pair]
  exact (pair_le (B (v i)) (v i)).trans (by rw [hn,mul_one])

theorem perturb_count (hA : IsSelfAdjoint A) (hl : 0 < ℓ)
    (hB : Upper (W-B) (ℓ/2)) :
    (countAbove (A+W) (z+ℓ) : ℝ) ≤ (countAbove A z : ℝ) + hs2 B / (ℓ/2)^2 := by
  obtain ⟨S,hS,he⟩ := countAbove_attained (A+W) (z+ℓ)
  let V := S ⊓ (high hA z)ᗮ
  have hd : finrank ℂ S ≤ finrank ℂ V + finrank ℂ (high hA z) := cut_dim S _
  rw [he,high_dim] at hd
  refine (Nat.cast_le.mpr hd).trans ?_
  rw [Nat.cast_add,add_comm]
  apply add_le_add_right
  apply hs2_charge V B (half_pos hl)
  intro x hx hn
  have h₀ : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have h₁ := hS x hx.1 h₀
  have h₂ := low_below hA z hx.2
  have h₃ := hB x
  rw [form_add] at h₁
  rw [form_sub] at h₃
  rw [hn] at h₁ h₂ h₃
  linarith

theorem upper_sandwich (hP : IsSelfAdjoint P) (hp : ‖P‖ ≤ 1) (hl : 0 ≤ ℓ)
    (h : Upper B ℓ) : Upper (P * B * P) ℓ := by
  intro x
  rw [form_sandwich hP]
  apply (h _).trans
  apply mul_le_mul_of_nonneg_left _ hl
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [one_mul] using P.le_of_opNorm_le hp x

theorem schur_ordinary (hA : IsSelfAdjoint A) (hW : IsSelfAdjoint W) (hw : 0 < w)
    (hb : Lower (clip hA z w - W) (w/2)) (hl : 0 < ℓ)
    (hB : Upper (correction (clip hA z w) W-B) (ℓ/2)) :
    (countAbove (A+W) (z+ℓ) : ℝ) ≤ (countAbove A z : ℝ) +
      hs2 (cut hA (z-w) * B * cut hA (z-w)) / (ℓ/2)^2 := by
  refine (Nat.cast_le.mpr (schur_count hA hW hw hb hl.le)).trans
    (perturb_count hA hl ?_)
  rw [← sub_mul, ← mul_sub]
  exact upper_sandwich (cut_sa _ _) (cut_norm _ _) (half_pos hl).le hB

theorem top_shift (A B : Op E) {s t : ℝ} (h : s ≤ t) (z : ℝ) :
    countAbove (A+B) (z+t) ≤ countAbove (A+(B-s • (1 : Op E))) z := by
  apply countAbove_mono
  intro x hx
  rw [form_add] at hx
  rw [form_add,form_sub,form_smul,form_one]
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖x‖)]

end
end FixedCayley
