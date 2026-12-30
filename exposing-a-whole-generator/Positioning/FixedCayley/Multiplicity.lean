import Positioning.FixedCayley.Quasirandom
import Positioning.FixedCayley.Spectral
import Positioning.FixedCayley.Forms

/-! Spectral consequence of the dimension bound. For a positive
equivariant operator annihilating the fixed vectors, each positive
eigenvalue occurs in dimension at least p/4. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Module
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {T : Op E} {p : Prime} {a : ℝ}

theorem count_trace (ht : IsSelfAdjoint T) (hp : Lower T 0) (a : ℝ) :
    (countAbove T a:ℝ) * a ≤ (tr T).re := by
  let s := univ.filter (fun i => a < eigenVal ht i)
  rw [countAbove_eigen ht,tr_form T (eigenBasis ht)]
  simp only [eigen_form ht]
  calc
    _ = ∑ _ ∈ s, a := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, eigenVal ht i := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => eigen_ge ht hp i

def InvariantKernel (π : Representation ℂ (SL p) E) (T : Op E) : Prop :=
  (∀ g x, T (π g x) = π g (T x)) ∧ (∀ x, (∀ g, π g x = x) → T x = 0)

omit [FiniteDimensional ℂ E] in
def spectralPiece {π : Representation ℂ (SL p) E}
    (h : InvariantKernel π T) (a : ℝ) : Subrepresentation π where
  toSubmodule := End.eigenspace T.toLinearMap (a:ℂ)
  apply_mem_toSubmodule := by
    intro g x hx
    apply End.mem_eigenspace_iff.mpr
    change T (π g x) = _
    rw [h.1,show T x = (a:ℂ) • x from End.mem_eigenspace_iff.mp hx,map_smul]

variable {π : Representation ℂ (SL p) E}

omit [FiniteDimensional ℂ E] in
theorem spectral_piece_apply (h : InvariantKernel π T)
    {x : E} (hx : x ∈ (spectralPiece h a).toSubmodule) : T x = a • x := by
  rw [← Complex.coe_smul]
  exact End.mem_eigenspace_iff.mp hx

theorem InvariantKernel.weight (h : InvariantKernel π T) (hp : 4 ≤ (p:ℕ))
    (ht : IsSelfAdjoint T) (hl : Lower T 0) (i : Dim E) :
    size p * eigenVal ht i ≤ 8*(tr T).re := by
  have hn := eigen_ge ht hl i
  have hx := count_trace ht hl (eigenVal ht i/2)
  rcases hn.eq_or_lt with h₀|h₀
  · rw [← h₀] at hx ⊢
    linarith
  let S := spectralPiece h (eigenVal ht i)
  have he : eigenBasis ht i ∈ S.toSubmodule := by
    apply End.mem_eigenspace_iff.mpr
    exact (eigen_apply ht i).trans (Complex.coe_smul _ _).symm
  have hne : ¬S.toRepresentation.IsTrivial := by
    intro hh
    have hz := h.2 (eigenBasis ht i) fun g =>
      congrArg Subtype.val (S.toRepresentation.isTrivial_apply g ⟨_,he⟩)
    rw [eigen_apply ht i] at hz
    exact (smul_ne_zero h₀.ne' ((eigenBasis ht).orthonormal.ne_zero i)) hz
  have ha : Above T (eigenVal ht i/2) S.toSubmodule := by
    intro x hm hne
    rw [form_pair,spectral_piece_apply h hm,pair_smul_left,pair_self]
    exact mul_lt_mul_of_pos_right (half_lt_self h₀) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  have hd := quasi_dim hp S.toRepresentation hne
  have he' : (finrank ℂ S.toSubmodule:ℝ) ≤ countAbove T (eigenVal ht i/2) :=
    Nat.cast_le.mpr (above_dim ha)
  linarith [mul_le_mul_of_nonneg_right hd hn,mul_le_mul_of_nonneg_right he' hn]

theorem InvariantKernel.bound (h : InvariantKernel π T) (hp : 4 ≤ (p:ℕ))
    (ht : IsSelfAdjoint T) (hl : Lower T 0) (x : E) :
    size p * ‖T x‖^2 ≤ 8*(tr T).re * form T x := by
  conv_lhs => rw [← eigen_diag ht,diag_norm_sq]
  rw [form_spectral ht,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [sq,← mul_assoc,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.weight hp ht hl i) (eigen_ge ht hl i)) (sq_nonneg _)

end
end FixedCayley
