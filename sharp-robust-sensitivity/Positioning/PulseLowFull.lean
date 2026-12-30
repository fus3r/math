import Positioning.PulseLowGrid

/-! The value of the top Fourier coefficient follows from the common parity of
the marked words, independently in each block. -/
namespace Pulse.Lower
open Strip Finset
noncomputable section

variable {m : ℕ}

private theorem full_zero (hm : 0 < m) : (∑ x : Word m, wal univ x) = 0 := by
  let i : Fin m := ⟨0,hm⟩
  have he := Equiv.sum_comp (Function.Involutive.toPerm (Strip.flip i) (Strip.flip_flip i))
    (wal univ)
  change (∑ x : Word m, wal univ (Strip.flip i x)) = _ at he
  simp only [wal_flip (mem_univ i),sum_neg_distrib] at he
  linarith

private theorem grid_wal (x : Word (m*m)) :
    wal univ x = ∏ i : Fin m, wal univ (grid m x i) := by
  unfold wal
  rw [← Equiv.prod_comp finProdFinEquiv (fun j => val (x j)), Fintype.prod_prod_type]
  rfl

private def block (M : Finset (Word m)) (x : Word m) : ℝ :=
  if x ∈ M then 0 else wal univ x

private theorem block_sum {M : Finset (Word m)} (hM : GoodMarks M) (hm : 0 < m) :
    |∑ x, block M x| = (M.card : ℝ) := by
  obtain ⟨b,hb⟩ := hM.2
  have h (x : Word m) : block M x = wal univ x - if x ∈ M then val b else 0 := by
    by_cases hx : x ∈ M
    · simp [block,hx,hb x hx]
    · simp [block,hx]
  simp only [h,sum_sub_distrib,full_zero hm,zero_sub,abs_neg,← sum_filter]
  cases b <;> simp [val]

private theorem block_prod (M : Finset (Word m)) (x : Word (m*m)) :
    val (alarm M x) * wal univ x = 2 * (∏ i, block M (grid m x i)) - wal univ x := by
  by_cases h : ∃ i, grid m x i ∈ M
  · rw [alarm_true.mpr h]
    obtain ⟨i,hi⟩ := h
    have hz : (∏ i, block M (grid m x i)) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [block,hi])
    simp [hz,val]
  · have hu (i : Fin m) : block M (grid m x i) = wal univ (grid m x i) :=
      ite_eq_right (fun hi => h ⟨i,hi⟩)
    have hz : alarm M x = false := by simp [alarm,h]
    simp only [hu,hz,val, Bool.false_eq_true,ite_false,one_mul,← grid_wal]
    ring

private theorem block_factor (M : Finset (Word m)) :
    (∑ x : Word (m*m), ∏ i, block M (grid m x i)) = (∑ x, block M x)^m := by
  rw [Equiv.sum_comp (grid m) (fun X => ∏ i, block M (X i))]
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Word m) (fun _ x => block M x)]
  simp

theorem alarm_coeff {M : Finset (Word m)} (hM : GoodMarks M) (hm : 0 < m) :
    |coeff (alarm M) univ| = 2 * ((M.card : ℝ) / 2^m)^m := by
  rw [coeff]
  simp_rw [block_prod]
  rw [sum_sub_distrib,← mul_sum,block_factor,full_zero (Nat.mul_pos hm hm),sub_zero,
    abs_div,abs_mul,abs_pow,block_sum hM hm,div_pow,← pow_mul]
  simp [mul_div_assoc]

end
end Pulse.Lower

namespace Pulse
open Strip Finset Lower
noncomputable section

theorem square_lower (m : ℕ) (hm : 0 < m) :
    ∃ f : Word (m*m) → Bool, (∀ x, sens f x ≤ m) ∧
      4 / (6*(m:ℝ))^(2*m) ≤ coeff f univ ^ 2 := by
  obtain ⟨M,hM,hs⟩ := marks_exist m hm
  refine ⟨alarm M,alarm_bound hM,?_⟩
  have hd : (1:ℝ) / (6*m) ≤ (M.card:ℝ) / 2^m := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,mul_comm (M.card:ℝ)]
    exact_mod_cast hs
  rw [← sq_abs,alarm_coeff hM hm]
  calc
    _ = (2 * ((1:ℝ)/(6*m))^m)^2 := by
      rw [mul_pow (2:ℝ),← pow_mul,div_pow,one_pow,Nat.mul_comm m 2]
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) (by positivity)) _

end
end Pulse
