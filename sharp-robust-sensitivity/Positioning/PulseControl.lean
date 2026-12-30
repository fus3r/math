import Positioning.PulseCapture

namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ} {f : Word n → Bool} {A : ℕ → Word n → Prop} {x : Word n}
    {R I D : Finset (Fin n)} {p : List Step}

theorem growth {m : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (birth : ∀ q : List Step, energy (cut D (dp f A x R (q ++ [.birth]))) ≤
      b * energy (cut D (dp f A x R q))) (hm : p.count .birth ≤ m) :
    energy (cut D (dp f A x R p)) ≤
      (R.card:ℝ)^(p.count .cross) * b^(p.count .birth) * (m:ℝ)^(p.count .ret) := by
  induction p using List.reverseRecOn with
  | nil => simpa using (cut_nil (D:=D) (f:=f) (A:=A) (x:=x) (R:=R))
  | append_singleton p a ih =>
    have h : p.count .birth ≤ m := by rw [List.count_append] at hm; omega
    specialize ih h
    cases a with
    | cross =>
      refine cut_cross.trans ((mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)).trans ?_)
      apply le_of_eq
      simp [pow_succ]
      ring
    | birth =>
      refine (birth p).trans ((mul_le_mul_of_nonneg_left ih hb).trans ?_)
      apply le_of_eq
      simp [pow_succ]
      ring
    | ret =>
      refine (cut_ret h).trans ((mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)).trans ?_)
      apply le_of_eq
      simp [pow_succ]
      ring

theorem amp_shape (hn : amp f A x R I p ≠ 0) :
    p.count .cross = R.card ∧ p.count .birth = I.card ∧ p.count .ret = I.card := by
  have he : (halves A x R I p).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hn (by simp [amp,h])
  obtain ⟨w,hw⟩ := he
  obtain ⟨hd,hc,rfl,_⟩ := mem_halves.mp hw
  exact mark_counts hd hc

theorem fixed_square (f : Word n → Bool) (A : ℕ → Word n → Prop) (x : Word n)
    (R I : Finset (Fin n)) (p : List Step) :
    amp f A x R I p ^ 2 ≤ (R.card:ℝ)^R.card * (I.card:ℝ)^(2*I.card) := by
  by_cases hn : amp f A x R I p = 0
  · rw [hn,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  obtain ⟨hc,hb,hr⟩ := amp_shape hn
  have hl : p.length = R.card + 2 * I.card := by
    rw [← step_total,hc,hb,hr]
    omega
  have he := growth (D := I) (f:=f) (A:=A) (x:=x) (R:=R) (Nat.cast_nonneg I.card)
    (fun _ => cut_birth) hb.le
  rw [hc,hb,hr,mul_assoc,← pow_add,← two_mul] at he
  refine le_trans ?_ he
  rw [← dp_terminal hl]
  let v := cut I (dp f A x R p)
  have hy : (v I (goalV x R))^2 ≤ ∑ y, (v I y)^2 :=
    single_le_sum (f := fun y => (v I y)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have hi : (∑ y, (v I y)^2) ≤ energy v :=
    single_le_sum (f := fun L => ∑ y, (v L y)^2)
      (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ I)
  simpa only [v, cut, Subset.refl, ite_true] using hy.trans hi

end
end Pulse
