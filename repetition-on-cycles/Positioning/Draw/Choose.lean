import Positioning.Draw.Slots

/-! A union bound with a bounded score. Only a first moment of
the score and a second moment of the residual are used. -/
namespace Multiplicity.Draw
open Models Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open Layers
variable {X I : Type} [Fintype X] [Fintype I]

def miss (P : X → Prop) := 𝔼 x, flag (¬ P x)

theorem nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

theorem fails (P Q : X → Prop) : miss (fun x => P x ∧ Q x) ≤ miss P + miss Q := by
  rw [miss,miss,miss,← expect_add_distrib]
  apply expect_le_expect
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [flag,hp,hq]

theorem any (P : I → X → Prop) :
    miss (fun x => ∀ i, P i x) ≤ ∑ i, miss (P i) := by
  unfold miss
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro x _
  by_cases h : ∀ i, P i x
  · simp [flag,h]
  have hh := h
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  have he := single_le_sum (f := fun i => flag (¬ P i x)) (fun _ _ => nonneg _) (mem_univ i)
  simpa only [flag,h,not_false_eq_true,hi,ite_true] using he

variable [Nonempty X]

theorem choose {δ t : ℝ} (ht : 0 < t) (P : X → Prop) (r g : X → ℝ)
    (hp : miss P < δ^2/4) (hr : (𝔼 x, r x ^ 2) / t^2 < δ^2/4)
    (hg : ∀ x, g x ≤ 1) (hm : δ^2 ≤ 𝔼 x, g x) :
    ∃ x, P x ∧ r x ≤ t ∧ δ^2/2 ≤ g x := by
  by_contra! h
  have hh (x : X) : g x ≤ δ^2/2 + r x ^ 2 / t^2 + flag (¬ P x) := by
    have hr' : 0 ≤ r x ^ 2 / t^2 := by positivity
    have hf := nonneg (¬ P x)
    by_cases hx : P x
    · rcases le_or_gt (r x) t with he|he
      · linarith [h x hx he]
      have hd : 1 ≤ r x ^ 2 / t^2 :=
        (one_le_div (by positivity)).mpr (pow_le_pow_left₀ ht.le he.le 2)
      linarith [hg x,sq_nonneg δ]
    rw [flag,ite_eq_left hx]
    linarith [hg x,sq_nonneg δ]
  have h' := hm.trans (expect_le_expect (s := univ) (fun x _ => hh x))
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,← expect_div] at h'
  unfold miss at hp
  linarith

end
end Multiplicity.Draw

