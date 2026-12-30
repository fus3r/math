import Positioning.PulseControl
import Positioning.PulseBirth

/-! The two half-walk estimates. The first uses fixed-label cancellation and a
count of possible prefixes. The second keeps the register of all possible
internal labels and uses the two-sided branching bound at births. -/
namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

theorem first_half (f : Word n → Bool) (A : ℕ → Word n → Prop) (x : Word n)
    (p : List Step) (r t s : ℕ) (hA : ∀ a y, A a y → sens f y ≤ s) :
    (∑ R ∈ layer n r, ∑ I ∈ layer n t, amp f A x R I p ^ 2)^2 ≤
      (s:ℝ)^(2*(r+t)) * (r:ℝ)^(2*t+r) * (t:ℝ)^(2*t) := by
  by_cases hn : ∀ R ∈ layer n r, ∀ I ∈ layer n t, amp f A x R I p = 0
  · have hz : (∑ R ∈ layer n r, ∑ I ∈ layer n t, amp f A x R I p ^ 2) = 0 := by
      exact sum_eq_zero fun R hr => sum_eq_zero fun I hi => by rw [hn R hr I hi]; simp
    rw [hz, zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  push Not at hn
  obtain ⟨R,hr,I,hi,hni⟩ := hn
  obtain ⟨hc,hb,hu⟩ := amp_shape hni
  rw [mem_layer.mp hr] at hc
  rw [mem_layer.mp hi] at hb hu
  let S := layer n r ×ˢ layer n t
  let g (z : Finset (Fin n) × Finset (Fin n)) := |amp f A x z.1 z.2 p|
  obtain ⟨⟨U,V⟩,hp,hbest⟩ := exists_max_image S g ⟨(R,I), mem_product.mpr ⟨hr,hi⟩⟩
  obtain ⟨hU,hV⟩ := mem_product.mp hp
  let M := |amp f A x U V p|
  have hm : M^2 ≤ (r:ℝ)^r * (t:ℝ)^(2*t) := by
    rw [← mem_layer.mp hU, ← mem_layer.mp hV]
    simpa only [M, sq_abs] using fixed_square f A x U V p
  have ha := ordinary_bound f A x p r t s hA
  rw [hc,hb,hu] at ha
  have hmass : (∑ R ∈ layer n r, ∑ I ∈ layer n t, amp f A x R I p ^ 2)
      ≤ M * ((s:ℝ)^(r+t) * (r:ℝ)^t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    simp only [mul_sum]
    refine sum_le_sum fun R' hr' => sum_le_sum fun I' hi' => ?_
    have h : |amp f A x R' I' p| ≤ M := hbest (R',I') (mem_product.mpr ⟨hr',hi'⟩)
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  refine (pow_le_pow_left₀ (by positivity) hmass 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans (le_of_eq ?_)
  simp only [two_mul,pow_add,mul_pow]
  ring

theorem second_half (f : Word n → Bool) (A : ℕ → Word n → Prop) (x : Word n)
    (p : List Step) (R : Finset (Fin n)) (u s : ℕ) (hA : ∀ a y, A a y → sens f y ≤ s) :
    (∑ J ∈ layer n u, amp f A x R J p ^ 2) ≤
      (R.card:ℝ)^R.card * ((s:ℝ)*R.card)^u * (u:ℝ)^u := by
  by_cases hn : ∀ J ∈ layer n u, amp f A x R J p = 0
  · have hz : (∑ J ∈ layer n u, amp f A x R J p ^ 2) = 0 := by
      exact sum_eq_zero fun J hj => by rw [hn J hj]; simp
    rw [hz]
    positivity
  push Not at hn
  obtain ⟨J,hj,hni⟩ := hn
  obtain ⟨hc,hb,hr⟩ := amp_shape hni
  rw [mem_layer.mp hj] at hb hr
  have hl : p.length = R.card + 2 * u := by rw [← step_total,hc,hb,hr]; omega
  have he := growth (D := univ) (f:=f) (A:=A) (x:=x) (R:=R)
    (show (0:ℝ) ≤ s * (R.card:ℝ) by positivity)
    (fun q => by rw [cut_univ,cut_univ]; exact free_birth hA) hb.le
  rw [cut_univ,hc,hb,hr] at he
  refine le_trans ?_ he
  let v := dp f A x R p
  calc
    _ ≤ ∑ L ∈ layer n u, ∑ y, (v L y)^2 := by
      refine sum_le_sum fun L hl' => ?_
      have hh : p.length = R.card + 2 * L.card := by rw [mem_layer.mp hl']; exact hl
      rw [← dp_terminal hh]
      exact single_le_sum (f := fun y => (v L y)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)

end
end Pulse
