import Positioning.PulseCauchy
import Positioning.PulseOptimize

namespace Pulse
open Strip Finset Real
noncomputable section
variable {n : ℕ}

theorem mass_product (r t u k s : ℕ) (hk : 2 ≤ k) (he : r + t + u = k)
    (P Q : Finset (Fin n) → Finset (Fin n) → ℝ)
    (hP : (∑ R ∈ layer n r, ∑ I ∈ layer n t, P R I ^ 2)^2 ≤
      (s:ℝ)^(2*(r+t)) * (r:ℝ)^(2*t+r) * (t:ℝ)^(2*t))
    (hQ : ∀ R ∈ layer n r, (∑ J ∈ layer n u, Q R J ^ 2) ≤
      (r:ℝ)^r * ((s:ℝ)*r)^u * (u:ℝ)^u) :
    (∑ R ∈ layer n r, ∑ I ∈ layer n t, ∑ J ∈ layer n u, P R I ^ 2 * Q R J ^ 2) ≤
      (k.factorial : ℝ) * (2*k/log k)^k * (s:ℝ)^k := by
  let B := (r:ℝ)^r * ((s:ℝ)*r)^u * (u:ℝ)^u
  have hh : (∑ R ∈ layer n r, ∑ I ∈ layer n t, ∑ J ∈ layer n u, P R I ^ 2 * Q R J ^ 2) ≤
      (∑ R ∈ layer n r, ∑ I ∈ layer n t, P R I ^ 2) * B := by
    simp only [sum_mul, ← mul_sum]
    exact sum_le_sum fun R hR => sum_le_sum fun I _ =>
      mul_le_mul_of_nonneg_left (hQ R hR) (sq_nonneg _)
  have hl := Real.log_pos (show (1:ℝ) < k by exact_mod_cast (show 1 < k by omega))
  refine hh.trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right hP (sq_nonneg B)).trans (optimize_parts r t u k s hk he)

theorem item_estimate (f : Word n → Bool) (x : Word n) {k : ℕ} (hk : 2 ≤ k)
    (j : Batch)
    (hP : ∀ (A : ℕ → Word n → Prop) (p : List Step) (r t s : ℕ),
      (∀ a y, A a y → sens f y ≤ s) →
      (∑ R ∈ layer n r, ∑ I ∈ layer n t, amp f A x R I p ^ 2)^2 ≤
        (s:ℝ)^(2*(r+t)) * (r:ℝ)^(2*t+r) * (t:ℝ)^(2*t))
    (hQ : ∀ (A : ℕ → Word n → Prop) (p : List Step) (R : Finset (Fin n)) (u s : ℕ),
      (∀ a y, A a y → sens f y ≤ s) →
      (∑ J ∈ layer n u, amp f A x R J p ^ 2) ≤
        (R.card:ℝ)^R.card * ((s:ℝ)*R.card)^u * (u:ℝ)^u) :
    (∑ U ∈ layer n k, ∑ z ∈ parts U, item f x (2*k) j z ^ 2) ≤
      (k.factorial : ℝ) * (2*k/log k)^k * (sens f x:ℝ)^k := by
  have hl := Real.log_pos (show (1:ℝ) < k by exact_mod_cast (show 1 < k by omega))
  unfold item
  by_cases h : (∑ U ∈ layer n k, ∑ z ∈ parts U,
      factors f x (maxTest (sens f) x (2*k) j.1) (2*k) j.2.1 j.2.2 z ^ 2) = 0
  · rw [h]; positivity
  have he := factor_count h
  let A := maxTest (sens f) x (2*k) j.1
  let p := j.2.2
  let Pl := leftTest A x j.2.1 (crossSize p)
  let Qr := rightTest A (2*k)
  refine (forget_disjoint f x A (2*k) j.2.1 k p).trans
    (mass_product _ _ _ k (sens f x) hk he
      (fun R I => amp f Pl x R I p.1) (fun R J => amp f Qr x R J p.2)
      (hP Pl _ _ _ _ (fun _ _ h₁ => h₁.1.1)) ?_)
  intro R hR
  have hx := hQ Qr p.2 R (rightSize p) (sens f x) (fun _ _ h₁ => h₁.1)
  rwa [mem_layer.mp hR] at hx

end
end Pulse
