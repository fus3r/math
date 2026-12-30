import Positioning.FixedCayley.Encoding
import Positioning.FixedCayley.Line
import Positioning.FixedCayley.ShortTrace

/-! A union bound over the short word codes. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {p : Prime} {n : ℕ} {L : ℝ}

theorem simultaneous_line (t : Frames p n) (ht : Function.Injective (axis t))
    (hl : 0 ≤ L) :
    fraction (fun x => ¬Separated (frameLine t x) L) ≤
      ((n:ℝ)*2+1)^⌊L⌋₊ * (L / size p) := by
  let P := fun (x : Fp p) (c : Code n ⌊L⌋₊) => Uses n (decode c) ∧ decode c ≠ 1 ∧
    ((decode c).toWord.length:ℝ) ≤ L ∧ evaluate (frameLine t x) (decode c) 0 1 = 0
  have he (c : Code n ⌊L⌋₊) : fraction (fun x => P x c) ≤ L / size p := by
    by_cases h : Uses n (decode c) ∧ decode c ≠ 1 ∧ ((decode c).toWord.length:ℝ) ≤ L
    · have h₁ := word_rare ht (decode c) h.1 h.2.1
      exact (fraction_mono (fun _ hx => hx.2.2.2)).trans
        (h₁.trans (div_le_div_of_nonneg_right h.2.2 (size_pos p).le))
    · have hh (x : Fp p) : ¬P x c := fun hx => h ⟨hx.1,hx.2.1,hx.2.2.1⟩
      simp only [fraction_avg,ind_of_false (hh _),avg_const]
      exact div_nonneg hl (size_pos p).le
  refine (fraction_mono (Q := fun x => ∃ c, P x c) ?_).trans ((fraction_exists P he).trans ?_)
  · intro x hx
    unfold Separated at hx
    push Not at hx
    obtain ⟨w,hu,hw,hd,hz⟩ := hx
    obtain ⟨c,rfl⟩ := encode w hu (Nat.le_floor hd)
    exact ⟨c,hu,hw,hd,hz⟩
  · rw [code_card,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]

theorem simultaneous_chart (p : Prime) (n : ℕ) (hl : 0 ≤ L) :
    fraction (fun t : Frames p n => ¬Separated (fun i => pack (t i)) L) ≤
      ((n:ℝ)*2)^2 * (1/size p) + (n*2+1:ℝ)^⌊L⌋₊ * (L/size p) := by
  have hp := size_pos p
  refine (sweep_except _ (fun t : Frames p n => ¬Function.Injective (axis t))
    (frameShift n) (r := (n*2+1:ℝ)^⌊L⌋₊ * (L/size p)) (by positivity) ?_).trans
    (add_le_add_left (axis_distinct p n) _)
  exact fun t ht => simultaneous_line t (not_not.mp ht) hl

theorem separation_bound (p : Prime) (n : ℕ) (hl : 0 ≤ L) :
    fraction (fun g : Sample p n => ¬Separated g L) ≤
      n * (2/size p) + 2^n * (((n:ℝ)*2)^2 * (1/size p) + (n*2+1:ℝ)^⌊L⌋₊ * (L/size p)) :=
  (transfer_sample _).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (simultaneous_chart p n hl) (by positivity)) _)

end
end FixedCayley
