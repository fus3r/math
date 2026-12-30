import Positioning.PulseLowDimension
import Positioning.PulseLowFull
import Positioning.PulseTail

namespace Pulse.Lower
open Strip Finset
noncomputable section

variable {m L n d s b : ℕ}

theorem scaled_top (f : Word n → Bool) (hL : 0 < L) :
    coeff (f ∘ packParity n L) univ = coeff f univ := by
  have he : pBlocks L (univ : Finset (Fin n)) = univ := by ext; simp [mem_pBlocks]
  simpa only [he] using packParity_coeff hL f univ

theorem dimension_choice (hd : 0 < d) (hs : d ≤ s*s) (hb : d ≤ b*s) :
    ∃ m L : ℕ, 0 < m ∧ 0 < L ∧ m ≤ 2*b ∧ m*L ≤ s ∧ d ≤ (m*m)*L := by
  have hp : 0 < s := Nat.pos_of_ne_zero (by intro h; rw [h] at hs; omega)
  have hq : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hb; omega)
  let m := min s (2*b)
  have hm : 0 < m := by unfold m; omega
  have hms : m ≤ s := min_le_left _ _
  have hL : 0 < s / m := Nat.div_pos hms hm
  refine ⟨m,s/m,hm,hL,min_le_right _ _,Nat.mul_div_le s m,?_⟩
  by_cases he : s ≤ 2*b
  · have hm' : m = s := min_eq_left he
    rw [hm',Nat.div_self hp,Nat.mul_one]
    exact hs
  have hm' : m = 2*b := min_eq_right (by omega)
  have hh : s ≤ 2 * (m * (s / m)) := by
    have hu := Nat.mod_add_div s m
    have hv := Nat.mod_lt s hm
    have hw : m ≤ m * (s / m) := by simpa using Nat.mul_le_mul_left m hL
    omega
  calc
    d ≤ b*s := hb
    _ ≤ b*(2*(m*(s/m))) := Nat.mul_le_mul_left _ hh
    _ = (m*m)*(s/m) := by rw [hm']; ring

private theorem scale_cost (hm : 0 < m) (h : m ≤ 2*b) :
    4 / (12*(b:ℝ))^(4*b) ≤ 4 / (6*(m:ℝ))^(2*m) := by
  have he : (m:ℝ) ≤ 2*b := by exact_mod_cast h
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (show 6*(m:ℝ) ≤ 12*b by linarith) _).trans ?_
  exact pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 12*b) (by omega)

theorem one_level (hd : 0 < d) (hn : d ≤ n) (hs : d ≤ s*s) (hb : d ≤ b*s) :
    ∃ (g : Word n → Bool) (S : Finset (Fin n)), (∀ x, sens g x ≤ s) ∧ S.card = d ∧
      4 / (12*(b:ℝ))^(4*b) ≤ coeff g S ^ 2 := by
  obtain ⟨m,L,hm,hL,hb',hs',hd'⟩ := dimension_choice hd hs hb
  obtain ⟨f,hf,hw⟩ := square_lower m hm
  have hu (x) : sens (f ∘ packParity (m*m) L) x ≤ s := by
    rw [packParity_sens]
    exact (Nat.mul_le_mul_right L (hf _)).trans hs'
  obtain ⟨g,hg,hc⟩ := restrict_top hd' _ hu
  obtain ⟨f',S,hf',he,hfS⟩ := extend_top hn g hg
  rw [scaled_top f hL] at hc
  refine ⟨f',S,hf',he,?_⟩
  rw [hfS]
  exact ((scale_cost hm hb').trans hw).trans hc

end
end Pulse.Lower

namespace Pulse
open Strip Finset
noncomputable section

/-- At every feasible level d, a single Fourier coefficient witnesses the tail
lower bound. The parameter b is the ceiling of d/s. -/
theorem fourier_lower {n d s : ℕ} (hd : 0 < d) (hn : d ≤ n) (hs : d ≤ s*s) :
    let b := (d+s-1)/s
    ∃ f : Word n → Bool, (∀ x, sens f x ≤ s) ∧
      4 / (12*(b:ℝ))^(4*b) ≤ fourierTail f d := by
  let b := (d+s-1)/s
  have hp : 0 < s := Nat.pos_of_ne_zero (by intro h; rw [h] at hs; omega)
  have hb : d ≤ b*s := by
    unfold b
    rw [Nat.mul_comm]
    have hu := Nat.mod_add_div (d+s-1) s
    have hv := Nat.mod_lt (d+s-1) hp
    omega
  obtain ⟨f,S,hf,he,hw⟩ := Lower.one_level hd hn hs hb
  refine ⟨f,hf,hw.trans ?_⟩
  exact single_le_sum (f := fun S => coeff f S ^ 2) (fun _ _ => sq_nonneg _)
    (mem_filter.mpr ⟨mem_univ S,he.ge⟩)

end
end Pulse
