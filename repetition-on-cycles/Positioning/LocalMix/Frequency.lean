import Positioning.LocalMix.Coefficient
import Mathlib.Tactic.Ring

/-! Spectral decomposition of an element of exponent dividing p.
The ambient permutation representation is allowed to be reducible. -/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open ZMod AddChar
variable (ρ : G →* Equiv.Perm X)

theorem cycle_add {g : G} (hg : g^p = 1) (a b : ZMod p) :
    g^(a+b).val = g^a.val * g^b.val := by
  rw [← pow_add,ZMod.val_add]
  conv_rhs => arg 2; rw [← Nat.mod_add_div (a.val+b.val) p]
  rw [pow_add,pow_mul,hg,one_pow,mul_one]

def Mode (g : G) (v : X → ℂ) (j : ZMod p) : Prop := shift ρ g v = stdAddChar j • v

def band (g : G) (v : X → ℂ) (j : ZMod p) : X → ℂ :=
  fun x => 𝔼 t : ZMod p, stdAddChar (-(t*j)) * shift ρ (g^t.val) v x

theorem band_sum (g : G) (v : X → ℂ) : (∑ j : ZMod p, band ρ g v j) = v := by
  have he (t : ZMod p) :
      ∑ j : ZMod p, stdAddChar (-(t*j)) = if t = 0 then (p : ℂ) else 0 := by
    split_ifs with h
    · simp [h,ZMod.card]
    · simp only [← neg_mul]
      exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p (neg_ne_zero.mpr h))
  funext x
  simp only [Finset.sum_apply,band,← expect_sum_comm,← sum_mul,he,ite_mul,zero_mul]
  rw [Fintype.expect_eq_sum_div_card,ZMod.card]
  simp
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

theorem band_mode {g : G} (hg : g^p = 1) (v : X → ℂ) (j : ZMod p) :
    Mode ρ g (band ρ g v j) j := by
  unfold Mode
  funext x
  change band ρ g v j (ρ g⁻¹ x) = stdAddChar j * band ρ g v j x
  unfold band
  rw [mul_expect]
  refine Fintype.expect_equiv (Equiv.addLeft 1) _ _ fun t => ?_
  rw [show (Equiv.addLeft (1:ZMod p)) t = 1+t from rfl]
  rw [cycle_add hg,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt,pow_one,shift_mul,← mul_assoc,← map_add_eq_mul]
  rw [show j + -((1+t)*j) = -(t*j) by ring]
  rfl

variable {ρ} {v w : X → ℂ} {g : G} {j k : ZMod p}

theorem Mode.pow (h : Mode ρ g v j) (n : ℕ) :
    Mode ρ (g^n) v ((n:ZMod p)*j) := by
  induction n with
  | zero => simp [Mode]
  | succ n ih =>
    unfold Mode
    rw [pow_succ,shift_mul,h,shift_smul,ih,smul_smul,← map_add_eq_mul]
    rw [show ((n+1:ℕ) : ZMod p)*j = j + (n:ZMod p)*j by push_cast; ring]

theorem Mode.orthogonal [Fintype X] (h : Mode ρ g v j) (k' : Mode ρ g w k) (hn : j ≠ k) :
    pair v w = 0 := by
  have he := pair_shift ρ g v w
  rw [h,k',pair_left,pair_right] at he
  have ht := congrArg (stdAddChar j * ·) he
  rw [← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_apply,one_pow,
    Complex.ofReal_one,one_mul] at ht
  exact (mul_eq_mul_right_iff.mp ht).resolve_left (ZMod.injective_stdAddChar.ne hn.symm)

end
end Multiplicity.LocalMix
