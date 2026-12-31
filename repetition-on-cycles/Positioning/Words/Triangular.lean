import Positioning.Words.Inverse
import Mathlib.Tactic.Ring

/-!
Multiplication is addition in each coordinate up to terms using
strictly shorter words. This also supplies the central filtration.
-/
namespace Multiplicity.Words
open List
open scoped Classical
noncomputable section

variable {F I D : Type*} [Field F] {m : ℕ} {w : Text I D}

def cuts (w : Text I D) : Finset ℕ := (Finset.range w.length).erase 0

theorem cut_lengths {k : ℕ} (h : k ∈ cuts w) :
    0 < (w.take k).length ∧ (w.take k).length < w.length ∧
    0 < (w.drop k).length ∧ (w.drop k).length < w.length ∧
    (w.take k).length + (w.drop k).length = w.length := by
  obtain ⟨hk,hl⟩ := Finset.mem_erase.mp h
  have hh := Finset.mem_range.mp hl
  rw [length_take_of_le hh.le,length_drop]
  omega

namespace Record

def lower (x y : Record m I D F) (w : Text I D) : F :=
  ∑ k ∈ cuts w, x.coeff (w.take k) * y.coeff (w.drop k)

theorem triangular (x y : Record m I D F) (hw : Allowed m w) (hn : 0 < w.length) :
    (x*y).coeff w = x.coeff w + y.coeff w + lower x y w := by
  rw [mul_coeff x y hw,conv_sum,Finset.sum_range_succ,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hn)]
  simp only [take_length,drop_length,take_zero,drop_zero,base,mul_one,one_mul,lower,cuts]
  ring

theorem lower_eq_zero_left {x : Record m I D F} (y : Record m I D F)
    (h : ∀ u : Text I D, 0 < u.length → u.length < w.length → x.coeff u = 0) :
    lower x y w = 0 :=
  Finset.sum_eq_zero fun _ hk => by
    obtain ⟨h₁,h₂,_⟩ := cut_lengths hk
    rw [h _ h₁ h₂,zero_mul]

theorem lower_eq_zero_right (x : Record m I D F) {y : Record m I D F}
    (h : ∀ u : Text I D, 0 < u.length → u.length < w.length → y.coeff u = 0) :
    lower x y w = 0 :=
  Finset.sum_eq_zero fun _ hk => by
    obtain ⟨_,_,h₁,h₂,_⟩ := cut_lengths hk
    rw [h _ h₁ h₂,mul_zero]

theorem unit_coeff (hn : 0 < w.length) : (1 : Record m I D F).coeff w = 0 := by
  cases w with
  | nil => simp at hn
  | cons => rfl

theorem quotient {x y : Record m I D F} (h : ∀ u : Text I D, u.length ≤ w.length →
    x.coeff u = y.coeff u) : (x*y⁻¹).coeff w = (1 : Record m I D F).coeff w := by
  by_cases hw : Allowed m w
  · have he : (x*y⁻¹).coeff w = (y*y⁻¹).coeff w := by
      rw [mul_coeff _ _ hw,mul_coeff _ _ hw]
      exact conv_congr (fun _ hu => h _ hu.length_le) (fun _ _ => rfl)
    rw [he,mul_inv_cancel]
  · rw [zero _ _ hw,zero _ _ hw]

end Record

end
end Multiplicity.Words
