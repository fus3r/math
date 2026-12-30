import Positioning.PulseBase
import Positioning.PulseBessel

namespace Pulse.Rev
open Finset Strip
noncomputable section

variable {n : ℕ}

def synth (z : Finset (Fin n) → ℝ) (x : Word n) : ℝ := ∑ S, z S * wal S x

theorem wal_prod_zero {S T : Finset (Fin n)} {i : Fin n} (hs : i ∈ S) (ht : i ∉ T) :
    (∑ x : Word n, wal S x * wal T x) = 0 := by
  let e : Word n ≃ Word n := ⟨Strip.flip i, Strip.flip i, Strip.flip_flip i, Strip.flip_flip i⟩
  have he := e.sum_comp (fun x => wal S x * wal T x)
  change (∑ x : Word n, wal S (Strip.flip i x) * wal T (Strip.flip i x)) = _ at he
  simp only [wal_flip hs, wal_flip_out ht, neg_mul, Finset.sum_neg_distrib] at he
  linarith

theorem wal_prod (S T : Finset (Fin n)) :
    (∑ x : Word n, wal S x * wal T x) = if S = T then (2:ℝ)^n else 0 := by
  by_cases h : S = T
  · subst T; simp
  simp only [h, ite_false]
  by_cases hs : S ⊆ T
  · obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp (show ¬T ⊆ S from fun ht => h (Finset.Subset.antisymm hs ht))
    simp_rw [mul_comm (wal S _)]
    exact wal_prod_zero hi hi'
  · obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hs
    exact wal_prod_zero hi hi'

theorem synth_inverse (g : Word n → ℝ) (x : Word n) :
    synth (pulseTransform g) x = g x := by
  unfold synth pulseTransform
  simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, (g y * ((2:ℝ)^n)⁻¹) * (∑ S : Finset (Fin n), wal S y * wal S x) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by
      simp only [pulse_orthogonal, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      field_simp

theorem synth_coeff (f : Word n → Bool) (x : Word n) :
    synth (coeff f) x = val (f x) := synth_inverse (fun y => val (f y)) x

theorem synth_isometry (z : Finset (Fin n) → ℝ) :
    (∑ x : Word n, synth z x ^ 2) / (2:ℝ)^n = ∑ S, z S ^ 2 := by
  have he (S : Finset (Fin n)) : pulseTransform (synth z) S = z S := by
    unfold pulseTransform synth
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h (T : Finset (Fin n)) :
        (∑ x, z T * wal T x * wal S x) = z T * (if T = S then (2:ℝ)^n else 0) := by
      rw [← wal_prod, Finset.mul_sum]
      simp only [mul_assoc]
    simp_rw [h]
    simp [mul_ite]
  have hh := pulse_parseval (synth z)
  simp_rw [he] at hh
  exact hh.symm

theorem wal_change (S : Finset (Fin n)) (x : Word n) :
    (∑ i : Fin n, (wal S x - wal S (Strip.flip i x))/2) = S.card * wal S x := by
  calc
    _ = ∑ i : Fin n, if i ∈ S then wal S x else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ S
      · simp [wal_flip h, h]
      · simp [wal_flip_out h, h]
    _ = _ := by
      rw [← Finset.sum_filter, show univ.filter (fun i => i ∈ S) = S by ext; simp]
      simp

theorem val_change (f : Word n → Bool) (x : Word n) :
    (∑ i : Fin n, (val (f x) - val (f (Strip.flip i x)))/2) =
      (sens f x:ℝ) * val (f x) := by
  calc
    _ = ∑ i : Fin n, if f (Strip.flip i x) ≠ f x then val (f x) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : f (Strip.flip i x) = f x
      · simp [h]
      · simp [val_ne h, h]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl

theorem lap_coeff (f : Word n → Bool) (x : Word n) :
    synth (fun S => coeff f S * (S.card:ℝ)) x = (sens f x:ℝ) * val (f x) := by
  rw [← val_change]
  simp_rw [← synth_coeff f]
  unfold synth
  simp only [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_assoc, ← wal_change S x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end
end Pulse.Rev

