import Positioning.PulseCapture
import Positioning.PulseMass

/-! When internal labels are free, each retained birth has at most r possible
predecessors and each predecessor has at most s sensitive successors. -/
namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ} {f : Word n → Bool} {A : ℕ → Word n → Prop} {x y : Word n}
    {R L : Finset (Fin n)} {p : List Step}

private theorem birth_row (f : Word n → Bool) (A : ℕ → Word n → Prop) (x : Word n)
    (R : Finset (Fin n)) (p : List Step) (L : Finset (Fin n)) (y : Word n) :
    (dp f A x R (p ++ [.birth]) L y)^2 ≤ (R.card:ℝ) *
      ∑ i, (edge f i y * dp f A x R p (toggle i L) (Strip.flip i y))^2 := by
  by_cases hn : dp f A x R (p ++ [.birth]) L y = 0
  · rw [hn,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  obtain ⟨hd,_,hc,_⟩ := dp_support hn
  let T := L ∩ delta x y
  let g (i : Fin n) := edge f i y * dp f A x R p (toggle i L) (Strip.flip i y)
  have he : dp f A x R (p ++ [.birth]) L y = ∑ i ∈ T, (1:ℝ) * g i := by
    simp only [one_mul]
    rw [dp_snoc hn,keys]
    symm
    trans ∑ i ∈ L, g i
    · refine sum_subset (show T ⊆ L from inter_subset_left) ?_
      intro i hi ht
      have hδ : i ∉ delta x y := fun hu => ht (mem_inter.mpr ⟨hi,hu⟩)
      have hi' : i ∉ R := disjoint_right.mp hd hi
      have hz : dp f A x R p (toggle i L) (Strip.flip i y) = 0 := by
        by_contra hv
        have hxy : x i = y i := by simpa [delta] using hδ
        have hm : i ∈ delta x (Strip.flip i y) := by simp [delta,hxy]
        have hl := ((dp_support hv).2.2.2.2 i hm).resolve_left hi'
        simp [toggle,hi] at hl
      simp [g,hz]
    · refine sum_congr rfl fun i hi => ?_
      simp [g,toggle,hi,prior]
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) g).trans ?_
  apply mul_le_mul _ _ (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  · have hh : T.card ≤ R.card := (card_le_card inter_subset_right).trans hc
    simpa using (Nat.cast_le (α := ℝ)).mpr hh
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => sq_nonneg _)

private theorem birth_reindex (f : Word n → Bool) (v : Finset (Fin n) → Word n → ℝ)
    (i : Fin n) :
    (∑ L, ∑ y, (edge f i y * v (toggle i L) (Strip.flip i y))^2) =
       ∑ L, ∑ y, (edge f i y * v L y)^2 := by
  apply Fintype.sum_equiv (Function.Involutive.toPerm (toggle i) (toggle_twice i))
  intro L
  apply Fintype.sum_equiv (Function.Involutive.toPerm (Strip.flip i) (Strip.flip_flip i))
  intro y
  change _ = (edge f i (Strip.flip i y) * v (toggle i L) (Strip.flip i y))^2
  rw [edge_flip]

private theorem birth_column {s : ℕ} (hA : ∀ a y, A a y → sens f y ≤ s) :
    (∑ i, (edge f i y * dp f A x R p L y)^2) ≤ (s:ℝ) * (dp f A x R p L y)^2 := by
  by_cases hn : dp f A x R p L y = 0
  · simp [hn]
  have hs := hA _ _ (dp_support hn).2.2.2.1
  have he (i : Fin n) : (edge f i y)^2 = |edge f i y| := by
    rw [← sq_abs,abs_edge]
    split <;> simp
  simp only [mul_pow,he,← sum_mul,sum_abs_edge]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (sq_nonneg _)

theorem free_birth {s : ℕ} (hA : ∀ a y, A a y → sens f y ≤ s) :
    energy (dp f A x R (p ++ [.birth])) ≤
      ((s:ℝ)*R.card) * energy (dp f A x R p) := by
  let v := dp f A x R p
  calc
    _ ≤ (R.card:ℝ) * ∑ L, ∑ y, ∑ i, (edge f i y * v (toggle i L) (Strip.flip i y))^2 := by
      simp only [energy,mul_sum]
      exact sum_le_sum fun L _ => sum_le_sum fun y _ => by
        simpa only [mul_sum] using birth_row f A x R p L y
    _ = (R.card:ℝ) * ∑ L, ∑ y, ∑ i, (edge f i y * v L y)^2 := by
      congr 1
      simp_rw [sum_comm (s := (univ : Finset (Word n))) (t := (univ : Finset (Fin n)))]
      rw [sum_comm, sum_comm (s := (univ : Finset (Finset (Fin n)))) (t := (univ : Finset (Fin n)))]
      exact sum_congr rfl fun i _ => birth_reindex f v i
    _ ≤ _ := by
      rw [mul_comm (s:ℝ), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [energy,mul_sum]
      refine sum_le_sum fun L _ => ?_
      rw [mul_sum]
      exact sum_le_sum fun _ _ => birth_column hA

end
end Pulse
