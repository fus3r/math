import Positioning.PulseFactor

namespace Pulse
open Strip Finset Classical
noncomputable section
variable {n : ℕ}

theorem amp_sizes {f : Word n → Bool} {A : ℕ → Word n → Prop} {x : Word n}
    {R I : Finset (Fin n)} {p : List Step} (he : amp f A x R I p ≠ 0) :
    p.count .cross = R.card ∧ p.count .birth = I.card ∧ p.count .ret = I.card := by
  obtain ⟨w, hw⟩ := nonempty_of_ne_empty (s := halves A x R I p)
    (fun h => he (by simp [amp,h]))
  obtain ⟨hd,hc,rfl,_,_⟩ := mem_halves.mp hw
  exact mark_counts hd hc

def crossSize (p : PairPattern) := p.1.count .cross
def leftSize (p : PairPattern) := p.1.count .birth
def rightSize (p : PairPattern) := p.2.count .birth

theorem factors_sizes {f : Word n → Bool} {A : ℕ → Word n → Prop} {x : Word n}
    {d h : ℕ} {p : PairPattern} {z : Labels n}
    (he : factors f x A d h p z ≠ 0) :
    z.1.card = crossSize p ∧ z.2.1.card = leftSize p ∧ z.2.2.card = rightSize p := by
  have ha := amp_sizes (left_ne_zero_of_mul he)
  have hb := amp_sizes (right_ne_zero_of_mul he)
  exact ⟨ha.1.symm, ha.2.1.symm, hb.2.1.symm⟩

theorem factor_count {f : Word n → Bool} {A : ℕ → Word n → Prop} {x : Word n}
    {d h k : ℕ} {p : PairPattern}
    (he : (∑ U ∈ layer n k, ∑ z ∈ parts U, factors f x A d h p z ^ 2) ≠ 0) :
    crossSize p + leftSize p + rightSize p = k := by
  by_contra hn
  apply he
  refine sum_eq_zero (fun U hU => sum_eq_zero (fun z hz => ?_))
  by_cases hx : factors f x A d h p z = 0
  · simp [hx]
  obtain ⟨hr,ht,hu⟩ := factors_sizes hx
  exact (hn (by rw [← hr,← ht,← hu,parts_sum hz, mem_layer.mp hU])).elim

/-- After squaring the individual products, remove the condition that the two
internal direction sets are disjoint. The direction union still determines U. -/
theorem forget_disjoint (f : Word n → Bool) (x : Word n) (A : ℕ → Word n → Prop)
    (d h k : ℕ) (p : PairPattern) :
    (∑ U ∈ layer n k, ∑ z ∈ parts U, factors f x A d h p z ^ 2) ≤
      ∑ R ∈ layer n (crossSize p), ∑ I ∈ layer n (leftSize p), ∑ J ∈ layer n (rightSize p),
        (amp f (leftTest A x h (crossSize p)) x R I p.1)^2 *
        (amp f (rightTest A d) x R J p.2)^2 := by
  let D := (layer n k).sigma (fun U => parts U)
  let T := layer n (crossSize p) ×ˢ layer n (leftSize p) ×ˢ layer n (rightSize p)
  let F : Labels n → ℝ := fun z => factors f x A d h p z ^ 2
  calc
    _ = ∑ j ∈ D, F j.2 := by rw [sum_sigma]
    _ = ∑ j ∈ D with j.2 ∈ T, F j.2 := by
      symm
      apply sum_filter_of_ne
      intro j _ hj
      have hf : factors f x A d h p j.2 ≠ 0 := fun h₀ => hj (by simp [F, h₀])
      simpa only [T, mem_product, mem_layer] using factors_sizes hf
    _ ≤ ∑ z ∈ T, F z := by
      apply sum_le_sum_of_injOn (fun j => j.2)
      · intro j hj l hl he
        have h₁ := (mem_parts.mp (mem_sigma.mp (mem_filter.mp hj).1).2).1
        have h₂ := (mem_parts.mp (mem_sigma.mp (mem_filter.mp hl).1).2).1
        exact Sigma.ext (h₁.symm.trans ((congrArg used he).trans h₂)) (heq_of_eq he)
      · intro z hz
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hj).2
      · exact fun _ _ => le_rfl
      · exact fun _ _ _ => sq_nonneg _
    _ = _ := by
      simp only [T, sum_product, F, factors, mul_pow]
      apply sum_congr rfl
      intro R hR
      rw [mem_layer.mp hR]

end
end Pulse
