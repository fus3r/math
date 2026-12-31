import Positioning.Layers.Count

/-! Taking Euclidean norms on the fibres of an equivariant map. -/
namespace Multiplicity.Layers
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X Y I D K : Type*}

variable [Fintype X] (π : X → D) (f : X → ℝ)

def pack (d : D) : ℝ := Real.sqrt (∑ x with π x = d, f x ^ 2)

theorem pack_nonneg (d : D) : 0 ≤ pack π f d := Real.sqrt_nonneg _

theorem pack_witness {d : D} (h : pack π f d ≠ 0) : ∃ x, π x = d ∧ f x ≠ 0 := by
  by_contra! hh
  have he : ∑ x with π x = d, f x ^ 2 = 0 := sum_eq_zero fun x hx => by
    rw [hh x (mem_filter.mp hx).2]; simp
  exact h (by rw [pack,he,Real.sqrt_zero])

variable [Fintype D]

theorem pack_small : (support (pack π f)).card ≤ (support f).card := by
  refine (card_le_card (t := (support f).image π) ?_).trans card_image_le
  intro d hd
  obtain ⟨x,hx,he⟩ := pack_witness π f (mem_support.mp hd)
  exact mem_image.mpr ⟨x,mem_support.mpr he,hx⟩

theorem pack_mass : mass (pack π f) = mass f := by
  unfold mass
  simp only [pack,Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
  exact sum_fiberwise _ _ _

theorem pack_step (σ : Equiv.Perm X) (r : Equiv.Perm D)
    (h : ∀ x, f x ≠ 0 → f (σ x) ≠ 0 → π (σ x) = r (π x)) :
    (∑ x, f x * f (σ x)) ≤ ∑ d, pack π f d * pack π f (r d) := by
  rw [← sum_fiberwise univ π]
  refine sum_le_sum fun d _ => ?_
  let a := univ.filter (fun x => π x = d)
  let b := a.filter (fun x => f x ≠ 0 ∧ f (σ x) ≠ 0)
  have he : ∑ x ∈ a, f x * f (σ x) = ∑ x ∈ b, f x * f (σ x) := by
    symm
    refine sum_subset (filter_subset _ _) fun x hx hn => ?_
    by_cases hz : f x = 0
    · simp [hz]
    have hz' : f (σ x) = 0 := by by_contra hu; exact hn (mem_filter.mpr ⟨hx,hz,hu⟩)
    simp [hz']
  have h1 : ∑ x ∈ b, f x ^ 2 ≤ ∑ x ∈ a, f x ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have h2 : ∑ x ∈ b, f (σ x) ^ 2 ≤ ∑ x with π x = r d, f x ^ 2 := by
    refine sum_le_sum_of_injOn σ σ.injective.injOn ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => sq_nonneg _)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(h _ ha hb).trans (congrArg r (mem_filter.mp hx).2)⟩
  refine he.trans_le ?_
  unfold pack
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)))

end
end Multiplicity.Layers

