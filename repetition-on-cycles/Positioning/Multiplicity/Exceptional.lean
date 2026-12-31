import Positioning.Multiplicity.Sparse

/-!
Cost of the exceptional paths. The sparse part absorbs every path with
too many contaminated positions, including any with a large active set.
The contribution of a dead slot to this part vanishes by the mask.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

namespace Channel
variable {I : Type*} {k : ℕ} (U : Channel G I)
    (Y : L → G) (bad : Path I k → Finset (Fin k)) (A : Activity I L k)

open scoped Classical in
def fewPart (l : L) (p : Path I k) : ℝ :=
  if Y l = 1 ∨ k ≤ 4 * #(bad p) then U.cost p else U.sparse A univ l p

def manyPart (l : L) (p : Path I k) : ℝ := U.cost p - U.fewPart Y bad A l p

def Invisible : Prop :=
  ∀ l p, Y l ≠ 1 → U.cost p ≠ 0 → ∀ i ∉ bad p,
    ∀ D, A (insert i D) l p = A D l p

theorem many_info (l : L) (p : Path I k) (h : U.manyPart Y bad A l p ≠ 0) :
    Y l ≠ 1 ∧ U.cost p ≠ 0 ∧ 4 * #(bad p) < k ∧
    k ≤ 2 * #(A univ l p) ∧ k ≤ 4 * #(A univ l p \ bad p) := by
  unfold manyPart fewPart sparse at h
  split_ifs at h with hy hs
  · simp at h
  · simp at h
  push Not at hy hs
  have hu : A univ l p ⊆ (A univ l p \ bad p) ∪ bad p := by
    intro i hi
    by_cases ht : i ∈ bad p
    · exact mem_union_right _ ht
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,ht⟩)
  have := (card_le_card hu).trans (card_union_le _ _)
  exact ⟨hy.1,by simpa using h,hy.2,hs,by omega⟩

theorem many_bound (l : L) (p : Path I k) : |U.manyPart Y bad A l p| ≤ 1 := by
  unfold manyPart fewPart sparse
  split_ifs <;> simp [U.cost_bound]

def errorFlag (bad : Path I k → Finset (Fin k)) (p : Path I k) : ℝ :=
  if k ≤ 4 * #(bad p) then 1 else 0

def approxPart (l : L) (p : Path I k) := truncate fun D => U.sparse A D l p

theorem point_error (hi : U.Invisible Y bad A) (l : L) (p : Path I k) (hy : Y l ≠ 1) :
    |U.fewPart Y bad A l p - U.approxPart A l p| ≤
      (1+4^k) * errorFlag bad p := by
  classical
  by_cases hb : k ≤ 4 * #(bad p)
  · rw [errorFlag,ite_eq_left hb,mul_one,fewPart,ite_eq_left (Or.inr hb)]
    refine (abs_sub _ _).trans (add_le_add (U.cost_bound p) (abs_truncate ?_))
    intro D; unfold sparse; split; apply cost_bound; simp
  rw [errorFlag,ite_eq_right hb,mul_zero,fewPart,ite_eq_right (not_or.mpr ⟨hy,hb⟩),
    approxPart,truncate_eq _ (lt_of_not_ge hb)]
  · simp
  · intro i ht D
    by_cases hu : U.cost p = 0
    · simp [sparse,hu]
    · rw [sparse,hi l p hy hu i ht,← sparse]

variable [Fintype L] [Fintype I] [Nonempty L] [Nonempty I] (ρ : Rep G E)
    {c : L → ℝ} {x : E} {γ : ℝ}

omit [Nonempty I] in
theorem error (hi : U.Invisible Y bad A) (hc : Mask Y c) (hx : ‖x‖ ≤ 1)
    (hb : (𝔼 p, errorFlag bad p) ≤ (2*γ)^k) (hγ : 0 ≤ γ) :
    ‖U.out ρ Y (U.fewPart Y bad A) c x - U.out ρ Y (U.approxPart A) c x‖ ≤
      (1+4^k)*(2*γ)^k := by
  rw [← out_sub]
  refine avg_bound fun l => ?_
  by_cases hy : Y l = 1
  · rw [hc.2 _ hy,zero_smul,norm_zero]; positivity
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hc.1 _)).trans ((norm_avg _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [mul_expect]
  refine expect_le_expect fun p _ => ?_
  rw [norm_smul,Real.norm_eq_abs,LinearIsometryEquiv.norm_map]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (U.point_error Y bad A hi l p hy)

theorem rates {z : ℝ} (hk : 2 ≤ k) (hγ : 0 ≤ γ) :
    (1+4^k)*(2*γ)^k + 4^k * (2^k * (γ^k + z)) ≤ (16*γ)^k + 8^k*z := by
  have he : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
  have he' : (3:ℝ) ≤ 2^k := by
    exact le_trans (by norm_num : (3:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) hk)
  have ha : (4:ℝ)^k * 2^k = 8^k := by rw [← mul_pow]; norm_num
  have hd : (16:ℝ)^k = 2^k * 8^k := by rw [← mul_pow]; norm_num
  rw [mul_pow,mul_pow,hd]
  have hu := mul_le_mul_of_nonneg_right he ((show 0 ≤ (2:ℝ)^k * γ^k by positivity))
  have hv := mul_le_mul_of_nonneg_right he' (show 0 ≤ 8^k * γ^k by positivity)
  rw [← ha] at *
  linarith only [hu,hv]

variable [DecidableEq I] {rev : Equiv.Perm I} {quiet : G → I → Prop} {σ : ℝ} {m : ℕ}

theorem few_bound (hk : 2 ≤ k) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hσ : 0 ≤ σ)
    (hU : U.Reversal rev) (hp : U.Damped ρ rev quiet Y k (2^m) ((γ^4)^(2^m)*σ))
    (hA : U.Predictable Y rev quiet A) (hi : U.Invisible Y bad A)
    (hb : (𝔼 p, errorFlag bad p) ≤ (2*γ)^k)
    (hc : Mask Y c) (hx : ‖x‖ ≤ 1) :
    ‖U.out ρ Y (U.fewPart Y bad A) c x‖ ≤ (16*γ)^k + 8^k * overhead I k σ := by
  refine (norm_le_norm_sub_add _ (U.out ρ Y (U.approxPart A) c x)).trans ?_
  refine (add_le_add (U.error Y bad A ρ hi hc hx hb hγ.le) ?_).trans (rates hk hγ.le)
  exact U.truncated_bound ρ (F := U.sparse A) (by unfold overhead; positivity)
    (fun _ hd => U.sparse_bound ρ hγ hγ' hσ hU hp hA hc hx hd)

end Channel

end
end Multiplicity

