import Positioning.Multiplicity.Removal

/-!
The duplicate count of multiplicity.tex §8. One successful path specifies
a whole set of forced coordinates on its fibre. This also covers weights
and avoids conditioning on any of the other duplicate choices.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable {k : ℕ} [Fintype J] [Nonempty J]

omit [Nonempty J] in
theorem fixed_positions (s : Finset (Path J k)) (A : Finset (Fin k))
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ t ∈ A, i t = j t) :
    #s * Fintype.card J ^ #A ≤ Fintype.card (Path J k) := by
  let f : s → (↥Aᶜ → J) := fun i t => i.val t.val
  have hf : Function.Injective f := by
    intro i j he
    refine Subtype.ext (funext fun t => ?_)
    by_cases ht : t ∈ A
    · exact h i i.property j j.property t ht
    · exact congrFun he ⟨t,mem_compl.mpr ht⟩
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fun, Fintype.card_coe, card_compl, Fintype.card_fin] at hc
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  have hA : #A ≤ k := by simpa using card_le_univ A
  simp only [← pow_add, Nat.sub_add_cancel hA, Path, Fintype.card_fun, Fintype.card_fin, le_refl]

theorem fiber_estimate (s : Finset (Path J k)) (A : Path J k → Finset (Fin k))
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ t ∈ A i, i t = j t) (ha : ∀ i ∈ s, k ≤ 4 * #(A i))
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hm : 1 ≤ b^8 * Fintype.card J) :
    (#s : ℝ) / Fintype.card (Path J k) ≤ (b^k)^2 := by
  rcases s.eq_empty_or_nonempty with e|⟨i,hi⟩
  · rw [e, card_empty, Nat.cast_zero, zero_div]; positivity
  have hs := fixed_positions s (A i) fun x hx y hy t ht =>
    (h i hi x hx t ht).symm.trans (h i hi y hy t ht)
  have hc : (#s : ℝ) * (Fintype.card J : ℝ) ^ #(A i) ≤ Fintype.card (Path J k) := by
    exact_mod_cast hs
  rw [div_le_iff₀ (by positivity)]
  have he := one_le_pow₀ hm (n := #(A i))
  rw [mul_pow, ← pow_mul] at he
  calc
    _ ≤ (#s : ℝ) * (b^(8 * #(A i)) * (Fintype.card J : ℝ) ^ #(A i)) :=
      le_mul_of_one_le_right (by positivity) he
    _ = b^(8 * #(A i)) * ((#s : ℝ) * (Fintype.card J : ℝ) ^ #(A i)) := by ring
    _ ≤ _ := by
      rw [← pow_mul]
      exact mul_le_mul (pow_le_pow_of_le_one hb hb' (by have := ha i hi; omega))
        hc (by positivity) (by positivity)

/-- At every retained path a successful comparison fixes the duplicate
at each of its active clean positions. -/
def Forced (Y : L → G) (s : Path B k → Path J k → G)
    (w : L → Path B k → Path J k → ℝ)
    (A : L → Path B k → Path J k → Finset (Fin k)) : Prop :=
  ∀ l r i j, w l r i ≠ 0 → w l r j ≠ 0 →
    transport (s r i) (Y l) = transport (s r j) (Y l) →
    ∀ t ∈ A l r i, i t = j t

theorem many_of_forced (Y : L → G) (s : Path B k → Path J k → G)
    {w : L → Path B k → Path J k → ℝ}
    {A : L → Path B k → Path J k → Finset (Fin k)}
    (hw : ∀ l r i, |w l r i| ≤ 1)
    (h : Forced Y s w A) (ha : ∀ l r i, w l r i ≠ 0 → k ≤ 4 * #(A l r i))
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hm : 1 ≤ b^8 * Fintype.card J) :
    Many Y s w ((b^k)^2) := by
  classical
  refine ⟨hw,fun r l j => ?_⟩
  let P := fun i => w l r i ≠ 0 ∧ transport (s r i) (Y l) = transport (s r j) (Y l)
  have hc : ∀ i, collision (s r i) (s r j) (Y l) (w l r i) ≤ if P i then 1 else 0 := by
    intro i
    by_cases he : w l r i = 0
    · simp [he, collision, P]
    by_cases ht : transport (s r i) (Y l) = transport (s r j) (Y l)
    · simpa [collision, P, he, ht] using hw l r i
    · simp [collision, P, ht]
  refine (expect_le_expect (fun i _ => hc i)).trans ?_
  rw [Fintype.expect_eq_sum_div_card, sum_boole]
  refine fiber_estimate _ (A l r) ?_ (fun i hi => ha l r i (mem_filter.mp hi).2.1) hb hb' hm
  intro i hi i' hi'
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hi
  obtain ⟨_,h3,h4⟩ := mem_filter.mp hi'
  exact h l r i i' h1 h3 (h2.trans h4.symm)

end
end Multiplicity

