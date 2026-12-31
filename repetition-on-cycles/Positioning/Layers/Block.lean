import Positioning.Layers.Displacement

/-! A block of siblings in the filtration of private orbits. -/
namespace Multiplicity.Layers
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X Y I D K : Type*}

variable [Fintype I] [Group K] [Fintype K]

structure Block (σ : I → Equiv.Perm X) (s : I → K) (U : X → Prop)
    (ρ : K →* Equiv.Perm D) (c : X → Y) (key : X × X → D) (t r : ℝ) : Prop where
  transition : ∀ x y, U x → U y → (𝔼 i, flag (c (σ i x) = c y)) ≤ r
  cells : ∀ i x y, U x → U y → U (σ i x) → U (σ i y) →
    (c (σ i x) = c (σ i y) ↔ c x = c y)
  small : ∀ x y, U x → U y → c x ≠ c y → Sparse ρ t (key (x,y))
  displace : ∀ i x y, U x → U y → U (σ i x) → U (σ i y) → c x ≠ c y →
    key (σ i x,σ i y) = ρ (s i) (key (x,y))

variable [Fintype X] [Fintype D] [Nonempty I] {σ : I → Equiv.Perm X} {s : I → K}
  {U : X → Prop} {ρ : K →* Equiv.Perm D} {c : X → Y} {key : X × X → D} {ε t r : ℝ}

omit [Fintype X] in
theorem far_info {f : X → ℝ} {z : X × X} (h : far c f z ≠ 0) :
    f z.1 ≠ 0 ∧ f z.2 ≠ 0 ∧ c z.1 ≠ c z.2 := by
  unfold far at h
  split at h
  · contradiction
  · exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h,by assumption⟩

theorem Block.bound (h : Block σ s U ρ c key t r)
    (he : 0 ≤ ε) (hs : Mixing s ε) (ht : 0 ≤ t) (f : X → ℝ) (hf : ∀ x, f x ≠ 0 → U x) :
    (𝔼 i, edge σ f i) ≤ Real.sqrt (ε + t*((support f).card:ℝ)^2 + r) * mass f := by
  have ha := far_mean c f σ ρ key he hs ht
    (fun z hz => h.small _ _ (hf _ (far_info hz).1) (hf _ (far_info hz).2.1)
      (far_info hz).2.2)
    (fun i z hz hy => h.displace i _ _ (hf _ (far_info hz).1) (hf _ (far_info hz).2.1)
      (hf _ (far_info hy).1) (hf _ (far_info hy).2.1) (far_info hz).2.2)
  have hb := near_mean c f σ (fun x y hx hy => h.transition _ _ (hf _ hx) (hf _ hy))
  have hc := (Cayley.mean_sq (edge σ f)).trans (expect_le_expect (fun i _ =>
    square_bound c f (σ i) fun x y hx hy ha hb =>
      h.cells i x y (hf _ hx) (hf _ hy) (hf _ ha) (hf _ hb)))
  rw [expect_add_distrib] at hc
  have hd := hc.trans (add_le_add ha hb)
  rw [← add_mul] at hd
  have hh := Real.le_sqrt_of_sq_le hd
  rwa [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (mass_pos f)] at hh

end
end Multiplicity.Layers

