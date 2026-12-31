import Positioning.Frames.Minor

/-!
Genericity on a finite sample space with a transitive polynomial
parametrisation by a vector space. The chart need not preserve uniform
measure. We average its translates by permutations of the sample space.
-/
namespace Multiplicity.Frames
open Differences Finset
open scoped BigOperators Classical
noncomputable section

variable {Z W F : Type*} [Fintype Z] {d p : ℕ} [Fact p.Prime]

open Layers

variable {U Ω : Type*} [Fintype U] [Fintype Ω] [Nonempty Ω]
  [AddCommGroup W] [Module (ZMod p) W] [Fintype W]

theorem translated (move : W → Equiv.Perm Ω) (P : Ω → Prop) {b : ℝ}
    (h : ∀ a, (𝔼 w, flag (P (move w a))) ≤ b) : (𝔼 a, flag (P a)) ≤ b := by
  have he (w : W) : (𝔼 a, flag (P (move w a))) = (𝔼 a, flag (P a)) :=
    Fintype.expect_equiv (move w) _ _ (fun _ => rfl)
  have ht := expect_le_expect (s := univ) (fun a _ => h a)
  rw [expect_comm] at ht
  simpa only [he,Fintype.expect_const] using ht

theorem flag_le {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  unfold flag
  split_ifs <;> norm_num
  exact False.elim (by grind)

def Rich (d : ℕ) (T : Set (Z → ZMod p)) (f : U → Z → ZMod p) : Prop :=
  ∀ x ∈ T, feature d x ∈ featureSpan d f

def testDegree (Z : Type*) [Fintype Z] (n d : ℕ) :=
  n*d*Fintype.card Z * Fintype.card (Grid Z d)

theorem generic {n : ℕ} (T : Set (Z → ZMod p)) (f : Ω → U → Z → ZMod p)
    (move : W → Equiv.Perm Ω) (onto : ∀ a b, ∃ w, move w a = b)
    (hm : ∀ a u, f a u ∈ T) (hd : ∀ a u z, Degree n (fun w => f (move w a) u z))
    (hr : ∃ a, Rich d T (f a)) :
    (𝔼 a, flag (¬ Rich d T (f a))) ≤ failure p (testDegree Z n d) := by
  obtain ⟨b,hb⟩ := hr
  let v := fun a u => feature d (f a u)
  obtain ⟨D,hD,he,hg⟩ := certificate (v b)
  refine translated move _ fun a => ?_
  have h : Degree (testDegree Z n d) (fun w => D (v (move w a))) :=
    hg (fun w => v (move w a)) (fun u i => feature_degree i (hd a u))
  have hn : ∃ w, D (v (move w a)) ≠ 0 := by
    obtain ⟨w,hw⟩ := onto a b
    exact ⟨w,by rw [hw,hD]; exact one_ne_zero⟩
  refine le_trans (expect_le_expect ?_) (roots h hn)
  intro w _
  apply flag_le
  intro hc
  by_contra ht
  have hk : featureSpan d (f (move w a)) = featureSpan d (f b) :=
    he _ (featureSpan_le (fun u => hb _ (hm _ u))) ht
  exact hc fun x hx => hk.symm ▸ hb x hx

end
end Multiplicity.Frames

