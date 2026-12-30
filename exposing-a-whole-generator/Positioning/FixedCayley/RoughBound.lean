import Positioning.FixedCayley.Rough

/-! Fourteen improvements suffice. We retain both signs, as well as a
free slot of mass 1/16 for an arbitrary preliminary letter. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n s j k : ℕ} {a : Weights} {c y u : ℝ}

def roughError (k : ℕ) := mag k (-1+1/5000)

def Rough (k : ℕ) : Prop :=
  ∀ s a, Path k s a → s ≤ 1 → mass a s ≤ 1/16 →
    ∀ n, s ≤ n → n ≤ s+k → WalkBound a n (roughError k)

theorem rough (hm : Mixing c) (hc : 0 < c) (ht : Short) : ∀ᶠ k in atTop, Rough k := by
  filter_upwards [stages hm hc ht 14,eventually_ge_atTop 64] with k h hk
  intro s a hp hs hmass n hn hn'
  refine (h s a hp (by omega) (by push_cast;linarith) n hn hn').mono ?_
  exact mag_mono (by omega) (by norm_num [exponent,loss])

theorem Rough.lights (h : Rough k) (hu : |u| = light k) (hn : n ≤ k) :
    WalkBound (fun _ => u) n (roughError k) :=
  h 0 _ (path_empty hu) (by omega) (by simp [mass]) n (by omega) (by omega)

theorem prepend_path (hk : 2 ≤ k) (hu : |u| = light k) (hy : |y| ≤ 1/16) :
    Path k 1 (prepend y fun _ => u) := by
  apply (path_empty hu).prepend (by omega)
  simp only [mass,range_zero,sum_empty,zero_add];linarith

theorem Rough.first (h : Rough k) (hk : 2 ≤ k) (hu : |u| = light k)
    (hy : |y| ≤ 1/16) (hn : n ≤ k) :
    WalkBound (prepend y fun _ => u) (n+1) (roughError k) := by
  apply h 1 _ (prepend_path hk hu hy) le_rfl _ (n+1) (by omega) (by omega)
  rw [show 1 = 0+1 by rfl,prepend_mass]
  simpa [mass] using hy

theorem Rough.heavy (h : Rough k) (hk : 2 ≤ k) (hu : |u| = light k)
    (hy : |y| ≤ 1/16) (hn : n ≤ k) :
    HeavyBound (fun _ => u) n y (roughError k) :=
  heavy_bound (h.first hk hu hy hn)

theorem pathOp_neg (a : Weights) (n : ℕ) : pathOp (-a) n = -pathOp a n := by
  funext t i
  simp only [pathOp,H,walk,Pi.neg_apply,neg_smul,sum_neg_distrib]

theorem wall_neg (a : Weights) (n : ℕ) : wall (-a) n = wall a n := by
  simp only [wall,increment,Pi.neg_apply,neg_sq]

theorem two_sided {δ : ℝ} (hd : 0 ≤ δ) (h : WalkBound a n δ) (h' : WalkBound (-a) n δ) :
    ∀ᶠ t in draws n, ∀ i, ‖pathOp a n t i‖ ≤ wall a n + δ := by
  filter_upwards [h,h'] with t ht ht' i
  apply norm_of_forms (pathOp_sa a n t i) (by linarith [wall_one a n]) (ht i)
  intro x
  have he : form (pathOp (-a) n t i) x ≤ (wall (-a) n + δ) * ‖x‖^2 := ht' i x
  rw [pathOp_neg,Pi.neg_apply,Pi.neg_apply,wall_neg,← zero_sub,form_sub,form_zero] at he
  linarith

end
end FixedCayley
