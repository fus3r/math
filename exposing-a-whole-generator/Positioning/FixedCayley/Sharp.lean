import Positioning.FixedCayley.Curvature
import Positioning.FixedCayley.Parameters

/-! Reduction to an upper edge for one auxiliary scalar walk. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {k n : ℕ} {u x c : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {H : Op E}

def shiftedEdge (k : ℕ) (u : ℝ) (n : ℕ) := edgeAt u (1-displacement k) n

theorem Subscale.edge (h : Subscale k) (hu : |u| = light k) (hn : n ≤ k) :
    barrier k n + (displacement k)^2/2 ≤ shiftedEdge k u n :=
  (h.window hu).lower hn

omit [FiniteDimensional ℂ E] in
theorem Subscale.deficit (h : Subscale k) (hu : |u| = light k) (hn : n ≤ k)
    (hb : Upper H (barrier k n+roughError k)) :
    Lower (gap (shiftedEdge k u n) H) ((displacement k)^2/4) :=
  (gap_lower hb _).mono (by linarith [h.edge hu hn,h.rough])

theorem Subscale.res (h : Subscale k) (hu : |u| = light k) (hn : n ≤ k)
    (hb : Upper H (barrier k n+roughError k)) :
    IsUnit (gap (shiftedEdge k u n) H) ∧
    2*‖inverse (gap (shiftedEdge k u n) H)‖ ≤ resCap k := by
  have hp := h.pos
  have he := h.deficit hu hn hb
  refine ⟨he.unit (by positivity),?_⟩
  apply (mul_le_mul_of_nonneg_left (he.inv_norm (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_trans (le_of_eq (by field_simp;norm_num)) h.cap

def curved (k : ℕ) (u : ℝ) (n : ℕ) (H A : Op E) :=
  perturb H A (inverse (gap (shiftedEdge k u n) H)) (1-displacement k) (curvatureWeight k)

def CurveBound (k : ℕ) : Prop :=
  ∀ u : ℝ, |u| = light k → ∀ n, n ≤ k → ∀ᶠ t in draws (n+1), ∀ i,
    Upper (curved k u n (prior (pathOp (fun _ => u) n) t i) (nextLetter n t i))
      (barrier k n + curvatureWeight k * displacement k)

theorem final_positive (h : Subscale k) (hr : Rough k) (hb : CurveBound k)
    (hs : SharpScale (smallRatio k) (heavySize k) (curvatureWeight k) (resCap k)
      (roughError k) (2*roughError k) (width k))
    (hh : heavySize k ≤ 1/16) (hu : |u| = light k) (hn : n ≤ k)
    (hx : 2*width k ≤ x) (hx' : x ≤ total k (1/16000) (width k)) :
    PositiveStep (fun _ => u) n x (width k) := by
  let a : Weights := fun _ => u
  have hw := width_pos h.two
  have hx₀ : 0 < x := by linarith
  have hx₁ := hx'.trans h.total_le
  have hy : ∀ᶠ t in draws (n+1), ∀ i,
      Upper (prior (pathOp a n) t i) (barrier k n+roughError k) := by
    rw [← wall_const h.two hu]
    exact tendsto_past.eventually (p := fun t => ∀ i, Upper (FixedCayley.H a t i) (wall a n + roughError k))
      (hr.lights hu hn)
  have hg := (h.window hu).walkGreen_lower hn hx₀ (by linarith [h.rough,h.rough_pos])
  have hg' := (walkGreen_bounds a n hx₀).2
  have hs₁ := hr.heavy h.two hu (by rwa [abs_of_pos hs.spos]) hn
  have hs₂ := hr.heavy h.two hu (y := -heavySize k) (by rwa [abs_neg,abs_of_pos hs.spos]) hn
  intro b hba
  filter_upwards [hy,hs₁,hs₂,hb u hu n hn] with t ht ht₁ ht₂ ht₃ i
  have hd := h.res hu hn (ht i)
  have hp := ht₁ i
  have hm := ht₂ i
  rw [wall_const h.two hu] at hp hm
  have hH : IsSelfAdjoint (prior (pathOp a n) t i) := pathOp_sa _ _ _ _
  have hw' : wall a n = barrier k n := wall_const h.two hu n
  change Lower (clip hH (wall a n+x) (width k) - insertOp (nextLetter n t i) (walkGreen a n x) b) _
  rw [hw']
  refine positive_both hs hH (letter_sa _ _) (next_norm _ _ _) (ht i) hw.le
    (by linarith) (by linarith [h.rough_pos]) (by linarith [h.width_le])
    (by linarith [h.rough,h.edge hu hn]) hd.1 hd.2 (hba.trans (hu.le.trans h.incoming))
    ?_ hg' h.ratio_le hp hm (ht₃ i)
  exact (sub_le_sub_left h.ratio_le 1).trans hg

theorem sharp_moves (ht : Short) (hm : Mixing c) (hc : 0 < c)
    (hb : ∀ᶠ k in atTop, CurveBound k) : SharpMoves c := by
  filter_upwards [eventual_subscale,rough hm hc ht,hb,eventual_scale,
    mag_small (by norm_num : (-499/1000:ℝ) < 0) (by norm_num : (0:ℝ) < 1/16)]
    with k h hr hb hs hh u hu n _ hn x hx hx'
  have hw := width_pos h.two
  exact scalar_step hm (hu.le.trans (light_small h.large)) hw (by linarith)
    (toll_pos h.two hw) (final_positive h hr hb hs hh hu (by omega) hx hx')

theorem fixed_of_curve (ht : Short) (hm : Mixing c) (hc : 0 < c)
    (hb : ∀ᶠ k in atTop, CurveBound k) : FixedAudit.Target :=
  fixed_of_seed_moves (by norm_num : (0:ℝ) < 14) hc ht.initial (sharp_moves ht hm hc hb)

end
end FixedCayley
