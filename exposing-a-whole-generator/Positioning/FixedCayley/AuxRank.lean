import Positioning.FixedCayley.AuxTransfer

/-! The distinguished generator is drawn before any ordinary increment.
Time n+1 of the rank process corresponds to n such increments. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {k n : ℕ} {u x c z : ℝ} {X : FieldOp n}

theorem fraction_anti {t : Draw n} {i : Index t.1} {y : ℝ} (h : x ≤ y) :
    fractionAbove X y t i ≤ fractionAbove X x t i :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (countAbove_anti _ h)) (Nat.cast_nonneg _)

theorem fraction_zero {t : Draw n} {i : Index t.1} :
    fractionAbove X z t i = 0 ↔ Upper (X t i) z := by
  have hd : ((block t.1 i).dim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Block.dim_pos _).ne'
  rw [fractionAbove,div_eq_zero_iff,or_iff_left hd,Nat.cast_eq_zero,countAbove_zero]

def auxRank (k : ℕ) (u : ℝ) : RankProcess Index
  | 0 => fun _ _ _ => 0
  | n+1 => fun t i x => fractionAbove (auxWalk k u n)
      (auxLevel k n + (x + n * toll k (auxWidth k))) t i

theorem aux_discrete (k : ℕ) (u : ℝ) : DiscreteRanks (auxRank k u) 4 := by
  rintro (_|n) t i x
  · exact Or.inl rfl
  · exact discrete_of_counts (Nat.cast_pos.mpr (Block.dim_pos _)) (block_dim _ _)

def AuxSeed (k : ℕ) (u : ℝ) :=
  ∀ n, n ≤ k → ∀ᶠ t in draws (n+1), ∀ i,
    fractionAbove (auxWalk k u n) (auxLevel k n + startWidth k) t i ≤
      decay t.1 ((k:ℝ)^(-14:ℝ))

namespace Auxiliary
variable (h : Auxiliary k) (hu : |u| = light k)
include h hu

theorem initial : ∀ᶠ t in draws 1, ∀ i, Upper (auxWalk k u 0 t i) 1 := by
  filter_upwards [h.good hu (Nat.zero_le _)] with t ht i
  have he : core u 0 t i = 0 := by simp [core,pathOp,H,walk,lights,prepend]
  change Upper (core u 0 t i +
    curvatureWeight k • bend (special 0 t i) (subRes k u 0 t i) (1-displacement k)) 1
  simp only [he,zero_add]
  exact upper_of_norm (h.perturb_small (special_norm _ _ _) (ht i).2)

variable (hcap : 4*(auxCap k)^2 ≤ (√(auxWidth k))⁻¹) (hm : Mixing c)
include hcap hm

theorem comparison (hn : n < k) (hx : 2*auxWidth k ≤ x-auxWidth k) :
    Compare (auxRank k u) (n+1) x (auxWidth k) c := by
  have hw := h.scale.wpos
  have hl := toll_pos h.two hw
  have hp : 0 ≤ (n:ℝ)*toll k (auxWidth k) := mul_nonneg (Nat.cast_nonneg _) hl.le
  obtain ⟨C,hC,Z,h₁,hz⟩ := h.transfer hu hn
    (x := x + n*toll k (auxWidth k)) (by linarith) hcap hm
  obtain ⟨_,_,_,h₂,_⟩ := h.transfer hu hn
    (x := x-auxWidth k + n*toll k (auxWidth k)) (by linarith) hcap hm
  refine ⟨C,hC,Z,?_,?_⟩
  · filter_upwards [h₁,h₂] with t ht hd i
    simp only [auxRank,Nat.cast_succ]
    constructor
    · rw [add_mul,one_mul,← add_assoc x,← add_assoc]
      exact (ht i).1
    · exact (fraction_anti (by linarith)).trans (hd i).2
  · simp only [auxRank]
    rw [show auxLevel k n + (x - auxWidth k + n*toll k (auxWidth k)) =
      auxLevel k n + (x + n*toll k (auxWidth k)) - auxWidth k by ring]
    exact hz

theorem scheme (hc : 0 < c) : Scheme (auxRank k u) 1 (k+1) (2*auxWidth k)
    (total k loss (auxWidth k)-auxWidth k) (auxWidth k) c where
  width_pos := h.scale.wpos
  saving_pos := hc
  nonneg := by
    rintro (_|n) t i x
    · exact le_rfl
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  anti := by
    rintro (_|n) t i x y hxy
    · exact le_rfl
    · exact fraction_anti (add_le_add_right (add_le_add_left hxy _) _)
  start := by
    filter_upwards [h.initial hu] with t ht i
    simp only [auxRank,Nat.cast_zero,zero_mul,add_zero]
    exact (fraction_zero.mpr ((ht i).mono (by linarith [h.level_lower 0,h.scale.wpos]))).le
  compare := by
    rintro (_|n) hs hn y hlow _
    · omega
    exact h.comparison hu hcap hm (by omega) hlow
end Auxiliary

end
end FixedCayley
