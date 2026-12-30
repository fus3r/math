import Positioning.FixedCayley.Spread
import Positioning.FixedCayley.Connector
import Positioning.FixedCayley.Line

/-! Track first and last directions of the nonconstant part of a word.
The fresh arguments in its ratio are independently sampled. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {p : Prime} {m d d' : ℕ} {b c e : Bool} {f : SL p → SL p} {H : SL p}

def DirectionAt (f : SL p → SL p) (b c : Bool) (m : ℕ) (t : Parameters p) :=
  ∃ a : Fp p, a ≠ 0 ∧ MatrixTop m (rankMatrix a (side t b) (side t c))
    (fun x => f (pack (along x t)))

def Directed (f : SL p → SL p) (b : Bool) (d : ℕ) :=
  ∃ c m, 0 < m ∧ m ≤ d ∧
    fraction (fun t => ¬DirectionAt f b c m t) ≤ 2*d/size p

theorem single_direction (b : Bool) (t : Parameters p) :
    DirectionAt (fun y => oriented y b) b (!b) 1 t := by
  have he := MatrixTop.chart_top t.1 t.2.1 t.2.2
  cases b
  · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,he.inv⟩
  · exact ⟨1,one_ne_zero,he⟩

theorem Directed.single (p : Prime) (b : Bool) (hd : 1 ≤ d) :
    Directed (fun y : SL p => oriented y b) b d := by
  refine ⟨!b,1,one_pos,hd,?_⟩
  refine (fraction_mono (Q := fun _ => False) (fun t ht => ht (single_direction b t))).trans ?_
  rw [fraction_false]
  have hp := size_pos p
  positivity

theorem Directed.mono (h : Directed f b d) (hd : d ≤ d') : Directed f b d' := by
  obtain ⟨c,m,hp,hm,he⟩ := h
  exact ⟨c,m,hp,hm.trans hd,he.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by norm_num)) (size_pos p).le)⟩

theorem Directed.cons (h : Directed f c d) (hj : b = c ∨ H 0 1 ≠ 0) :
    Directed (fun y => oriented y b * H * f y) b (d+1) := by
  obtain ⟨e,m,hm,hd,hf⟩ := h
  refine ⟨e,1+m,by omega,by omega,?_⟩
  refine (fraction_mono (Q := fun t => (¬DirectionAt f c e m t) ∨
    joinValue (side t (!b)) H (side t c) = 0) ?_).trans
    ((fraction_union _ _).trans ((add_le_add hf (join_rare hj)).trans ?_))
  · intro t ht
    by_contra hn
    obtain ⟨h₁,h₂⟩ := not_or.mp hn
    obtain ⟨a,ha,ha'⟩ := single_direction b t
    obtain ⟨z,hz,hz'⟩ := not_not.mp h₁
    have hh := (ha'.mul (.const H)).mul hz'
    rw [rankMatrix_bridge] at hh
    exact ht ⟨_,mul_ne_zero (mul_ne_zero ha hz) h₂,hh⟩
  · rw [Nat.cast_succ];exact le_of_eq (by ring)

def ratioMap {G : Type} [Group G] (f : G → G) (t : G × G) := (f t.1)⁻¹ * f t.2

theorem direction_ratio {t : ParameterPair p} (hl : DirectionAt f b c m t.1)
    (hr : DirectionAt f b c m t.2) (he : side t.1 b ≠ side t.2 b) :
    PairTop (m+m) c (ratioMap f) t := by
  obtain ⟨a,ha,h₁⟩ := hl
  obtain ⟨z,hz,h₂⟩ := hr
  have hh := h₁.inv.mul h₂
  rw [rankMatrix_mul] at hh
  exact ⟨_,mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hz) (sub_ne_zero.mpr he),hh⟩

theorem Directed.spread (h : Directed f b d) : Spread (ratioMap f) (40*d+16) := by
  obtain ⟨c,m,hm,hd,hf⟩ := h
  apply spread_of_top (m := m+m) (b := c) (by omega) (by omega)
  let Bad := fun t => ¬DirectionAt f b c m t
  refine (fraction_mono (Q := fun t : ParameterPair p => (Bad t.1 ∨ Bad t.2) ∨
    side t.1 b = side t.2 b) ?_).trans ((fraction_union _ _).trans
      ((add_le_add (fraction_union _ _) (same_side_rare p b)).trans ?_))
  · intro t ht
    by_contra hn
    obtain ⟨he,hne⟩ := not_or.mp hn
    exact ht (direction_ratio (not_not.mp (not_or.mp he).1) (not_not.mp (not_or.mp he).2) hne)
  · rw [fraction_fst Bad,fraction_snd Bad]
    exact (add_le_add_left (add_le_add hf hf) _).trans_eq (by ring)

end
end FixedCayley
