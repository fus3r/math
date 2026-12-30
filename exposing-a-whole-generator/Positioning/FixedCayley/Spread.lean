import Positioning.FixedCayley.TwoVariables

/-! A rank-one leading term with two independent directions prevents
concentration on a small set. This uses only polynomial interpolation
and root counts. In particular no pointwise fibre bound is needed. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {p : Prime} {m d D : ℕ} {b : Bool}

abbrev ParameterPair (p : Prime) := Parameters p × Parameters p
def alongPair (x : Fp p) := Equiv.prodCongr (along x) (along x)
def packPair (t : ParameterPair p) := (pack t.1,pack t.2)

def PairTop (m : ℕ) (b : Bool) (F : SL p × SL p → SL p) (t : ParameterPair p) :=
  ∃ a : Fp p, a ≠ 0 ∧ MatrixTop m (rankMatrix a (side t.1 b) (side t.2 b))
    (fun x => F (packPair (alongPair x t)))

def Spread (F : SL p × SL p → SL p) (C : ℝ) :=
  ∀ (D : ℕ) (S : Finset (SL p)), S.card < (D+1)^3 →
    fraction (fun t => F t ∈ S) ≤ C*(D+1)/size p

theorem pair_hit {F : SL p × SL p → SL p} (hm : 0 < m)
    (S : Finset (SL p)) (hs : S.card < (D+1)^3) (b : Bool) :
    fraction (fun t => F (packPair t) ∈ S) ≤
      fraction (fun t => ¬PairTop m b F t) + 2*D/size p + (m:ℝ)*(3*D)/size p := by
  obtain ⟨s,c,hn,hc,hv⟩ := interpolate S hs
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image weight hn
  let T := s.filter (fun i => weight i = weight j)
  let Bad := fun t : ParameterPair p => leadingPart T c (side t.1 b) (side t.2 b) = 0
  have he : fraction Bad ≤ 2*D/size p :=
    leading_rare (s := T) (k := weight j) ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
      (fun _ hi => (mem_filter.mp hi).2) (fun i hi => hc i (mem_filter.mp hi).1) b
  have hp := size_pos p
  refine (sweep_except _ (fun t => (¬PairTop m b F t) ∨ Bad t) alongPair
    (r := (m:ℝ)*(3*D)/size p) (by positivity) ?_).trans
    (add_le_add_left ((fraction_union _ _).trans (add_le_add_right he _)) _)
  intro t ht
  obtain ⟨hh,hb⟩ := not_or.mp ht
  obtain ⟨a,ha,h₁⟩ := not_not.mp hh
  refine (h₁.hit hm ha hmax hb hv).trans (div_le_div_of_nonneg_right ?_ hp.le)
  exact_mod_cast Nat.mul_le_mul_left m (weight_le j)

theorem spread_of_top {F : SL p × SL p → SL p} (hm : 0 < m) (hd : m ≤ 2*d)
    (ht : fraction (fun t => ¬PairTop m b F t) ≤ (4*d+1)/size p) :
    Spread F (40*d+16) := by
  intro D S hs
  refine (transfer_pair _).trans ?_
  have hp := size_pos p
  have h₁ := pair_hit (F := F) hm S hs b
  have h₂ : (m:ℝ) ≤ 2*d := by exact_mod_cast hd
  refine le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_left (add_le_add_left ht _) _))
      (show (0:ℝ) ≤ 4 by norm_num)) _) ?_
  field_simp
  linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg D),
    show (0:ℝ) ≤ D*d by positivity, Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) D]

end
end FixedCayley
