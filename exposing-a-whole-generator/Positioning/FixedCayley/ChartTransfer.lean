import Positioning.FixedCayley.GroupSize
import Positioning.FixedCayley.Rare

/-! Transfer estimates in the affine chart to the uniform law.
For fixed tuple length the constant 2ⁿ is harmless. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [Nonempty X]
    {p : Prime} {n : ℕ}

theorem fraction_apply [DecidableEq I] (i : I) (P : X → Prop) :
    fraction (fun t : I → X => P (t i)) = fraction P := by
  let e := fun _ : Unit => i
  have he : Function.Injective e := fun a b _ => Subsingleton.elim _ _
  exact (fraction_injection (X := X) he (fun g => P (g ()))).trans
    (fraction_equiv (Equiv.funUnique Unit X) _ P (fun _ => Iff.rfl))

theorem fraction_snd [Nonempty Y] (P : Y → Prop) :
    fraction (fun t : X × Y => P t.2) = fraction P := by
  simp only [fraction_avg,avg_prod,avg_const]

theorem fraction_transfer [Nonempty Y] (f : X → Y) (g : Y → X)
    (miss : Y → Prop) (h : ∀ y, ¬miss y → f (g y) = y) {c : ℝ}
    (hc : (Fintype.card X:ℝ) ≤ c*Fintype.card Y) (P : Y → Prop) :
    fraction P ≤ fraction miss + c*fraction (fun t => P (f t)) := by
  classical
  have hx : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hy : 0 < (Fintype.card Y:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine (fraction_mono (Q := fun y => miss y ∨ ¬miss y ∧ P y)
    (fun y hy => or_iff_not_imp_left.mpr fun hn => ⟨hn,hy⟩)).trans
    ((fraction_union _ _).trans (add_le_add_right ?_ _))
  have hi : (univ.filter fun y => ¬miss y ∧ P y).card ≤ (univ.filter fun t => P (f t)).card := by
    refine card_le_card_of_injOn g ?_ ?_
    · intro y hy
      obtain ⟨hm,hp⟩ := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _,(h y hm).symm ▸ hp⟩
    · intro a ha b hb he
      exact (h a (mem_filter.mp ha).2.1).symm.trans ((congrArg f he).trans (h b (mem_filter.mp hb).2.1))
  rw [fraction_card,fraction_card,← mul_div_assoc,div_le_div_iff₀ hy hx]
  refine (mul_le_mul (Nat.cast_le.mpr hi) hc hx.le (Nat.cast_nonneg _)).trans_eq ?_
  ring

theorem transfer_sample (P : Sample p n → Prop) :
    fraction P ≤ n * (2/size p) +
      (2:ℝ)^n * fraction (fun t : Fin n → Parameters p => P (fun i => pack (t i))) := by
  let miss := fun g : Sample p n => ∃ i, (g i) 0 1 = 0
  have hm : fraction miss ≤ n * (2/size p) := by
    have hh := fraction_exists (fun (t : Sample p n) i => (t i) 0 1 = 0)
      (r := 2/size p) (fun i => (fraction_apply i (fun g : SL p => g 0 1 = 0)).le.trans (chart_miss p))
    rwa [Fintype.card_fin] at hh
  have he : (Fintype.card (Fin n → Parameters p):ℝ) ≤ (2:ℝ)^n * Fintype.card (Sample p n) := by
    rw [sample_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (chart_ratio p) n
  exact (fraction_transfer (X := Fin n → Parameters p) (Y := Sample p n) (c := (2:ℝ)^n) (fun t i => pack (t i)) (fun g i => unpack (g i))
    miss (fun g hg => funext fun i => pack_unpack fun hi => hg ⟨i,hi⟩) he P).trans
      (add_le_add_left hm _)

theorem transfer_pair (P : SL p × SL p → Prop) :
    fraction P ≤ 4/size p +
      4 * fraction (fun t : Parameters p × Parameters p => P (pack t.1,pack t.2)) := by
  let miss := fun g : SL p × SL p => g.1 0 1 = 0 ∨ g.2 0 1 = 0
  have hm : fraction miss ≤ 4/size p := by
    refine (fraction_union _ _).trans ?_
    rw [fraction_fst (fun g : SL p => g 0 1 = 0),fraction_snd (fun g : SL p => g 0 1 = 0)]
    linarith [chart_miss p,show 4/size p = 2/size p+2/size p by ring]
  have he : (Fintype.card (Parameters p × Parameters p):ℝ) ≤
      4 * Fintype.card (SL p × SL p) := by
    conv_lhs => rw [Fintype.card_prod,Nat.cast_mul]
    conv_rhs => rw [Fintype.card_prod,Nat.cast_mul]
    refine le_trans (mul_self_le_mul_self (Nat.cast_nonneg _) (chart_ratio p)) ?_
    exact le_of_eq (by ring)
  refine (fraction_transfer (X := Parameters p × Parameters p) (Y := SL p × SL p) (c := 4) (fun t => (pack t.1,pack t.2)) (fun g => (unpack g.1,unpack g.2))
    miss ?_ he P).trans (add_le_add_left hm _)
  intro g hg
  exact Prod.ext (pack_unpack (not_or.mp hg).1) (pack_unpack (not_or.mp hg).2)

end
end FixedCayley
