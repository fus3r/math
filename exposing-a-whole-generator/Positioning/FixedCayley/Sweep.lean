import Positioning.FixedCayley.ChartTransfer

/-! Translate a uniform parameter tuple before applying a univariate
zero estimate. The exceptional set need only control starting tuples. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {p : Prime} {r : ℝ}

omit [Nonempty X] [Nonempty Y] in
theorem avg_swap (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg,← sum_div]
  rw [sum_comm]
  exact div_right_comm _ _ _

omit [Nonempty X] in
theorem fraction_sweep (P : X → Prop) (e : Y → Equiv.Perm X) :
    fraction P = avg (fun t => fraction (fun y => P (e y t))) := by
  simp only [fraction_avg]
  rw [avg_swap (fun t y => ind (P (e y t)))]
  exact (avg_const (X := Y) _).symm.trans (congrArg avg (funext fun y =>
    (avg_equiv (e y) _ (fun x => ind (P x)) (fun _ => rfl)).symm))

theorem sweep_le (P : X → Prop) (e : Y → Equiv.Perm X)
    (h : ∀ t, fraction (fun y => P (e y t)) ≤ r) : fraction P ≤ r := by
  rw [fraction_sweep P e]
  exact (avg_mono h).trans_eq (avg_const _)

theorem sweep_except (P B : X → Prop) (e : Y → Equiv.Perm X) (hr : 0 ≤ r)
    (h : ∀ t, ¬B t → fraction (fun y => P (e y t)) ≤ r) :
    fraction P ≤ fraction B + r := by
  rw [fraction_sweep P e,fraction_avg B]
  refine le_trans (b := avg (fun t => ind (B t) + r)) (avg_mono ?_) ?_
  · intro t
    by_cases ht : B t
    · rw [ind_of_true ht]
      exact (fraction_le_one _).trans (le_add_of_nonneg_right hr)
    · rw [ind_of_false ht,zero_add];exact h t ht
  · rw [avg_add,avg_const]

theorem rare_unique {P : Fp p → Prop} (h : ∀ x y, P x → P y → x = y) :
    fraction P ≤ 1/size p := by
  classical
  have hh : (univ.filter P).card ≤ 1 :=
    card_le_one.mpr fun x hx y hy => h x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [fraction_card,ZMod.card]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (size_pos p).le

theorem fraction_false (X : Type) [Fintype X] [Nonempty X] :
    fraction (fun _ : X => False) = 0 := by
  simp only [fraction_avg,ind_of_false not_false,avg_const]

end
end FixedCayley
