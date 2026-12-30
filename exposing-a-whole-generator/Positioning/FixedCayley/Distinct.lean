import Positioning.FixedCayley.Sweep

/-! Pairwise distinction of the 2n directions in a chart tuple. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {p : Prime} {n : ℕ}

abbrev Frames (p : Prime) (n : ℕ) := Fin n → Parameters p

def side (t : Parameters p) (b : Bool) : Fp p := bif b then t.1 else t.2.1
def axis (t : Frames p n) (i : Fin n × Bool) : Fp p := side (t i.1) i.2

def along (x : Fp p) : Equiv.Perm (Parameters p) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight x))

def frameShift (n : ℕ) (x : Fp p) : Equiv.Perm (Frames p n) :=
  Equiv.piCongrRight fun _ => along x

def offset (i : Fin n × Bool) (x : Fp p) : Frames p n :=
  fun j => (if (j,true) = i then x else 0,if (j,false) = i then x else 0,0)

theorem axis_add (i j : Fin n × Bool) (t : Frames p n) (x : Fp p) :
    axis (t+offset i x) j = axis t j + if j = i then x else 0 := by
  obtain ⟨j,b⟩ := j
  cases b <;> rfl

theorem axis_collision (i j : Fin n × Bool) (hne : j ≠ i) :
    fraction (fun t : Frames p n => axis t i = axis t j) ≤ 1/size p := by
  refine sweep_le _ (fun x : Fp p => Equiv.addRight (offset i x)) ?_
  intro t
  apply rare_unique
  intro x y hx hy
  change axis (t+offset i x) i = axis (t+offset i x) j at hx
  change axis (t+offset i y) i = axis (t+offset i y) j at hy
  simp only [axis_add,ite_eq_right hne,add_zero] at hx hy
  exact add_left_cancel (hx.trans hy.symm)

theorem axis_distinct (p : Prime) (n : ℕ) :
    fraction (fun t : Frames p n => ¬Function.Injective (axis t)) ≤
      ((n:ℝ)*2)^2 * (1/size p) := by
  let P := fun (t : Frames p n) (b : (Fin n × Bool) × (Fin n × Bool)) =>
    b.2 ≠ b.1 ∧ axis t b.1 = axis t b.2
  have he (b) : fraction (fun t => P t b) ≤ 1/size p := by
    by_cases h : b.2 = b.1
    · simp only [P,h,ne_eq,not_true_eq_false,false_and,fraction_false]
      exact div_nonneg zero_le_one (size_pos p).le
    · exact (fraction_mono fun _ ht => ht.2).trans (axis_collision b.1 b.2 h)
  refine (fraction_mono (Q := fun t => ∃ b, P t b) ?_).trans ((fraction_exists P he).trans ?_)
  · intro t ht
    unfold Function.Injective at ht
    push Not at ht
    obtain ⟨i,j,h,hn⟩ := ht
    exact ⟨(i,j),Ne.symm hn,h⟩
  · simp [sq,Fintype.card_prod]

end
end FixedCayley
