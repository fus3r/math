import Positioning.FixedCayley.Homogeneous
import Positioning.FixedCayley.Distinct

/-! The leading homogeneous part of a nonzero polynomial in three
variables stays nonzero as a polynomial of two independent directions. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {p : Prime} {D k : ℕ} {s : Finset (Powers D)} {c : Powers D → Fp p}

theorem side_uniform (b : Bool) (P : Fp p → Prop) :
    fraction (fun t : Parameters p => P (side t b)) = fraction P := by
  cases b
  · exact (fraction_snd (X := Fp p) (fun u : Fp p × Fp p => P u.1)).trans
      (fraction_fst (Y := Fp p) P)
  · exact fraction_fst P

theorem fraction_slices {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (P : X × Y → Prop) (B : X → Prop) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ¬B x → fraction (fun y => P (x,y)) ≤ r) :
    fraction P ≤ fraction B + r := by
  rw [fraction_avg,avg_prod,fraction_avg B]
  refine le_trans (b := avg (fun x => ind (B x) + r)) (avg_mono ?_) ?_
  · intro x
    rw [← fraction_avg (fun y => P (x,y))]
    by_cases hx : B x
    · rw [ind_of_true hx];exact (fraction_le_one _).trans (le_add_of_nonneg_right hr)
    · rw [ind_of_false hx,zero_add];exact h x hx
  · rw [avg_add,avg_const]

theorem top_slice (s : Finset (Powers D)) (c : Powers D → Fp p) (l : Fp p)
    (h : ∀ i ∈ s, i.2.2.val ≤ k) :
    TopCoeff k (∑ i ∈ s with i.2.2.val = k, c i*l^i.2.1.val) (leadingPart s c l) := by
  have he := TopCoeff.sum_top s (fun i => c i*l^i.2.1.val)
    (fun i r => c i*l^i.2.1.val*r^i.2.2.val) (fun i => i.2.2.val) (m := 1) one_pos h
    (by
      intro i _
      simpa only [one_pow,mul_one,Nat.zero_add,id] using
        (TopCoeff.const (c i*l^i.2.1.val)).mul (TopCoeff.var.pow i.2.2.val))
  rw [Nat.one_mul] at he
  exact he

theorem top_single {e : ℕ} (hs : s.Nonempty) (hw : ∀ i ∈ s, weight i = k)
    (hb : ∀ i ∈ s, i.2.2.val = e) (hc : ∀ i ∈ s, c i ≠ 0) :
    fraction (fun l => ∑ i ∈ s, c i*l^i.2.1.val = 0) ≤ D / size p := by
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun i => i.2.1.val) hs
  have he := TopCoeff.sum_top s c (fun i l => c i*l^i.2.1.val) (fun i => i.2.1.val)
    (m := 1) one_pos hmax (by
      intro i _
      simpa only [one_pow,mul_one,Nat.zero_add,id] using
        (TopCoeff.const (c i)).mul (TopCoeff.var.pow i.2.1.val))
  rw [Nat.one_mul] at he
  have hd : j.2.1.val ≤ D := by omega
  refine (he.rare ?_).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (size_pos p).le)
  rw [sum_eq_single_of_mem (s := s.filter (fun i => i.2.1.val = j.2.1.val)) j (mem_filter.mpr ⟨hj,rfl⟩)]
  · exact hc j hj
  · intro i hi hn
    obtain ⟨hi,hij⟩ := mem_filter.mp hi
    have ha := hw i hi
    have ha' := hw j hj
    have hb' := (hb i hi).trans (hb j hj).symm
    unfold weight at ha ha'
    exact (hn (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext hij) (Fin.ext hb')))).elim

theorem leading_rare (hs : s.Nonempty) (hw : ∀ i ∈ s, weight i = k)
    (hc : ∀ i ∈ s, c i ≠ 0) (b : Bool) :
    fraction (fun t : Parameters p × Parameters p =>
      leadingPart s c (side t.1 b) (side t.2 b) = 0) ≤ 2*D / size p := by
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun i => i.2.2.val) hs
  let t := s.filter (fun i => i.2.2.val = j.2.2.val)
  let B := fun l => ∑ i ∈ t, c i*l^i.2.1.val = 0
  have hB : fraction B ≤ D / size p :=
    top_single (s := t) (k := k) ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
      (fun i hi => hw i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
      (fun i hi => hc i (mem_filter.mp hi).1)
  have hp := size_pos p
  refine (fraction_slices _ (fun x => B (side x b)) (r := D/size p) (by positivity) ?_).trans ?_
  · intro x hx
    rw [side_uniform b (fun r => leadingPart s c (side x b) r = 0)]
    exact ((top_slice s c (side x b) hmax).rare hx).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hp.le)
  · rw [side_uniform b B,mul_div_assoc]
    linarith

end
end FixedCayley
