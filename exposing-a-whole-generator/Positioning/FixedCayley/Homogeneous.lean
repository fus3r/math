import Positioning.FixedCayley.Vanishing
import Positioning.FixedCayley.Direction

/-! Composition with a matrix of polynomials. On its rank-one leading
term, the three output coordinates become a multiple of (1,l,r). -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {p : Prime} {D m k : ℕ} {a l r : Fp p}
    {f : Fp p → SL p} {s : Finset (Powers D)} {c : Powers D → Fp p}

def leadingPart (s : Finset (Powers D)) (c : Powers D → Fp p) (l r : Fp p) : Fp p :=
  ∑ i ∈ s, c i * l^i.2.1.val * r^i.2.2.val

theorem MatrixTop.coordinate_top (h : MatrixTop m (rankMatrix a l r) f)
    (i : Powers D) (b : Fp p) :
    TopCoeff (m * weight i) (a^weight i * (b*l^i.2.1.val*r^i.2.2.val))
      (fun x => b * coordinate i (f x)) := by
  have h₁ : TopCoeff m a (fun x => -f x 0 1) := by simpa [rankMatrix] using (h 0 1).neg
  have h₂ : TopCoeff m (a*l) (fun x => -f x 1 1) := by simpa [rankMatrix] using (h 1 1).neg
  have h₃ : TopCoeff m (a*r) (fun x => f x 0 0) := h 0 0
  have he := (TopCoeff.const b).mul
    (((h₁.pow i.1.val).mul (h₂.pow i.2.1.val)).mul (h₃.pow i.2.2.val))
  rw [Nat.zero_add] at he
  rw [weight,Nat.mul_add,Nat.mul_add,pow_add,pow_add]
  rw [mul_pow,mul_pow] at he
  convert he using 1
  · ring
  · rfl

theorem MatrixTop.hit (h : MatrixTop m (rankMatrix a l r) f) (hm : 0 < m)
    (ha : a ≠ 0) (hw : ∀ i ∈ s, weight i ≤ k)
    (ht : leadingPart (s.filter fun i => weight i = k) c l r ≠ 0)
    {S : Finset (SL p)} (hs : ∀ g ∈ S, ∑ i ∈ s, c i * coordinate i g = 0) :
    fraction (fun x => f x ∈ S) ≤ (m*k:ℕ)/size p := by
  have he := TopCoeff.sum_top s
    (fun i => a^weight i * (c i*l^i.2.1.val*r^i.2.2.val))
    (fun i x => c i * coordinate i (f x)) weight hm hw
    (fun i _ => h.coordinate_top i (c i))
  refine (fraction_mono (fun x hx => hs (f x) hx)).trans (he.rare ?_)
  have hh : ∑ i ∈ s with weight i = k, a^weight i * (c i*l^i.2.1.val*r^i.2.2.val) =
      a^k * leadingPart (s.filter fun i => weight i = k) c l r := by
    rw [leadingPart,mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [hh]
  exact mul_ne_zero (pow_ne_zero _ ha) ht

end
end FixedCayley
