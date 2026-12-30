import Positioning.FixedCayley.TopCoeff

/-! The coefficient of highest degree in the chart is a matrix of
rank one. Its two directions are independent, and inversion swaps them. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {p : Prime} {d e : ℕ} {a b l r u v : Fp p} {A B : M2 p}
  {f g : Fp p → SL p}

def rankMatrix (a l r : Fp p) : M2 p := !![a*r,-a; a*l*r,-(a*l)]

def joinValue (r : Fp p) (H : SL p) (u : Fp p) : Fp p :=
  r * (H 0 0 + H 0 1*u) - (H 1 0 + H 1 1*u)

theorem rankMatrix_mul (a b l r u v : Fp p) :
    rankMatrix a l r * rankMatrix b u v = rankMatrix (a*b*(r-u)) l v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,rankMatrix] <;> ring

theorem rankMatrix_bridge (a b l r u v : Fp p) (H : SL p) :
    rankMatrix a l r * H.val * rankMatrix b u v = rankMatrix (a*b*joinValue r H u) l v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two] <;> simp [rankMatrix,joinValue] <;> ring

def MatrixTop (d : ℕ) (A : M2 p) (f : Fp p → SL p) :=
  ∀ i j, TopCoeff d (A i j) (fun x => f x i j)

namespace MatrixTop

theorem const (g : SL p) : MatrixTop 0 g.val (fun _ => g) :=
  fun i j => TopCoeff.const (g i j)

theorem mul (h : MatrixTop d A f) (h' : MatrixTop e B g) :
    MatrixTop (d+e) (A*B) (fun x => f x * g x) := by
  intro i j
  simp only [sl_mul,Matrix.mul_apply,Fin.sum_univ_two]
  exact ((h i 0).mul (h' 0 j)).add ((h i 1).mul (h' 1 j))

theorem inv (h : MatrixTop d (rankMatrix a l r) f) :
    MatrixTop d (rankMatrix (-a) r l) (fun x => (f x)⁻¹) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl,rankMatrix]
  · exact h 1 1
  · simpa [rankMatrix] using (h 0 1).neg
  · simpa [rankMatrix,mul_right_comm _ l r]
      using (h 1 0).neg
  · exact h 0 0

theorem chart_top (l r s : Fp p) :
    MatrixTop 1 (rankMatrix 1 l r) (fun x => chart l r (s+x)) := by
  have he : TopCoeff 1 1 (fun x => s+x) := by
    simpa using ((TopCoeff.const s).raise (by decide : 0 < 1)).add TopCoeff.var
  have hl := he.mul (TopCoeff.const l)
  have hr := he.mul (TopCoeff.const r)
  have hc := (TopCoeff.const (1:Fp p)).raise (by decide : 0 < 1)
  have hs := (TopCoeff.const (l-r)).raise (by decide : 0 < 1)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [chart,rankMatrix]
  · simpa using hc.add hr
  · simpa using he.neg
  · simpa using hs.add (hl.mul (TopCoeff.const r))
  · simpa using hc.sub hl

end MatrixTop

end
end FixedCayley
