import Positioning.FixedCayley.Branches

/-! Sums of mutually orthogonal forward shifts. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

theorem real_adj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : Op E} (h : IsSelfAdjoint A) (a : ℝ) : IsSelfAdjoint (a • A) :=
  (IsSelfAdjoint.all _).smul h

theorem tree_smul_sa {A : TreeOp} (h : IsSelfAdjoint A) (a : ℝ) : IsSelfAdjoint (a • A) :=
  real_adj h a

theorem tree_form_smul (a : ℝ) (A : TreeOp) (x : Tree) :
    form (a • A) x = a * form A x := form_smul a A x

variable {I : Finset ℕ} {j : ℕ}

def cones (I : Finset ℕ) : TreeOp := ∑ i ∈ I, sector i
def forwardSum (I : Finset ℕ) : TreeOp := ∑ i ∈ I, outward i
def freeSum (I : Finset ℕ) (a : Weights) : TreeOp := ∑ i ∈ I, a i • branch i

theorem form_sum {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset J) (A : J → Op E) (x : E) :
    form (∑ i ∈ s, A i) x = ∑ i ∈ s, form (A i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s h ih => rw [sum_insert h,sum_insert h,form_add,ih]

theorem cones_sa (I : Finset ℕ) : IsSelfAdjoint (cones I) := by
  simp only [isSelfAdjoint_iff,cones,star_sum,(sector_sa _).star_eq]

theorem cones_sq (I : Finset ℕ) : cones I * cones I = cones I := by
  rw [cones,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum,sum_eq_single_of_mem i hi (fun j _ hj => sector_orth hj.symm),sector_sq]

theorem cones_root (I : Finset ℕ) : cones I root = 0 := by
  simp only [cones,_root_.sum_apply,sector_root,sum_const_zero]

theorem cones_orth (hj : j ∉ I) : cones I * sector j = 0 := by
  rw [cones,sum_mul]
  exact sum_eq_zero fun i hi => sector_orth (fun he => hj (he ▸ hi))

theorem cones_forwardSum (I : Finset ℕ) : cones I * forwardSum I = forwardSum I := by
  rw [cones,forwardSum,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [sum_mul,sum_eq_single_of_mem j hj (fun i _ hi => sector_outward_orth hi),sector_outward]

theorem forwardSum_energy (I : Finset ℕ) :
    star (forwardSum I) * forwardSum I = (2 * (I.card : ℝ)) • (1 : TreeOp) - cones I := by
  rw [forwardSum,star_sum,sum_mul]
  have h : ∀ i ∈ I, star (outward i) * (∑ j ∈ I, outward j) = 1+1-sector i := by
    intro i hi
    rw [mul_sum,sum_eq_single_of_mem i hi (fun _ _ hj => outward_star_orth hj.symm),
      outward_star_self]
  rw [sum_congr rfl h,sum_sub_distrib,sum_const,cones]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ,two_mul,add_smul,smul_add]

theorem forwardSum_norm_sq (I : Finset ℕ) (x : Tree) :
    ‖forwardSum I x‖^2 = (2 * (I.card : ℝ))*‖x‖^2 - form (cones I) x := by
  rw [← star_energy,forwardSum_energy,form_sub,tree_form_smul,form_one]

theorem forwardSum_star_root (I : Finset ℕ) : star (forwardSum I) root = 0 := by
  simp only [forwardSum,star_sum,_root_.sum_apply,outward_star_root,sum_const_zero]

theorem freeSum_sa (I : Finset ℕ) (a : Weights) : IsSelfAdjoint (freeSum I a) := by
  rw [isSelfAdjoint_iff,freeSum,star_sum]
  apply sum_congr rfl
  intro i _
  exact (tree_smul_sa (branch_sa _) _).star_eq

theorem freeSum_const (I : Finset ℕ) (u : ℝ) :
    freeSum I (fun _ => u) = u • (forwardSum I + star (forwardSum I)) := by
  simp only [freeSum,forwardSum,branch_decomp,star_sum,sum_add_distrib,smul_sum,smul_add]

theorem treeWalk_sa (a : Weights) (n : ℕ) : IsSelfAdjoint (treeWalk a n) :=
  freeSum_sa _ _

end
end FixedCayley
