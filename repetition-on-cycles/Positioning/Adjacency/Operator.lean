import Positioning.Adjacency.Neighbors
import Positioning.Transfer.Regular

/-! The symmetric right walk and its quadratic form, with
probability normalization on the vertex and generator sets. -/
namespace Multiplicity.Adjacency
open Finset Cayley MultiplicityAudit
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {G I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]

open Transfer
variable (s : I → G)

def op : EuclideanSpace ℝ G →ₗ[ℝ] EuclideanSpace ℝ G where
  toFun x := avg fun a : Letter I => right G (Cayley.value s a) x
  map_add' x y := by simp only [map_add,avg_add]
  map_smul' c x := by simp only [map_smul,avg_smul,RingHom.id_apply]

omit [Nonempty I] in
theorem apply_op (x : EuclideanSpace ℝ G) :
    op s x = avg fun a : Letter I => right G (Cayley.value s a) x := rfl

omit [Nonempty I] in
theorem symmetric : (op s).IsSymmetric := by
  intro x y
  let rev : Equiv.Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  rw [apply_op,apply_op,avg_inner,inner_avg]
  refine Fintype.expect_equiv (Equiv.prodCongr (Equiv.refl I) rev) _ _ ?_
  rintro ⟨i,b⟩
  rw [Multiplicity.shift]
  cases b <;> simp [Equiv.prodCongr,rev,Cayley.value]

omit [Nonempty I] in
theorem coordinate (f : EuclideanSpace ℝ G) (x : G) :
    op s f x = 𝔼 a : Letter I, f (x * Cayley.value s a) := by
  rw [apply_op,avg,PiLp.smul_apply,smul_eq_mul,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  congr 1
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  rfl

omit [Nonempty I] in
theorem quadratic (f : G → ℝ) :
    ⟪op s (vec f),vec f⟫ = Fintype.card G * form (fun i x => x * s i) f := by
  rw [apply_op,avg_inner,Cayley.mean_prod,form,mul_expect]
  apply expect_congr rfl
  intro i _
  have he (b : Bool) : ⟪right G (Cayley.value s (i,b)) (vec f),vec f⟫ =
      (Fintype.card G:ℝ) * Cayley.pair f (f ∘ fun x => x * s i) := by
    cases b
    · change ⟪right G (s i)⁻¹ (vec f),vec f⟫ = _
      rw [Multiplicity.shift,inv_inv,real_inner_comm,right_pair]
      rfl
    exact right_pair (s i) f
  simp only [he,Fintype.expect_const]

end
end Multiplicity.Adjacency

