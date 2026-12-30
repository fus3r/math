import Positioning.FixedCayley.Multiplicity
import Positioning.FixedCayley.Regular

/-! A positive convolution kernel with zero sum has a small second
moment on the group. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Module
open scoped InnerProductSpace

variable {G : Type} [Group G] [Fintype G] {p : Prime} {k : G → ℂ}

abbrev RegularSpace (G : Type) := EuclideanSpace ℂ G

def convolution (k : G → ℂ) : Op (RegularSpace G) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 fun g => ∑ h, k (g*h⁻¹)*x h
    map_add' := by
      intro x y
      apply PiLp.ext
      intro g
      simp only [PiLp.add_apply,mul_add,sum_add_distrib]
    map_smul' := by
      intro c x
      apply PiLp.ext
      intro g
      simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,
        mul_left_comm _ c,mul_sum] }

theorem convolution_apply (k : G → ℂ) (x : RegularSpace G) (g : G) :
    convolution k x g = ∑ h, k (g*h⁻¹)*x h := rfl

theorem conv_basis (k : G → ℂ) (g h : G) :
    convolution k (EuclideanSpace.basisFun G ℂ h) g = k (g*h⁻¹) := by
  classical
  simp [convolution_apply,EuclideanSpace.basisFun_apply]

theorem conv_form (k : G → ℂ) (g : G) :
    form (convolution k) (EuclideanSpace.basisFun G ℂ g) = (k 1).re := by
  classical
  have he (y : RegularSpace G) :
      ⟪EuclideanSpace.basisFun G ℂ g,y⟫_ℂ = y g := by
    rw [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,map_one,one_mul]
  rw [form,ContinuousLinearMap.reApplyInnerSelf_apply,← inner_conj_symm,he,conv_basis,mul_inv_cancel]
  exact Complex.conj_re _

theorem conv_trace (k : G → ℂ) :
    (tr (convolution k)).re = Fintype.card G * (k 1).re := by
  rw [tr_form _ (EuclideanSpace.basisFun G ℂ)]
  simp only [conv_form,sum_const,card_univ,nsmul_eq_mul]

theorem conv_equivariant (k : G → ℂ) (a : G) (x : RegularSpace G) :
    convolution k (right G a x) = right G a (convolution k x) := by
  apply PiLp.ext
  intro g
  change ∑ h, k (g*h⁻¹)*x (h*a) = ∑ h, k (g*a*h⁻¹)*x h
  refine Fintype.sum_equiv (Equiv.mulRight a) _ _ ?_
  intro h
  simp [mul_inv_rev,← mul_assoc]

theorem conv_kill (hk : ∑ g, k g = 0) (x : RegularSpace G) (hx : ∀ a, right G a x = x) :
    convolution k x = 0 := by
  have he (a : G) : x a = x 1 := by
    have hh : x (1*a) = x 1 := congrArg (fun y : RegularSpace G => y 1) (hx a)
    rwa [one_mul] at hh
  apply PiLp.ext
  intro g
  have hh : ∑ h, k (g*h⁻¹) = 0 :=
    (Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft g)) _ k fun _ => rfl).trans hk
  change ∑ h, k (g*h⁻¹)*x h = 0
  simp_rw [he,← sum_mul,hh,zero_mul]

theorem kernel_second {k : SL p → ℂ} (hp : 4 ≤ (p:ℕ)) (hk : ∑ g, k g = 0)
    (ht : IsSelfAdjoint (convolution k)) (hl : Lower (convolution k) 0) :
    size p * ∑ g, ‖k g‖^2 ≤ 8 * Fintype.card (SL p) * (k 1).re^2 := by
  have hi : InvariantKernel (right (SL p)) (convolution k) :=
    ⟨conv_equivariant k,conv_kill hk⟩
  have he := hi.bound hp ht hl (EuclideanSpace.basisFun _ ℂ 1)
  simp only [EuclideanSpace.norm_sq_eq,conv_basis,inv_one,mul_one,conv_trace,conv_form] at he
  exact he.trans_eq (by ring)

end
end FixedCayley
