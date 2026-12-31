import Positioning.Selection.Population
import Positioning.Cayley.Coset
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Regular matrix coefficients and averaging over two parametrisations
of the same finite subgroup. -/
namespace Multiplicity.Transfer
open Finset Words Models
open Frames (push inc sym)
open scoped BigOperators Classical Matrix RealInnerProductSpace
noncomputable section

variable {N L : Type} [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
  {p m n M : ℕ} [Fact p.Prime]

variable {G D X : Type} [Group G] [Fintype G] [Group D] [Fintype D] [Group X] [Fintype X]

omit [Fintype G] in
theorem same_range (a : X →* G) (b : D →* G) (h : a.range = b.range) (u : G → ℝ) :
    (𝔼 x, u (a x)) = 𝔼 y, u (b y) := by
  have he (y) : (𝔼 x, u (a x * b y)) = 𝔼 x, u (a x) := by
    obtain ⟨z,hz⟩ := MonoidHom.mem_range.mp
      (show b y ∈ a.range by rw [h]; exact ⟨y,rfl⟩)
    exact Fintype.expect_equiv (Equiv.mulRight z) _ _ fun x => by
      rw [Equiv.coe_mulRight,map_mul,hz]
  have ht (x) : (𝔼 y, u (a x * b y)) = 𝔼 y, u (b y) := by
    obtain ⟨z,hz⟩ := MonoidHom.mem_range.mp
      (show a x ∈ b.range by rw [← h]; exact ⟨x,rfl⟩)
    exact Fintype.expect_equiv (Equiv.mulLeft z) _ _ fun y => by
      rw [Equiv.coe_mulLeft,map_mul,hz]
  simpa only [he,ht,Fintype.expect_const] using
    (expect_comm univ univ fun y x => u (a x * b y))

def right (G : Type) [Group G] [Fintype G] : Rep G (EuclideanSpace ℝ G) where
  toFun g := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulRight g).symm
  map_one' := by
    ext x y
    change x (y*1) = x y
    rw [mul_one]
  map_mul' g h := by
    ext x y
    change x (y*(g*h)) = x (y*g*h)
    rw [mul_assoc]

def vec (f : G → ℝ) : EuclideanSpace ℝ G := WithLp.toLp 2 f

theorem norm_sq (f : G → ℝ) : ‖vec f‖^2 = Fintype.card G * Cayley.pair f f := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Cayley.pair,
    Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity)]
  exact sum_congr rfl fun i _ => Real.inner_apply _ _

theorem right_pair (g : G) (f : G → ℝ) :
    ⟪right G g (vec f),vec f⟫ = Fintype.card G * 𝔼 x, f x * f (x*g) := by
  rw [real_inner_comm,PiLp.inner_apply,Fintype.expect_eq_sum_div_card,
    mul_div_cancel₀ _ (by positivity)]
  exact sum_congr rfl fun i _ => Real.inner_apply _ _

def difference (s : G) (b : D →* G) (f : G → ℝ) :=
  𝔼 x, f x * (f (x*s) - 𝔼 y, f (x*b y*s))

theorem coefficient (φ : X →* G) (A : Subgroup X) (s : X) (b : D →* G)
    (h : (φ.comp A.subtype).range = b.range)
    (hs : s ∈ Subgroup.normalizer (A : Set X)) (f : G → ℝ) :
    let π := (right G).comp φ
    ⟪π s (Selection.center π A (vec f)),vec f⟫ =
      Fintype.card G * difference (φ s) b f := by
  intro π
  rw [Selection.center,map_sub,← proj_commute _ _ _ hs,inner_sub_left,project,
    LocalMix.proj,avg_inner]
  simp only [← Multiplicity.action,π,MonoidHom.comp_apply,right_pair]
  have hr := same_range _ _ h (fun u => Fintype.card G * 𝔼 x, f x * f (x*(u * φ s)))
  simp only [MonoidHom.comp_apply,Subgroup.coe_subtype] at hr
  rw [hr]
  simp only [difference,mul_sub,mul_expect,expect_sub_distrib,mul_assoc]
  rw [expect_comm (s := (univ : Finset D))]

end
end Multiplicity.Transfer

