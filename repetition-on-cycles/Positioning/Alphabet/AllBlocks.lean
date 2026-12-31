import Positioning.Words.Deduction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RepresentationTheory.Basic

/-!
The comparison in the paper and the regular quadratic bound.

For each fixed finite semidirect product, real scalar functions on the
group test the inequality for every finite-dimensional complex unitary
representation of the private factor. The two sides use the same constant.
All subgroup averages in the projected term act at the new core coordinate.
-/
namespace MultiplicityAudit.AllBlocks
open Finset Cayley SemidirectProduct
open scoped BigOperators InnerProductSpace ComplexConjugate
noncomputable section

variable {N K I : Type} [Group N] [Group K] [Fintype K] [Fintype N] [Fintype I]
  {α : K →* MulAut N} (s : I → N ⋊[α] K) (H : I → Subgroup N)
  [∀ i, Fintype (H i)]

/-- Correlation kernel of real scalar functions on the semidirect product. -/
def scalar (f : N ⋊[α] K → ℝ) (g h : K) (z : N) : ℝ :=
  𝔼 x, f ⟨x,g⟩ * f ⟨x*z,h⟩

/-- The true right step minus the invariant projection at the same core shift. -/
def test (c : K → K → N → ℝ) :=
  𝔼 i, 𝔼 g, (c g (g*(s i).right) (α g (s i).left) -
    𝔼 d : H i, c g (g*(s i).right) d)

def energy (c : K → K → N → ℝ) := 𝔼 g, c g g 1

variable [Fintype (N ⋊[α] K)]

theorem prod_avg (f : N ⋊[α] K → ℝ) :
    (𝔼 z, f z) = 𝔼 g, 𝔼 x, f ⟨x,g⟩ := by
  apply Eq.trans (Fintype.expect_equiv equivProd f (fun w => f ⟨w.1,w.2⟩) (fun _ => rfl))
  rw [← univ_product_univ,expect_product,expect_comm]

theorem scalar_energy (f : N ⋊[α] K → ℝ) :
    energy (scalar f) = pair f f := by
  unfold energy scalar pair
  rw [prod_avg]
  simp only [mul_one]

omit [Fintype K] [Fintype N] [Fintype I] [Fintype (N ⋊[α] K)] in
/-- At fixed g the resampling term averages over precisely the original subgroup. -/
theorem resample_at (ha : ∀ i, (s i).left ∈ H i)
    (hs : ∀ i g x, α g x ∈ H i ↔ x ∈ H i)
    (f : N ⋊[α] K → ℝ) (i : I) (x : N) (g : K) :
    (𝔼 d : H i, f (mk x g * inc α (H i) d * s i)) =
      𝔼 d : H i, f ⟨x*d,g*(s i).right⟩ := by
  let e : H i ≃ H i := Equiv.subtypeEquiv (α g).toEquiv fun z => (hs i g z).symm
  refine Fintype.expect_equiv ((Equiv.mulRight (⟨(s i).left,ha i⟩ : H i)).trans e) _ _ fun d => ?_
  rw [mul_assoc,private_step (ha i),← mul_assoc]
  change f ⟨x * α g ((d : N)*(s i).left) * α (g*1) 1,g*1*(s i).right⟩ = _
  rw [map_one,mul_one,mul_one]
  rfl

theorem scalar_test (ha : ∀ i, (s i).left ∈ H i)
    (hs : ∀ i g x, α g x ∈ H i ↔ x ∈ H i) (f : N ⋊[α] K → ℝ) :
    test s H (scalar f) =
      defect s (D := fun i => H i) (fun i => inc α (H i)) f := by
  unfold test scalar defect
  refine expect_congr rfl fun i _ => ?_
  rw [prod_avg]
  refine expect_congr rfl fun g _ => ?_
  rw [expect_comm (f := fun (d : H i) (x : N) => f ⟨x,g⟩ * f ⟨x*d,g*(s i).right⟩)]
  simp only [resample_at s H ha hs,mul_sub,mul_expect,expect_sub_distrib]
  rfl

section Test
omit [Fintype N] [Fintype (N ⋊[α] K)]
variable {J : Type} [Fintype J] (c d : K → K → N → ℝ)

def Controls (δ : ℝ) (c : K → K → N → ℝ) : Prop :=
  |test s H c| ≤ δ * energy c

variable {s H c d} {δ : ℝ}

theorem Controls.add (hc : Controls s H δ c) (hd : Controls s H δ d) :
    Controls s H δ (c+d) := by
  unfold Controls test energy at *
  simp only [Pi.add_apply,expect_add_distrib,add_sub_add_comm,mul_add]
  exact (abs_add_le _ _).trans (add_le_add hc hd)

theorem Controls.sum (a : J → K → K → N → ℝ) (ha : ∀ j, Controls s H δ (a j)) :
    Controls s H δ (fun g h x => ∑ j, a j g h x) := by
  unfold Controls test energy at *
  simp only [expect_sum_comm,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ha i)

theorem Controls.descent {t : ℝ} (ht : 0 < t)
    (hc : Controls s H δ (fun g h x => t * c g h x)) :
    Controls s H δ c := by
  unfold Controls test energy at *
  simp only [← mul_expect,← mul_sub,abs_mul,abs_of_pos ht] at hc
  rw [mul_left_comm δ] at hc
  exact (mul_le_mul_iff_right₀ ht).mp hc

end Test

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (π : Representation ℂ N E) (v : K → E)

def Unitary : Prop := ∀ a x y, ⟪π a x,π a y⟫_ℂ = ⟪x,y⟫_ℂ

def kernel (g h : K) (z : N) : ℝ := (⟪v g,π z (v h)⟫_ℂ).re

omit [Group K] [Fintype N] in
theorem kernel_energy : energy (kernel π v) = 𝔼 g, ‖v g‖^2 := by
  refine expect_congr rfl fun g _ => ?_
  unfold kernel
  rw [map_one]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (v g)

section Parseval
variable {J : Type} [Fintype J] (e : OrthonormalBasis J ℂ E)

def coord (j : J) (w : N ⋊[α] K) : ℂ := ⟪e j,π w.left (v w.right)⟫_ℂ

omit [Fintype K] [Fintype (N ⋊[α] K)] in
theorem coordinates_sum (hu : Unitary π) (g h : K) (z : N) :
    (∑ j, (scalar (fun w : N ⋊[α] K => (coord π v e j w).re) +
             scalar (fun w : N ⋊[α] K => (coord π v e j w).im)) g h z) = kernel π v g h z := by
  simp only [Pi.add_apply,scalar,← expect_add_distrib,← expect_sum_comm]
  refine Eq.trans ?_ (Fintype.expect_const (ι := N) (kernel π v g h z))
  refine expect_congr rfl fun x _ => ?_
  have eq := congrArg Complex.re (e.sum_inner_mul_inner (π x (v g)) (π (x*z) (v h)))
  rw [map_mul] at eq
  change _ = (⟪π x (v g), π x (π z (v h))⟫_ℂ).re at eq
  rw [hu x] at eq
  refine Eq.trans ?_ eq
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  change (⟪e j,π x (v g)⟫_ℂ).re * (⟪e j,π (x*z) (v h)⟫_ℂ).re +
    (⟪e j,π x (v g)⟫_ℂ).im * (⟪e j,π (x*z) (v h)⟫_ℂ).im = _
  rw [← inner_conj_symm (π x (v g)) (e j)]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,map_mul,Module.End.mul_apply,
    neg_mul,sub_neg_eq_add]

end Parseval

/-- Operator norm test on the Hermitian part, written as a real quadratic form. -/
def EveryBlock (δ : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (π : Representation ℂ N E), Unitary π → ∀ v : K → E,
      |test s H (kernel π v)| ≤ δ * 𝔼 g, ‖v g‖^2

theorem every_of_regular (ha : ∀ i, (s i).left ∈ H i)
    (hs : ∀ i g x, α g x ∈ H i ↔ x ∈ H i) {δ : ℝ}
    (hr : RegularBound s (D := fun i => H i) (fun i => inc α (H i)) δ) :
    EveryBlock s H δ := by
  intro E _ _ _ π hu v
  let e := stdOrthonormalBasis ℂ E
  have hh (f : N ⋊[α] K → ℝ) : Controls s H δ (scalar f) := by
    unfold Controls
    rw [scalar_test s H ha hs,scalar_energy]
    exact hr f
  rw [← kernel_energy π v]
  change Controls s H δ (kernel π v)
  have he : kernel π v = fun g h z => ∑ j,
      (scalar (fun w : N ⋊[α] K => (coord π v e j w).re) +
       scalar (fun w : N ⋊[α] K => (coord π v e j w).im)) g h z :=
    funext fun g => funext fun h => funext fun z => (coordinates_sum π v e hu g h z).symm
  rw [he]
  exact Controls.sum (fun j =>
    scalar (fun w : N ⋊[α] K => (coord π v e j w).re) +
    scalar (fun w : N ⋊[α] K => (coord π v e j w).im)) (fun _ => (hh _).add (hh _))

def translation (N : Type) [Group N] [Fintype N] : Representation ℂ N (EuclideanSpace ℂ N) where
  toFun a := {
    toFun f := WithLp.toLp 2 fun x => f (x*a)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by
    refine LinearMap.ext fun f => PiLp.ext fun x => ?_
    change f (x*1) = f x
    rw [mul_one]
  map_mul' a b := by
    refine LinearMap.ext fun f => PiLp.ext fun x => ?_
    change f (x*(a*b)) = f (x*a*b)
    rw [mul_assoc]

theorem translation_unitary : Unitary (translation N) := by
  intro a f h
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Fintype.sum_equiv (Equiv.mulRight a) _ _ fun _ => rfl

def bundle (f : N ⋊[α] K → ℝ) (g : K) : EuclideanSpace ℂ N :=
  WithLp.toLp 2 fun x => (f ⟨x,g⟩ : ℂ)

omit [Fintype K] [Fintype (N ⋊[α] K)] in
theorem bundle_kernel (f : N ⋊[α] K → ℝ) :
    kernel (translation N) (bundle f) =
      fun g h z => (Fintype.card N : ℝ) * scalar f g h z := by
  funext g h z
  rw [kernel,PiLp.inner_apply,Complex.re_sum,scalar,Fintype.expect_eq_sum_div_card,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  refine sum_congr rfl fun x _ => ?_
  change (⟪(f ⟨x,g⟩ : ℂ),(f ⟨x*z,h⟩ : ℂ)⟫_ℂ).re = _
  rw [RCLike.inner_apply',Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]

theorem regular_iff_every (ha : ∀ i, (s i).left ∈ H i)
    (hs : ∀ i g x, α g x ∈ H i ↔ x ∈ H i) (δ : ℝ) :
    RegularBound s (D := fun i => H i) (fun i => inc α (H i)) δ ↔ EveryBlock s H δ := by
  refine ⟨every_of_regular s H ha hs,?_⟩
  intro h f
  have hh := h _ (translation N) translation_unitary (bundle f)
  rw [← kernel_energy (translation N) (bundle f)] at hh
  change Controls s H δ (kernel (translation N) (bundle f)) at hh
  rw [bundle_kernel] at hh
  rw [← scalar_test s H ha hs,← scalar_energy f]
  exact hh.descent (Nat.cast_pos.mpr Fintype.card_pos)

open Multiplicity.Words.Construction

theorem bound_iff_every (M n p : ℕ) [Fact p.Prime] (δ : ℝ) :
    Bound M n p δ ↔ EveryBlock (generator M n p) (Multiplicity.Words.Construction.H M n p) δ :=
  regular_iff_every _ _ (left_mem M n p) (private_iff M n p) δ

/-- The order of quantifiers in the paper. Both thresholds may depend on δ,
and the lower bound on primes may additionally depend on the chosen rank. -/
def UniformComparison (M : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, 6 ∣ n → ∃ P : ℕ,
    ∀ p ≥ P, ∀ [Fact p.Prime],
      EveryBlock (generator M n p) (Multiplicity.Words.Construction.H M n p) δ

theorem vanishing_iff_every (M : ℕ) :
    Vanishing M ↔
      ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 0 < n ∧ 6 ∣ n ∧ ∃ P : ℕ,
        ∀ p ≥ P, ∀ [Fact p.Prime],
          EveryBlock (generator M n p) (Multiplicity.Words.Construction.H M n p) δ := by
  simp only [Vanishing,bound_iff_every]

theorem vanishing_of_uniform {M : ℕ} (h : UniformComparison M) : Vanishing M := by
  apply (vanishing_iff_every M).mpr
  intro δ hδ
  obtain ⟨n₀,h₀⟩ := h δ hδ
  let n := 6*(n₀+1)
  have hn : n₀ ≤ n := by unfold n; omega
  have hd : 6 ∣ n := dvd_mul_right _ _
  exact ⟨n,by unfold n; omega,hd,h₀ n hn hd⟩

end
end MultiplicityAudit.AllBlocks
