import Positioning.LocalMix.Induction
import Positioning.Multiplicity.Hilbert
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Transfer from scalar functions to any finite-dimensional real
orthogonal representation. -/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open scoped RealInnerProductSpace
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype G] [Fintype J] (π : Rep G E)

def regular (G J : Type*) [Group G] : G →* Equiv.Perm (G × J) where
  toFun g := (Equiv.mulLeft g).prodCongr (Equiv.refl J)
  map_one' := by
    apply Equiv.Perm.ext; rintro ⟨g,i⟩
    change ((1:G)*g,i) = _
    rw [one_mul]; rfl
  map_mul' := by
    intro g h
    apply Equiv.Perm.ext; rintro ⟨t,i⟩
    change (g*h*t,i) = (g*(h*t),i)
    rw [mul_assoc]

def embed (e : OrthonormalBasis J ℝ E) (x : E) (z : G × J) : ℂ :=
  ⟪e z.2, π z.1⁻¹ x⟫

theorem coeff_embed (e : OrthonormalBasis J ℝ E) (x : E) (a : G) :
    coeff (regular G J) (embed π e x) a = (Fintype.card G:ℂ) * ⟪x,π a x⟫ := by
  rw [coeff,pair,Fintype.sum_prod_type]
  have hu (g : G) :
      ∑ i, conj (embed π e x (g,i)) * shift (regular G J) a (embed π e x) (g,i) =
      (⟪x,π a x⟫:ℂ) := by
    change ∑ i, conj (↑⟪e i,π g⁻¹ x⟫:ℂ) * ↑⟪e i,π (a⁻¹*g)⁻¹ x⟫ = _
    simp only [Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sum,
      mul_inv_rev,inv_inv,action,real_inner_comm (π g⁻¹ x) (e _)]
    rw [e.sum_inner_mul_inner,(π g⁻¹).inner_map_map]
  simp only [hu,sum_const,card_univ,nsmul_eq_mul]

theorem mass_embed (e : OrthonormalBasis J ℝ E) (x : E) :
    mass (embed π e x) = Fintype.card G * ‖x‖^2 := by
  have he := coeff_embed π e x 1
  rw [coeff,shift_one,pair_self,identity,real_inner_self_eq_norm_sq] at he
  apply Complex.ofReal_injective
  rw [he,Complex.ofReal_mul,Complex.ofReal_natCast]

variable [Fintype I] [Nonempty I] {s : I → G} {ε : ℝ} [FiniteDimensional ℝ E]

theorem quadratic (he : ∀ a : G, a^p = 1) (hs : Bias p s ε)
    {d : ℕ} (h : (⊤ : Subgroup G).lowerCentralSeries (d+1) = ⊥) (v : E) :
    |(𝔼 i, ⟪v,π (s i) v⟫) - (𝔼 g, ⟪v,π g v⟫)| ≤ error p ε d * ‖v‖^2 := by
  let e := stdOrthonormalBasis ℝ E
  have ht := mixing (regular G _) he hs h (embed π e v)
  simp only [coeff_embed,← mul_expect,← mul_sub,← Complex.ofReal_expect,
    ← Complex.ofReal_sub,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    mass_embed] at ht
  rw [mul_left_comm (error p ε d)] at ht
  exact le_of_mul_le_mul_left ht (by positivity)

end
end Multiplicity.LocalMix
