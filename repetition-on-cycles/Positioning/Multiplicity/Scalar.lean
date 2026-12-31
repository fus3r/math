import Positioning.Multiplicity.Affinity
import Positioning.Multiplicity.Product

/-!
Scalar core walks, with original probability mass and both orientations.
-/
namespace Multiplicity
open Finset
open scoped BigOperators
noncomputable section

variable {K I : Type*} [Group K] [Fintype K] [Fintype I] [Nonempty I]

def scalar (s : I → K) (f : K → ℝ) (g : K) := 𝔼 i, f (g * s i)

def Mixing (s : I → K) (ε : ℝ) : Prop :=
  ∀ f : K → ℝ, (𝔼 g, f g) = 0 →
    (𝔼 g, (scalar s f g)^2) ≤ ε^2 * 𝔼 g, (f g)^2

def displacement (s : I → K) {n : ℕ} (p : Path I n) := join (fun i => s (p i))

theorem scalar_mean (s : I → K) (f : K → ℝ) : (𝔼 g, scalar s f g) = 𝔼 g, f g := by
  unfold scalar
  rw [expect_comm]
  have he (i : I) : (𝔼 g, f (g * s i)) = 𝔼 g, f g := Cayley.mean_perm (Equiv.mulRight _) _
  simp only [he, Fintype.expect_const]

omit [Fintype K] [Nonempty I] in
theorem scalar_path (s : I → K) (f : K → ℝ) (n : ℕ) (g : K) :
    (scalar s)^[n] f g = 𝔼 p : Path I n, f (g * displacement s p) := by
  induction n generalizing g with
  | zero => simp [displacement,join]
  | succ n ih =>
    rw [expect_cons,Function.iterate_succ_apply',scalar]
    simp only [ih,displacement,join, Fin.cons_zero, Fin.cons_succ,mul_assoc]

theorem Mixing.power {s : I → K} {ε : ℝ} (h : Mixing s ε) (n : ℕ) :
    Mixing (displacement s (n := n)) (ε^n) := by
  intro f hf
  have hm (t : ℕ) : (𝔼 g, (scalar s)^[t] f g) = 0 := by
    induction t with
    | zero => exact hf
    | succ t ih => rw [Function.iterate_succ_apply',scalar_mean,ih]
  have hu (t : ℕ) : (𝔼 g, ((scalar s)^[t] f g)^2) ≤ (ε^t)^2 * 𝔼 g, f g^2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply',pow_succ' ε t,mul_pow,mul_assoc]
      exact (h _ (hm t)).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
  simpa only [scalar_path,scalar] using hu n

omit [Nonempty I] in
theorem correlation_eq (s : I → K) (f : K → ℝ) :
    correlation s f = 𝔼 g, f g * scalar s f g := by
  simp only [correlation,scalar,mul_expect]

theorem correlation_unif (f : K → ℝ) : correlation id f = (𝔼 g, f g)^2 := by
  have he (g : K) : scalar id f g = 𝔼 u, f u := Cayley.mean_perm (Equiv.mulLeft g) f
  simp only [correlation_eq,he,← expect_mul,sq]

theorem Mixing.correlation_bound {s : I → K} {ε : ℝ} (he : 0 ≤ ε) (h : Mixing s ε) :
    Expands s ε := by
  intro f
  let m := 𝔼 u, f u
  let w := fun u => f u - m
  have hw : (𝔼 u, w u) = 0 := by simp [w,m,expect_sub_distrib]
  have hw' : (𝔼 u, w u ^ 2) ≤ 𝔼 u, f u ^ 2 := by
    have hu : (𝔼 u, w u ^ 2) = (𝔼 u, f u ^ 2) - m^2 := by
      simp only [w,sub_sq,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,
        ← expect_mul,← mul_expect]
      change _ - 2*m*m + m^2 = _
      ring
    exact hu.trans_le (sub_le_self _ (sq_nonneg _))
  have hs : (𝔼 g, f g * scalar s w g) ≤ ε * (𝔼 g, f g ^ 2) := by
    have h0 := expect_nonneg (s := univ) (fun u _ => sq_nonneg (f u))
    apply le_of_sq_le_sq _ (by positivity)
    refine (expect_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have ht := (h w hw).trans (mul_le_mul_of_nonneg_left hw' (sq_nonneg ε))
    exact (mul_le_mul_of_nonneg_left ht h0).trans_eq (by ring)
  have he' (g : K) : scalar s w g = scalar s f g - m := by
    simp [scalar,w,expect_sub_distrib]
  simp only [he',mul_sub,expect_sub_distrib,← expect_mul] at hs
  rw [correlation_unif,correlation_eq]
  unfold m at hs
  linarith

end
end Multiplicity

