import Positioning.Words.Triple
import Mathlib.LinearAlgebra.Vandermonde

/-!
Projective freeness from a cyclic vector. Only the two determinant
tests are needed. Distinct eigenvalues can be imposed as a further
restriction on the alphabet without changing the proof.
-/
namespace Multiplicity.Words
open Matrix
open scoped Matrix
noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

def krylov (A : Mat (Fin n) F) (v : Fin n → F) : Mat (Fin n) F :=
  Matrix.of fun i j => ((A ^ (j:ℕ)) *ᵥ v) i

theorem scalar_of_cyclic {A g : Mat (Fin n) F} {v : Fin n → F} {c : F}
    (hk : IsUnit (krylov A v).det) (h : Commute g A) (hv : g *ᵥ v = c • v) :
    g = c • 1 := by
  apply right_cancel hk
  rw [Matrix.smul_mul,one_mul]
  ext i j
  change (g *ᵥ ((A^(j:ℕ)) *ᵥ v)) i = (c • ((A^(j:ℕ)) *ᵥ v)) i
  rw [mulVec_mulVec,(h.pow_right (j:ℕ)).eq,← mulVec_mulVec,hv,mulVec_smul]

theorem diagonal_cyclic {d : Fin n → F} (h : Function.Injective d) :
    IsUnit (krylov (diagonal d) (fun _ => 1)).det := by
  have he : krylov (diagonal d) (fun _ => 1) = vandermonde d := by
    ext i j
    simp [krylov,diagonal_pow,mulVec_diagonal,vandermonde_apply]
  rw [he]
  exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr h)

structure Admissible (x : Triple (Fin n) F) : Prop where
  symmQ : x.2.1.IsSymm
  symmR : x.2.2.IsSymm
  unitQ : IsUnit x.2.1.det
  cyclic : IsUnit (krylov (x.2.2 * x.2.1⁻¹) x.1).det

theorem example_input {d : Fin n → F} (h : Function.Injective d) :
    Admissible ((fun _ => 1),1,diagonal d) :=
  ⟨isSymm_one,isSymm_diagonal _,by simp,by simpa using diagonal_cyclic h⟩

variable [NeZero n] {x : Triple (Fin n) F}

theorem Admissible.Q_ne (h : Admissible x) : x.2.1 ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr h.unitQ).ne_zero

theorem Admissible.stabilizer (h : Admissible x) (g : CoreGroup (Fin n) F)
    (c : F) (he : tripleAction (Fin n) F g x = c • x) : g = 1 := by
  have hv : g.val *ᵥ x.1 = c • x.1 := congrArg Prod.fst he
  have hq : g.val * x.2.1 * g.valᵀ = c • x.2.1 := congrArg (fun z => z.2.1) he
  have hr : g.val * x.2.2 * g.valᵀ = c • x.2.2 := congrArg (fun z => z.2.2) he
  have hg : IsUnit g.val.det := g.property.symm ▸ isUnit_one
  have hs := scalar_of_cyclic h.cyclic (centralizer h.unitQ hg hq hr) hv
  have hc : c ≠ 0 := by
    intro hz
    exact ((Matrix.isUnit_iff_isUnit_det _).mpr hg).ne_zero (by rw [hs,hz,zero_smul])
  rw [hs,transpose_smul,transpose_one,Matrix.smul_mul,one_mul,Matrix.mul_smul,mul_one,
    smul_smul] at hq
  have hh : c*c = c := (smul_left_inj h.Q_ne).mp hq
  have hc' : c = 1 := mul_left_cancel₀ hc (hh.trans (mul_one c).symm)
  exact Subtype.ext (hs.trans (by rw [hc',one_smul]; rfl))

theorem Admissible.free (h : Admissible x) :
    FreeLine (dualPerm (tripleAction (Fin n) F)) (coordinates F x) := by
  refine linear_free _ ?_ h.stabilizer
  exact fun hh => h.Q_ne (congrArg (fun z : Triple (Fin n) F => z.2.1) hh)

end
end Multiplicity.Words

