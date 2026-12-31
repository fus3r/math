import Positioning.Frames.Twist
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Tensor the base matrices with permutations on a finite auxiliary
space. Even block count ensures the determinant is unchanged. -/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M F : Type} [CommRing F] [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

variable {D : Type} [Fintype D] [DecidableEq D]

def along (N : Type) (d : D) (i : N) := (i,d)

theorem perm_power (F : Type) [CommRing F] (σ : Equiv.Perm D) {n : ℕ} (h : Even n) :
    (inc F σ).det ^ n = 1 := by
  obtain ⟨k,hk⟩ := h
  have he := congrArg Matrix.det (inc_self (F := F) σ.injective)
  rw [det_mul,det_transpose,det_one] at he
  rw [hk,← two_mul,pow_mul,sq,he,one_pow]

def tensor (hb : Even (Fintype.card B)) (g : SpecialLinearGroup (B × N) F)
    (σ : Equiv.Perm D) : SpecialLinearGroup (B × N × D) F :=
  ⟨reindex (Equiv.prodAssoc B N D) (Equiv.prodAssoc B N D)
    (kroneckerMap (· * ·) g.val (inc F σ)),by
    rw [det_reindex_self,det_kronecker,g.property,one_pow,one_mul,Fintype.card_prod,
      perm_power _ σ (hb.mul_right _)]⟩

theorem tensor_act (hb : Even (Fintype.card B)) (g : SpecialLinearGroup (B × N) F)
    (σ : Equiv.Perm D) (d : D) :
    (tensor hb g σ).val * inc F (copies B (along N d)) =
      inc F (copies B (along N (σ d))) * g.val := by
  rw [mul_inc]
  ext ⟨b,i,y⟩ j
  simp only [tensor,reindex_apply,submatrix_apply,Equiv.prodAssoc_symm_apply,id_eq,
    copies,along,Prod.map_apply,kroneckerMap_apply,inc_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,Prod.mk.injEq]
  by_cases h : y = σ d
  · simp [along,h,ite_and]
  · simp [along,h]

theorem ring_act (X : Mat N F) (d : D) :
    blockDiagonal (fun _ : D => X) * inc F (along N d) = inc F (along N d) * X := by
  rw [mul_inc]
  ext ⟨i,y⟩ j
  simp only [blockDiagonal_apply,submatrix_apply,id_eq,inc_apply,Matrix.mul_apply,along,
    Prod.mk.injEq]
  by_cases h : y = d
  · simp [h]
  · simp [h]

def tensorBase (hb : Even (Fintype.card B)) (P : Base A B N F)
    (ρ : FreeGroup A →* Equiv.Perm D) : Base A B (N × D) F :=
  (fun a => tensor hb (P.1 a) (ρ (FreeGroup.of a)),
    fun b => blockDiagonal (fun _ : D => P.2 b))

theorem tensor_word (hb : Even (Fintype.card B)) (P : Base A B N F)
    (ρ : FreeGroup A →* Equiv.Perm D) (g : Op A B) (d : D) :
    (act (tensorBase hb P ρ) g).val * inc F (copies B (along N d)) =
      inc F (copies B (along N (ρ (proj g) d))) * (act P g).val :=
  twist (Q := tensorBase hb P ρ) (P := P) ρ (along N) (fun _ _ => tensor_act hb _ _ _)
    (fun _ _ => ring_act _ _) g d

end
end Multiplicity.Frames

