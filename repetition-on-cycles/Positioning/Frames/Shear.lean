import Positioning.Frames.Embed

/-! Block transvections. The identity plus an off-diagonal block
has determinant one by Sylvester's determinant identity. -/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M K F : Type*} [CommRing F] [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

def col (F N : Type*) [CommRing F] [DecidableEq N] (b : B) :=
  inc F (fun i : N => (b,i))

theorem col_self (b : B) : (col F N b)ᵀ * col F N b = 1 :=
  inc_self (fun _ _ h => congrArg Prod.snd h)

theorem col_other {b c : B} (h : b ≠ c) : (col F N b)ᵀ * col F N c = 0 :=
  inc_disjoint (fun _ _ e => h (congrArg Prod.fst e))

def step (i j : B) (X : Mat N F) : Mat (B × N) F :=
  col F N i * X * (col F N j)ᵀ

def shear {i j : B} (h : i ≠ j) (X : Mat N F) : SpecialLinearGroup (B × N) F :=
  ⟨1 + step i j X,by
    rw [step,det_one_add_mul_comm,← Matrix.mul_assoc,col_other h.symm,Matrix.zero_mul,
      add_zero,det_one]⟩

theorem shear_sum {i j : B} (h : i ≠ j) (X Y : Mat N F) :
    shear h (X+Y) = shear h X * shear h Y := by
  apply Subtype.ext
  change 1 + step i j (X+Y) = (1 + step i j X)*(1 + step i j Y)
  have he : step i j X * step i j Y = 0 := by
    simp only [step,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (col F N j)ᵀ,col_other h.symm]
    simp
  rw [mul_add,mul_one,add_mul,one_mul,he,add_zero,add_assoc]
  simp only [step,Matrix.mul_add,Matrix.add_mul]

@[simp] theorem shear_zero {i j : B} (h : i ≠ j) : shear h (0 : Mat N F) = 1 := by
  apply Subtype.ext
  change 1 + step i j (0 : Mat N F) = 1
  simp [step]

@[simp] theorem shear_inv {i j : B} (h : i ≠ j) (X : Mat N F) :
    (shear h X)⁻¹ = shear h (-X) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← shear_sum,add_neg_cancel,shear_zero]

def copies (B : Type*) (e : N → M) : B × N → B × M := Prod.map id e

omit [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] in
theorem copies_inj {e : N → M} (h : Function.Injective e) : Function.Injective (copies B e) :=
  fun _ _ he => Prod.ext (congrArg (@Prod.fst B M) he) (h (congrArg (@Prod.snd B M) he))

theorem copies_col (e : N → M) (b : B) :
    inc F (copies B e) * col F N b = col F M b * inc F e := by
  unfold col; rw [inc_comp,inc_comp]; rfl

theorem col_copies (e : N → M) (b : B) :
    (col F M b)ᵀ * inc F (copies B e) = inc F e * (col F N b)ᵀ := by
  have he : inc F e * (col F N b)ᵀ = (col F N b * (inc F e)ᵀ)ᵀ := by
    rw [transpose_mul,transpose_transpose]
  rw [he,col,col,inc_mul]
  ext i j
  obtain ⟨a,k⟩ := j
  by_cases h : a = b <;> simp [inc,Matrix.mul_apply,Matrix.one_apply,copies,h,eq_comm,Ne.symm]
  rw [sum_eq_single_of_mem k (mem_univ _) (fun x _ hx => by simp [hx.symm])]
  simp

theorem shear_copies (e : N → M) {X : Mat N F} {Y : Mat M F}
    (h : Y * inc F e = inc F e * X) {i j : B} (hij : i ≠ j) :
    (shear hij Y).val * inc F (copies B e) =
      inc F (copies B e) * (shear hij X).val := by
  change (1 + step i j Y) * inc F (copies B e) =
    inc F (copies B e) * (1 + step i j X)
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one]
  simp only [step,Matrix.mul_assoc,col_copies,← Matrix.mul_assoc Y,h]
  rw [← Matrix.mul_assoc (inc F (copies B e)),copies_col]
  simp only [Matrix.mul_assoc]

end
end Multiplicity.Frames

