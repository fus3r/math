import Positioning.Words.Triple

/-! Rectangular substitutions on the vector and two forms. Both forms
are recorded in full, before symmetrisation. This lets us use uniform
entries as independent parameters in the sampling argument. -/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {N M K F : Type*} [CommRing F] [Fintype M] [Fintype N]

def push (V : Matrix M N F) : Triple N F →ₗ[F] Triple M F where
  toFun x := (V *ᵥ x.1,V * x.2.1 * Vᵀ,V * x.2.2 * Vᵀ)
  map_add' x y := by simp [mulVec_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' c x := by simp [mulVec_smul]

omit [Fintype M] in
theorem push_zero (x : Triple N F) : push (0 : Matrix M N F) x = 0 := by
  change _ = (0,0,0)
  simp [push]

theorem push_one [DecidableEq N] (x : Triple N F) : push (1 : Mat N F) x = x := by
  simp [push]

theorem push_mul (U : Matrix K M F) (V : Matrix M N F) (x : Triple N F) :
    push U (push V x) = push (U*V) x := by
  simp [push,mulVec_mulVec,transpose_mul,Matrix.mul_assoc]

def sym (F N : Type*) [CommRing F] : Triple N F →ₗ[F] Triple N F where
  toFun x := (x.1,x.2.1+x.2.1ᵀ,x.2.2+x.2.2ᵀ)
  map_add' x y := by simp [add_add_add_comm]
  map_smul' c x := by simp [smul_add]

omit [Fintype N] in
theorem sym_apply (x : Triple N F) :
    sym F N x = (x.1,x.2.1+x.2.1ᵀ,x.2.2+x.2.2ᵀ) := rfl

omit [Fintype M] in
theorem push_sym (V : Matrix M N F) (x : Triple N F) :
    push V (sym F N x) = sym F M (push V x) := by
  simp [push,sym_apply,transpose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]

abbrev Coord (C : Type*) := C ⊕ (Bool × C × C)

def encode (x : Triple N F) : Coord N → F
  | .inl i => x.1 i
  | .inr (false,i,j) => x.2.1 i j
  | .inr (true,i,j) => x.2.2 i j

def decode (F N : Type*) [CommRing F] : (Coord N → F) →ₗ[F] Triple N F where
  toFun y := (fun i => y (.inl i),Matrix.of (fun i j => y (.inr (false,i,j))),
    Matrix.of (fun i j => y (.inr (true,i,j))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype N] in
@[simp] theorem decode_encode (x : Triple N F) : decode F N (encode x) = x := rfl

def extract (F : Type*) [CommRing F] (i : Coord N) : Triple N F →ₗ[F] F where
  toFun x := encode x i
  map_add' _ _ := by rcases i with c|⟨_|_,c,d⟩ <;> rfl
  map_smul' _ _ := by rcases i with c|⟨_|_,c,d⟩ <;> rfl

omit [Fintype N] in
theorem encode_add (x y : Triple N F) : encode (x+y) = encode x + encode y :=
  funext fun i => map_add (extract F i) x y

omit [Fintype N] in
theorem encode_smul (c : F) (x : Triple N F) : encode (c • x) = c • encode x :=
  funext fun i => map_smul (extract F i) c x

end
end Multiplicity.Frames

