import Positioning.Words.Rename
import Mathlib.GroupTheory.SemidirectProduct

/-! The diagonal action on letters and the ambient semidirect product. -/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

def move (q : Equiv.Perm D) (X : D → F) : D → F := fun d => X (q⁻¹ d)

omit [Field F] in
@[simp] theorem move_one (X : D → F) : move 1 X = X := by ext; simp [move]
omit [Field F] in
@[simp] theorem move_mul (p q : Equiv.Perm D) (X : D → F) :
    move (p*q) X = move p (move q X) := by ext; simp [move]
@[simp] theorem move_neg (p : Equiv.Perm D) (X : D → F) :
    move p (-X) = -move p X := rfl
@[simp] theorem move_zero (p : Equiv.Perm D) : move p (0 : D → F) = 0 := rfl
theorem move_ne (q : Equiv.Perm D) {X : D → F} (h : X ≠ 0) : move q X ≠ 0 := by
  intro he
  have hh := congrArg (move q⁻¹) he
  exact h (by simpa only [← move_mul,inv_mul_cancel,move_one,move_zero] using hh)

theorem change_letter [DecidableEq I] (p : Equiv.Perm I) (q : Equiv.Perm D)
    (i : I) (X : D → F) :
    change p q (letter m i X) = letter m (p i) (move q X) := by
  apply Record.eq_of_coeff
  intro w hw
  change (letter m i X).coeff (w.map (pair p⁻¹ q⁻¹)) = _
  rw [letter_coeff _ (hw.rename _ _),letter_coeff _ hw]
  have he : put i X ∘ pair p⁻¹ q⁻¹ = put (p i) (move q X) := by
    funext a
    simp [pair,put,move,Equiv.symm_apply_eq]
  simp only [rawExp,tensor,map_map,he,length_map]

variable {K : Type*} [Group K] (π : K →* Equiv.Perm D)

def action (m : ℕ) (I F : Type*) [Field F] : K →* MulAut (Record m I D F) where
  toFun := fun g => change 1 (π g)
  map_one' := by
    apply MulEquiv.ext
    intro x
    change rename 1 (π 1) x = x
    rw [map_one,rename_one]
  map_mul' := by
    intro g h
    apply MulEquiv.ext
    intro x
    change rename 1 (π (g*h)) x = rename 1 (π g) (rename 1 (π h) x)
    rw [rename_comp,one_mul,map_mul]

abbrev Ambient (m : ℕ) (I F : Type*) [Field F] := Record m I D F ⋊[action π m I F] K

variable [DecidableEq I]

theorem act_letter (g : K) (i : I) (X : D → F) :
    action π m I F g (letter m i X) = letter m i (move (π g) X) :=
  change_letter 1 _ _ _

def gens (m : ℕ) (U : I → D → F) (B : I → K) (i : I) : Ambient π m I F :=
  ⟨letter m i (U i),B i⟩

end
end Multiplicity.Words

