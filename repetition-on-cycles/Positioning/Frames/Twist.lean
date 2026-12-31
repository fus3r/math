import Positioning.Frames.Pattern

/-! A common intertwining identity for direct sums, enlargement
and the tensor product with a permutation representation. -/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M F : Type} [CommRing F] [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

theorem inverse_act {X : SpecialLinearGroup N F} {Y : SpecialLinearGroup M F}
    {U V : Matrix M N F} (h : Y.val * U = V * X.val) :
    (Y⁻¹).val * V = U * (X⁻¹).val := by
  have he : (Y⁻¹).val * Y.val = (1 : Mat M F) := by
    change (Y⁻¹ * Y).val = _
    rw [inv_mul_cancel]; rfl
  have hf : X.val * (X⁻¹).val = (1 : Mat N F) := by
    change (X * X⁻¹).val = _
    rw [mul_inv_cancel]; rfl
  calc
    _ = (Y⁻¹).val * (V * X.val * (X⁻¹).val) := by rw [Matrix.mul_assoc V,hf,Matrix.mul_one]
    _ = _ := by rw [← h,← Matrix.mul_assoc (Y⁻¹).val,← Matrix.mul_assoc,he,Matrix.one_mul]

theorem block_act (e : N → M) {X : Bool → Mat N F} {Y : Bool → Mat M F}
    (h : ∀ a, Y a * inc F e = inc F e * X a) (s : Step B) :
    (block Y s).val * inc F (copies B e) = inc F (copies B e) * (block X s).val := by
  unfold block
  split
  · apply shear_copies
    cases s.2.2 with
    | none => simp [coeff]
    | some a => exact h _
  · simp

theorem twist {D : Type*} (ρ : FreeGroup A →* Equiv.Perm D) (e : D → N → M)
    {P : Base A B N F} {Q : Base A B M F}
    (h : ∀ d a, (Q.1 a).val * inc F (copies B (e d)) =
      inc F (copies B (e (ρ (FreeGroup.of a) d))) * (P.1 a).val)
    (k : ∀ d a, Q.2 a * inc F (e d) = inc F (e d) * P.2 a)
    (g : Op A B) (d : D) : (act Q g).val * inc F (copies B (e d)) =
      inc F (copies B (e (ρ (proj g) d))) * (act P g).val := by
  induction g using FreeGroup.induction_on generalizing d with
  | one => simp
  | of s =>
    cases s with
    | inl a =>
      simp only [act,proj,FreeGroup.lift_apply_of,Sum.elim_inl]
      exact h _ _
    | inr s =>
      simp only [act,proj,FreeGroup.lift_apply_of,Sum.elim_inr,map_one,Equiv.Perm.one_apply]
      exact block_act _ (k d) s
  | inv_of s ih =>
    rw [map_inv,map_inv,map_inv,map_inv]
    have ht := ih ((ρ (proj (FreeGroup.of s)))⁻¹ d)
    rw [← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply] at ht
    exact inverse_act ht
  | mul x y hx hy =>
    simp only [map_mul,SpecialLinearGroup.coe_mul,Equiv.Perm.mul_apply]
    rw [Matrix.mul_assoc,hy,← Matrix.mul_assoc,hx,Matrix.mul_assoc]

def Extends (P : Base A B N F) (Q : Base A B M F) (e : N → M) :=
  (∀ a, (Q.1 a).val * inc F (copies B e) = inc F (copies B e) * (P.1 a).val) ∧
  (∀ a, Q.2 a * inc F e = inc F e * P.2 a)

theorem Extends.act_eq {P : Base A B N F} {Q : Base A B M F} {e : N → M}
    (h : Extends P Q e) (g : Op A B) : (act Q g).val * inc F (copies B e) =
      inc F (copies B e) * (act P g).val :=
  twist (P := P) (Q := Q) (D := Unit) 1 (fun _ => e)
    (fun _ => h.1) (fun _ => h.2) g ()

end
end Multiplicity.Frames

