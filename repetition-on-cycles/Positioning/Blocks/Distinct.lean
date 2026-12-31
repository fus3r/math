import Positioning.Blocks.Triangular

/-! A diagonal with distinct nonzero entries has trivial centralizer
inside the unitriangular group. Finiteness then makes its commutator
map onto that group. -/
namespace Multiplicity.Blocks
open Finset Words
open Matrix hiding col
open Frames (col col_other col_self shear)
open scoped Matrix Classical commutatorElement
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

variable {α : Type} [LinearOrder α] {b : N → α} {x y : Mat N F}

def diag (r : N → Fˣ) : UnitMat N F where
  val := diagonal (fun i => (r i).val)
  inv := diagonal (fun i => ((r i)⁻¹).val)
  val_inv := by rw [diagonal_mul_diagonal]; simp
  inv_val := by rw [diagonal_mul_diagonal]; simp

theorem Uni.conjugate {u : UnitMat N F} (hu : Uni b u.val) (r : N → Fˣ) :
    Uni b (diag r * u * (diag r)⁻¹).val := by
  change Uni b (diagonal (fun i => (r i).val) * u.val * diagonal (fun i => ((r i)⁻¹).val))
  constructor
  · intro i j h
    rw [mul_diagonal,diagonal_mul,hu.1 h,mul_zero,zero_mul]
  · intro i
    rw [mul_diagonal,diagonal_mul,hu.2,mul_one,Units.mul_inv]

theorem centralizer {r : N → Fˣ} (hr : Function.Injective r)
    {u : UnitMat N F} (hu : Uni b u.val) (he : diag r * u = u * diag r) : u = 1 := by
  apply Units.ext
  ext i j
  rw [Units.val_one,Matrix.one_apply]
  split
  · subst j; exact hu.2 i
  rename_i h
  have ht := congrArg (fun x : UnitMat N F => x.val i j) he
  change (diagonal (fun i => (r i).val) * u.val) i j =
    (u.val * diagonal (fun i => (r i).val)) i j at ht
  rw [diagonal_mul,mul_diagonal,mul_comm (u.val i j)] at ht
  by_contra hn
  exact h (hr (Units.ext (mul_right_cancel₀ hn ht)))

theorem commute_eq {G : Type} [Group G] {a x y : G} (h : ⁅x,a⁆ = ⁅y,a⁆) :
    a * (x⁻¹*y) = (x⁻¹*y) * a := by
  rw [commutatorElement_def,commutatorElement_def] at h
  have he := mul_right_cancel h
  have ht := congrArg (fun z => x⁻¹ * z * y) he
  simp only [← mul_assoc,inv_mul_cancel,one_mul] at ht
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using ht

theorem Uni.comm [Fintype F] (hx : Uni b x) (hb : Function.Injective b) (hu : IsUnit x)
    (hsize : Fintype.card N < Fintype.card F) :
    ∃ a c : UnitMat N F, x = (⁅a,c⁆).val := by
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card N ≤ Fintype.card Fˣ by rw [Fintype.card_units]; omega)
  let S := {u : UnitMat N F // Uni b u.val}
  let φ : S → S := fun u => ⟨⁅u.val,diag r⁆,by
    rw [commutatorElement_def,mul_assoc u.val, mul_assoc u.val]
    exact u.property.mul ((u.property.inv hb).conjugate r) hb⟩
  have hφ : Function.Injective φ := by
    intro u v he
    have hc : ⁅u.val,diag r⁆ = ⁅v.val,diag r⁆ := congrArg Subtype.val he
    have h1 := centralizer r.injective ((u.property.inv hb).mul v.property hb) (commute_eq hc)
    exact Subtype.ext (inv_mul_eq_one.mp h1)
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hφ ⟨hu.unit,by rw [hu.unit_spec]; exact hx⟩
  exact ⟨a.val,diag r,(congrArg (fun u : S => u.val.val) ha).symm⟩

end
end Multiplicity.Blocks

