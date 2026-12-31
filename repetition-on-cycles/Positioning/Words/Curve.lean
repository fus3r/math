import Positioning.Words.Triangular
import Positioning.Differences.Degree

/-!
A polynomial family of private words is filtered by the amount by
which its coordinate degrees beat the allowance d times length.
-/
namespace Multiplicity.Words
open List
open scoped Classical
noncomputable section

variable {F I D : Type*} [Field F] {m : ℕ} {w : Text I D}
open Differences
variable {W : Type*} [AddCommMonoid W] {d r : ℕ} {u v : W → Record m I D F}

def Order (d r : ℕ) (u : W → Record m I D F) (w : Text I D) : Prop :=
  Vanish (d*w.length+1-r) (fun x => (u x).coeff w)

def Curve (d r : ℕ) (u : W → Record m I D F) : Prop :=
  ∀ w, 0 < w.length → Order d r u w

theorem Order.zero (h : ∀ x, (u x).coeff w = 0) : Order d r u w := by
  unfold Order
  simp only [h]; exact vanish_zero _

theorem Order.beyond (h : Order d r u w) (hr : d*w.length < r) (x : W) :
    (u x).coeff w = 0 := by
  unfold Order at h
  rw [Nat.sub_eq_zero_of_le hr] at h
  exact h x

theorem Order.relax (h : Order d r u w) : Order d 0 u w :=
  Vanish.mono h (Nat.sub_le _ _)

theorem Order.lower (hu : ∀ v : Text I D, 0 < v.length → v.length < w.length → Order d 0 u v)
    (hv : ∀ z : Text I D, 0 < z.length → z.length < w.length → Order d r v z) :
    Vanish (d*w.length+1-r) (fun x => Record.lower (u x) (v x) w) := by
  apply Vanish.sum (cuts w) (fun k x => (u x).coeff (w.take k) * (v x).coeff (w.drop k))
  intro k hk
  obtain ⟨h₁,h₂,h₃,h₄,he⟩ := cut_lengths hk
  have ha := hu _ h₁ h₂
  have hb := hv _ h₃ h₄
  by_cases hh : d*(w.drop k).length < r
  · simp only [hb.beyond hh,mul_zero]
    exact vanish_zero _
  have ht := congrArg (d * ·) he
  rw [Nat.mul_add] at ht
  exact (Vanish.product ha hb).mono (by omega)

theorem Curve.mul (hu : Curve d 0 u) (hv : Curve d 0 v) :
    Curve d 0 (fun x => u x * v x) := by
  intro w hn
  by_cases hw : Allowed m w
  · unfold Order
    simp only [Record.triangular _ _ hw hn]
    exact (Vanish.add (hu w hn) (hv w hn)).add
      (Order.lower (fun a h _ => hu a h) (fun a h _ => hv a h))
  · exact Order.zero fun _ => Record.zero _ _ hw

theorem Curve.one : Curve d 0 (fun _ : W => (1 : Record m I D F)) :=
  fun _ hn => Order.zero fun _ => Record.unit_coeff hn

theorem Curve.relax (hu : Curve d r u) : Curve d 0 u := fun w h => (hu w h).relax

theorem Curve.inv (hu : Curve d 0 u) : Curve d 0 (fun x => (u x)⁻¹) := by
  intro w hn
  induction w using (measure (fun w : Text I D => w.length)).wf.induction with
  | h w ih =>
    by_cases hw : Allowed m w
    · have he (x : W) : ((u x)⁻¹).coeff w = (0 - (u x).coeff w) - Record.lower (u x) (u x)⁻¹ w := by
        have ha := Record.triangular (u x) (u x)⁻¹ hw hn
        rw [mul_inv_cancel,Record.unit_coeff hn] at ha
        rw [ha]; ring
      unfold Order
      simp only [he]
      exact ((vanish_zero _).sub (hu _ hn)).sub (Order.lower
        (fun a h _ => hu a h) (fun a h hh => ih a hh h))
    · exact Order.zero fun _ => Record.zero _ _ hw

end
end Multiplicity.Words
