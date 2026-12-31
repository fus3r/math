import Positioning.Words.Curve
import Positioning.LocalMix.Difference

/-!
Group differences lower degree even in nonabelian subgroups. The proof
uses only triangular multiplication in the actual finite word group.
-/
namespace Multiplicity.Words
open List
open scoped Classical
noncomputable section

variable {F I D : Type*} [Field F] {m : ℕ} {w : Text I D}
open Differences
variable {W : Type*} [AddCommMonoid W] {d r : ℕ} {u v : W → Record m I D F}

theorem Order.difference (h : Order d r u w) (a : W) :
    Vanish (d*w.length+1-(r+1)) (fun x => (u (x+a)).coeff w - (u x).coeff w) := by
  by_cases hr : d*w.length < r
  · simp only [h.beyond hr,sub_zero]
    exact vanish_zero _
  unfold Order at h
  rw [show d*w.length+1-r = d*w.length+1-(r+1)+1 by omega] at h
  exact h.step a

def changeBy (a : W) (u : W → Record m I D F) := fun x => (u x)⁻¹ * u (x+a)

theorem Curve.increment (hu : Curve d r u) (a : W) :
    Curve d (r+1) (changeBy a u) := by
  intro w hn
  induction w using (measure (fun w : Text I D => w.length)).wf.induction with
  | h w ih =>
    by_cases hw : Allowed m w
    · have he (x : W) : (changeBy a u x).coeff w = (u (x+a)).coeff w - (u x).coeff w -
          Record.lower (u x) (changeBy a u x) w := by
        have ha := Record.triangular (u x) (changeBy a u x) hw hn
        rw [show u x * changeBy a u x = u (x+a) from mul_inv_cancel_left _ _] at ha
        rw [ha]; ring
      unfold Order
      simp only [he]
      exact ((hu w hn).difference a).sub (Order.lower (fun v h _ => hu.relax v h)
        (fun v h hh => ih v hh h))
    · exact Order.zero fun _ => Record.zero _ _ hw

def Length (H : Subgroup (Record m I D F)) (L : ℕ) :=
  ∀ g ∈ H, ∀ w : Text I D, L < w.length → g.coeff w = 0

variable {H : Subgroup (Record m I D F)} {L : ℕ}

theorem Curve.ends (hH : Length H L) (hu : Curve d r u) (hm : ∀ x, u x ∈ H)
    (hr : d*L < r) (x : W) : u x = 1 := by
  by_contra hn
  obtain ⟨w,_,hw,hg⟩ := Record.witness hn
  apply hg
  by_cases ht : L < w.length
  · exact hH _ (hm x) _ ht
  · exact (hu w (length_pos_iff.mpr hw)).beyond
      ((Nat.mul_le_mul_left d (not_lt.mp ht)).trans_lt hr) x

theorem scalar_order (hH : Length H L) (χ : H → F)
    (hχ : ∀ a b, χ (a*b) = χ a + χ b) (f : W → H)
    (hf : Curve d r (fun x => (f x).val)) {k : ℕ} (hk : d*L < k+r) :
    Vanish k (fun x => χ (f x)) := by
  induction k generalizing f r with
  | zero =>
    intro x
    have hu : f x = 1 := Subtype.ext (hf.ends hH (fun x => (f x).property) (by omega) x)
    have he : χ 1 = 0 := by simpa using hχ 1 1
    exact (congrArg χ hu).trans he
  | succ k ih =>
    intro a
    have he : Differences.delta a (fun x => χ (f x)) =
        fun x => χ ((f x)⁻¹ * f (x+a)) := by
      funext x
      rw [Differences.delta,hχ,LocalMix.additive_inv hχ,sub_eq_add_neg,add_comm]
    rw [he]
    exact ih _ (hf.increment a) (by omega)

theorem scalar_degree (hH : Length H L) (χ : H → F)
    (hχ : ∀ a b, χ (a*b) = χ a + χ b) (f : W → H)
    (hf : Curve d 0 (fun x => (f x).val)) : Degree (d*L) (fun x => χ (f x)) :=
  scalar_order hH χ hχ f hf (by omega)

end
end Multiplicity.Words
