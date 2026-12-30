import Positioning.FixedCayley.Poisson
import Mathlib.Tactic.NoncommRing

/-! Algebraic identities for continuation of the Schur correction.
All the identities hold in noncommutative rings. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

section Algebra
variable {A : Type} [Ring A] {T U S V W Q R L : A}

theorem resolvent_change (ha : T = S + T*Q*S) (hb : U = V + V*Q*U) :
    U - T = (1+T*Q)*(V-S)*(1+Q*U) := by
  have he : (1+T*Q)*S = T := by rw [add_mul,one_mul,← ha]
  have hf : V*(1+Q*U) = U := by rw [mul_add,mul_one,← mul_assoc,← hb]
  rw [mul_sub,he,sub_mul,mul_assoc,hf,add_mul,mul_add,one_mul,mul_one,mul_assoc,
    add_sub_add_right_eq_sub]

theorem change_left (ht : T = W+T*R*W) (hs : S = W+L*W*S) (hc : L*W = W*L) :
    T = S + T*(R-L)*S := by
  rw [hc] at hs
  calc T = T + T*L*S - T*L*S := by abel
       _ = (W + W*L*S) + T*R*(W + W*L*S) - T*L*S := by
           rw [show W + W*L*S + T*R*(W + W*L*S) = (W+T*R*W)+(W+T*R*W)*L*S by noncomm_ring,
             ← ht]
       _ = _ := by rw [← hs]; noncomm_ring

theorem change_right (ht : T = W+W*R*T) (hs : S = W+S*L*W) :
    T = S + S*(R-L)*T := by
  calc T = T + S*L*T - S*L*T := by abel
       _ = (W + S*L*W) + (W + S*L*W)*R*T - S*L*T := by
           rw [show W + S*L*W + (W + S*L*W)*R*T = (W+W*R*T)+S*L*(W+W*R*T) by noncomm_ring,
             ← ht]
       _ = _ := by rw [← hs]; noncomm_ring

theorem feedback (ha : T = S + T*Q*S) (hb : U = V + V*Q*U) :
    U = (T + ((V-S) + T*Q*(V-S))) + ((V-S) + T*Q*(V-S))*Q*U := by
  have h := resolvent_change ha hb
  rw [add_mul,one_mul,mul_add,mul_one,← mul_assoc] at h
  exact (sub_eq_iff_eq_add'.mp h).trans (add_assoc _ _ _).symm

end Algebra

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D W : Op E} {g : ℝ}

theorem correction_eq_left (hD : IsUnit D) (h : IsUnit (D-W)) :
    correction D W = W + correction D W * inverse D * W := by
  rw [correction_left h,mul_assoc (W * _),mul_inverse_cancel _ hD,mul_one]
  exact (correction_left h).symm.trans (correction_expand h)

theorem correction_eq_right (hD : IsUnit D) (h : IsUnit (D-W)) :
    correction D W = W + W * inverse D * correction D W := by
  rw [correction_right h,← mul_assoc (W * _),← mul_assoc (W * _),mul_assoc W,
    inverse_mul_cancel _ hD,mul_one]
  exact (correction_right h).symm.trans (correction_expand h)

theorem starter_left (hs : IsUnit (1-g • W)) :
    starter W g = W + starter W g * (g • (1 : Op E)) * W := by
  rw [mul_assoc,smul_mul_assoc,one_mul]
  exact starter_eq' hs

theorem starter_right (hs : IsUnit (1-g • W)) :
    starter W g = W + W * (g • (1 : Op E)) * starter W g := by
  rw [mul_smul_comm,mul_one]
  exact starter_eq hs

theorem correction_start_left (hD : IsUnit D) (h : IsUnit (D-W)) (hs : IsUnit (1-g • W)) :
    correction D W = starter W g + correction D W * (inverse D-g • 1) * starter W g := by
  apply change_left (correction_eq_left hD h)
  · rw [smul_mul_assoc,one_mul]
    exact starter_eq hs
  · rw [smul_mul_assoc,one_mul,mul_smul_comm,mul_one]

theorem correction_start_right (hD : IsUnit D) (h : IsUnit (D-W)) (hs : IsUnit (1-g • W)) :
    correction D W = starter W g + starter W g * (inverse D-g • 1) * correction D W :=
  change_right (correction_eq_right hD h) (starter_left hs)

end
end FixedCayley
