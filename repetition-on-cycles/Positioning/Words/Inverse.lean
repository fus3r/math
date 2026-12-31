import Positioning.Words.Record

/-!
A reciprocal computed degree by degree. Existence of the inverse
does not require a finite alphabet or any assumption on characteristic.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

def approx (f : Raw A F) : ℕ → Raw A F
  | 0 => delta
  | n+1 => fun w => match w with
    | [] => 1
    | x::t => -conv (front x f) (approx f n) t

theorem approx_stable (f : Raw A F) {w : List A} {a b : ℕ}
    (ha : w.length ≤ a) (hb : w.length ≤ b) : approx f a w = approx f b w := by
  induction a generalizing b w with
  | zero =>
    have : w = [] := by simpa using ha
    subst w; cases b <;> rfl
  | succ a ih =>
    cases w with
    | nil => cases b <;> rfl
    | cons x w =>
      cases b with
      | zero => simp at hb
      | succ b =>
        rw [approx,approx]
        simp only [length_cons] at ha hb
        exact congrArg Neg.neg (conv_congr (fun _ _ => rfl)
          (fun v hv => ih (hv.length_le.trans (Nat.le_of_succ_le_succ ha))
            (hv.length_le.trans (Nat.le_of_succ_le_succ hb))))

def recip (f : Raw A F) : Raw A F := fun w => approx f w.length w

theorem conv_recip (f : Raw A F) (h : f [] = 1) : conv f (recip f) = delta := by
  funext w
  cases w with
  | nil => rw [conv_nil,h,one_mul]; rfl
  | cons x w =>
    have he : recip f (x::w) = -conv (front x f) (recip f) w :=
      congrArg Neg.neg (conv_congr (fun _ _ => rfl)
        (fun v hv => approx_stable f hv.length_le le_rfl))
    rw [conv_cons,h,he,one_mul,neg_add_cancel,delta]

namespace Record

def inverse (x : Record m I D F) := cut m (recip x.coeff) (by rfl)

theorem right (x : Record m I D F) : x * x.inverse = 1 := by
  apply eq_of_coeff
  intro w hw
  rw [mul_coeff _ _ hw]
  refine (conv_congr (fun _ _ => rfl) (fun _ hv => cut_eq (hw.infix hv))).trans ?_
  exact congrFun (conv_recip x.coeff x.base) w

instance : Group (Record m I D F) where
  inv := inverse
  inv_mul_cancel x := by
    change x.inverse * x = 1
    calc
      _ = x.inverse * x * (x.inverse * x.inverse.inverse) := by rw [right,mul_one]
      _ = x.inverse * (x * x.inverse) * x.inverse.inverse := by simp only [mul_assoc]
      _ = 1 := by rw [right,mul_one,right]

end Record

end
end Multiplicity.Words

