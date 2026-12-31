import Positioning.Words.Inverse
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.Pi

/-! Finiteness of the actual group and the same bound on a local alphabet. -/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

theorem finite_words (m : ℕ) (I D : Type*) [Finite I] [Finite D] :
    {w : Text I D | Allowed m w}.Finite := by
  let _ := Fintype.ofFinite I
  exact (finite_length_lt (I × D) ((m+1)^Fintype.card I)).subset
    fun w hw => by simpa using Allowed.bound hw Finset.univ (fun _ _ => Finset.mem_univ _)

instance [Finite I] [Finite D] [Finite F] : Finite (Record m I D F) := by
  let _ : Finite {w : Text I D // Allowed m w} := finite_words m I D
  exact Finite.of_injective
    (fun x : Record m I D F => fun w : {w : Text I D // Allowed m w} => x.coeff w.val)
    (fun _ _ he => Record.eq_of_coeff fun w hw => congrFun he ⟨w, hw⟩)

theorem local_length {s : Finset I} {w : Text I D} {a : ℕ} (h : Allowed m w)
    (hs : Over s w) (hc : s.card ≤ a) : w.length < (m+1)^a :=
  (h.bound s hs).trans_le (Nat.pow_le_pow_right (by omega) hc)

end
end Multiplicity.Words

