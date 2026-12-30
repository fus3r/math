import Positioning.FixedCayley.Words
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! Padding by an extra symbol bounds the number of short words,
including when the alphabet or the length bound is zero. -/
namespace FixedCayley
open FreeGroup
noncomputable section

variable {n m : ℕ}

abbrev Code (n m : ℕ) := Fin m → Option (Fin n × Bool)

def decodeLetter : Option (Fin n × Bool) → Word
  | none => 1
  | some (j,b) => mk [(j.val,b)]

def decode : {m : ℕ} → Code n m → Word
  | 0,_ => 1
  | _+1,f => decodeLetter (f 0) * decode (fun i => f i.succ)

theorem code_exists (L : List Symbol) (hu : ∀ i ∈ L, i.1 < n) (hl : L.length ≤ m) :
    ∃ c : Code n m, decode c = mk L := by
  induction m generalizing L with
  | zero =>
    have he : L = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    rw [he];exact ⟨fun _ => none,rfl⟩
  | succ m ih =>
    cases L with
    | nil =>
      obtain ⟨c,hc⟩ := ih [] hu (by simp)
      refine ⟨Fin.cons none c,?_⟩
      simp only [decode,Fin.cons_zero,Fin.cons_succ,decodeLetter,one_mul,hc]
    | cons i L =>
      obtain ⟨c,hc⟩ := ih L (fun j hj => hu j (List.mem_cons_of_mem _ hj))
        (by simpa using hl)
      refine ⟨Fin.cons (some (⟨i.1,hu i (List.mem_cons_self ..)⟩,i.2)) c,?_⟩
      simp only [decode,Fin.cons_zero,Fin.cons_succ,decodeLetter,hc,mul_mk,List.cons_append,
        List.nil_append]

theorem encode (w : Word) (hu : Uses n w) (hl : w.toWord.length ≤ m) :
    ∃ c : Code n m, decode c = w := by
  simpa only [mk_toWord] using code_exists w.toWord hu hl

theorem code_card (n m : ℕ) : Fintype.card (Code n m) = (n*2+1)^m := by
  simp [Code]

end
end FixedCayley
