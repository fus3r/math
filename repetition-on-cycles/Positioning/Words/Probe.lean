import Positioning.Words.Exponential

/-!
Antisymmetrization on disjoint adjacent pairs of coordinates. A probe
is a signed combination of coefficients, retaining a free prefix for
the induction on the number of exponentials.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

def probe : List (A × A) → Raw A F → Raw A F
  | [], f => f
  | (a,b)::p, f => fun z => probe p f (z ++ [a,b]) - probe p f (z ++ [b,a])

variable (p : List (A × A)) (f g : Raw A F)

theorem probe_add : probe p (f+g) = probe p f + probe p g := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    obtain ⟨a,b⟩ := u
    funext z
    simp only [probe,ih,Pi.add_apply,add_sub_add_comm]

theorem probe_smul (c : F) : probe p (c • f) = c • probe p f := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    obtain ⟨a,b⟩ := u
    funext z
    simp only [probe,ih,Pi.smul_apply,smul_sub]

theorem probe_front (x : A) (z : List A) : probe p (front x f) z = probe p f (x::z) := by
  induction p generalizing z with
  | nil => rfl
  | cons u p ih =>
    obtain ⟨a,b⟩ := u
    simp only [probe,ih,cons_append]

theorem probe_detect (z : List A) (h : probe p f z ≠ 0) :
    ∃ w, w.length = z.length + 2*p.length ∧ f w ≠ 0 := by
  induction p generalizing z with
  | nil => exact ⟨z,by simp,h⟩
  | cons u p ih =>
    obtain ⟨a,b⟩ := u
    simp only [probe] at h
    by_cases hz : probe p f (z ++ [a,b]) = 0
    · have h' : probe p f (z ++ [b,a]) ≠ 0 := fun h' => h (by rw [hz,h',sub_self])
      obtain ⟨w,hw,hh⟩ := ih _ h'
      exact ⟨w,by simp at hw ⊢; omega,hh⟩
    · obtain ⟨w,hw,hh⟩ := ih _ hz
      exact ⟨w,by simp at hw ⊢; omega,hh⟩

def Exchange (f : Raw A F) : Prop :=
  ∀ (z : List A) (a b : A) (w : List A), f (z ++ a::b::w) = f (z ++ b::a::w)

def Along (f : Raw A F) (X : A → F) (c : ℕ → F) : Prop :=
  ∀ z, f z = c z.length * tensor X z

theorem Along.exchange {f : Raw A F} {X : A → F} {c : ℕ → F} (h : Along f X c) :
    Exchange f := by
  intro z a b w
  rw [h,h (z ++ b::a::w)]
  simp only [length_append,length_cons,tensor_append,tensor_cons,mul_left_comm (X b) (X a)]

theorem exp_along (X : A → F) :
    Along (rawExp X) X (fun n => (n.factorial : F)⁻¹) :=
  fun z => by rw [rawExp,div_eq_inv_mul]

end
end Multiplicity.Words

