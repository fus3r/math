import Positioning.Words.PrivateGroup

/-! Erasing any chosen set of labels is an endomorphism. It fixes
every retained private subgroup pointwise and kills all the others. -/
namespace Multiplicity.Weighted
open Words Finset MultiplicityAudit
open scoped BigOperators Classical
noncomputable section


variable {F I D : Type} [Field F] {m : ℕ}

def retained (P : I → Prop) (w : Text I D) : Prop := ∀ a ∈ w, P a.1

def restrict (P : I → Prop) (x : Record m I D F) : Record m I D F where
  coeff := fun w => if retained P w then x.coeff w else 0
  base := by simp [retained]
  zero w h := by rw [x.zero w h,ite_self]

variable (P : I → Prop) (x y : Record m I D F)

theorem restrict_on : On P (restrict P x) := by
  intro w h
  by_contra hn
  exact h (ite_eq_right hn)

theorem restrict_mul : restrict P (x*y) = restrict P x * restrict P y := by
  apply Record.eq_of_coeff
  intro w hw
  by_cases h : retained P w
  · have he (z : Record m I D F) (v : Text I D) (hv : v <:+: w) :
        (restrict P z).coeff v = z.coeff v :=
      ite_eq_left (fun a ha => h a (hv.subset ha))
    rw [he _ _ (List.infix_refl _),Record.mul_coeff _ _ hw,Record.mul_coeff _ _ hw]
    exact (conv_congr (he x) (he y)).symm
  have hh : (restrict P x * restrict P y).coeff w = 0 := by
    by_contra hn
    exact h (((restrict_on P x).mul (restrict_on P y)) w hn)
  rw [hh]
  exact ite_eq_right h

def erase (m : ℕ) (D F : Type) [Field F] : Record m I D F →* Record m I D F where
  toFun := restrict P
  map_mul' := restrict_mul P
  map_one' := by
    ext w
    cases w <;> simp [restrict,retained,delta]

theorem fixed {i : I} (h : On (· = i) x) :
    erase P m D F x = if P i then x else 1 := by
  ext w
  cases w with
  | nil => simp
  | cons a w =>
    change (if retained P (a::w) then x.coeff (a::w) else 0) = _
    by_cases hz : x.coeff (a::w) = 0
    · by_cases hp : P i <;> simp [hz,hp,delta]
    have he : retained P (a::w) ↔ P i :=
      ⟨fun ht => (h _ hz a List.mem_cons_self) ▸ ht a List.mem_cons_self,
       fun ht b hb => (h _ hz b hb).symm ▸ ht⟩
    by_cases hp : P i <;> simp [he,hp,delta]

open Words.Construction

theorem private_erase {M n p : ℕ} [Fact p.Prime] (P : Label n p → Prop) (i : Label n p)
    (x : Private M n p) (h : x ∈ H M n p i) :
    erase P (2*M) (D := Construction.D n p) (ZMod p) x = if P i then x else 1 := by
  induction h using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨v,_,rfl⟩ := hy
    exact fixed P _ (On.letter_mem (P := (· = i)) (i := i) rfl _)
  | one => simp
  | mul _ _ _ _ hx hy => rw [map_mul,hx,hy]; split <;> simp
  | inv _ _ h => rw [map_inv,h]; split <;> simp

end
end Multiplicity.Weighted

