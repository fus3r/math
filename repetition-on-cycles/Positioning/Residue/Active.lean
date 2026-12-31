import Positioning.Residue.Decay

/-! The finite models retain the private multipliers that act on a
good summand. A deleted letter keeps its core shift, at zero weight. -/
namespace Multiplicity.Residue
open Filter Topology Subgroup Finset Models Ultra
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Models.Tower
variable {T : Tower}

namespace Region
variable (R : Region T)
variable {A M J L : Type} [Fintype A] [Fintype M] [Fintype J] {ε : ℝ}
  (W : Sample T A M J L ε)

def Active (i : ℕ) (j : Picks A M J L) : Prop :=
  W.D i j ≤ normalizer (R.D i : Set (T.G i)) ∧ ¬W.D i j ≤ R.D i

def Both (i : ℕ) (l : L) : Prop :=
  R.Active W i (.inr (l,false)) ∧ R.Active W i (.inr (l,true))

theorem active (j : Picks A M J L) : ∀ᶠ i in along, R.Active W i j ↔ W.Live R.D j := by
  by_cases hn : W.Normalizes R.D j
  · by_cases hb : T.Below (W.H j) R.D
    · exact (hn.and hb).mono fun _ h => ⟨fun ha => (ha.2 h.2).elim,fun ha => (ha.2 hb).elim⟩
    · exact (hn.and (Ultra.neg.mp hb)).mono fun _ h => iff_of_true h ⟨hn,hb⟩
  exact (Ultra.neg.mp hn).mono fun _ h => ⟨fun ha => (h ha.1).elim,fun ha => (hn ha.1).elim⟩

theorem both (l : L) : ∀ᶠ i in along, R.Both W i l ↔ W.Survives R.D l :=
  ((R.active W (.inr (l,false))).and (R.active W (.inr (l,true)))).mono
    fun _ h => and_congr h.1 h.2

theorem active_mem {i : ℕ} {j : Picks A M J L} (h : R.Active W i j)
    {x : T.G i} (hx : x ∈ W.D i j) : x ∈ R.N i :=
  ⟨h.1 hx,Subgroup.le_normalizer ((W.spans i).small j hx)⟩

def take (i : ℕ) (j : Picks A M J L) (x : T.G i) (hx : x ∈ W.D i j) : R.N i :=
  if h : R.Active W i j then ⟨x,R.active_mem W h hx⟩ else 1

theorem take_live {i : ℕ} {j : Picks A M J L} {x : T.G i} (hx : x ∈ W.D i j)
    (h : R.Active W i j) : (R.take W i j x hx).val = x := by rw [take,dite_eq_left h]

theorem take_dead {i : ℕ} {j : Picks A M J L} {x : T.G i} (hx : x ∈ W.D i j)
    (h : ¬R.Active W i j) : R.take W i j x hx = 1 := dite_eq_right h

theorem take_in {i : ℕ} {j : Picks A M J L} {x : T.G i} (hx : x ∈ W.D i j) :
    (R.take W i j x hx).val ∈ W.D i j := by
  by_cases h : R.Active W i j
  · rwa [R.take_live W hx h]
  rw [R.take_dead W hx h]
  exact Subgroup.one_mem _

def input (i : ℕ) (j : Picks A M J L) : R.N i :=
  R.take W i j (W.u i j) ((W.spans i).mem j)

def mult (i : ℕ) (j : Idx A M J) : R.N i :=
  R.take W i (.inl (pos j)) (part (T.κ i) (W.s i) (W.u i) j) ((W.spans i).part_mem _ _)

def turn (i : ℕ) (b : Base A M) : R.N i :=
  coreIn (R.good i) (T.stage i).stable (W.base b i)

def full (i : ℕ) (j : Idx A M J) := R.mult W i j * R.turn W i j.1

def oldAt (i : ℕ) (l : L) : R.N i :=
  if R.Both W i l then (R.input W i (.inr (l,false)))⁻¹ * R.input W i (.inr (l,true)) else 1

theorem full_live {i : ℕ} {j : Idx A M J} (h : R.Active W i (.inl (pos j))) :
    (R.full W i j).val = W.letter j i := by
  rw [full,Subgroup.coe_mul,mult,R.take_live W _ h]
  rfl

theorem old_live {i : ℕ} {l : L} (h : R.Both W i l) :
    (R.oldAt W i l).val = W.pair l i := by
  rw [oldAt,ite_eq_left h,Subgroup.coe_mul,Subgroup.coe_inv,input,input,
    R.take_live W _ h.1,R.take_live W _ h.2]
  rfl

theorem old_ne {i : ℕ} {l : L} (h : R.Both W i l) : reduce (R.oldAt W i l) ≠ 1 := by
  rw [Ne,reduce_one,R.old_live W h]
  exact fun he => h.1.2 ((((W.spans i).pair_iff (R.good i)
    (show Sum.inr (l,false) ≠ (Sum.inr (l,true) : Picks A M J L) by simp)).mp he).1)

end Region

end
end Multiplicity.Residue

