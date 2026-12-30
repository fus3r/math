import Positioning.PulseBase

/-! A real signed flip has squared norm exactly equal to the number of allowed
directions. The identity still holds when flips also toggle a register of labels.
Discarding the insensitive edges gives an inequality. -/
namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ} {α : Type} [Fintype α]

section Signed

variable (loc : α → Word n) (T : Fin n → α → α)
  (hT : ∀ i, Function.Involutive (T i))
  (comm : ∀ i j z, T i (T j z) = T j (T i z))
  (hloc : ∀ i z, loc (T i z) = Strip.flip i (loc z))

private def act (D : Finset (Fin n)) (v : α → ℝ) (z : α) : ℝ :=
  ∑ i ∈ D, sgn i (loc z) * v (T i z)

omit [Fintype α] in
include hT comm hloc in
private theorem act_twice (D : Finset (Fin n)) (v : α → ℝ) (z : α) :
    act loc T D (act loc T D v) z = (D.card : ℝ) * v z := by
  let g (i j : Fin n) := sgn i (loc z) * sgn j (loc (T i z)) * v (T j (T i z))
  have hg (i j : Fin n) : g i j + g j i = if i = j then v z + v z else 0 := by
    by_cases h : i = j
    · subst j
      simp [g, hloc, hT i _]
    · simp only [g, hloc, ite_eq_right h]
      rw [sgn_anti h, comm j i, neg_mul, neg_add_cancel]
  have e : (∑ i ∈ D, ∑ j ∈ D, g i j) + (∑ i ∈ D, ∑ j ∈ D, g i j) =
      (D.card : ℝ) * v z + (D.card : ℝ) * v z := by
    conv => lhs; rhs; rw [sum_comm]
    simp only [← sum_add_distrib, hg, sum_ite_eq]
    rw [sum_congr rfl (g := fun _ => v z + v z) (fun _ hi => ite_eq_left hi)]
    simp
  rw [← two_mul, ← two_mul] at e
  simp only [act, mul_sum, ← mul_assoc]
  exact mul_left_cancel₀ two_ne_zero e

include hT hloc in
private theorem act_pair (D : Finset (Fin n)) (u v : α → ℝ) :
    ∑ z, act loc T D u z * v z = ∑ z, u z * act loc T D v z := by
  simp only [act, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset α))]
  refine sum_congr rfl fun i _ => ?_
  apply Fintype.sum_equiv (Function.Involutive.toPerm (T i) (hT i))
  intro z
  change _ = u (T i z) * (sgn i (loc (T i z)) * v (T i (T i z)))
  rw [hloc, sgn_flip, hT i z]
  ring

include hT comm hloc in
private theorem act_sq (D : Finset (Fin n)) (v : α → ℝ) :
    ∑ z, (act loc T D v z)^2 = (D.card : ℝ) * ∑ z, (v z)^2 := by
  simp only [sq]
  rw [act_pair loc T hT hloc D v (act loc T D v), mul_sum]
  simp_rw [act_twice loc T hT comm hloc]
  exact sum_congr rfl fun _ _ => by ring

include hT comm hloc in
theorem edge_energy (f : Word n → Bool) (D : Finset (Fin n)) (v : α → ℝ) :
    ∑ z, (∑ i ∈ D, edge f i (loc z) * v (T i z))^2 ≤
      (D.card : ℝ) * ∑ z, (v z)^2 := by
  let u (b : Bool) (z : α) := if f (loc z) = b then v z else 0
  have he (z : α) :
      ∑ i ∈ D, edge f i (loc z) * v (T i z) = act loc T D (u (!(f (loc z)))) z := by
    refine sum_congr rfl fun i _ => ?_
    simp only [edge, u, hloc]
    cases f (loc z) <;> cases f (Strip.flip i (loc z)) <;> simp
  calc
    _ ≤ ∑ z, ((act loc T D (u false) z)^2 + (act loc T D (u true) z)^2) := by
      refine sum_le_sum fun z _ => ?_
      rw [he]
      cases f (loc z)
      · exact le_add_of_nonneg_left (sq_nonneg _)
      · exact le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by
      rw [sum_add_distrib, act_sq loc T hT comm hloc, act_sq loc T hT comm hloc,
        ← mul_add, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun z _ => ?_
      simp only [u]
      cases f (loc z) <;> simp

end Signed

theorem plain_energy (f : Word n → Bool) (D : Finset (Fin n)) (v : Word n → ℝ) :
    ∑ y, (∑ i ∈ D, edge f i y * v (Strip.flip i y))^2 ≤
      (D.card : ℝ) * ∑ y, (v y)^2 :=
  edge_energy id Strip.flip Strip.flip_flip Strip.flip_comm (fun _ _ => rfl) f D v

def toggle (i : Fin n) (L : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ L then L.erase i else insert i L

@[simp] theorem mem_toggle {i j : Fin n} {L : Finset (Fin n)} :
    j ∈ toggle i L ↔ if j = i then j ∉ L else j ∈ L := by
  by_cases h : j = i
  · subst j
    by_cases hi : i ∈ L <;> simp [toggle, hi]
  · unfold toggle
    split <;> simp [h]

theorem toggle_twice (i : Fin n) (L : Finset (Fin n)) : toggle i (toggle i L) = L := by
  ext j
  by_cases h : j = i <;> simp [h]

theorem toggle_comm (i j : Fin n) (L : Finset (Fin n)) :
    toggle i (toggle j L) = toggle j (toggle i L) := by
  ext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp only [mem_toggle] <;> split_ifs <;> simp

theorem lifted_energy (f : Word n → Bool) (D : Finset (Fin n))
    (v : Finset (Fin n) → Word n → ℝ) :
    ∑ L, ∑ y, (∑ i ∈ D, edge f i y * v (toggle i L) (Strip.flip i y))^2 ≤
      (D.card : ℝ) * ∑ L, ∑ y, (v L y)^2 := by
  let T (i : Fin n) (z : Finset (Fin n) × Word n) := (toggle i z.1, Strip.flip i z.2)
  have ht (i : Fin n) : Function.Involutive (T i) := by
    intro z; simp [T, toggle_twice]
  have hc (i j : Fin n) (z : Finset (Fin n) × Word n) : T i (T j z) = T j (T i z) := by
    simp [T, toggle_comm i j, Strip.flip_comm i j]
  have h := edge_energy Prod.snd T ht hc (fun _ _ => rfl) f D (fun z => v z.1 z.2)
  simpa only [Fintype.sum_prod_type, T] using h

end
end Pulse
