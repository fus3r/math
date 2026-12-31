import Positioning.Multiplicity.Height

/-!
A finite exponential moment for projected paths. The exceptional paths
can be charged their full probability even in the sparse estimate.
-/
namespace Multiplicity
open Finset
open scoped BigOperators
noncomputable section

structure Projection (B X : Type*) where
  root : X
  move : X → B → X
  ht : X → ℕ
  start : ht root = 0
  unit : ∀ x b, ht (move x b) = ht x + 1 ∨ ht x = ht (move x b) + 1

namespace Projection
variable {B X : Type*} (P : Projection B X) {k : ℕ}

def node (x : X) (p : Path B k) : ℕ → X
  | 0 => x
  | i+1 => if h : i < k then P.move (node x p i) (p ⟨i,h⟩) else x

theorem node_step (x : X) (p : Path B k) (i : Fin k) :
    P.node x p (i.val+1) = P.move (P.node x p i) (p i) := by
  rw [node, dite_eq_left i.isLt]

theorem node_cons (x : X) (b : B) (p : Path B k) {t : ℕ} (ht : t ≤ k) :
    P.node x (Fin.cons b p) (t+1) = P.node (P.move x b) p t := by
  induction t with
  | zero => simp [node]
  | succ t ih =>
    rw [node, dite_eq_left (show t+1 < k+1 by omega), ih (by omega)]
    rw [show (⟨t+1, _⟩ : Fin (k+1)) = (⟨t, ht⟩ : Fin k).succ from rfl, Fin.cons_succ]
    rw [node,dite_eq_left (show t < k from ht)]

def trace (p : Path B k) : Height k where
  H i := P.ht (P.node P.root p i)
  start := P.start
  step i hi := by
    rw [P.node_step P.root p ⟨i,hi⟩]
    apply P.unit

def toll (r : ℝ) (x : X) (b : B) : ℝ := if P.ht (P.move x b) < P.ht x then r^24 else 1

def cost (r : ℝ) (x : X) (p : Path B k) : ℝ :=
  ∏ i : Fin k, P.toll r (P.node x p i) (p i)

theorem cost_cons (r : ℝ) (x : X) (b : B) (p : Path B k) :
    P.cost r x (Fin.cons b p) = P.toll r x b * P.cost r (P.move x b) p := by
  rw [cost, Fin.prod_univ_succ, Fin.cons_zero]
  refine congrArg (P.toll r x b * ·) (prod_congr rfl fun i _ => ?_)
  rw [Fin.val_succ,P.node_cons _ _ _ i.isLt.le,Fin.cons_succ]

theorem cost_eq (r : ℝ) (p : Path B k) :
    P.cost r P.root p = r^(24 * #(P.trace p).downs) := by
  have he (i : Fin k) : P.toll r (P.node P.root p i) (p i) =
      if (P.trace p).H (i.val+1) < (P.trace p).H i then r^24 else 1 := by
    simp only [toll,trace,node_step]
  rw [cost, prod_congr rfl (fun i _ => he i), prod_ite, prod_const, prod_const_one,
    mul_one,pow_mul,Height.downs]

variable [Fintype B] [Nonempty B]

def Rare (γ : ℝ) : Prop :=
  ∀ x, (𝔼 b, if P.ht (P.move x b) < P.ht x then (1:ℝ) else 0) ≤ γ^24

theorem moment {γ : ℝ} (hγ : 0 < γ) (hp : P.Rare γ) (x : X) :
    (𝔼 p : Path B k, P.cost γ⁻¹ x p) ≤ 2^k := by
  induction k generalizing x with
  | zero => simp [cost]
  | succ k ih =>
    have he : (𝔼 b, P.toll γ⁻¹ x b) ≤ 2 := by
      have ha := mul_le_mul_of_nonneg_left (hp x) (show 0 ≤ γ⁻¹^24 by positivity)
      rw [inv_pow, inv_mul_cancel₀ (by positivity), mul_expect] at ha
      calc
        _ ≤ 𝔼 b, (1 + (γ^24)⁻¹ * (if P.ht (P.move x b) < P.ht x then (1:ℝ) else 0)) := by
          refine expect_le_expect fun b _ => ?_
          unfold toll; rw [inv_pow]; split <;> simp
        _ ≤ _ := by rw [expect_add_distrib, Fintype.expect_const]; linarith
    rw [expect_cons]
    simp only [cost_cons, ← mul_expect]
    calc
      _ ≤ 𝔼 b, P.toll γ⁻¹ x b * 2^k := expect_le_expect fun b _ =>
        mul_le_mul_of_nonneg_left (ih _) (by unfold toll; split <;> positivity)
      _ ≤ _ := by rw [← expect_mul,pow_succ']; gcongr

def exception (L : ℕ) (p : Path B k) : ℝ :=
  if k ≤ 4 * #((P.trace p).bad L) then 1 else 0

theorem tail {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) (hp : P.Rare γ)
    {L : ℕ} (hk : 8*(L+1) ≤ k) : (𝔼 p : Path B k, P.exception L p) ≤ (2*γ)^k := by
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (P.moment hγ hp P.root) (pow_nonneg hγ.le k))
  rw [expect_mul]
  refine expect_le_expect fun p _ => ?_
  rw [cost_eq,exception]
  split
  · rename_i h
    have hu := pow_le_pow_right₀ (one_le_inv₀ hγ |>.mpr hγ') ((P.trace p).exceptional hk h)
    simpa [inv_pow,ne_of_gt hγ] using mul_le_mul_of_nonneg_right hu (pow_nonneg hγ.le k)
  · positivity

end Projection
end
end Multiplicity

