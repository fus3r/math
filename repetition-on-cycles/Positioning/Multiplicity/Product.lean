import Positioning.Multiplicity.Channel

/-!
Applying the sparse factors in chronological order. Each free position
pays r on the accumulated vector with one additive error σ. The power
estimate only has to hold on the individual prefixes.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable {I : Type*} {k : ℕ}

def join : {n : ℕ} → Path G n → G
  | 0, _ => 1
  | _+1, p => p 0 * join (fun i => p i.succ)

def before : {n : ℕ} → Path G n → Fin n → G
  | 0, _, i => i.elim0
  | _+1, p, i => Fin.cases 1 (fun t => p 0 * before (fun j => p j.succ) t) i

@[simp] theorem before_zero (p : Path G (k+1)) : before p 0 = 1 := by simp [before]

@[simp] theorem before_succ (p : Path G (k+1)) (t : Fin k) :
    before p t.succ = p 0 * before (fun i => p i.succ) t := by simp [before]

namespace Channel
variable (ρ : Rep G E) (U : Path (Channel G I) k) [Fintype I]

def product (v : E) :=
  avg fun p : Path I k => (∏ i, (U i).amp (p i)) • ρ (join fun i => (U i).step (p i))⁻¹ v

def Eligible (t : Fin k) (p : Path I k) : Prop :=
  ∀ i < t, (U i).amp (p i) ≠ 0

def PowerAt (F : Finset (Fin k)) (v : E) (n : ℕ) (e : ℝ) : Prop :=
  ∀ t ∈ F, ∀ p : Path I k, Eligible U t p →
    ‖((U t).op ρ)^[n] (ρ (before (fun i => (U i).step (p i)) t)⁻¹ v)‖ ≤ e

def tailSeq (S : Path (Channel G I) (k+1)) : Path (Channel G I) k := fun i => S i.succ

def tailFree (F : Finset (Fin (k+1))) : Finset (Fin k) := univ.filter fun i => i.succ ∈ F

theorem product_step (S : Path (Channel G I) (k+1)) (v : E) :
    product ρ S v = product ρ (tailSeq S) ((S 0).op ρ v) := by
  rw [product,avg_cons,avg_comm,product]
  refine avg_congr fun p => ?_
  simp only [op,action_avg,map_smul,← avg_smul]
  refine avg_congr fun i => ?_
  simp only [join, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_inv_rev,action,tailSeq]
  rw [← mul_smul,mul_comm]

variable [Nonempty I]

theorem power_tail {S : Path (Channel G I) (k+1)} {v : E} {F : Finset (Fin (k+1))}
    {n : ℕ} {e : ℝ} (he : 0 ≤ e) (h : PowerAt ρ S F v n e) :
    PowerAt ρ (tailSeq S) (tailFree F) ((S 0).op ρ v) n e := by
  intro t ht p hp
  have ht' := (mem_filter.mp ht).2
  rw [op, action_avg, pow_avg]
  refine (norm_avg _).trans (expect_bound fun i => ?_)
  rw [map_smul, pow_smul, norm_smul,Real.norm_eq_abs]
  by_cases hi : (S 0).amp i = 0
  · rw [hi,abs_zero,zero_mul]; exact he
  refine (mul_le_of_le_one_left (norm_nonneg _) ((S 0).bound i)).trans ?_
  have h' := h _ ht' (Fin.cons i p) (by
    intro j hj
    cases j using Fin.cases with
    | zero => simpa only [Fin.cons_zero]
    | succ j => rw [Fin.cons_succ]; exact hp j (Fin.succ_lt_succ_iff.mp hj))
  simpa only [before_succ, Fin.cons_zero, Fin.cons_succ,mul_inv_rev,action,tailSeq] using h'

theorem contract_product (F : Finset (Fin k)) (v : E) {r σ : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hσ : 0 ≤ σ)
    (hs : ∀ t ∈ F, SymmetricOp ((U t).op ρ))
    {m : ℕ} (hp : PowerAt ρ U F v (2^m) (r^(2^m)*σ)) :
    ‖product ρ U v‖ ≤ r^#F * ‖v‖ + k * σ := by
  induction k generalizing v with
  | zero =>
    have he : F = ∅ := by ext i; exact i.elim0
    simp [product,join,avg_unique,he]
  | succ k ih =>
    rw [product_step]
    have h := ih (tailSeq U) (tailFree F) ((U 0).op ρ v)
      (fun t ht => hs _ (mem_filter.mp ht).2) (power_tail ρ (by positivity) hp)
    have h0 : ‖(U 0).op ρ v‖ ≤ (if 0 ∈ F then r else 1) * ‖v‖ + σ := by
      split
      · rename_i hF
        let p : Path I (k+1) := Classical.arbitrary _
        have hh := hp 0 hF p (fun _ hi => (Fin.not_lt_zero _ hi).elim)
        apply one_step ((U 0).contract ρ) (hs _ hF) hr hσ (m := m)
        simpa using hh
      · rw [one_mul]; exact ((U 0).contract ρ v).trans (le_add_of_nonneg_right hσ)
    have hh : r^#(tailFree F) * (if 0 ∈ F then r else 1) = r^#F := by
      have hu : ∏ i : Fin (k+1), (if i ∈ F then r else 1) = r^#F := by
        rw [← prod_filter, show univ.filter (· ∈ F) = F by ext; simp, prod_const]
      rw [← hu, Fin.prod_univ_succ,mul_comm, ← prod_const,tailFree,prod_filter]
    have he := mul_le_mul_of_nonneg_left h0 (pow_nonneg hr.le #(tailFree F))
    rw [mul_add,← mul_assoc,hh] at he
    have hu := mul_le_of_le_one_left hσ (pow_le_one₀ hr.le hr' (n := #(tailFree F)))
    push_cast
    linarith only [h,he,hu]

end Channel

end
end Multiplicity

