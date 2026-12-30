import Positioning.FixedCayley.GroupSize
import Mathlib.Algebra.Polynomial.Roots

/-! A polynomial function with a specified coefficient at the top
allowed degree. The coefficient is allowed to be zero. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Polynomial

variable {K : Type} [Field K] {d e : ℕ} {a b : K} {f g : K → K}

def TopCoeff (d : ℕ) (a : K) (f : K → K) :=
  ∃ P : Polynomial K, P.natDegree ≤ d ∧ P.coeff d = a ∧ ∀ x, P.eval x = f x

namespace TopCoeff

theorem const (a : K) : TopCoeff 0 a (fun _ => a) :=
  ⟨C a,by simp,coeff_C_zero,fun _ => eval_C⟩

theorem var : TopCoeff 1 (1:K) id :=
  ⟨X,natDegree_X.le,coeff_X_one,fun _ => eval_X⟩

theorem raise (h : TopCoeff d a f) (he : d < e) : TopCoeff e 0 f := by
  obtain ⟨P,hP,_,h₁⟩ := h
  exact ⟨P,hP.trans he.le,coeff_eq_zero_of_natDegree_lt (hP.trans_lt he),h₁⟩

theorem zero (K : Type) [Field K] (d : ℕ) : TopCoeff d (0:K) (fun _ => 0) :=
  ⟨0,by simp,by simp,by simp⟩

theorem add (h : TopCoeff d a f) (h' : TopCoeff d b g) :
    TopCoeff d (a+b) (fun x => f x + g x) := by
  obtain ⟨P,hP,ha,h₁⟩ := h
  obtain ⟨Q,hQ,hb,h₂⟩ := h'
  exact ⟨P+Q,(natDegree_add_le _ _).trans (max_le hP hQ),
    by rw [coeff_add,ha,hb],fun _ => by rw [eval_add,h₁,h₂]⟩

theorem neg (h : TopCoeff d a f) : TopCoeff d (-a) (fun x => -f x) := by
  obtain ⟨P,hP,ha,h₁⟩ := h
  exact ⟨-P,(natDegree_neg _).le.trans hP,by rw [coeff_neg,ha],fun _ => by rw [eval_neg,h₁]⟩

theorem sub (h : TopCoeff d a f) (h' : TopCoeff d b g) :
    TopCoeff d (a-b) (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem mul (h : TopCoeff d a f) (h' : TopCoeff e b g) :
    TopCoeff (d+e) (a*b) (fun x => f x * g x) := by
  obtain ⟨P,hP,ha,h₁⟩ := h
  obtain ⟨Q,hQ,hb,h₂⟩ := h'
  exact ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add hP hQ),
    by rw [coeff_mul_add_eq_of_natDegree_le hP hQ,ha,hb],fun _ => by rw [eval_mul,h₁,h₂]⟩

theorem pow (h : TopCoeff d a f) (j : ℕ) :
    TopCoeff (d*j) (a^j) (fun x => f x ^ j) := by
  induction j with
  | zero => simp only [pow_zero,Nat.mul_zero];exact const _
  | succ j ih => simp only [pow_succ,Nat.mul_succ];exact ih.mul h

theorem sum {I : Type} (s : Finset I) (a : I → K) (f : I → K → K)
    (h : ∀ i ∈ s, TopCoeff d (a i) (f i)) :
    TopCoeff d (∑ i ∈ s, a i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero _ _
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem roots_le [Fintype K] [DecidableEq K] (h : TopCoeff d a f) (ha : a ≠ 0) :
    (univ.filter fun x => f x = 0).card ≤ d := by
  obtain ⟨P,hP,he,h₁⟩ := h
  have hn : P ≠ 0 := by intro hh; simp [hh] at he;exact ha he.symm
  refine (card_le_card (t := P.roots.toFinset) ?_).trans
    (P.roots.toFinset_card_le.trans ((card_roots' _).trans hP))
  intro x hx
  rw [Multiset.mem_toFinset,mem_roots hn,IsRoot,h₁]
  exact (mem_filter.mp hx).2

theorem rare {p : Prime} {a : Fp p} {f : Fp p → Fp p}
    (h : TopCoeff d a f) (ha : a ≠ 0) :
    fraction (fun x => f x = 0) ≤ d/size p := by
  rw [fraction_card,ZMod.card]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (h.roots_le ha)) (size_pos p).le

end TopCoeff

end
end FixedCayley
