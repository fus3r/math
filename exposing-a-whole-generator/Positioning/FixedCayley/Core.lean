import Positioning.FixedCayley.Parity
import Positioning.FixedCayley.Sharp

/-! Prefixes for the perturbation argument. Index zero is the
distinguished generator, and i+1 is the i-th light generator. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n k : ℕ} {u : ℝ}

def lights (u : ℝ) : Weights := prepend 0 (fun _ => u)
def core (u : ℝ) (n : ℕ) := pathOp (lights u) (n+1)
def treeCore (u : ℝ) (n : ℕ) := treeWalk (lights u) (n+1)
def special (n : ℕ) : FieldOp (n+1) :=
  fun t i => letter (block t.1 i).rep (t.2 0)
def indices (n : ℕ) := (range (n+1)).erase 0

@[simp] theorem indices_card (n : ℕ) : (indices n).card = n := by
  simp [indices,card_erase_of_mem]

theorem indices_miss (n : ℕ) : 0 ∉ indices n := notMem_erase _ _

theorem treeCore_eq (u : ℝ) (n : ℕ) :
    treeCore u n = freeSum (indices n) (fun _ => u) := by
  rw [treeCore,treeWalk,freeSum,indices,← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos n))]
  rw [lights,prepend,zero_smul,zero_add]
  apply sum_congr rfl
  rintro (_|i) hi
  · exact ((notMem_erase _ _) hi).elim
  · rfl

theorem core_wall (hk : 2 ≤ k) (hu : |u| = light k) (n : ℕ) :
    wall (lights u) (n+1) = barrier k n := by
  simp [lights,prepend_wall,wall_const hk hu,increment]

theorem core_step (u : ℝ) (n : ℕ) :
    core u (n+1) = prior (core u n) + u • nextLetter (n+1) := pathOp_step _ _

theorem special_step (n : ℕ) : special (n+1) = prior (special n) := rfl

theorem core_sa (u : ℝ) (n : ℕ) (t : Draw (n+1)) (i : Index t.1) :
    IsSelfAdjoint (core u n t i) := pathOp_sa _ _ _ _

theorem treeCore_sa (u : ℝ) (n : ℕ) : IsSelfAdjoint (treeCore u n) := treeWalk_sa _ _

theorem special_sa (n : ℕ) (t : Draw (n+1)) (i : Index t.1) :
    IsSelfAdjoint (special n t i) := letter_sa _ _

theorem special_norm (n : ℕ) (t : Draw (n+1)) (i : Index t.1) :
    ‖special n t i‖ ≤ 2 := letter_norm (block t.1 i).unitary _

theorem special_eq (n : ℕ) : special n =
    wordOp (n+1) (FreeGroup.of 0) + wordOp (n+1) (FreeGroup.of 0)⁻¹ := by
  funext t i
  rw [Pi.add_apply,Pi.add_apply,wordOp_inv]
  change _ = op (block t.1 i).rep (evaluate t.2 (FreeGroup.of (0 : Fin (n+1)).val)) +
    star (op (block t.1 i).rep (evaluate t.2 (FreeGroup.of (0 : Fin (n+1)).val)))
  rw [eval_of];rfl

theorem special_odd (n : ℕ) : PairedOdd (special n) (branch 0) := by
  rw [special_eq]
  exact ((Poly.atom _ (odd_zero n)).add (.atom _ (odd_zero n).inv)).approx

theorem core_away (u : ℝ) (n : ℕ) : Poly (Away (n+1)) (core u n) (treeCore u n) := by
  induction n with
  | zero =>
    have he : core u 0 = 0 := by
      funext t i
      simp [core,pathOp,H,walk,lights,prepend]
    rw [he,treeCore_eq]
    exact .zero
  | succ n ih =>
    rw [core_step,treeCore,treeWalk,sum_range_succ,nextLetter_eq]
    have ho := away_of (Nat.lt_succ_self (n+1)) (Nat.succ_ne_zero n)
    exact ((ih.lift (fun _ h => h.1.1)).mono
      (fun _ h => ⟨⟨h.1.1.mono (Nat.le_succ _),h.1.2⟩,h.2⟩)).add
        (.smul u ((Poly.atom _ ho).add (.atom _ ho.inv)))

theorem treeCore_norm (hk : 2 ≤ k) (hu : |u| = light k) (n : ℕ) :
    ‖treeCore u n‖ ≤ barrier k n :=
  (treeWalk_norm _ _).trans_eq (core_wall hk hu n)

theorem core_norm (h : Rough k) (hk : 2 ≤ k) (hu : |u| = light k) (hn : n ≤ k) :
    ∀ᶠ t in draws (n+1), ∀ i, ‖core u n t i‖ ≤ barrier k n+roughError k := by
  have he : -(lights u) = lights (-u) := by
    funext j;cases j <;> simp [lights,prepend]
  have h₁ : WalkBound (lights u) (n+1) (roughError k) :=
    h.first hk hu (by norm_num) hn
  have h₂ : WalkBound (-(lights u)) (n+1) (roughError k) := by
    rw [he];exact h.first hk (by rwa [abs_neg] : |-u| = light k) (by norm_num) hn
  rw [← core_wall hk hu]
  exact two_sided (mag_pos hk _).le h₁ h₂

theorem core_reorder (u : ℝ) (t : Draw (n+1)) (i : Index t.1) :
    core u n (reorder t) i = prior (pathOp (fun _ => u) n) t i := by
  have h := reorder_op 0 (fun _ => u) t i
  rw [zero_smul,add_zero] at h; exact h

theorem special_reorder (t : Draw (n+1)) (i : Index t.1) :
    special n (reorder t) i = nextLetter n t i :=
  congrArg (letter (block t.1 i).rep) (reorder_first t)

end
end FixedCayley
