import Positioning.FixedCayley.SchurCost
import Positioning.FixedCayley.WalkRank

/-! Block operators depending on a sample. The predicates in this file
refer to the same event for all blocks. The word approximation and the
probability bound on its compression are kept separate. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

abbrev Space (p : Prime) (i : Index p) := (block p i).E
abbrev FieldOp (n : ℕ) := (t : Draw n) → (i : Index t.1) → Op (Space t.1 i)

variable {n : ℕ} {a : Weights} {c : ℝ}

def prior (X : FieldOp n) : FieldOp (n+1) := fun t i => X (past t) i
def nextLetter (n : ℕ) : FieldOp (n+1) := fun t i =>
  letter (block t.1 i).rep (lastDraw t)
def pathOp (a : Weights) (n : ℕ) : FieldOp n := fun t i => H a t i

theorem pathOp_sa (a : Weights) (n : ℕ) (t : Draw n) (i : Index t.1) :
    IsSelfAdjoint (pathOp a n t i) := walk_sa _ _ _

theorem pathOp_step (a : Weights) (n : ℕ) :
    pathOp a (n+1) = prior (pathOp a n) + a n • nextLetter n :=
  funext fun _ => funext fun _ => walk_step _ _ _

theorem prior_extend (X : FieldOp n) (t : Draw n) (y : SL t.1) (i : Index t.1) :
    prior X (extend t y) i = X t i := by
  let f : Sample t.1 n → Op (Space t.1 i) := fun g => X ⟨t.1,g⟩ i
  exact congrArg f (past_extend_snd t y)

theorem prior_add (X Y : FieldOp n) : prior (X+Y) = prior X + prior Y := rfl
theorem prior_mul (X Y : FieldOp n) : prior (X*Y) = prior X * prior Y := rfl
theorem prior_smul (x : ℝ) (X : FieldOp n) : prior (x • X) = x • prior X := rfl
theorem prior_one : prior (1 : FieldOp n) = 1 := rfl

def Close (X Y : FieldOp n) (δ : ℝ) : Prop :=
  ∀ᶠ t in draws n, ∀ i, ‖X t i - Y t i‖ ≤ δ

def Bounded (X : FieldOp n) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in draws n, ∀ i, ‖X t i‖ ≤ M

theorem Close.refl (X : FieldOp n) {δ : ℝ} (hd : 0 ≤ δ) : Close X X δ :=
  Eventually.of_forall fun _ _ => by rwa [sub_self,norm_zero]

theorem Close.symm {X Y : FieldOp n} {δ : ℝ} (h : Close X Y δ) : Close Y X δ :=
  h.mono fun _ ht i => (norm_sub_rev _ _).le.trans (ht i)

theorem Close.lift {X Y : FieldOp n} {δ : ℝ} (h : Close X Y δ) :
    Close (prior X) (prior Y) δ := tendsto_past.eventually (p := fun t => ∀ i, ‖X t i - Y t i‖ ≤ δ) h

theorem Bounded.lift {X : FieldOp n} (h : Bounded X) : Bounded (prior X) := by
  obtain ⟨M,hm,hM⟩ := h
  exact ⟨M,hm,tendsto_past.eventually (p := fun t => ∀ i, ‖X t i‖ ≤ M) hM⟩

theorem Bounded.of_le {X : FieldOp n} {M : ℝ}
    (h : ∀ᶠ t in draws n, ∀ i, ‖X t i‖ ≤ M) : Bounded X :=
  ⟨max 1 M, by positivity, h.mono fun _ ht i => (ht i).trans (le_max_right _ _)⟩

theorem bounded_pathOp (a : Weights) (n : ℕ) : Bounded (pathOp a n) :=
  Bounded.of_le (M := mass a n * 2)
    (Eventually.of_forall fun t i => walk_norm (block t.1 i).unitary t.2 a)

theorem bounded_nextLetter (n : ℕ) : Bounded (nextLetter n) :=
  Bounded.of_le (M := 2)
    (Eventually.of_forall fun t i => letter_norm (block t.1 i).unitary _)

def rawCost (P : FieldOp n) (B : FieldOp (n+1)) (t : Draw (n+1)) (i : Index t.1) : ℝ :=
  hs2 (prior P t i * B t i * prior P t i) / (block t.1 i).dim

def costAt (P : FieldOp n) (B : FieldOp (n+1)) (t : Draw n) (i : Index t.1) (y : SL t.1) :=
  hs2 (P t i * (show Op (Space t.1 i) from B (extend t y) i) * P t i) / (block t.1 i).dim

theorem rawCost_extend (P : FieldOp n) (B : FieldOp (n+1)) (t : Draw n) (i : Index t.1)
    (y : SL t.1) : rawCost P B (extend t y) i = costAt P B t i y := by
  let f : Op (Space t.1 i) → ℝ := fun X =>
    hs2 (X * (show Op (Space t.1 i) from B (extend t y) i) * X) / (block t.1 i).dim
  exact congrArg f (prior_extend P t y i)

def Controlled (B : FieldOp (n+1)) (c : ℝ) : Prop :=
  ∀ P : FieldOp n, (∀ t i, IsStarProjection (P t i)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in draws n, ∀ i,
      Weighted t.1 C c ((tr (P t i)).re / (block t.1 i).dim) (costAt P B t i)

theorem Controlled.on_cut {B : FieldOp (n+1)} (hb : Controlled B c)
    {X : FieldOp n} (hX : ∀ t i, IsSelfAdjoint (X t i)) (z ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in draws n, ∀ i,
      Weighted t.1 C c ((countAbove (X t i) z : ℝ) / (block t.1 i).dim)
        (fun y => rawCost (fun t i => cut (hX t i) z) B (extend t y) i / (ℓ/2)^2) := by
  let P : FieldOp n := fun t i => cut (hX t i) z
  have hp (t : Draw n) (i : Index t.1) : IsStarProjection (P t i) :=
    ⟨cut_sq (hX t i) z,cut_sa (hX t i) z⟩
  obtain ⟨C,hC,h⟩ := hb P hp
  refine ⟨((ℓ/2)^2)⁻¹ * C,by positivity,?_⟩
  filter_upwards [h] with t ht i
  have hu := (ht i).scale (show 0 ≤ ((ℓ/2)^2)⁻¹ by positivity)
  change Weighted _ _ _ ((tr (cut (hX t i) z)).re / _) _ at hu
  rw [cut_trace,Complex.natCast_re] at hu
  simp only [rawCost_extend,div_eq_inv_mul] at hu ⊢
  exact hu

end
end FixedCayley
