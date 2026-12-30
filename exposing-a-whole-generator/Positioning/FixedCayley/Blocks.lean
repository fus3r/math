import Positioning.FixedCayley.Regular
import Positioning.FixedCayley.Edge

/-! A deterministic finite family of irreducibles controlling every
one-sided event. We split the mean-zero regular action as in
`Regular.lean`, keeping the summands and the dimension budget.
Multiplicities do not matter. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open scoped InnerProductSpace
open Module

structure Block (G : Type) [Group G] where
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  [finite : FiniteDimensional ℂ E]
  [nonzero : Nontrivial E]
  rep : Representation ℂ G E
  unitary : Unitary rep
  irreducible : rep.IsIrreducible
  noFixed : NoFixed rep

attribute [instance] Block.normed Block.inner Block.finite Block.nonzero

variable {E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {k : ℕ} {a b : ℝ} {g : Fin k → G}

def Block.dim (W : Block G) := finrank ℂ W.E
theorem Block.dim_pos (W : Block G) : 0 < W.dim := finrank_pos

def Block.test (W : Block G) (g : Fin k → G) (a b : ℝ) : Prop :=
  Upper (a • adjacency W.rep g) b

theorem upper_orthogonal {T : Op E} {x y : E} (h : ⟪x,y⟫_ℂ = 0)
    (hx : ⟪T x,y⟫_ℂ = 0) (hy : ⟪x,T y⟫_ℂ = 0)
    (hu : form T x ≤ b * ‖x‖^2) (hv : form T y ≤ b * ‖y‖^2) :
    form T (x+y) ≤ b * ‖x+y‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ), h, map_zero, mul_zero, add_zero, mul_add]
  simp only [form, ContinuousLinearMap.reApplyInnerSelf_apply, map_add, inner_add_left,
    inner_add_right, hx, inner_eq_zero_symm.mp hy, zero_add, add_zero] at *
  exact add_le_add hu hv

variable [FiniteDimensional ℂ E] {ρ : Representation ℂ G E}

theorem upper_sub (u : Unitary ρ) (S : Subrepresentation ρ)
    (hu : Upper (a • adjacency S.toRepresentation g) b) {x : E} (hx : x ∈ S.toSubmodule) :
    form (a • adjacency ρ g) x ≤ b * ‖x‖ ^ 2 := by
  let z : S.toSubmodule := ⟨x,hx⟩
  have hh := hu z
  rw [form_smul] at hh ⊢
  change a * RCLike.re ⟪(adjacency S.toRepresentation g z).val,z.val⟫_ℂ ≤ b * ‖x‖ ^ 2 at hh
  rwa [sub_adjacency u] at hh

theorem upper_split (u : Unitary ρ) (S : Subrepresentation ρ)
    (h₁ : Upper (a • adjacency S.toRepresentation g) b)
    (h₂ : Upper (a • adjacency (orthogonalRep u S).toRepresentation g) b) :
    Upper (a • adjacency ρ g) b := by
  intro x
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal
    (K := S.toSubmodule) x
  have hv' : (a • adjacency ρ g) v ∈ S.toSubmodule := by
    rw [smul_apply, ← Complex.coe_smul]
    exact S.toSubmodule.smul_mem _ (adjacency_mem u S g hv)
  have hw' : (a • adjacency ρ g) w ∈ S.toSubmoduleᗮ := by
    rw [smul_apply, ← Complex.coe_smul]
    exact S.toSubmoduleᗮ.smul_mem _ (adjacency_mem u (orthogonalRep u S) g hw)
  exact upper_orthogonal ((S.toSubmodule.mem_orthogonal _).mp hw _ hv)
    ((S.toSubmodule.mem_orthogonal _).mp hw _ hv')
    ((S.toSubmodule.mem_orthogonal _).mp hw' _ hv)
    (upper_sub u S h₁ hv) (upper_sub u _ h₂ hw)

structure Splitting (ρ : Representation ℂ G E) where
  I : Type
  [finite : Fintype I]
  pieces : I → Block G
  count : Fintype.card I ≤ finrank ℂ E
  dim : ∀ i, (pieces i).dim ≤ finrank ℂ E
  controls : ∀ {k : ℕ} (g : Fin k → G) (a b : ℝ), (∀ i, (pieces i).test g a b) →
    Upper (a • adjacency ρ g) b

attribute [instance] Splitting.finite

def Splitting.combine (u : Unitary ρ) (S : Subrepresentation ρ)
    (L : Splitting S.toRepresentation) (R : Splitting (orthogonalRep u S).toRepresentation) :
    Splitting ρ where
  I := L.I ⊕ R.I
  pieces := Sum.elim L.pieces R.pieces
  count := by
    rw [Fintype.card_sum]
    exact (Nat.add_le_add L.count R.count).trans_eq S.toSubmodule.finrank_add_finrank_orthogonal
  dim := by
    rintro (i|i)
    · exact (L.dim i).trans S.toSubmodule.finrank_le
    · exact (R.dim i).trans (orthogonalRep u S).toSubmodule.finrank_le
  controls _ _ _ h := upper_split u S (L.controls _ _ _ fun i => h (.inl i))
    (R.controls _ _ _ fun i => h (.inr i))

theorem splitting_exists (u : Unitary ρ) (hf : NoFixed ρ) : Nonempty (Splitting ρ) := by
  classical
  generalize hd : finrank ℂ E = d
  induction d using Nat.strong_induction_on generalizing E with
  | h d ih =>
    by_cases hE : Nontrivial E
    · by_cases hi : ρ.IsIrreducible
      · let W : Block G := { E := E, rep := ρ, unitary := u, irreducible := hi, noFixed := hf }
        exact ⟨⟨Unit, fun _ => W, by rw [Fintype.card_unique]; exact finrank_pos,
          fun _ => le_rfl, fun _ _ _ h => h ()⟩⟩
      have hS : Nontrivial (Subrepresentation ρ) := by
        obtain ⟨y,hy⟩ := exists_ne (0 : E)
        refine ⟨⊤,⊥,fun he => hy ?_⟩
        have hmem : y ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
        rw [he] at hmem
        exact (Submodule.mem_bot ℂ).mp hmem
      have hnot : ¬∀ S : Subrepresentation ρ, S = ⊥ ∨ S = ⊤ :=
        fun h => hi ((isSimpleOrder_iff _).mpr ⟨hS,h⟩)
      obtain ⟨S,hS'⟩ := not_forall.mp hnot
      obtain ⟨hnz,hnt⟩ := not_or.mp hS'
      have hs : S.toSubmodule ≠ ⊤ :=
        fun he => hnt (Subrepresentation.toSubmodule_injective he)
      have ht : (orthogonalRep u S).toSubmodule ≠ ⊤ := fun he =>
        hnz (Subrepresentation.toSubmodule_injective ((S.toSubmodule.orthogonal_eq_top_iff).mp he))
      have smaller (V : Subrepresentation ρ) (hv : V.toSubmodule ≠ ⊤) :
          Nonempty (Splitting V.toRepresentation) :=
        ih _ ((Submodule.finrank_lt hv).trans_eq hd) (sub_unitary u V) (sub_noFixed hf V) rfl
      obtain ⟨L⟩ := smaller S hs
      obtain ⟨R⟩ := smaller _ ht
      exact ⟨Splitting.combine u S L R⟩
    · have := not_nontrivial_iff_subsingleton.mp hE
      refine ⟨⟨Empty, Empty.elim, by simp, fun i => i.elim, ?_⟩⟩
      intro k g a b _ x
      rw [Subsingleton.elim x 0]
      simp [form, ContinuousLinearMap.reApplyInnerSelf_apply]

end
end FixedCayley
