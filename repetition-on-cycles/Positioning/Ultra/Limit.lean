import Positioning.Multiplicity.Hilbert
import Mathlib.Topology.Ultrafilter

/-! A fixed nonprincipal limit for the prime parameter in §5. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


abbrev ultra := Ultrafilter.of (atTop : Filter ℕ)
abbrev along := (ultra : Filter ℕ)

theorem late {P : ℕ → Prop} (h : ∀ᶠ i in atTop, P i) : ∀ᶠ i in along, P i :=
  h.filter_mono (Ultrafilter.of_le _)

theorem neg {P : ℕ → Prop} : (¬ ∀ᶠ i in along, P i) ↔ ∀ᶠ i in along, ¬ P i :=
  Filter.not_eventually.trans Ultrafilter.frequently_iff_eventually

theorem decide (P : ℕ → Prop) : (∀ᶠ i in along, P i) ∨ ∀ᶠ i in along, ¬ P i :=
  or_iff_not_imp_left.mpr neg.mp

theorem select {I : Type} [Finite I] {P : ℕ → I → Prop}
    (h : ∀ᶠ i in along, ∃ t, P i t) : ∃ t, ∀ᶠ i in along, P i t := by
  by_contra! h'
  obtain ⟨i,⟨t,ht⟩,ht'⟩ := (h.and (eventually_all.mpr fun t => h' t)).exists
  exact ht' t ht

def limit (x : ℕ → ℝ) : ℝ := limUnder along x

theorem converges {x : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in along, ‖x i‖ ≤ C) :
    Tendsto x along (𝓝 (limit x)) := by
  have he : Set.Icc (-C) C ∈ ultra.map x := h.mono (fun _ hx => abs_le.mp (by simpa using hx))
  obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds' _ he
  have hh : Tendsto x along (𝓝 y) := hy
  rwa [limit,hh.limUnder_eq]

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)]
  {f g : ∀ i, E i}

def Bdd (f : ∀ i, E i) := ∃ C : ℝ, ∀ᶠ i in along, ‖f i‖ ≤ C

theorem bdd_of_limit {c : ℝ} (h : Tendsto (fun i => ‖f i‖) along (𝓝 c)) : Bdd f :=
  ⟨c+1,(h.eventually_lt_const (by linarith : c < c+1)).mono fun i hi => hi.le⟩

theorem Bdd.norm (h : Bdd f) :
    Tendsto (fun i => ‖f i‖) along (𝓝 (limit fun i => ‖f i‖)) := by
  obtain ⟨c,hc⟩ := h
  exact converges (C := c) (by simpa using hc)

theorem Bdd.inner [∀ i, InnerProductSpace ℝ (E i)] (h : Bdd f) (h' : Bdd g) :
    Tendsto (fun i => ⟪f i,g i⟫) along (𝓝 (limit fun i => ⟪f i,g i⟫)) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := h'
  apply converges (C := c*d)
  filter_upwards [hc,hd] with i hi hj
  exact (norm_inner_le_norm _ _).trans (mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi))

theorem Bdd.zero : Bdd (fun i => (0 : E i)) := ⟨0,by simp⟩

theorem Bdd.add (h : Bdd f) (h' : Bdd g) : Bdd (fun i => f i + g i) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := h'
  exact ⟨c+d,(hc.and hd).mono fun _ hi => (norm_add_le _ _).trans (add_le_add hi.1 hi.2)⟩

variable [∀ i, InnerProductSpace ℝ (E i)]

theorem Bdd.smul (h : Bdd f) (a : ℝ) : Bdd (fun i => a • f i) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨‖a‖*c,hc.mono fun _ hi => (norm_smul _ _).le.trans
    (mul_le_mul_of_nonneg_left hi (norm_nonneg _))⟩

variable (E)
def bounded : Submodule ℝ (∀ i, E i) where
  carrier := {f | Bdd f}
  zero_mem' := Bdd.zero
  add_mem' := fun h h' => Bdd.add h h'
  smul_mem' := fun a _ h => Bdd.smul h a

def null : Submodule ℝ (bounded E) where
  carrier := {x | Tendsto (fun i => ‖x.val i‖) along (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (.of_forall fun i => norm_add_le (x.val i) (y.val i)) ?_
    simpa only [zero_add] using Tendsto.add hx hy
  smul_mem' := by
    intro c x hx
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (.of_forall fun i => norm_smul_le c (x.val i)) ?_
    simpa only [mul_zero] using Tendsto.const_mul ‖c‖ hx

def Space := (bounded E) ⧸ null E

instance : AddCommGroup (Space E) :=
  inferInstanceAs (AddCommGroup ((bounded E) ⧸ null E))

instance : Module ℝ (Space E) :=
  inferInstanceAs (Module ℝ ((bounded E) ⧸ null E))

end
end Multiplicity.Ultra

