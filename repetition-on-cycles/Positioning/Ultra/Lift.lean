import Positioning.Ultra.Limit

/-! Working with arbitrary representatives of vectors. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {f g : ∀ i, E i}
variable {x y z : Space E}

def mk (f : ∀ i, E i) (h : Bdd f) : Space E := Submodule.Quotient.mk ⟨f,h⟩

def Lift (f : ∀ i, E i) (x : Space E) : Prop := ∃ h : Bdd f, mk f h = x

theorem Lift.mk (f : ∀ i, E i) (h : Bdd f) : Lift f (Ultra.mk f h) := ⟨h,rfl⟩

theorem exists_lift (x : Space E) : ∃ f, Lift f x := by
  obtain ⟨⟨f,h⟩,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨f,h,rfl⟩

def rep (x : Space E) := (exists_lift x).choose

theorem represents (x : Space E) : Lift (rep x) x := (exists_lift x).choose_spec

namespace Lift

theorem bdd (h : Lift f x) : Bdd f := h.choose

theorem eq (h : Lift f x) (h' : Lift g y) :
    x = y ↔ Tendsto (fun i => ‖f i - g i‖) along (𝓝 0) := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := h'
  exact Submodule.Quotient.eq _

theorem unique (h : Lift f x) (h' : Lift f y) : x = y := by
  rw [h.eq h']; simp

theorem congr (h : Lift f x) (he : ∀ᶠ i in along, f i = g i) : Lift g x := by
  obtain ⟨c,hc⟩ := h.bdd
  have hh : Bdd g := ⟨c,(hc.and he).mono fun _ hi => hi.2 ▸ hi.1⟩
  have hm := Lift.mk g hh
  exact ⟨hh,(hm.eq h).mpr (tendsto_const_nhds.congr' (he.mono fun _ hi => by simp [hi]))⟩

theorem zero : Lift (fun i => (0 : E i)) 0 := ⟨Bdd.zero,rfl⟩

theorem is_zero (h : Lift f x) :
    x = 0 ↔ Tendsto (fun i => ‖f i‖) along (𝓝 0) := by
  simpa only [sub_zero] using h.eq zero

theorem add (h : Lift f x) (h' : Lift g y) : Lift (fun i => f i + g i) (x+y) := by
  obtain ⟨hf,rfl⟩ := h
  obtain ⟨hg,rfl⟩ := h'
  exact ⟨hf.add hg,rfl⟩

theorem smul (h : Lift f x) (c : ℝ) : Lift (fun i => c • f i) (c • x) := by
  obtain ⟨hf,rfl⟩ := h
  exact ⟨hf.smul c,rfl⟩

theorem neg (h : Lift f x) : Lift (fun i => -f i) (-x) := by
  simpa using h.smul (-1)

theorem sub (h : Lift f x) (h' : Lift g y) : Lift (fun i => f i - g i) (x-y) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem inner_zero (h : Lift f 0) (h' : Lift g y) :
    Tendsto (fun i => ⟪f i,g i⟫) along (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (.of_forall fun i => norm_inner_le_norm (f i) (g i))
  simpa only [zero_mul] using (h.is_zero.mp rfl).mul h'.bdd.norm

theorem inner_eq {f' : ∀ i, E i} (h : Lift f x) (h₁ : Lift f' x) (h₂ : Lift g y) :
    limit (fun i => ⟪f i,g i⟫) = limit (fun i => ⟪f' i,g i⟫) := by
  have he := (h.sub h₁)
  rw [sub_self] at he
  have hh := he.inner_zero h₂
  simp only [inner_sub_left] at hh
  exact sub_eq_zero.mp (tendsto_nhds_unique ((h.bdd.inner h₂.bdd).sub (h₁.bdd.inner h₂.bdd)) hh)

end Lift

end
end Multiplicity.Ultra

