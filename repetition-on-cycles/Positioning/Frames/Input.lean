import Positioning.Frames.Expression
import Positioning.Words.OrbitBias

/-! The symmetric private subgroup for a fixed label, parametrised
by all raw triples. Its set of generators and the subgroup are both
stable under the core. -/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M T : Type} [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype C] [DecidableEq T] {p m L : ℕ} [Fact p.Prime]

def entry (m : ℕ) (i : T) (v : Triple N (ZMod p)) : Space m T N p :=
  atom m i (sym (ZMod p) N v)

def inputs (m : ℕ) (N : Type) (p : ℕ) [Fact p.Prime] (i : T) :=
  Set.range (entry (N := N) (p := p) m i)

def localGroup (m : ℕ) (N : Type) (p : ℕ) [Fact p.Prime] (i : T) :=
  Subgroup.closure (inputs m N p i)

omit [Fintype N] [DecidableEq N] in
theorem entry_mem (i : T) (v : Triple N (ZMod p)) :
    entry m i v ∈ localGroup m N p i := Subgroup.subset_closure (Set.mem_range_self _)

omit [Fintype N] [DecidableEq N] in
@[simp] theorem entry_zero (i : T) : entry m i (0 : Triple N (ZMod p)) = 1 := by
  rw [entry,map_zero,atom,coord_zero,letter_zero]

omit [Fintype N] [DecidableEq N] in
theorem local_le {i : T} {s : Finset T} (hi : i ∈ s) :
    localGroup m N p i ≤ letters m s N p := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨v,rfl⟩
  exact atom_mem hi _

theorem rotate_entry (g : CoreGroup N (ZMod p)) (i : T) (v : Triple N (ZMod p)) :
    rotate m T N p g (entry m i v) = entry m i (push g.val v) := by
  rw [rotate_eq,entry,entry,← push_sym]
  exact apply_atom _ _ _

theorem rotate_local (g : CoreGroup N (ZMod p)) {i : T} {x : Space m T N p}
    (hx : x ∈ localGroup m N p i) : rotate m T N p g x ∈ localGroup m N p i := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨v,rfl⟩ := hx
    rw [rotate_entry]
    exact entry_mem _ _
  | one => rw [map_one]; apply Subgroup.one_mem
  | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact Subgroup.mul_mem _ h₁ h₂
  | inv _ _ h => rw [map_inv]; exact Subgroup.inv_mem _ h

theorem rotate_local_iff (g : CoreGroup N (ZMod p)) (i : T) (x : Space m T N p) :
    rotate m T N p g x ∈ localGroup m N p i ↔ x ∈ localGroup m N p i := by
  refine ⟨fun h => ?_,rotate_local g⟩
  have he := rotate_local g⁻¹ h
  rwa [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply] at he

omit [DecidableEq T] in
theorem orbit_rotate (x : Space m T N p) (g : CoreGroup N (ZMod p)) :
    orbitSpan (rotate m T N p g x) = orbitSpan x := by
  have he (y : Space m T N p) (a : CoreGroup N (ZMod p)) :
      orbitSpan (rotate m T N p a y) ≤ orbitSpan y := by
    refine span_le fun b => ?_
    unfold orbitMap
    rw [← MulAut.mul_apply,← map_mul]
    exact (inside (orbitMap y) (b*a)).property
  have hh := he (rotate m T N p g x) g⁻¹
  rw [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply] at hh
  exact le_antisymm (he _ _) hh

end
end Multiplicity.Frames

