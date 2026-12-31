import Positioning.Selection.Sequence

/-! The concrete sample has all the input and specialization
properties used by the finite quotient argument. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {A B M J L N T E : Type} [Fintype A] [Fintype M] [Fintype J] [Fintype L]
    [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] {m p : ℕ} [Fact p.Prime]
    {ε δ t : ℝ} {D : Directions A B M} {S : Finset (Op A B)}

open Words
variable [DecidableEq T]

theorem gen_mem (a : T) (x : Triple N (ZMod p)) :
    gen m a x ∈ localPart m N p a := Subgroup.mem_map_of_mem _ (Frames.entry_mem _ _)

theorem inv_closed (hm : m < p) (a : T) (x : Total m T N p) (hx : x ∈ opts m N p a) :
    x⁻¹ ∈ opts m N p a := by
  obtain ⟨v,rfl⟩ := hx
  exact ⟨-v,(gen_inv (char_ok hm) _ _).symm⟩

theorem move_closed (a : T) (x : Total m T N p) (hx : x ∈ opts m N p a)
    (k : CoreGroup N (ZMod p)) : moved (root m T N p k) x ∈ opts m N p a := by
  obtain ⟨v,rfl⟩ := hx
  exact ⟨_,(gen_rotate k _ _).symm⟩

theorem transport_closed (a : T) (k : CoreGroup N (ZMod p)) (x : Total m T N p)
    (hx : x ∈ opts m N p a) : transport (root m T N p k) x ∈ opts m N p a := by
  simpa only [moved,transport,map_inv,inv_inv] using move_closed a x hx k⁻¹

omit [Fintype A] [Fintype M] [Fintype J] [Fintype L] in
theorem step_closed (hm : m < p) (s : A × M → CoreGroup N (ZMod p))
    (label : Picks A M J L → T) (x : Picks A M J L → Triple N (ZMod p))
    (j : Idx A M J) : part (root m T N p) s (fun a => gen m (label a) (x a)) j ∈
      opts m N p (label (.inl (pos j))) := by
  rw [part]
  split
  · exact Set.mem_range_self _
  exact move_closed _ _ (inv_closed hm _ _ (Set.mem_range_self _)) _

open Words
namespace Sequence
variable {pr : ℕ → ℕ} [∀ i, Fact (pr i).Prime]
  (V : ∀ i, Witness N D J L m (pr i) S ε δ t)
  (hg : Tendsto pr along atTop)

def rich : Rich (sample V hg) D S where
  set i j := opts m (B × N) (pr i) ((V i).label j)
  one _ _ := ⟨0,gen_zero _⟩
  small i j := by
    rintro _ ⟨x,rfl⟩
    exact gen_mem _ _
  sample i := step_closed (V i).char _ _ _
  stable i j := transport_closed ((V i).label j)
  inv i j := inv_closed (V i).char _
  θ i := Frames.act (V i).P.1
  token _ _ := rfl
  law i := Script.law (V i).rule (V i).label

end Sequence

end
end Multiplicity.Selection


