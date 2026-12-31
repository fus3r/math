import Positioning.Residue.Lifts

/-! The finite core remains faithful in the normalizer quotient.
Hence its scalar gap and its orbit law transport without any loss. -/
namespace Multiplicity.Residue
open Filter Topology Subgroup Finset Models Ultra
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G K E : Type} [Group G] [Group K] {D U : Subgroup G} {κ : K →* G}

theorem change_group [Fintype K] [Fintype G] {I : Type} [Fintype I] (e : K ≃* G)
    {s : I → K} {ε : ℝ} (h : Mixing s ε) : Mixing (fun i => e (s i)) ε := by
  intro f hf
  have he (u : G → ℝ) : (𝔼 k, u (e k)) = 𝔼 g, u g :=
    Fintype.expect_equiv e.toEquiv _ _ fun _ => rfl
  have hh := h (fun k => f (e k)) ((he f).trans hf)
  rw [← he,← he (fun g => f g ^ 2)]
  simpa only [scalar,map_mul] using hh

open Models.Tower
variable {T : Tower}

namespace Region
variable (R : Region T)

def core (i : ℕ) := into (R.good i) (T.stage i).stable

def equiv (i : ℕ) : T.K i ≃* (R.core i).range :=
  MulEquiv.ofBijective (R.core i).rangeRestrict
    ⟨fun _ _ h => injective _ _ (T.stage i).faithful (R.valid i) (congrArg Subtype.val h),
     MonoidHom.rangeRestrict_surjective _⟩

theorem conjugate (i : ℕ) (g : T.K i) (a : R.Q i) (x : R.F i) :
    (R.finiteRep i (transport ((R.equiv i g⁻¹ : (R.core i).range) : R.Q i) a) x : T.E i) =
      T.π i (Layers.conj _ (T.κ i g) (raw a).val) x := by
  let h := coreIn (R.good i) (T.stage i).stable g
  have he : (↑(R.equiv i g⁻¹) : R.Q i) = (reduce h)⁻¹ := map_inv (R.core i) g
  rw [he,transport,inv_inv]
  have hh : reduce h * a * (reduce h)⁻¹ = reduce (h*raw a*h⁻¹) := by
    rw [map_mul,map_mul,map_inv,reduce_raw]
  rw [hh]
  exact rep_reduce _ _ _

theorem core_average (i : ℕ) [Fintype (R.core i).range] (a : R.Q i) (x : R.F i) :
    coreAverage (R.finiteRep i) (R.core i).range a x =
      ⟪(x:T.E i),avg (fun g => T.π i (Layers.conj _ (T.κ i g) (raw a).val) x)⟫ := by
  rw [coreAverage,inner_avg]
  symm
  refine Fintype.expect_equiv ((Equiv.inv _).trans (R.equiv i).toEquiv) _ _ fun g => ?_
  rw [Submodule.coe_inner]
  exact congrArg (fun y : T.E i => ⟪(x:T.E i),y⟫) (R.conjugate i g a x).symm

end Region

end
end Multiplicity.Residue

