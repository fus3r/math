import Positioning.LocalMix.Phase

/-! Working modulo the kernel on the cyclic representation of v. -/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open ZMod AddChar
variable (ρ : G →* Equiv.Perm X)
open scoped commutatorElement

def kernel (v : X → ℂ) : Subgroup G where
  carrier := {g | Acts ρ g v 1}
  one_mem' := fun t => by rw [shift_one,one_smul]
  mul_mem' {a b} ha hb := by
    change Acts ρ a v 1 at ha
    change Acts ρ b v 1 at hb
    intro t
    rw [shift_mul,hb,one_smul,ha,one_smul]
  inv_mem' {a} ha := by
    change Acts ρ a v 1 at ha
    intro t
    have hh := congrArg (shift ρ a⁻¹) (ha t)
    simpa only [one_smul,← shift_mul,inv_mul_cancel_left] using hh.symm

def Pure (p : ℕ) [Fact p.Prime] (v : X → ℂ) (a : G) :=
  ∃ j : ZMod p, Acts ρ a v (stdAddChar j)

variable {ρ} {v : X → ℂ} {a b : G} {A : Subgroup G}

theorem mem_kernel (ha : a ∈ kernel ρ v) (g : G) :
    shift ρ a (shift ρ g v) = shift ρ g v := (show Acts ρ a v 1 from ha) g |>.trans (one_smul _ _)

theorem kernel_band (ρ : G →* Equiv.Perm X) (v : X → ℂ) (a : G) (j : ZMod p) :
    kernel ρ v ≤ kernel ρ (band ρ a v j) :=
  fun _ h => (show Acts ρ _ v 1 from h).pass _ _

theorem Pure.pass (h : Pure ρ p v a) (b : G) (j : ZMod p) :
    Pure ρ p (band ρ b v j) a := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.pass _ _⟩

theorem Mode.acts {j : ZMod p} (h : Mode ρ a v j) (ha : a ∈ A)
    (hc : ⁅A,⊤⁆ ≤ kernel ρ v) : Acts ρ a v (stdAddChar j) := by
  intro t
  have ht := hc (Subgroup.commutator_mem_commutator ha (Subgroup.mem_top t))
  rw [← shift_mul,show a*t = ⁅a,t⁆ * (t*a) by rw [commutatorElement_def]; group,
    shift_mul,mem_kernel ht,shift_mul,h,shift_smul]

theorem central_band (ha : a ∈ A) (he : a^p = 1) (hc : ⁅A,⊤⁆ ≤ kernel ρ v)
    (j : ZMod p) : Acts ρ a (band ρ a v j) (stdAddChar j) :=
  (band_mode ρ he v j).acts ha (hc.trans (kernel_band _ _ _ _))

theorem Pure.witness (h : Pure ρ p v a) (ha : a ∉ kernel ρ v) :
    ∃ j : ZMod p, j ≠ 0 ∧ Acts ρ a v (stdAddChar j) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j,?_,hj⟩
  rintro rfl
  rw [map_zero_eq_one] at hj
  exact ha hj

end
end Multiplicity.LocalMix
