import Positioning.Ultra.Bridge

/-! Prime-limit form of the commuting estimate. An off-diagonal
orbit bound on the lifted vector alone is sufficient. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G : ℕ → Type} [∀ i, Group (G i)] {I J L : Type}
variable {B : Type} {k : ℕ}
variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {π : ∀ i, Rep (G i) (E i)} {ρ : Rep (Product G) X}
namespace Bridge
variable (R : Bridge π ρ)
variable [Fintype L] [Nonempty L] [Fintype B] [Nonempty B] [Fintype J] [Nonempty J]
  [DecidableEq B] [DecidableEq J] [∀ i, FiniteDimensional ℝ (E i)] [∀ i, Finite (G i)]
  {W : Bundle G B J L} (V : Fibres W) [∀ i, Fintype (V.core i).K]

def Decay (Y : ∀ i, L → G i) : Prop :=
  ∀ j k, pushed Y j ≠ pushed Y k → ∀ a : ∀ i, G i, ∀ {f x}, R.rel f x →
    Tendsto (fun i => coreAverage (π i) (V.core i).K
      (transport (a i) (Y i j) * (transport (a i) (Y i k))⁻¹) (f i)) along (𝓝 0)

omit [Nonempty L] [Fintype B] [Nonempty B] [Fintype J] [Nonempty J]
  [DecidableEq B] [DecidableEq J] [∀ i, FiniteDimensional ℝ (E i)] [∀ i, Finite (G i)] in
theorem finite_decay {Y : ∀ i, L → G i} (hd : R.Decay V Y) (a : ∀ i, G i)
    {f x} (hx : R.rel f x) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in along, ∀ j k, Y i j ≠ Y i k →
      |coreAverage (π i) (V.core i).K
        (transport (a i) (Y i j) * (transport (a i) (Y i k))⁻¹) (f i)| ≤ t := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  by_cases he : pushed Y j = pushed Y k
  · exact (push_eq.mp he).mono fun _ hi hn => (hn hi).elim
  have hh := (hd _ _ he a hx).abs
  rw [abs_zero] at hh
  exact (hh.eventually_le_const ht).mono fun _ hi _ => hi

theorem power (rev : Equiv.Perm (B × J))
    (hr : ∀ i, (W.walk i).joint.Reversal rev)
    {ε : ℝ} (he : 0 ≤ ε) (hm : ∀ i, Mixing (V.core i).shift ε)
    {Y : ∀ i, L → G i} (hy : ∀ᶠ i in along, Distinct (Y i))
    (hd : R.Decay V Y) :
    V.limitCore.PowerBound ρ rev (pushed Y) ε (1/Fintype.card L) := by
  intro s hs a c hc hq x hx n
  obtain ⟨a,rfl⟩ := push_surj a
  obtain ⟨f,hf,hf'⟩ := R.unit x hx
  have ho := R.orbit_lift Y a c hf
  have hu := R.finite_decay V hd a ho (by positivity : 0 < 1 / (Fintype.card L : ℝ))
  apply le_of_tendsto ((R.norm (R.powers W s ho n)).pow 4)
  filter_upwards [V.silent hq,mask hc,hu,hy] with i hqi hci hui hyi
  exact (V.core i).pointwise (π i) rev (Y i) (fun _ _ => rfl) (hr i) he (hm i)
    (by positivity) hyi hs (a i) hci hqi (hf' i) (fun j k _ _ => hui j k) n

end Bridge

end
end Multiplicity.Ultra

