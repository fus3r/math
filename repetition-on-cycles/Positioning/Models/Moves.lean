import Positioning.Models.Density

/-! A group element normalizing the private part permutes exact types.
The extensional form of the last assertion is useful for finite supports. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


theorem move_le {G : Type} [Group G] {D H : Subgroup G} (g : G) :
    move G g D ≤ move G g H ↔ D ≤ H :=
  map_le_map_iff_of_injective (f := (MulAut.conj g : G →* G)) (MulAut.conj g).injective

namespace Tower
variable {T : Tower} {A B D : T.Place} {x y : T.Point}

variable {a b : T.GroupSeq}

theorem Inside.preserves (ha : T.Inside a) : T.Preserving a :=
  ha.mono fun _ hi => Subgroup.le_normalizer hi

theorem Preserving.mul (ha : T.Preserving a) (hb : T.Preserving b) :
    T.Preserving (a*b) := (ha.and hb).mono fun _ h => Subgroup.mul_mem _ h.1 h.2

theorem Preserving.inv (ha : T.Preserving a) : T.Preserving a⁻¹ :=
  ha.mono fun _ hi => Subgroup.inv_mem _ hi

theorem incl_preserves (k : T.CoreSeq) : T.Preserving (T.incl k) :=
  .of_forall fun i => (T.stage i).stable _

theorem Valid.move (hd : T.Valid D) (ha : T.Preserving a) : T.Valid (T.Carries a D) := by
  filter_upwards [hd,ha] with i hi hi'
  exact ((move_le (a i)).mpr hi).trans_eq (move_eq.mpr hi')

theorem carries_cancel (a : T.GroupSeq) (A : T.Place) : T.Carries a (T.Carries a⁻¹ A) = A :=
  funext fun _ => Layers.act_cancel _ _ _

theorem below_move (a : T.GroupSeq) :
    T.Below (T.Carries a⁻¹ A) D ↔ T.Below A (T.Carries a D) := by
  have he (i : ℕ) : move _ (a i)⁻¹ (A i) ≤ D i ↔ A i ≤ move _ (a i) (D i) := by
    rw [← move_le (a i),Layers.act_cancel]
  exact ⟨fun h => h.mono fun i hi => (he i).mp hi,fun h => h.mono fun i hi => (he i).mpr hi⟩

theorem exact_move (ha : T.Preserving a) (hx : x ∈ T.exactAt D) :
    T.act a x ∈ T.exactAt (T.Carries a D) := by
  rw [exact_iff]
  intro A hA
  have he := pr_move (T.Carries a⁻¹ A) a x
  rw [carries_cancel,exact_iff.mp hx _ (hA.move ha.inv),below_move] at he
  rw [he]; split <;> simp

theorem exact_stays (hx : x ∈ T.exactAt D)
    (hy : ∀ᶠ i in along, a i ∈ normalizer (D i : Set (T.G i))) (ha : T.Preserving a) :
    T.act a x ∈ T.exactAt D := by
  have he := exact_move ha hx
  rwa [exact_congr (A := T.Carries a D) (B := D) (hy.mono fun _ hi => move_eq.mpr hi)] at he

theorem action_zero (ha : T.Preserving a) {c e : T.Tag}
    (hx : x ∈ piece c) (hy : y ∈ piece e)
    (h : ¬ ∀ᶠ i in along, move _ (a i) (data c i) = data e i) :
    ⟪T.act a x,y⟫ = 0 :=
  exact_inner ((valid c).move ha) (valid e) (exact_move ha hx) hy h

theorem action_support (ha : T.Preserving a) {c e : T.Tag}
    (hx : x ∈ piece c) (hy : y ∈ piece e) (h : ⟪T.act a x,y⟫ ≠ 0) :
    ∀ᶠ i in along, move _ (a i) (data c i) = data e i :=
  Classical.byContradiction fun hn => h (action_zero ha hx hy hn)

end Tower

end
end Multiplicity.Models

