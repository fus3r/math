import Positioning.Script.Pairs

/-! Lift a relation on the sample to any iterated comparison template.
All core factors cancel in the ratio of the two runs. -/
namespace Multiplicity.Script
open Models Stack Finset
open Frames (Op Pattern)
open scoped BigOperators Classical
noncomputable section

variable {A B M J L I G H : Type} [Group G] [Group H] {k : ℕ}

namespace Data
variable {W : Walk G (Base A M) J} {D : Directions A B M}
    {C : Core W.joint} {Y : L → G} {s : Idx A M J → Set G}
    (P : Data D C Y s)

variable {R : Subgroup (G × G)} {φ : G →* G}

def Covers (R : Subgroup (G × G)) (φ : G →* G) (S : Finset (Op A B)) :=
  ∀ i o, o ∈ S → Pair R (P.entry (.inl i) o) (φ (P.entry (.inl i) o))

theorem Covers.mono {P : Data D C Y s} {S T : Finset (Op A B)} (h : P.Covers R φ T)
    (hs : S ⊆ T) : P.Covers R φ S := fun _ _ ho => h _ _ (hs ho)

theorem covered (b : Path (Base A M) k) (i : Path J k)
    (h : P.Covers R φ (D.places b)) :
    Pair R (join (C.full (zip b i))) (φ (join (C.full (zip b i)))) := by
  rw [map_join]
  apply Pair.path
  intro t
  rw [P.full]
  have hs := (h (pos (b t,i t)) _ (mem_image_of_mem (D.location b) (mem_univ t))).oriented
    (b t).1.2
  simpa only [sign,apply_ite φ,map_inv] using hs

theorem compared (b : Path (Base A M) k) (i j : Path J k)
    (h : P.Covers R φ (D.places b)) :
    Pair R (W.run b i * (W.run b j)⁻¹) (φ (W.run b i * (W.run b j)⁻¹)) := by
  rw [P.ratio,map_mul,map_inv]
  exact (P.covered b i h).mul (P.covered b j h).inv

theorem tests (f : Test (Base A M) J) (h : P.Covers R φ (D.support f)) (l : L) (Z : L → G)
    (hz : Pair R (Y l) (φ (Z l))) :
    Pair R (f.right W) (φ (f.right W)) ∧ Pair R (f.eval W Y l) (φ (f.eval W Z l)) := by
  induction f with
  | start => exact ⟨by rw [Test.right,map_one]; exact Pair.one _,hz⟩
  | compare f b i j ih =>
    rw [Directions.support] at h
    obtain ⟨hw,hy⟩ := ih (h.mono subset_union_left)
    have hc := P.compared b i j (h.mono subset_union_right)
    constructor
    · rw [Test.right,nextWord,mul_assoc _ (W.run b i),map_mul,map_mul,map_inv]
      exact (hw.inv.mul hc).mul hw
    · simp only [Test.eval,nextTest]
      rw [map_mul,map_mul,map_mul,map_mul,map_mul,
        map_inv,map_inv,map_inv]
      exact (hw.inv.mul (((hy.inv.mul hc).mul hy).mul hc.inv)).mul hw

theorem erasure (W : Walk G (Base A M) J) (f : Test (Base A M) J) (l : L) :
    f.eval W (fun _ : L => 1) l = 1 := by
  induction f with
  | start => rfl
  | compare f b i j ih =>
    simp only [Test.eval,ih,next_eq]
    simp [transport]

end Data

end
end Multiplicity.Script

