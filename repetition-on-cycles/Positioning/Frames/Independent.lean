import Positioning.Frames.Catalogue
import Positioning.Frames.Input

/-!
The orbit of a sampled input generates the entire private subgroup.
Two different inputs may be varied independently in an equation
involving their quotient, in either orientation.
-/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M T : Type} [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype C] [DecidableEq T] {p m L : ℕ} [Fact p.Prime]

variable [Fintype I] [Finite T] {S : Finset (Op A B)} {P : Params A B I N (ZMod p)}
  (hP : Rule m S P) (hs : 1 ∈ S) (label : I → T)

def sample (m : ℕ) (P : Params A B I N (ZMod p)) (label : I → T) (i : I) :=
  entry m (label i) (P.2 i)

include hP hs

theorem Rule.inputs (w : FreeGroup I) (v : I → Triple (B × N) (ZMod p)) :
    eval m label v w ∈ orbitSpan (eval m label P.2 w) := by
  let D : Pattern A B I I := ⟨id,fun _ => 1⟩
  have he : moved D P = P.2 := by
    funext j
    simp [moved,D,push_one]
  have hv : Variation D P v := by
    intro i
    exact Or.inl (fun j h => congrArg (@Prod.fst I (FreeGroup A)) h)
  refine hP D (fun _ => hs) label v hv w _ ?_
  intro g
  rw [he]
  exact (inside (orbitMap (eval m label P.2 w)) g).property

theorem Rule.whole (i : I) :
    localGroup m (B × N) p (label i) ≤ orbitSpan (sample m P label i) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x,rfl⟩
  have he := hP.inputs hs label (FreeGroup.of i) (fun _ => x)
  rw [eval_of,eval_of] at he
  exact he

theorem Rule.two {i j : I} (h : i ≠ j) :
    localGroup m (B × N) p (label i) ⊔ localGroup m (B × N) p (label j) ≤
      orbitSpan ((sample m P label i)⁻¹ * sample m P label j) := by
  let W := (FreeGroup.of i)⁻¹ * FreeGroup.of j
  have he (v : I → Triple (B × N) (ZMod p)) :
      eval m label v W = (entry m (label i) (v i))⁻¹ * entry m (label j) (v j) := by
    unfold W
    rw [map_mul,map_inv,eval_of,eval_of]; rfl
  have ht (x y : Triple (B × N) (ZMod p)) :
      (entry m (label i) x)⁻¹ * entry m (label j) y ∈
        orbitSpan ((sample m P label i)⁻¹ * sample m P label j) := by
    have hh := hP.inputs hs label W (fun k => if k = i then x else y)
    simp only [he,ite_true,ite_eq_right h.symm] at hh
    exact hh
  refine sup_le ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
  · rintro _ ⟨x,rfl⟩
    exact (Subgroup.inv_mem_iff _).mp (by simpa only [entry_zero,mul_one] using ht x 0)
  · rintro _ ⟨x,rfl⟩
    simpa only [SetLike.mem_coe,entry_zero,inv_one,one_mul] using ht 0 x

theorem Rule.reversed {i j : I} (h : i ≠ j) :
    sample m P label i ∈ orbitSpan (sample m P label i * (sample m P label j)⁻¹) := by
  let W := FreeGroup.of i * (FreeGroup.of j)⁻¹
  have hh := hP.inputs hs label W (fun k => if k = i then P.2 i else 0)
  have he (v : I → Triple (B × N) (ZMod p)) (i : I) :
      eval m label v (FreeGroup.of i) = entry m (label i) (v i) := eval_of _ _ _
  simp only [W,map_mul,map_inv,he,ite_true,ite_eq_right h.symm,entry_zero,inv_one,mul_one] at hh
  exact hh

end
end Multiplicity.Frames

