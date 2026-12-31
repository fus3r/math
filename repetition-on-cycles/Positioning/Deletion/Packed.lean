import Positioning.Deletion.Ambient
import Positioning.Alphabet.AlphabetGraph

/-! The projected lower bound for the actual distinct-spectrum labels,
with the original denominator and arbitrary weights. -/
namespace Multiplicity.Deletion
open Finset Models Quasirandom
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open Words Words.Construction MultiplicityAudit MultiplicityAudit.AlphabetCut Cayley
variable {M n p : ℕ} [Fact p.Prime] {δ d : ℝ}


theorem packed_ambient (hp : (2*M+1)^2 < p) (hn : n ≤ p)
    (hu : Sample (K n p) (eta ((2*M+1)^2) p) d)
    (h : Weighted.Every (step M n p) (priv M n p) δ) :
    UniformLower (fun i x => x * step M n p i) (δ+d) := by
  let _ := packed_nonempty n p hn
  obtain ⟨I,fi,ni,s,ε,r,hr,hm,he,ht⟩ := hu
  refine ambient (step M n p) (priv M n p) (fun i => left_mem M n p i.val) (fun i => private_iff M n p i.val) h ?_
  intro w hw hw' x
  let π := leftRep (coreAction M n p)
  let ρ := coreRep (coreAction M n p)
  let D := localH M n p
  have hc (i) : Commutes π (D i) ρ := commute (Transfer.right (GroupSpace M n p)) (D i) (private_iff M n p (packing n p i).val)
  have ha (i j) : Near π (D i) (D j) (eta ((2*M+1)^2) p) :=
    private_near π hp (packing n p i).val (packing n p j).val
  have hh := lower π D ρ (eta_nonneg ((2*M+1)^2) p) hc ha hr hm he (w ∘ packing n p)
    (fun i => hw _) (fun i => hw' _) x
  refine (mul_le_mul_of_nonneg_right (neg_le_neg ht) (sq_nonneg _)).trans (hh.trans_eq ?_)
  exact Fintype.expect_equiv (packing n p) _ _ (fun _ => rfl)

theorem reindex_lower {I J G : Type} [Fintype I] [Fintype J] [Group G] [Fintype G]
    (e : J ≃ I) (s : I → G) (h : UniformLower (fun i x => x * s i) δ) :
    UniformLower (fun j x => x * s (e j)) δ := by
  intro w hw hw' f
  refine (h (w ∘ e.symm) (fun i => hw _) (fun i => hw' _) f).trans_eq ?_
  unfold weighted
  symm
  exact Fintype.expect_equiv e _ _ fun j => by rw [Function.comp_apply,e.symm_apply_apply]

theorem restrict_lower {I G : Type} [Fintype I] [Group G] [Fintype G]
    (U : Subgroup G) [Fintype U] (s : I → U)
    (h : UniformLower (fun i (x : G) => x * s i) δ) :
    UniformLower (fun i (x : U) => x * s i) δ := by
  intro w hw hw' f
  have hh := h w hw hw' (f ∘ within U)
  rw [show pair (f ∘ within U) (f ∘ within U) = pair f f from
    within_mean U (fun x => f x * f x)] at hh
  refine hh.trans_eq (expect_congr rfl fun i _ => ?_)
  simp only [Cayley.pair,Function.comp_apply,within_mul]
  rw [within_mean U (fun x => f x * f (x * s i))]

theorem packed (hp : (2*M+1)^2 < p) (hn : n ≤ p)
    (hu : Sample (K n p) (eta ((2*M+1)^2) p) d)
    (h : Weighted.Every (step M n p) (priv M n p) δ) :
    UniformLower (fun i (x : grp M n p) => x * colorStep M n p i) (δ+d) :=
  restrict_lower (grp M n p) (colorStep M n p)
    (reindex_lower (packing n p) _ (packed_ambient hp hn hu h))

end
end Multiplicity.Deletion

