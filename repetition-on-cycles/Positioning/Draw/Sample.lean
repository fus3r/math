import Positioning.Draw.Choose

/-! Simultaneous success of the two vector tests, the catalogue,
core mixing, and all admissibility tests. -/
namespace Multiplicity.Draw
open Models Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {A M J L K R Z E : Type} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def orient (e : R ≃ R) : Picks A M J L → (R ≃ R)
  | .inl _ => Equiv.refl _
  | .inr _ => e

def admissible (V : R → Prop) (e : R ≃ R) (P : Ω A M J L K R Z) : Prop :=
  ∀ i, V (orient e i (P.2 i))

variable [Fintype A] [Fintype M] [Fintype J] [Fintype L] [Fintype K] [Fintype R] [Fintype Z]
    [Nonempty R] [Nonempty Z] [DecidableEq A] [DecidableEq M] [DecidableEq J] [DecidableEq L]

theorem invalid (V : R → Prop) (e : R ≃ R) :
    miss (admissible (A := A) (M := M) (J := J) (L := L) (K := K) (Z := Z) V e) ≤
      Fintype.card (Picks A M J L) * miss V := by
  refine (any (fun i (P : Ω A M J L K R Z) => V (orient e i (P.2 i)))).trans ?_
  have he (i : Picks A M J L) :
      miss (fun P : Ω A M J L K R Z => V (orient e i (P.2 i))) = miss V :=
    ((Uniform.equiv (orient e i)).comp (input i)) (fun v => Layers.flag (¬ V v))
  simp only [he,sum_const,card_univ,nsmul_eq_mul,le_refl]

variable [Nonempty A] [Nonempty M] [Nonempty J] [Nonempty L]

theorem sample (F : Bool → K × R → E) (h : Z → M → K)
    (Q U : Ω A M J L K R Z → Prop) (V : R → Prop) (e : K → R ≃ R)
    {δ t a : ℝ} {x : E} (hd : 0 < δ) (ht : 0 < t) (ha : δ ≤ |a|) (hx : ‖x‖ = 1)
    (hs : ∀ i, ⟪F false i,x⟫ = ⟪F true i,x⟫) (he : mean F = a • x)
    (hf : ∀ u v, ‖F u v‖ ≤ 1) (hr : (1/(Fintype.card A:ℝ)) / t^2 < δ^2/4)
    (hq : miss Q < δ^2/16) (hu : miss U < δ^2/16)
    (hv : Fintype.card (Picks A M J L) * miss V < δ^2/16) :
    ∃ b P, Q P ∧ U P ∧ admissible V (e b) P ∧ ‖observed F h P - a • x‖ ≤ t ∧
      δ^2/2 ≤ score F b (e b) P := by
  obtain ⟨b,hb⟩ := large F hx hs hd ha he
  let W (P : Ω A M J L K R Z) := Q P ∧ U P ∧ admissible V (e b) P
  have hw : miss W < δ^2/4 := by
    refine lt_of_le_of_lt (fails Q (fun P => U P ∧ admissible V (e b) P)) ?_
    have h' := (fails U (admissible V (e b))).trans
      (add_le_add le_rfl (invalid V (e b)))
    linarith [sq_nonneg δ]
  have hm := (div_le_div_of_nonneg_right
    (residual (A := A) (J := J) (L := L) F h hf) (sq_nonneg t)).trans_lt hr
  rw [he] at hm
  obtain ⟨P,⟨h₁,h₂,h₃⟩,h₄,h₅⟩ := choose ht W _ (score F b (e b)) hw hm
    (score_bound F b (e b) hf) (hb.trans_eq (score_mean F b (e b)).symm)
  exact ⟨b,P,h₁,h₂,h₃,h₄,h₅⟩

end
end Multiplicity.Draw

