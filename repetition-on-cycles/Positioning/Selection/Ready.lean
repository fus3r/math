import Positioning.Selection.Parameters
import Positioning.Frames.Frequency

/-! The finite specialization test costs a vanishing fraction of
samples, in the same order of parameters as the prime cutoff. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {A B M J L N T E : Type} [Fintype A] [Fintype M] [Fintype J] [Fintype L]
    [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] {m p : ℕ} [Fact p.Prime]
    {ε δ t : ℝ} {D : Directions A B M} {S : Finset (Op A B)}

open Words Layers Differences
set_option synthInstance.maxSize 1024

def Typical (m : ℕ) (S : Finset (Op A B)) (N I : Type)
    [Fintype N] [DecidableEq N] [Fintype I] (p : ℕ) [Fact p.Prime] (η : ℝ) :=
  (𝔼 P : Params A B I N (ZMod p), flag (¬ Frames.Rule m S P)) < η

theorem rule_frequency (A B I : Type) [Fintype A] [Fintype B] [DecidableEq B] [Fintype I]
    (hb : Even (Fintype.card B)) (S : Finset (Op A B)) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ r, ∀ (N : Type) [Fintype N] [DecidableEq N], r ≤ Fintype.card N →
      ∀ᶠ p in atTop, ∀ [Fact p.Prime], Room (B × N) p (depth m I) →
        Typical m S N I p η := by
  let d := depth m I
  let C := Fin (2*d)
  obtain ⟨r,hr⟩ := Frames.frequency (Frames.catalogue I S) C d
  refine ⟨r,?_⟩
  intro N _ _ hn
  obtain ⟨k,hk⟩ := hr N hn
  filter_upwards [(failure_limit tendsto_id k).eventually_lt_const hη] with p hp
  intro _ R
  unfold Typical
  refine lt_of_le_of_lt (le_trans ?_ (hk p)) hp
  apply expect_le_expect
  intro P _
  by_cases hu : Frames.Universal (Frames.catalogue I S) C d P
  · have hh : Frames.Rule m S P := Frames.rule (C := C) hb R (by simp [C,d]) le_rfl hu
    simp [flag,hu,hh]
  simp only [flag,hu,not_false_eq_true,ite_true]
  split <;> norm_num

structure Ready (N : Type) [Fintype N] [DecidableEq N] (D : Directions A B M)
    (J : Type) [Fintype J] (q m p : ℕ) [Fact p.Prime] (ε δ t : ℝ) : Prop where
  room : Room (B × N) p (depth m (Picks A M J (Fin (q+1))))
  field : depth m (Near A M J) < p
  char : m < p
  catalog : Typical m (D.vocab q) N (Picks A M J (Fin (q+1))) p (δ^2/16)
  cutoff : IsEmpty (Witness N D J (Fin (q+1)) m p (D.vocab q) ε δ t)

variable [Nonempty A] [Nonempty M] [Nonempty J] [Nonempty B]
  [DecidableEq A] [DecidableEq M] [DecidableEq J]

theorem Tuning.ready (h : Tuning A J δ ε t) (hd : 0 < δ) (D : Directions A B M)
    (hb : Even (Fintype.card B)) (m : ℕ) :
    ∃ q r, ∀ (N : Type) [Fintype N] [DecidableEq N], r ≤ Fintype.card N →
      ∀ᶠ p in atTop, ∀ [Fact p.Prime], Ready N D J q m p ε δ t := by
  obtain ⟨γ,hg,hg',hg'',ha,hj,he⟩ := h.paths
  obtain ⟨q,hq⟩ := exclude D (depth m (Near A M J)+1) hd hg hg' hg'' ha hj h.positive.le he
  let I := Picks A M J (Fin (q+1))
  let d := depth m I
  obtain ⟨r,hr⟩ := rule_frequency A B I hb (D.vocab q) m (show 0 < δ^2/16 by positivity)
  refine ⟨q,max r (2*(2*d+1)),?_⟩
  intro N _ _ hn
  obtain ⟨n,hn'⟩ := cutoff N hd h.radius h.small h.bad hq
  have hw : 2*(2*d+1) ≤ Fintype.card (B × N) := by
    rw [Fintype.card_prod]
    exact (le_max_right _ _).trans (hn.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos))
  have hf := (failure_limit tendsto_id (2*d)).add (failure_limit tendsto_id (Fintype.card (B × N)))
  filter_upwards [hr N ((le_max_left _ _).trans hn),eventually_ge_atTop n,
    eventually_gt_atTop d,eventually_gt_atTop m,eventually_gt_atTop (depth m (Near A M J)),
    hf.eventually_lt_const (by norm_num : (0:ℝ)+0 < 1)] with p hp hpn hpd hpm hpf hpe
  intro _
  have hR : Room (B × N) p d := ⟨hpd,hw,hpe⟩
  exact ⟨hR,hpf,hpm,hp hR,hn' p hpn⟩

end
end Multiplicity.Selection


