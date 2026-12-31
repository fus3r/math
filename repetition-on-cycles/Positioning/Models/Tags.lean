import Positioning.Models.Exact

/-! Internal subgroup indices and maximal nonzero projections. The
maximum is taken among bounded integers before the prime limit. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

namespace Tower
variable {T : Tower} {A B D : T.Place} {x y : T.Point}

def relation (T : Tower) : Setoid {D : T.Place // T.Valid D} where
  r A B := ∀ᶠ i in along, A.val i = B.val i
  iseqv := ⟨fun _ => .of_forall fun _ => rfl,
    fun h => h.mono fun _ e => e.symm,
    fun h h' => (h.and h').mono fun _ e => e.1.trans e.2⟩

abbrev Tag (T : Tower) := Quotient (T.relation)

def tag (h : T.Valid D) : T.Tag := Quotient.mk _ ⟨D,h⟩

def data (b : T.Tag) : T.Place := b.out.val

theorem valid (b : T.Tag) : T.Valid (data b) := b.out.property

theorem tag_data (h : T.Valid D) : ∀ᶠ i in along, data (tag h) i = D i :=
  Quotient.mk_out (s := T.relation) ⟨D,h⟩

theorem tag_eq {b c : T.Tag} : b = c ↔ ∀ᶠ i in along, data b i = data c i := by
  refine ⟨fun e => e ▸ .of_forall fun _ => rfl,fun h => ?_⟩
  have he : Quotient.mk T.relation b.out = Quotient.mk T.relation c.out := Quotient.sound h
  rwa [Quotient.out_eq,Quotient.out_eq] at he

theorem tag_ne {b c : T.Tag} (h : b ≠ c) : ∀ᶠ i in along, data b i ≠ data c i :=
  Ultra.neg.mp (mt tag_eq.mpr h)

def piece (b : T.Tag) := T.exactAt (data b)

theorem exact_congr (h : ∀ᶠ i in along, A i = B i) : T.exactAt A = T.exactAt B := by
  have hh (C : T.Place) : T.Below C A ↔ T.Below C B :=
    ⟨fun ha => (ha.and h).mono fun _ hi => hi.1.trans_eq hi.2,
     fun hb => (hb.and h).mono fun _ hi => hi.1.trans_eq hi.2.symm⟩
  ext x
  simp only [exact_iff,hh]

theorem piece_tag (h : T.Valid D) : piece (tag h) = T.exactAt D :=
  exact_congr (tag_data h)

theorem piece_inner {b c : T.Tag} (h : b ≠ c) (hx : x ∈ piece b) (hy : y ∈ piece c) :
    ⟪x,y⟫ = 0 := exact_inner (valid _) (valid _) hx hy (mt tag_eq.mpr h)

def Reaches (x : T.Point) (m : ℕ) :=
  ∃ D : T.Place, T.Valid D ∧ T.pr D x ≠ 0 ∧ ∀ᶠ i in along, m ≤ LocalMix.rank (T.p i) (D i)

theorem Reaches.bound {m : ℕ} (h : Reaches x m) : m ≤ T.r := by
  obtain ⟨D,hd,_,hm⟩ := h
  obtain ⟨i,hi,hi'⟩ := (hd.and hm).exists
  exact hi'.trans ((T.stage i).bounded hi)

theorem maximal (hx : x ≠ 0) : ∃ D : T.Place, T.Valid D ∧ T.pr D x ≠ 0 ∧ T.pr D x ∈ T.exactAt D := by
  have h0 : Reaches x 0 :=
    ⟨⊥,.of_forall fun _ => bot_le,by rwa [pr_bot],.of_forall fun _ => Nat.zero_le _⟩
  let m := Nat.findGreatest (Reaches x) T.r
  obtain ⟨D,hd,he,hm⟩ := Nat.findGreatest_spec (Nat.zero_le T.r) h0
  refine ⟨D,hd,he,exact_iff.mpr fun A ha => ?_⟩
  split
  · exact pr_left ha hd ‹_› x
  · rename_i hn
    rw [pr_join ha hd]
    by_contra h'
    have hh : Reaches x (m+1) := by
      refine ⟨A ⊔ D,ha.sup hd,h',?_⟩
      filter_upwards [hm,ha,hd,Ultra.neg.mp hn] with i hi hi' hj hk
      have hlt : D i < A i ⊔ D i :=
        lt_of_le_not_ge le_sup_right fun hu => hk (le_sup_left.trans hu)
      exact Nat.succ_le_of_lt (hi.trans_lt ((T.stage i).strict (sup_le hi' hj) hlt))
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) hh.bound hh

end Tower

end
end Multiplicity.Models

