import Positioning.Words.Language

/-!
The insertion lemma, including the two end gaps. Splitting at any
distinguished letter gives a budget of one gap per occurrence plus one.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {I D : Type*} {m : ℕ}

variable [DecidableEq I] {w : Text I D} {i : I} {s : Finset I}

theorem Gaps.cost (h : Gaps m i w) (hs : Over s w) :
    w.length < (hits i w + 1) * (m+1)^(s.erase i).card := by
  induction hn' : hits i w using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hn : n = 0
    · have ha := hits_zero.mp (hn'.trans hn)
      rw [hn,zero_add,one_mul]
      exact (h w (infix_refl _) ha).bound _ fun a hw => Finset.mem_erase.mpr ⟨ha a hw,hs a hw⟩
    have hh : 0 < hits i w := by omega
    obtain ⟨a,ha,he⟩ := countP_pos_iff.mp hh
    have hai : a.1 = i := of_decide_eq_true he
    obtain ⟨u,v,rfl⟩ := mem_iff_append.mp ha
    rw [hits_append,show hits i (a::v) = hits i v + 1 by simp [hits,hai]] at hn'
    have hu := ih (hits i u) (by omega) (h.infix (prefix_append u _).isInfix)
      (fun x hx => hs x (mem_append_left _ hx)) rfl
    have hv := ih (hits i v) (by omega)
      (h.infix ((suffix_cons a v).isInfix.trans (suffix_append _ _).isInfix))
      (fun x hx => hs x (mem_append_right _ (mem_cons_of_mem _ hx))) rfl
    rw [length_append,length_cons,show n + 1 = (hits i u + 1) + (hits i v + 1) by omega,
      Nat.add_mul]
    omega

theorem Gaps.allowed (h : Gaps m i w) (hn : hits i w ≤ m) : Allowed m w := by
  intro v hv s hs
  by_cases hi : i ∈ s
  · have he := (h.infix hv).cost hs
    have hc := (hits_infix (i := i) hv).trans hn
    rw [← Finset.card_erase_add_one hi, pow_succ, Nat.mul_comm]
    exact he.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_succ hc))
  · exact (h v hv fun a ha he => hi (he ▸ hs a ha)).bound _ hs

end
end Multiplicity.Words

