import Positioning.PulseTerminal

/-! A dynamic sum records the endpoint and the set of all internal labels
introduced so far. Repetitions are legal until the final state is prescribed. -/
namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

theorem snoc_words (g : List (Fin n) → ℝ) (k : ℕ) :
    (∑ w ∈ words n (k+1), g w) = ∑ i : Fin n, ∑ w ∈ words n k, g (w ++ [i]) := by
  have he : words n (k+1) = univ.biUnion (fun i : Fin n =>
        (words n k).image (fun w => w ++ [i])) := by
    ext w
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w i _ => simp [List.append_singleton_inj]
  rw [he, sum_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    exact sum_image (fun _ _ _ _ h => (List.append_singleton_inj.mp h).1)
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro w hi hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,e⟩ := mem_image.mp hj
    exact hij (List.append_singleton_inj.mp e.symm).2

theorem prefix_snoc {l w : List (Fin n)} {i : Fin n} :
    l <+: w ++ [i] ↔ l <+: w ∨ l = w ++ [i] := by
  constructor
  · intro h
    by_cases hl : l.length ≤ w.length
    · left
      apply List.prefix_iff_eq_take.mpr
      simpa only [List.take_append_of_le_length hl] using List.prefix_iff_eq_take.mp h
    right
    apply h.eq_of_length
    have := h.length_le
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega
  · rintro (h|rfl)
    · exact h.trans (List.prefix_append _ _)
    · exact ⟨[], by simp⟩

theorem cap_snoc (x : Word n) (r : ℕ) (w : List (Fin n)) (i : Fin n) :
    cap x r (w ++ [i]) ↔ cap x r w ∧ (delta x (Strip.flip i (endpt x w))).card ≤ r := by
  simp only [cap,prefix_snoc,or_imp,forall_and,forall_eq,endpt_append,endpt]

theorem tests_snoc (A : ℕ → Word n → Prop) (x : Word n) (w : List (Fin n)) (i : Fin n) :
    tests A x (w ++ [i]) ↔ tests A x w ∧ A (w.length+1) (Strip.flip i (endpt x w)) := by
  simp only [tests,prefix_snoc,or_imp,forall_and,forall_eq,endpt_append,endpt,
    List.length_append,List.length_cons,List.length_nil]

def alive (A : ℕ → Word n → Prop) (x : Word n) (R : Finset (Fin n))
    (p : List Step) (L : Finset (Fin n)) (y : Word n) (w : List (Fin n)) : Prop :=
  mark R ∅ w = p ∧ seen R w = L ∧ endpt x w = y ∧ cap x R.card w ∧ tests A x w

open Classical in
def dp (f : Word n → Bool) (A : ℕ → Word n → Prop) (x : Word n)
    (R : Finset (Fin n)) (p : List Step) (L : Finset (Fin n)) (y : Word n) : ℝ :=
  ∑ w ∈ words n p.length, if alive A x R p L y w then wt f x w else 0

variable {f : Word n → Bool} {A : ℕ → Word n → Prop} {x y : Word n}
    {R I L : Finset (Fin n)} {p : List Step}

theorem dp_alive (hn : dp f A x R p L y ≠ 0) : ∃ w, alive A x R p L y w := by
  by_contra! h
  exact hn (sum_eq_zero fun w _ => ite_eq_right (h w))

theorem dp_support (hn : dp f A x R p L y ≠ 0) :
    Disjoint R L ∧ L.card = p.count .birth ∧ (delta x y).card ≤ R.card ∧
    A p.length y ∧ ∀ i ∈ delta x y, i ∈ R ∨ i ∈ L := by
  obtain ⟨w, rfl,rfl,rfl,hc,ht⟩ := dp_alive hn
  rw [mark_birth,mark_length]
  have hw : w <+: w := ⟨[], by simp⟩
  refine ⟨disjoint_seen _ _,rfl,hc _ hw,ht _ hw,?_⟩
  intro i hi
  by_cases hr : i ∈ R
  · exact Or.inl hr
  right
  refine mem_seen.mpr ⟨List.count_pos_iff.mp ?_, hr⟩
  have hm := mem_delta_endpt.mp hi
  omega

theorem dp_terminal (hl : p.length = R.card + 2 * I.card) :
    dp f A x R p I (goalV x R) = amp f A x R I p := by
  classical
  have he : (words n p.length).filter (alive A x R p I (goalV x R)) = halves A x R I p := by
    ext w
    rw [mem_filter, mem_words, mem_halves]
    constructor
    · rintro ⟨hw,hm,hs,hy,hc,ht⟩
      have hd : Disjoint R I := by rw [← hs]; exact disjoint_seen _ _
      exact ⟨hd,counts_of_terminal x (eq_goalV.mp hy) hs (hw.trans hl), hm, hc, ht⟩
    · rintro ⟨hd,hc,hm,ha,ht⟩
      exact ⟨(counts_length hd hc).trans hl.symm, hm, counts_seen hd hc,
        eq_goalV.mpr (counts_delta x hc), ha, ht⟩
  rw [dp, ← sum_filter, he, amp]

theorem amp_zero (hl : p.length ≠ R.card + 2 * I.card) :
    amp f A x R I p = 0 := by
  apply sum_eq_zero
  intro w hw
  obtain ⟨hd,hc,hm,_⟩ := mem_halves.mp hw
  exfalso
  exact hl (by rw [← hm, mark_length, counts_length hd hc])

end
end Pulse
