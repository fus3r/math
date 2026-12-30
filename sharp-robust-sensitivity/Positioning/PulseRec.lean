import Positioning.PulseRoutes

namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

def keys (R L : Finset (Fin n)) : Step → Finset (Fin n)
  | .cross => R
  | .birth | .ret => L

def prior (L : Finset (Fin n)) (i : Fin n) : Step → Finset (Fin n)
  | .cross | .ret => L
  | .birth => L.erase i

private theorem keys_iff {R L : Finset (Fin n)} {a : Step} {w : List (Fin n)}
    {i : Fin n} (hd : Disjoint R L) :
    sym R (seen R w) i = a ∧ seen R (w ++ [i]) = L ↔
      i ∈ keys R L a ∧ seen R w = prior L i a := by
  constructor
  · rintro ⟨rfl,rfl⟩
    rw [seen_snoc]
    by_cases hr : i ∈ R
    · simp [sym,keys,prior,hr]
    by_cases hm : i ∈ seen R w
    · simp [sym,keys,prior,hr,hm,insert_eq_of_mem]
    · simp [sym,keys,prior,hr,hm]
  · rintro ⟨hi,hs⟩
    rw [seen_snoc,hs]
    cases a with
    | cross =>
      change i ∈ R at hi
      simp [sym,prior,hi]
    | birth =>
      change i ∈ L at hi
      have hr := disjoint_right.mp hd hi
      simp [sym,prior,hr,insert_erase hi]
    | ret =>
      change i ∈ L at hi
      have hr := disjoint_right.mp hd hi
      simp [sym,prior,hr,hi,insert_eq_of_mem]

variable {f : Word n → Bool} {A : ℕ → Word n → Prop} {x y : Word n}
    {R I L : Finset (Fin n)} {p : List Step} {a : Step}

private theorem alive_snoc {w : List (Fin n)} {i : Fin n} (hd : Disjoint R L)
    (hc : (delta x y).card ≤ R.card) (ht : A (p.length+1) y) (hw : w.length = p.length) :
    alive A x R (p ++ [a]) L y (w ++ [i]) ↔
    i ∈ keys R L a ∧ alive A x R p (prior L i a) (Strip.flip i y) w := by
  simp only [alive,mark_snoc,List.append_singleton_inj,endpt_append,endpt,
    cap_snoc,tests_snoc,hw]
  constructor
  · rintro ⟨⟨hm,hk⟩,hs,hy,⟨h₁,_⟩,h₂,_⟩
    obtain ⟨hi,he⟩ := (keys_iff hd).mp ⟨hk,hs⟩
    exact ⟨hi,hm,he,by rw [← hy, Strip.flip_flip],h₁,h₂⟩
  · rintro ⟨hi,hm,he,hy,h₁,h₂⟩
    obtain ⟨hk,hs⟩ := (keys_iff hd).mpr ⟨hi,he⟩
    rw [hy,Strip.flip_flip]
    exact ⟨⟨hm,hk⟩,hs,rfl,⟨h₁,hc⟩,h₂,ht⟩

theorem dp_snoc (hn : dp f A x R (p ++ [a]) L y ≠ 0) :
    dp f A x R (p ++ [a]) L y =
      ∑ i ∈ keys R L a, edge f i y * dp f A x R p (prior L i a) (Strip.flip i y) := by
  classical
  obtain ⟨hd,_,hc,ht,_⟩ := dp_support hn
  simp only [List.length_append,List.length_cons,List.length_nil] at ht
  have he : keys R L a = univ.filter (fun i => i ∈ keys R L a) := by ext; simp
  rw [dp, List.length_append, List.length_singleton, snoc_words]
  conv => rhs; rw [he, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ keys R L a
  · rw [ite_eq_left hi, dp, mul_sum]
    refine sum_congr rfl fun w hw => ?_
    have e := alive_snoc (a := a) (i := i) hd hc ht (mem_words.mp hw)
    simp only [e, hi, true_and, wt_append, wt, mul_one]
    split_ifs with h
    · rw [h.2.2.1, edge_flip, mul_comm]
    · simp
  · rw [ite_eq_right hi]
    refine sum_eq_zero fun w hw => ?_
    exact ite_eq_right (fun hs => hi ((alive_snoc hd hc ht (mem_words.mp hw)).mp hs).1)

end
end Pulse
