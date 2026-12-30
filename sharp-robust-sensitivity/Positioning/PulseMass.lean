import Positioning.PulseRoutes
import Mathlib.Tactic.Positivity

/-! Forgetting signs, a return must choose an open coordinate and every other
step must choose a sensitive one. -/
namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

private def loose (A : ℕ → Word n → Prop) (x : Word n) (r : ℕ) (p : List Step)
    (w : List (Fin n)) : Prop :=
  cap x r w ∧ tests A x w ∧ (∀ i, w.count i ≤ 2) ∧ ∃ R, mark R ∅ w = p

open Classical in
private def mass (f : Word n → Bool) (A : ℕ → Word n → Prop) (x : Word n) (r : ℕ)
    (p : List Step) : ℝ :=
  ∑ w ∈ words n p.length, if loose A x r p w then |wt f x w| else 0

variable {A : ℕ → Word n → Prop} {x : Word n} {r : ℕ}
    {p : List Step} {a : Step} {w : List (Fin n)} {i : Fin n}

private theorem loose_prev (h : loose A x r (p ++ [a]) (w ++ [i])) :
    loose A x r p w ∧ (a = .ret → i ∈ delta x (endpt x w)) := by
  obtain ⟨hc,ht,hb,R,hm⟩ := h
  rw [mark_snoc,List.append_singleton_inj] at hm
  obtain ⟨hm,rfl⟩ := hm
  rw [cap_snoc] at hc
  rw [tests_snoc] at ht
  have hw (j) : w.count j ≤ 2 := by
    have := hb j
    rw [List.count_append] at this
    omega
  refine ⟨⟨hc.1,ht.1,hw,R,hm⟩,?_⟩
  intro he
  have hi : i ∈ seen R w := by
    unfold sym at he
    split_ifs at he
    assumption
  have hu := List.count_pos_iff.mpr (mem_seen.mp hi).1
  have hh := hb i
  simp only [List.count_append, List.count_cons_self, List.count_nil] at hh
  rw [mem_delta_endpt]
  omega

theorem sum_abs_edge (f : Word n → Bool) (y : Word n) :
    ∑ i, |edge f i y| = (sens f y : ℝ) := by
  unfold sens
  have he (i : Fin n) : |edge f i y| = if f (Strip.flip i y) ≠ f y then 1 else 0 := by
    rw [abs_edge]
    split <;> simp [*]
  simp only [he, ← sum_filter]
  simp

private def rate (s r : ℕ) (a : Step) : ℝ :=
  if a = .ret then r else s

open Classical in
private theorem mass_row (f : Word n → Bool) (s : ℕ)
    (hA : ∀ a y, A a y → sens f y ≤ s) :
    (∑ i, if loose A x r (p ++ [a]) (w ++ [i]) then |wt f x (w ++ [i])| else 0) ≤
      (if loose A x r p w then |wt f x w| else 0) * rate s r a := by
  by_cases hw : loose A x r p w
  · rw [ite_eq_left hw]
    have hpre : w <+: w := ⟨[],by simp⟩
    by_cases ha : a = .ret
    · have hδ := hw.1 _ hpre
      calc
        _ ≤ ∑ i, if i ∈ delta x (endpt x w) then |wt f x w| else 0 := by
          refine sum_le_sum fun i _ => ?_
          split_ifs with h h' h'
          · rw [wt_append,wt,wt,mul_one,abs_mul,abs_edge]
            split <;> simp
          · exact (h' ((loose_prev h).2 ha)).elim
          · exact abs_nonneg _
          · exact le_rfl
        _ = |wt f x w| * ((delta x (endpt x w)).card : ℝ) := by
          rw [← sum_filter]
          simp [mul_comm]
        _ ≤ _ := by
          rw [rate,ite_eq_left ha]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hδ) (abs_nonneg _)
    · calc
        _ ≤ ∑ i, |wt f x w| * |edge f i (endpt x w)| := by
          refine sum_le_sum fun i _ => ?_
          split
          · simp [wt_append,wt,abs_mul]
          · exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
        _ ≤ _ := by
          rw [← mul_sum,sum_abs_edge,rate,ite_eq_right ha]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hA _ _ (hw.2.1 _ hpre)))
            (abs_nonneg _)
  · rw [ite_eq_right hw,zero_mul]
    exact le_of_eq (sum_eq_zero fun _ _ => ite_eq_right fun h => hw (loose_prev h).1)

private theorem mass_le (f : Word n → Bool) (s : ℕ) (hA : ∀ a y, A a y → sens f y ≤ s) :
    mass f A x r p ≤ (s:ℝ)^(p.count .cross + p.count .birth) * (r:ℝ)^(p.count .ret) := by
  induction p using List.reverseRecOn with
  | nil =>
    simp [mass, words, wt]
    split <;> simp
  | append_singleton p a ih =>
    have hrate : 0 ≤ rate s r a := by unfold rate; split <;> positivity
    calc
      _ ≤ mass f A x r p * rate s r a := by
        rw [mass,mass,List.length_append,List.length_singleton,snoc_words,sum_comm,sum_mul]
        exact sum_le_sum fun _ _ => mass_row f s hA
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_right ih hrate).trans
        apply le_of_eq
        cases a <;> simp [rate,pow_succ,Nat.add_right_comm] <;> ring

open Classical in
private theorem ordinary_row (f : Word n → Bool) (t : ℕ) :
    (∑ R ∈ layer n r, ∑ I ∈ layer n t,
      if w ∈ halves A x R I p then |wt f x w| else 0) ≤
      if loose A x r p w then |wt f x w| else 0 := by
  let c := if loose A x r p w then |wt f x w| else 0
  have hc : 0 ≤ c := by unfold c; split <;> simp
  let T := delta x (endpt x w)
  let J := seen T w
  calc
    _ ≤ ∑ R ∈ layer n r, ∑ I ∈ layer n t,
        if R = T then (if I = J then c else 0) else 0 := by
      refine sum_le_sum fun R hr => sum_le_sum fun I _ => ?_
      by_cases hw : w ∈ halves A x R I p
      · obtain ⟨hd,hb,hm,ha,ht⟩ := mem_halves.mp hw
        have hR : R = T := (counts_delta x hb).symm
        have hI : I = J := by unfold J; rw [← hR,counts_seen hd hb]
        have hl : loose A x r p w := by
          refine ⟨?_,ht,?_,R,hm⟩
          · rwa [← mem_layer.mp hr]
          intro i
          rw [hb i]
          split_ifs <;> omega
        rw [ite_eq_left hw,ite_eq_left hR,ite_eq_left hI]
        simp [c,hl]
      · rw [ite_eq_right hw]
        split_ifs <;> first | exact hc | exact le_rfl
    _ ≤ _ := by
      change _ ≤ c
      rw [sum_comm]
      simp only [sum_ite_eq']
      by_cases h : T ∈ layer n r
      · simp only [h,ite_true,sum_ite_eq']
        split <;> first | assumption | exact le_rfl
      · simp [h,hc]

theorem ordinary_bound (f : Word n → Bool) (A : ℕ → Word n → Prop)
    (x : Word n) (p : List Step) (r t s : ℕ) (hA : ∀ a y, A a y → sens f y ≤ s) :
    (∑ R ∈ layer n r, ∑ I ∈ layer n t, |amp f A x R I p|) ≤
      (s:ℝ)^(p.count .cross + p.count .birth) * (r:ℝ)^(p.count .ret) := by
  classical
  refine le_trans ?_ (mass_le (r := r) (p := p) (x := x) f s hA)
  calc
    _ ≤ ∑ R ∈ layer n r, ∑ I ∈ layer n t, ∑ w ∈ words n p.length,
        if w ∈ halves A x R I p then |wt f x w| else 0 := by
      refine sum_le_sum fun R _ => sum_le_sum fun I _ => ?_
      have he : (words n p.length).filter (fun w => w ∈ halves A x R I p) =
          halves A x R I p := by
        ext w
        rw [mem_filter]
        exact ⟨And.right, fun h => ⟨(mem_filter.mp h).1,h⟩⟩
      rw [← sum_filter,he,amp]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      simp_rw [sum_comm (s := layer n t) (t := words n p.length)]
      rw [sum_comm]
      exact sum_le_sum fun _ _ => ordinary_row f t

end
end Pulse
