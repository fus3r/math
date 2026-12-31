import Positioning.Cayley.Matching
import Positioning.Cayley.Structure
import Mathlib.GroupTheory.Coset.Card

/-!
Checks on the meaning of the formal statements in the multiplicity proof.
The analytic comparison estimates remain explicit hypotheses in these checks.
-/
namespace MultiplicityAudit
open Cayley Finset
open scoped BigOperators
noncomputable section

section Words
variable {G I : Type*} [Group G] (s : I → G) (w : Word I)

/-- A walk of length at least three, returning to its start, whose vertices
at times 0 through length minus one are all distinct. -/
def SimpleWalk : Prop :=
  3 ≤ w.length ∧ eval s w = 1 ∧
  ∀ i j : ℕ, i < j → j < w.length → eval s (w.take i) ≠ eval s (w.take j)

theorem cycle_iff : Cayley.Cycle s w ↔ SimpleWalk s w := by
  constructor
  · rintro ⟨hl, he, h⟩
    refine ⟨hl, he, ?_⟩
    intro i j hij hj hret
    let v := (w.take j).drop i
    have hv : v <:+: w :=
      (List.drop_suffix i (w.take j)).isInfix.trans (List.take_prefix j w).isInfix
    have hlen : v.length = j - i := by
      simp only [v, List.length_drop, List.length_take_of_le hj.le]
    have hne : v ≠ [] := List.length_pos_iff.mp (by omega)
    have h1 : eval s v = 1 := by
      apply mul_left_cancel (a := eval s (w.take i))
      rw [mul_one, ← eval_append, hret]
      have hti : (w.take j).take i = w.take i := by
        rw [List.take_take, min_eq_left hij.le]
      have ha := List.take_append_drop i (w.take j)
      rw [hti] at ha
      exact congrArg (eval s) ha
    rw [h v hv hne h1] at hlen
    omega
  · rintro ⟨hl, he, h⟩
    refine ⟨hl, he, ?_⟩
    rintro v ⟨a,b,rfl⟩ hn hv
    have hp := List.length_pos_iff.mpr hn
    simp only [List.length_append] at hl
    have hlen : (a ++ v ++ b).length = a.length + v.length + b.length := by simp only [List.length_append]
    have ha : (a ++ v ++ b).take a.length = a := by
      rw [List.append_assoc, List.take_left]
    by_cases hb : b = []
    · subst b
      rw [List.append_nil, eval_append, hv, mul_one] at he
      by_cases hz : a = []
      · simp [hz]
      exfalso
      have hpos := List.length_pos_iff.mpr hz
      have hc := h 0 a.length hpos (by omega)
      exact hc (by rw [ha, List.take_zero, eval_nil, he])
    · exfalso
      have hpos := List.length_pos_iff.mpr hb
      have hc := h a.length (a ++ v).length (by simp; omega) (by simp; omega)
      exact hc (by rw [ha, List.take_left, eval_append, hv, mul_one])

theorem minimal_iff [DecidableEq I] (r : ℕ) :
    Minimal r s ↔ Directions s ∧
      ∀ w, SimpleWalk s w → ∀ i, occurrences i w = 0 ∨ r < occurrences i w := by
  constructor
  · intro hm
    refine ⟨hm.toDirections, ?_⟩
    intro u hu i
    exact (Nat.eq_zero_or_pos (occurrences i u)).imp_right
      (hm.repeats u ((cycle_iff s u).mpr hu) i)
  · rintro ⟨hd,h⟩
    refine ⟨hd, ?_⟩
    intro u hu i hi
    exact (h u ((cycle_iff s u).mp hu) i).resolve_left (Nat.ne_of_gt hi)

end Words
section Cosets
variable {G I : Type*} [Group G] (H : Subgroup G)

/-- Write x = representative(x H) * within x, with right steps preserving x H. -/
def within (x : G) : H :=
  ⟨(Quotient.out (x : G ⧸ H))⁻¹ * x,
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (x : G ⧸ H))⟩

theorem within_mul (x : G) (s : H) :
    within H (x * (s : G)) = within H x * s := by
  apply Subtype.ext
  change (Quotient.out ((x * (s : G) : G) : G ⧸ H))⁻¹ * _ =
    ((Quotient.out (x : G ⧸ H))⁻¹ * x) * _
  rw [QuotientGroup.mk_mul_of_mem x s.property, mul_assoc]

def cosets : G ≃ (G ⧸ H) × H where
  toFun x := ((x : G ⧸ H), within H x)
  invFun z := Quotient.out z.1 * (z.2 : G)
  left_inv x := mul_inv_cancel_left _ _
  right_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext
    · exact (QuotientGroup.mk_mul_of_mem a.out b.property).trans (QuotientGroup.out_eq' a)
    · change within H (a.out * (b : G)) = b
      rw [within_mul, show within H a.out = 1 from ?_, one_mul]
      apply Subtype.ext
      change (Quotient.out (a.out : G ⧸ H))⁻¹ * a.out = 1
      rw [QuotientGroup.out_eq', inv_mul_cancel]

variable [Fintype G] [Fintype H]
theorem within_mean (f : H → ℝ) : (𝔼 x, f (within H x)) = (𝔼 x, f x) := by
  classical
  rw [Fintype.expect_equiv (cosets H) (fun x => f (within H x))
    (fun z => f z.2) (fun _ => rfl), mean_prod]
  exact Fintype.expect_const (ι := G ⧸ H) (𝔼 x, f x)

/-- An independent set copies to the ambient group at exactly the same density. -/
theorem copy_independent (s : I → H) {A : Finset H}
    (hi : Independent (fun i x => x * s i) A) :
    ∃ B : Finset G, Independent (fun i x => x * (s i : G)) B ∧ density B = density A := by
  classical
  let B := univ.filter (fun x => within H x ∈ A)
  refine ⟨B, ?_, ?_⟩
  · intro i x hx hx'
    have h' := (mem_filter.mp hx').2
    rw [within_mul] at h'
    exact hi i _ (mem_filter.mp hx).2 h'
  · have eq : ∀ x, ind B x = ind A (within H x) := by
      intro x
      by_cases h : within H x ∈ A <;> simp [B,ind,h]
    rw [← mean_ind B, ← mean_ind A]
    simp_rw [eq]
    exact within_mean H _

/-- Copying a coloring preserves both the one-point law and every ordered edge law. -/
theorem copy_laws {C : Type*} (color : H → C) (s : H) :
    freq (color ∘ within H) = freq color ∧
    table (color ∘ within H) (fun x => x * (s : G)) = table color (fun x => x * s) := by
  have hc : ∀ a x, channel (color ∘ within H) a x = channel color a (within H x) := by
    intro a x
    classical
    by_cases h : color (within H x) = a <;> simp [channel, ind, h]
  constructor
  · funext a
    unfold freq
    simp_rw [hc]
    exact within_mean H _
  · funext a b
    simp only [table, pair, Function.comp_apply, hc, within_mul]
    exact within_mean H (fun x => channel color a x * channel color b (x * s))
end Cosets

section Uniform
variable {G Y K V : Type*} [Group G] [Group K] [Fintype G]
  [Fintype Y] [Nonempty Y] [Fintype K] [Fintype V] [Nonempty V]

/-- In the first construction each base move occurs once per private input. -/
theorem all_shifts (k : K) (f : K → ℝ) :
    (𝔼 i : V × K, f (k * i.2)) = (𝔼 y, f y) := by
  rw [mean_prod]
  simp only [Fintype.expect_const]
  exact mean_perm (Equiv.mulLeft k) f

/-- This is the genuine right-step map written in the coordinates of the paper. -/
def stepIn (e : G ≃ Y × K) (s : V × K → G) (i : V × K) (z : Y × K) : Y × K :=
  e (e.symm z * s i)

theorem transport {I : Type*} {X : Type*} [Fintype X] (e : G ≃ X)
    (s : I → G) {A : Finset G} (ha : Independent (fun i x => x * s i) A) :
    ∃ B : Finset X, Independent (fun i z => e (e.symm z * s i)) B ∧ density B = density A := by
  let B := A.map e.toEmbedding
  have mem : ∀ x, x ∈ B ↔ e.symm x ∈ A := by
    intro x
    rw [show B = A.map e.toEmbedding from rfl, mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e.symm x,hx,e.apply_symm_apply x⟩
  refine ⟨B, ?_, ?_⟩
  · intro i x hx hx'
    have hc := (mem _).mp hx'
    rw [e.symm_apply_apply] at hc
    exact ha i _ ((mem x).mp hx) hc
  · unfold density
    rw [show B = A.map e.toEmbedding from rfl, card_map, Fintype.card_congr e]

/-- The non-involution comparison of section 2 implies the cubic bound *on
the subgroup*. The inequality in 'comp' is still a hypothesis. -/
theorem subgroup_cubic (H : Subgroup G) [Fintype H] (s : V × K → H)
    (e : G ≃ Y × K) (Q : V × K → Resampler (Y × K)) {δ : ℝ} (hd : 0 ≤ δ)
    (comp : Compares (stepIn e (fun i => (s i : G))) Q
      (fun i z => (z.1, z.2 * i.2)) δ)
    {A : Finset H} (ha : Independent (fun i x => x * s i) A) :
    density A ^ 3 ≤ δ := by
  obtain ⟨B, hb, hba⟩ := copy_independent H s ha
  obtain ⟨C, hc, hcb⟩ := transport e (fun i => (s i : G)) hb
  rw [← hba, ← hcb]
  exact uniform_independence (fun (i : V × K) k => k * i.2)
    (all_shifts (V := V)) comp hd hc

end Uniform

section Weighted

variable {G I : Type*} [Group G] [Fintype G] [Fintype I] (H : Subgroup G) [Fintype H]
  (s : I → H) (Q : I → Resampler G) {Δ η : ℝ}

/-- The uniform norm bound of the matching construction suffices for arbitrary
retained sets. Both the unmodified denominator and the cost of renormalizing
are visible in this statement. -/
theorem retained (hd : 0 ≤ Δ)
    (ctrl : Controls (fun i x => x * (s i : G)) Q Δ)
    (J : Finset I) (hη : 0 < η) (hJ : η ≤ density J)
    {A : Finset H} (ha : Independent (fun (i : J) x => x * s i) A) :
    density A ≤ (Δ / η) / (1 + Δ / η) := by
  have ne : Nonempty J := by
    by_contra hn
    have hz : J = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun i hi => hn ⟨⟨i,hi⟩⟩
    simp [hz, density] at hJ
    exact (not_le_of_gt hη) hJ
  obtain ⟨B, hb, hba⟩ := copy_independent H (fun i : J => s i) ha
  rw [← hba]
  exact hb.hoffman (fun i => (Equiv.mulRight (s i : G)).bijective)
    (div_nonneg hd hη.le) ((ctrl.uniformLower hd).delete hd J hη hJ)

/-- This version uses the same palette and the same probability space for
the vertex and edge colors as in the actual Cayley graph. Mixture parameters
can be sampled from the ambient space, as in the paper. -/
theorem matching_law {C : Type*} [Fintype C] (color : H → C)
    (hd : 0 ≤ Δ) (ctrl : Controls (fun i x => x * (s i : G)) Q Δ) :
    ∃ B : I → C → C → ℝ, (∀ i, IsMixture G (freq color) (B i)) ∧
      (𝔼 i, max ((∑ a, freq color a ^ 2) - trace (table color (fun x => x * s i))) 0) ≤ Δ ∧
      (𝔼 i, tv (table color (fun x => x * s i)) (B i)) ≤
        Δ * (∑ a, Real.sqrt (freq color a))^2 ∧
      Δ * (∑ a, Real.sqrt (freq color a))^2 ≤ (Fintype.card C : ℝ) * Δ := by
  have h := ctrl.jointLaw (color ∘ within H) hd
  rw [(copy_laws H color 1).1] at h
  simp_rw [fun i => (copy_laws H color (s i)).2] at h
  exact h
end Weighted

section Generators
variable {G I : Type*} [Group G] (s : I → G)

def inGenerated (i : I) : Subgroup.closure (Set.range s) :=
  ⟨s i, Subgroup.subset_closure (Set.mem_range_self i)⟩

theorem generates : Subgroup.closure (Set.range (inGenerated s)) = ⊤ := by
  have eq : Set.range (inGenerated s) =
      (Subgroup.closure (Set.range s)).subtype ⁻¹' Set.range s := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,Subtype.ext hi⟩
  rw [eq, Subgroup.closure_preimage_eq_top]

theorem val_inGenerated (a : Letter I) : ↑(value (inGenerated s) a) = value s a := by
  cases a with | mk i b => cases b <;> rfl

theorem eval_one (w : Word I) : eval (inGenerated s) w = 1 ↔ eval s w = 1 := by
  have eq : ↑(eval (inGenerated s) w) = eval s w := by
    induction w with
    | nil => rfl
    | cons a t ih => rw [eval_cons, Subgroup.coe_mul, val_inGenerated, ih, eval_cons]
  rw [← eq]
  exact ⟨fun h => by rw [h, Subgroup.coe_one], fun h => Subtype.ext h⟩

theorem restrict_minimal [DecidableEq I] {M : ℕ} (hm : Minimal M s) :
    Minimal M (inGenerated s) := by
  constructor
  · constructor
    · intro i h
      exact hm.nontrivial i (congrArg Subtype.val h)
    · intro a b h
      apply hm.separate a b
      rw [← val_inGenerated s a, ← val_inGenerated s b, ← Subgroup.coe_mul, h, Subgroup.coe_one]
  · intro w hw
    apply hm.repeats w
    unfold Cayley.Cycle at *
    simpa only [eval_one s] using hw
end Generators

section Main
variable {G Y K V : Type*} [Group G] [Group K] [Fintype G]
  [Fintype Y] [Nonempty Y] [Fintype K] [Fintype V] [Nonempty V] [DecidableEq (V × K)]

/-- An explicit conditional bridge from the two main inputs of section 2
to all three finite assertions of Theorem 1. The constructed labels must still
satisfy 'hm', and the walk must still satisfy 'comp' at tolerance below η³. -/
theorem finite_conclusion (s : V × K → G) [Fintype (Subgroup.closure (Set.range s))]
    (e : G ≃ Y × K) (Q : V × K → Resampler (Y × K))
    {M : ℕ} (hm : Minimal M s)
    {δ η : ℝ} (hd : 0 ≤ δ) (hη : 0 < η) (hsmall : δ < η ^ 3)
    (comp : Compares (stepIn e s) Q (fun i z => (z.1, z.2 * i.2)) δ) :
    Subgroup.closure (Set.range (inGenerated s)) = ⊤ ∧
    Minimal M (inGenerated s) ∧
    ∀ A : Finset (Subgroup.closure (Set.range s)),
      Independent (fun i x => x * inGenerated s i) A →
      (A.card : ℝ) < η * Fintype.card (Subgroup.closure (Set.range s)) := by
  refine ⟨generates s, restrict_minimal s hm, ?_⟩
  intro A ha
  have h := subgroup_cubic _ (inGenerated s) e Q hd comp ha
  have hlt : density A < η := (pow_lt_pow_iff_left₀ (density_nonneg A) hη.le
    (by decide : 3 ≠ (0 : ℕ))).mp (h.trans_lt hsmall)
  exact (div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) <
    Fintype.card (Subgroup.closure (Set.range s)))).mp hlt
end Main

end
end MultiplicityAudit
