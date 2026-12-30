import Positioning.FixedCayley.Statement

/-!
Regular adjacency and the simultaneous bound on irreducible representations
in Theorem 1 of the accompanying paper.

The forward implication splits an invariant space orthogonally and uses
induction on dimension. For the converse, each matrix coefficient has
zero sum, and summing their squared norms cancels the group order.
The proof applies to every tuple, including tuples with repetitions.
-/
namespace FixedAudit
open Filter Topology
open scoped InnerProductSpace
noncomputable section
attribute [local instance] completeFD primeFact primeNZ

variable {G E : Type} [Group G] {k : ℕ} {g : Fin k → G} {b : ℝ}

section Reduction
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {π : Representation ℂ G E}

/-- Only the zero vector is invariant. -/
def NoFixed (π : Representation ℂ G E) : Prop :=
  ∀ x : E, (∀ a, π a x = x) → x = 0

theorem irreducible_noFixed (hi : π.IsIrreducible) (hn : ¬π.IsTrivial) : NoFixed π := by
  let W : Subrepresentation π := {
    toSubmodule := {
      carrier := {x | ∀ a, π a x = x}
      zero_mem' := fun _ => map_zero _
      add_mem' := fun hx hy a => by rw [map_add, hx a, hy a]
      smul_mem' := fun c _ hx a => by rw [map_smul, hx a] }
    apply_mem_toSubmodule := fun a _ h d => by rw [h a, h d] }
  have hw (x : E) : x ∈ W.toSubmodule ↔ ∀ a, π a x = x := Iff.rfl
  rcases hi.eq_bot_or_eq_top W with h | h
  · intro x hx
    have H := (hw x).mpr hx
    rw [h] at H
    exact (Submodule.mem_bot ℂ).mp H
  · exfalso
    apply hn
    refine ⟨fun a => LinearMap.ext fun x => ?_⟩
    exact (hw x).mp (by rw [h]; exact Submodule.mem_top) a

theorem sub_unitary (u : Unitary π) (S : Subrepresentation π) :
    Unitary S.toRepresentation :=
  fun a x y => u a x.val y.val

theorem sub_noFixed (h : NoFixed π) (S : Subrepresentation π) :
    NoFixed S.toRepresentation :=
  fun x hx => Subtype.ext (h x.val fun a => congrArg Subtype.val (hx a))

def orthogonalRep (u : Unitary π) (S : Subrepresentation π) : Subrepresentation π where
  toSubmodule := S.toSubmoduleᗮ
  apply_mem_toSubmodule a x hx := by
    refine (S.toSubmodule.mem_orthogonal _).mpr ?_
    intro y hy
    have h := (S.toSubmodule.mem_orthogonal _).mp hx _ (S.apply_mem_toSubmodule a⁻¹ hy)
    simpa only [π.self_inv_apply] using (u a (π a⁻¹ y) x).trans h

variable [FiniteDimensional ℂ E]

theorem sub_adjacency (u : Unitary π) (S : Subrepresentation π) (g : Fin k → G)
    (x : S.toSubmodule) :
    (adjacency S.toRepresentation g x).val = adjacency π g x.val := by
  rw [adjacency_apply (sub_unitary u S),adjacency_apply u,Submodule.coe_sum]
  rfl

theorem adjacency_mem (u : Unitary π) (S : Subrepresentation π) (g : Fin k → G)
    {x : E} (hx : x ∈ S.toSubmodule) : adjacency π g x ∈ S.toSubmodule :=
  (sub_adjacency u S g ⟨x,hx⟩) ▸ (adjacency S.toRepresentation g ⟨x,hx⟩).property

omit [FiniteDimensional ℂ E] in
theorem orthogonal_bound (A : E →L[ℂ] E) (x y : E) (hb : 0 ≤ b)
    (hxy : ⟪x,y⟫_ℂ = 0) (hA : ⟪A x,A y⟫_ℂ = 0)
    (hx : ‖A x‖ ≤ b * ‖x‖) (hy : ‖A y‖ ≤ b * ‖y‖) :
    ‖A (x+y)‖ ≤ b * ‖x+y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
  rw [map_add, mul_pow, sq, sq b, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hA,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hxy,
    mul_add, mul_mul_mul_comm b b ‖x‖ ‖x‖, mul_mul_mul_comm b b ‖y‖ ‖y‖]
  exact add_le_add (mul_self_le_mul_self (norm_nonneg _) hx)
    (mul_self_le_mul_self (norm_nonneg _) hy)

theorem bound_of_good (h : Good g b) (hb : 0 ≤ b) (u : Unitary π) (hf : NoFixed π)
    (x : E) : ‖adjacency π g x‖ ≤ b * ‖x‖ := by
  classical
  generalize hd : Module.finrank ℂ E = d
  induction d using Nat.strong_induction_on generalizing E with
  | h d ih =>
    by_cases hE : Nontrivial E
    · have hS : Nontrivial (Subrepresentation π) := by
        obtain ⟨y,hy⟩ := exists_ne (0 : E)
        refine ⟨⊤,⊥,fun he => hy ?_⟩
        have hmem : y ∈ (⊤ : Subrepresentation π).toSubmodule := Submodule.mem_top
        rw [he] at hmem
        exact (Submodule.mem_bot ℂ).mp hmem
      by_cases hir : ∀ S : Subrepresentation π, S = ⊥ ∨ S = ⊤
      · have hi : π.IsIrreducible := (isSimpleOrder_iff _).mpr ⟨hS,hir⟩
        have hn : ¬π.IsTrivial := by
          intro ht
          obtain ⟨y,hy⟩ := exists_ne (0 : E)
          exact hy (hf y fun a => π.isTrivial_apply a y)
        exact (adjacency π g).le_of_opNorm_le (h E π hi hn u) x
      obtain ⟨S,hS'⟩ := not_forall.mp hir
      obtain ⟨hnz,hnt⟩ := not_or.mp hS'
      have hs : S.toSubmodule ≠ ⊤ :=
        fun he => hnt (Subrepresentation.toSubmodule_injective he)
      have ht : (orthogonalRep u S).toSubmodule ≠ ⊤ := fun he =>
        hnz (Subrepresentation.toSubmodule_injective ((S.toSubmodule.orthogonal_eq_top_iff).mp he))
      have smaller (V : Subrepresentation π) (hv : V.toSubmodule ≠ ⊤)
          (v : E) (hm : v ∈ V.toSubmodule) : ‖adjacency π g v‖ ≤ b * ‖v‖ := by
        let z : V.toSubmodule := ⟨v,hm⟩
        have hr := ih _ ((Submodule.finrank_lt hv).trans_eq hd)
          (sub_unitary u V) (sub_noFixed hf V) z rfl
        change ‖(adjacency V.toRepresentation g z).val‖ ≤ b * ‖v‖ at hr
        rwa [sub_adjacency u] at hr
      obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal
        (K := S.toSubmodule) x
      exact orthogonal_bound _ _ _ hb ((S.toSubmodule.mem_orthogonal _).mp hw _ hv)
        ((S.toSubmodule.mem_orthogonal _).mp (adjacency_mem u (orthogonalRep u S) g hw)
          _ (adjacency_mem u S g hv))
        (smaller S hs v hv) (smaller (orthogonalRep u S) ht w hw)
    · have := not_nontrivial_iff_subsingleton.mp hE
      rw [Subsingleton.elim x 0, map_zero, norm_zero, mul_zero]

theorem sub_bound_iff (u : Unitary π) (S : Subrepresentation π) (g : Fin k → G)
    (hb : 0 ≤ b) :
    ‖adjacency S.toRepresentation g‖ ≤ b ↔
      ∀ f : E, f ∈ S.toSubmodule → ‖adjacency π g f‖ ≤ b * ‖f‖ := by
  constructor
  · intro h f hf
    let x : S.toSubmodule := ⟨f,hf⟩
    have H := (adjacency S.toRepresentation g).le_of_opNorm_le h x
    change ‖(adjacency S.toRepresentation g x).val‖ ≤ b * ‖f‖ at H
    rwa [sub_adjacency u] at H
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hb fun x => ?_
    change ‖(adjacency S.toRepresentation g x).val‖ ≤ b * ‖x.val‖
    rw [sub_adjacency u]
    exact h x.val x.property

end Reduction

section Regular
variable (G : Type) [Group G] [Fintype G]

/-- Right translations on functions with counting inner product. -/
def right : Representation ℂ G (EuclideanSpace ℂ G) where
  toFun a := {
    toFun f := WithLp.toLp 2 fun x => f (x*a)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by
    refine LinearMap.ext fun f => PiLp.ext fun x => ?_
    change f (x*1) = f x
    rw [mul_one]
  map_mul' a b := by
    refine LinearMap.ext fun f => PiLp.ext fun x => ?_
    change f (x*(a*b)) = f (x*a*b)
    rw [mul_assoc]

theorem right_unitary : Unitary (right G) := by
  intro a f h
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Fintype.sum_equiv (Equiv.mulRight a) _ _ fun _ => rfl

/-- The subspace of functions of sum zero. -/
def zeroSum : Subrepresentation (right G) where
  toSubmodule := {
    carrier := {f | ∑ x, f x = 0}
    zero_mem' := by simp
    add_mem' := by
      intro f h hf hh
      change ∑ x, f x = 0 at hf
      change ∑ x, h x = 0 at hh
      simp only [Set.mem_ofPred, PiLp.add_apply, Finset.sum_add_distrib, hf, hh, add_zero]
    smul_mem' := by
      intro c f hf
      change ∑ x, f x = 0 at hf
      simp only [Set.mem_ofPred, PiLp.smul_apply, ← Finset.smul_sum, hf, smul_zero] }
  apply_mem_toSubmodule := by
    intro a f hf
    exact (Fintype.sum_equiv (Equiv.mulRight a) (fun x => f (x*a)) (fun x => f x)
      fun _ => rfl).trans hf

theorem zeroSum_iff (f : EuclideanSpace ℂ G) :
    f ∈ (zeroSum G).toSubmodule ↔ ∑ x, f x = 0 := Iff.rfl

omit [Group G] in
theorem inner_const (f : EuclideanSpace ℂ G) (c : ℂ) :
    ⟪WithLp.toLp 2 (fun _ : G => c), f⟫_ℂ = (∑ x, f x) * star c := by
  rw [PiLp.inner_apply, Finset.sum_mul]
  exact Fintype.sum_congr _ _ fun _ => rfl

theorem orthogonal_constants (f : EuclideanSpace ℂ G) :
    f ∈ (zeroSum G).toSubmodule ↔
      ∀ c : ℂ, ⟪WithLp.toLp 2 (fun _ : G => c), f⟫_ℂ = 0 := by
  rw [zeroSum_iff]
  constructor
  · intro h c
    rw [inner_const, h, zero_mul]
  · intro h
    simpa only [inner_const, star_one, mul_one] using h 1

theorem zeroSum_noFixed : NoFixed (G := G) (E := ↥(zeroSum G).toSubmodule) (zeroSum G).toRepresentation := by
  intro x hx
  have hc (a : G) : x.val a = x.val 1 := by
    have H := congrArg (fun y : (zeroSum G).toSubmodule => y.val 1) (hx a)
    change x.val (1*a) = x.val 1 at H
    rwa [one_mul] at H
  have hz : ∑ a, x.val a = 0 := x.property
  have ht := Fintype.sum_congr _ (fun _ : G => x.val 1) hc
  rw [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hz
  have h1 := (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact Subtype.ext (PiLp.ext fun a => (hc a).trans h1)

end Regular

section Comparison
variable [Fintype G]

def RegularGood (g : Fin k → G) (b : ℝ) : Prop :=
  ‖adjacency (E := ↥(zeroSum G).toSubmodule) (zeroSum G).toRepresentation g‖ ≤ b

/-- Explicit formula at each vertex of the whole undirected multigraph. -/
theorem right_apply (g : Fin k → G) (f : EuclideanSpace ℂ G) (x : G) :
    adjacency (right G) g f x = ∑ i, (f (x * g i) + f (x * (g i)⁻¹)) := by
  rw [adjacency_apply (right_unitary G), WithLp.ofLp_sum, Finset.sum_apply]
  rfl

theorem regular_iff (g : Fin k → G) (hb : 0 ≤ b) :
    RegularGood g b ↔ ∀ f : EuclideanSpace ℂ G, ∑ x, f x = 0 →
      ‖adjacency (right G) g f‖ ≤ b * ‖f‖ :=
  sub_bound_iff (right_unitary G) (zeroSum G) g hb

theorem regular_of_good (h : Good g b) (hb : 0 ≤ b) : RegularGood g b :=
  ContinuousLinearMap.opNorm_le_bound _ hb
    (bound_of_good h hb (sub_unitary (right_unitary G) (zeroSum G)) (zeroSum_noFixed G))

end Comparison

section Coefficients
variable [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {π : Representation ℂ G E}

def coeff (π : Representation ℂ G E) (v x : E) : EuclideanSpace ℂ G :=
  WithLp.toLp 2 fun a => ⟪v, π a x⟫_ℂ

theorem coeff_zeroSum (hf : NoFixed π) (v x : E) :
    ∑ a, coeff π v x a = 0 := by
  have hz : ∑ a, π a x = 0 := by
    refine hf _ fun d => ?_
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft d) _ _ fun a => ?_
    change π d (π a x) = π (d*a) x
    rw [map_mul, Module.End.mul_apply]
  change ∑ a, ⟪v, π a x⟫_ℂ = 0
  rw [← inner_sum,hz,inner_zero_right]

omit [Fintype G] in
theorem unitary_norm (u : Unitary π) (a : G) (x : E) : ‖π a x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x, u]

theorem sum_coeff (u : Unitary π) {I : Type} [Fintype I] (e : OrthonormalBasis I ℂ E)
    (x : E) :
    ∑ i, ‖coeff π (e i) x‖ ^ 2 = Fintype.card G * ‖x‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  change ∑ a : G, ∑ i, ‖⟪e i, π a x⟫_ℂ‖ ^ 2 = _
  simp only [e.sum_sq_norm_inner_right, unitary_norm u, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

variable [FiniteDimensional ℂ E]

theorem coeff_transport (u : Unitary π) (g : Fin k → G) (v x : E) :
    adjacency (right G) g (coeff π v x) = coeff π v (adjacency π g x) := by
  refine PiLp.ext fun a => ?_
  rw [right_apply, adjacency_apply u]
  change ∑ i, (⟪v, π (a * g i) x⟫_ℂ + ⟪v, π (a * (g i)⁻¹) x⟫_ℂ) =
    ⟪v, π a (∑ i, (π (g i) x + π (g i)⁻¹ x))⟫_ℂ
  simp only [map_mul, Module.End.mul_apply, map_sum, map_add, inner_sum, inner_add_right]

theorem bound_of_regular (h : RegularGood g b) (hb : 0 ≤ b) (u : Unitary π)
    (hf : NoFixed π) (x : E) : ‖adjacency π g x‖ ≤ b * ‖x‖ := by
  let e := stdOrthonormalBasis ℂ E
  have he (v : E) := (regular_iff g hb).mp h _ (coeff_zeroSum hf v x)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
  have hc : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [← sum_coeff u e, mul_pow, mul_left_comm, ← sum_coeff u e, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← coeff_transport u, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mpr (he (e i))

end Coefficients

theorem good_iff_regular [Fintype G] (g : Fin k → G) (hb : 0 ≤ b) :
    Good g b ↔ RegularGood g b := by
  refine ⟨fun h => regular_of_good h hb, ?_⟩
  intro h V _ _ _ π hi hn u
  exact ContinuousLinearMap.opNorm_le_bound _ hb
    (bound_of_regular h hb u (irreducible_noFixed hi hn))

def regularSuccess (C : ℝ) (k : ℕ) (p : Nat.Primes) : ℝ :=
  fraction fun g : Sample p k => RegularGood g (edge C k)

theorem success_eq_regularSuccess {C : ℝ} (hc : 0 < C) (k : ℕ) :
    success C k = regularSuccess C k := by
  have hb : 0 ≤ edge C k :=
    add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  funext p
  exact congrArg fraction (funext fun g : Sample p k => propext (good_iff_regular g hb))

def RegularTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
    Tendsto (regularSuccess C k) growingPrimes (𝓝 1)

theorem target_iff_regular : Target ↔ RegularTarget := by
  unfold Target RegularTarget
  apply exists_congr
  intro C
  apply and_congr_right
  intro hc
  simp only [success_eq_regularSuccess hc]

end
end FixedAudit
