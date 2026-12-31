import Positioning.Cayley.SimpleGraph

/-!
A different proof of the deduction in section 10 of multiplicity.tex.
Use the same vertex set. For each generator and vertex choose a bit,
retaining each forward arc on which the bit changes from false to true.
A color then meets each vertex at most once. Every cycle of the retained
graph remains a cycle of the original graph. All counts below are exact.
-/

namespace MultiplicityAudit.Thinning
open SimpleGraph Cayley Finset Graph
noncomputable section
open scoped Classical

section Counting

variable {X C : Type*} [Fintype X] [Fintype C] [DecidableEq X] [DecidableEq C]

/-- At most a 1/|C| fraction of assignments give a monochromatic arc. -/
theorem equal_count (x y : X) (h : x ≠ y) :
    #{f : X → C | f x = f y} * Fintype.card C ≤ Fintype.card (X → C) := by
  let S := univ.filter (fun f : X → C => f x = f y)
  suffices #(S ×ˢ (univ : Finset C)) ≤ #(univ : Finset (X → C)) by
    simpa only [card_product,card_univ] using this
  apply card_le_card_of_injOn (fun p => Function.update p.1 x p.2)
  · exact fun _ _ => mem_univ _
  · rintro ⟨f,c⟩ hf ⟨g,d⟩ hg he
    change Function.update f x c = Function.update g x d at he
    have hfx : f x = f y := (mem_filter.mp (mem_product.mp hf).1).2
    have hgx : g x = g y := (mem_filter.mp (mem_product.mp hg).1).2
    have ho (z) (hz : z ≠ x) : f z = g z := by
      simpa only [Function.update_of_ne hz] using congrFun he z
    apply Prod.ext
    · change f = g
      funext z
      rcases eq_or_ne z x with rfl | hz
      · exact hfx.trans ((ho y h.symm).trans hgx.symm)
      · exact ho _ hz
    · simpa only [Function.update_self] using congrFun he x

variable (τ : Equiv.Perm X)

def avoids (S : Finset X) : Finset (X → Bool) :=
  univ.filter (fun f => ∀ x ∈ S, (f x, f (τ x)) ≠ (false,true))

def allowed : Finset (Bool × Bool) := univ.erase (false,true)

theorem one_pair (S : Finset X) (x : X) (hx : x ∈ S) (hne : τ x ≠ x) :
    4 * #(avoids τ S) ≤ 3 * #(avoids τ (S \ {x,τ x,τ.symm x})) := by
  let T := S \ {x,τ x,τ.symm x}
  let fill (f : X → Bool) (p : Bool × Bool) := Function.update (Function.update f x p.1) (τ x) p.2
  have far (f p z) (hz : z ≠ x) (ht : z ≠ τ x) : fill f p z = f z := by
    simp only [fill,Function.update_of_ne ht,Function.update_of_ne hz]
  have ha : #allowed = 3 := by decide
  have hb : #(univ : Finset (Bool × Bool)) = 4 := by decide
  suffices #((univ : Finset (Bool × Bool)) ×ˢ avoids τ S) ≤ #(allowed ×ˢ avoids τ T) by
    rwa [card_product,card_product,ha,hb] at this
  apply card_le_card_of_injOn (fun p => ((p.2 x,p.2 (τ x)),fill p.2 p.1))
  · rintro ⟨p,f⟩ hf
    have h := (mem_filter.mp (mem_product.mp hf).2).2
    refine mem_product.mpr ⟨mem_erase.mpr ⟨h x hx,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro z hz
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hz
    simp only [mem_insert,mem_singleton,not_or] at hn
    have hzx : τ z ≠ x := fun e => hn.2.2 (τ.eq_symm_apply.mpr e)
    have hzt : τ z ≠ τ x := fun e => hn.1 (τ.injective e)
    change (fill f p z,fill f p (τ z)) ≠ _
    rw [far f p z hn.1 hn.2.1,far f p _ hzx hzt]
    exact h z hs
  · rintro ⟨p,f⟩ _ ⟨q,g⟩ _ he
    change ((f x,f (τ x)),fill f p) = ((g x,g (τ x)),fill g q) at he
    obtain ⟨he,hfg⟩ := Prod.mk.inj he
    obtain ⟨hx',ht⟩ := Prod.mk.inj he
    apply Prod.ext
    · apply Prod.ext
      · simpa only [fill,Function.update_of_ne hne.symm,Function.update_self] using congrFun hfg x
      · simpa only [fill,Function.update_self] using congrFun hfg (τ x)
    · change f = g
      funext z
      rcases eq_or_ne z x with rfl | hz
      · exact hx'
      rcases eq_or_ne z (τ x) with rfl | ht'
      · exact ht
      rw [← far f p _ hz ht',hfg,far g q _ hz ht']

/-- Removing the arc and its predecessor and successor frees both tested
bits. A two-cycle merely removes fewer arcs. -/
theorem avoid_count (hne : ∀ x, τ x ≠ x) (n : ℕ) (S : Finset X) (hs : 3*n ≤ #S) :
    4^n * #(avoids τ S) ≤ 3^n * Fintype.card (X → Bool) := by
  induction n generalizing S with
  | zero => simpa only [pow_zero,one_mul] using card_le_univ (avoids τ S)
  | succ n ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < #S)
    let T := S \ {x,τ x,τ.symm x}
    have ht : 3*n ≤ #T := by
      have h := card_le_card_sdiff_add_card (s := S) (t := {x,τ x,τ.symm x})
      have hc : #({x,τ x,τ.symm x} : Finset X) ≤ 3 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (by rw [card_singleton])) 1)
      unfold T
      omega
    calc
      _ = 4^n * (4 * #(avoids τ S)) := by rw [pow_succ,mul_assoc]
      _ ≤ 4^n * (3 * #(avoids τ T)) := Nat.mul_le_mul_left _ (one_pair τ S x hx (hne x))
      _ = 3 * (4^n * #(avoids τ T)) := by rw [mul_left_comm]
      _ ≤ 3 * (3^n * Fintype.card (X → Bool)) := Nat.mul_le_mul_left _ (ih _ ht)
      _ = _ := by rw [pow_succ',mul_assoc]

end Counting

section Density

variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq G]

def internal (s : I → G) (A : Finset G) : Finset (I × G) :=
  univ.filter (fun p => p.2 ∈ A ∧ p.2 * s p.1 ∈ A)

def monoArcs (s : I → G) (A : Finset G) {t : ℕ} (f : G → Fin t) :=
  (internal s A).filter fun p => f p.2 = f (p.2 * s p.1)

/-- Delete the tails of monochromatic arcs and split the rest by color. -/
theorem one_coloring {s : I → G} (hd : Directions s) (A : Finset G)
    {t : ℕ} (f : G → Fin t) :
    #A ≤ t * (graph s).indepNum + #(monoArcs s A f) := by
  let D := (monoArcs s A f).image Prod.snd
  let B := A \ D
  have bound (c : Fin t) : #(B.filter (fun z => f z = c)) ≤ (graph s).indepNum := by
    apply IsIndepSet.card_le_indepNum
    apply (independent_iff hd _).mp
    intro i x hx hy
    obtain ⟨hb,hf⟩ := mem_filter.mp hx
    obtain ⟨hb',hf'⟩ := mem_filter.mp hy
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hb
    exact hn (mem_image.mpr ⟨(i,x),mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,ha,(mem_sdiff.mp hb').1⟩,hf.trans hf'.symm⟩,rfl⟩)
  have he : #B ≤ t * (graph s).indepNum := by
    have hu := sum_le_sum (s := univ) (fun c _ => bound c)
    rw [sum_card_fiberwise_eq_card_filter] at hu
    simpa using hu
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add he card_image_le)

/-- A finite counting version of the edge lower bound. It suffices to
average over all vertex colorings by an auxiliary set of t colors. -/
theorem internal_bound {s : I → G} (hd : Directions s) (A : Finset G) {t : ℕ} (ht : 0 < t) :
    #A * t ≤ t * (graph s).indepNum * t + #(internal s A) := by
  let F := G → Fin t
  let : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  have budget :
      (∑ f : F, #(monoArcs s A f)) * t ≤ #(internal s A) * Fintype.card F := by
    simp only [monoArcs,card_filter]
    rw [sum_comm,sum_mul]
    conv_rhs => rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p _
    have hne := (adj_gen hd p.2 p.1).ne
    have h := equal_count (C := Fin t) p.2 (p.2 * s p.1) hne
    rw [Fintype.card_fin,card_filter] at h
    exact h
  have he := Nat.mul_le_mul_right t
    (sum_le_sum (s := (univ : Finset F)) (fun f _ => one_coloring hd A f))
  rw [sum_add_distrib, sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul,
    add_mul, mul_assoc, mul_assoc (Fintype.card F)] at he
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := F))
  rw [mul_add,mul_comm (Fintype.card F) #(internal s A)]
  exact he.trans (Nat.add_le_add_left budget _)

theorem large_internal {s : I → G} (hd : Directions s) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1)
    (hα : ((graph s).indepNum : ℝ) ≤ η ^ 2 / 64 * Fintype.card G)
    (A : Finset G) (hA : η * Fintype.card G ≤ (#A : ℝ)) :
    3 * (3 * Fintype.card G) ≤ #(internal s A) := by
  let t := ⌈24 / η⌉₊
  have ht : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have hu : 24 ≤ (t : ℝ) * η := (div_le_iff₀ hη).mp (Nat.le_ceil _)
  have hv : (t : ℝ) * η ≤ 32 := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (show 0 ≤ 24 / η by positivity)) hη
    rw [add_mul,div_mul_cancel₀ _ hη.ne',one_mul] at h
    unfold t
    linarith
  have hi : ((#A : ℝ) * t) ≤ t * ((graph s).indepNum : ℝ) * t + #(internal s A) := by
    exact_mod_cast internal_bound hd A ht
  have ha : (t : ℝ) * (graph s).indepNum ≤ η * Fintype.card G / 2 := by
    refine (mul_le_mul_of_nonneg_left hα (by positivity : 0 ≤ (t : ℝ))).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hv
      (show 0 ≤ η * Fintype.card G by positivity)]
  have he := mul_le_mul_of_nonneg_right (sub_le_sub hA ha) (Nat.cast_nonneg (α := ℝ) t)
  have hn := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) (Fintype.card G))
  have hz : (3:ℝ) * (3 * Fintype.card G) ≤ #(internal s A) := by
    linarith only [hi,he,hn,Nat.cast_nonneg (α := ℝ) (Fintype.card G)]
  exact_mod_cast hz

end Density

section Choice

variable {G I : Type*} [Group G]

def shift (s : I → G) : Equiv.Perm (I × G) :=
  Equiv.prodCongrRight (fun i => Equiv.mulRight (s i))

theorem shift_apply (s : I → G) (p : I × G) : shift s p = (p.1,p.2 * s p.1) := rfl

theorem shift_ne {s : I → G} (hd : Directions s) (p : I × G) : shift s p ≠ p := by
  intro he
  exact hd.nontrivial p.1 (mul_eq_left.mp (congrArg Prod.snd he))

variable [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]

/-- Every large set contains a selected directed edge, simultaneously. -/
theorem choose_bits {s : I → G} (hd : Directions s) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1)
    (hα : ((graph s).indepNum : ℝ) ≤ η ^ 2 / 64 * Fintype.card G) :
    ∃ f : I × G → Bool, ∀ A : Finset G, η * Fintype.card G ≤ (#A : ℝ) →
      ∃ (i : I) (x : G), x ∈ A ∧ x * s i ∈ A ∧ f (i,x) = false ∧ f (i,x * s i) = true := by
  let n := Fintype.card G
  let F := I × G → Bool
  let family := univ.filter (fun A : Finset G => η * Fintype.card G ≤ (#A : ℝ))
  let bad (A : Finset G) := avoids (shift s) (internal s A)
  have he : 4^(3*n) * #(family.biUnion bad) ≤
      2^n * (3^(3*n) * Fintype.card F) := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    have hn : #family ≤ 2^n := (card_le_univ family).trans_eq Fintype.card_finset
    refine le_trans ?_ (Nat.mul_le_mul_right _ hn)
    conv_rhs => rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro A hA
    exact avoid_count (shift s) (shift_ne hd) _ _
      (large_internal hd hη hη' hα A (mem_filter.mp hA).2)
  have hlt : 2^n * 3^(3*n) < 4^(3*n) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt (Fintype.card_pos (α := G)))
  have ht : #(family.biUnion bad) < Fintype.card F := by
    apply Nat.lt_of_mul_lt_mul_left
    exact he.trans_lt (by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hlt Fintype.card_pos)
  obtain ⟨f,hf⟩ : ∃ f : F, f ∉ family.biUnion bad := by
    by_contra! h
    have hu : (univ : Finset F) ⊆ family.biUnion bad := fun i _ => h i
    exact ht.not_ge (by simpa only [card_univ] using card_le_card hu)
  refine ⟨f,?_⟩
  intro A hA
  by_contra! hn
  apply hf
  refine mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rintro ⟨i,x⟩ hp h
  obtain ⟨hx,hx'⟩ := (mem_filter.mp hp).2
  obtain ⟨h0,h1⟩ := Prod.mk.inj h
  exact hn i x hx hx' h0 h1

end Choice

section Graphs

variable {G I : Type*} [Group G] {s : I → G}

/-- Proper means two distinct edges incident at any one vertex have different labels. -/
def Proper {X : Type*} {D : SimpleGraph X} (C : D.EdgeLabeling I) : Prop :=
  ∀ (x y z : X) (h : D.Adj x y) (h' : D.Adj x z), y ≠ z → C.get x y h ≠ C.get x z h'

def chosen (s : I → G) (f : I × G → Bool) : SimpleGraph G :=
  fromRel fun x y => ∃ i, x * s i = y ∧ f (i,x) = false ∧ f (i,y) = true

theorem chosen_le (s : I → G) (f : I × G → Bool) : chosen s f ≤ graph s := by
  intro x y h
  obtain ⟨hn,h'⟩ := (fromRel_adj _ _ _).mp h
  apply (mulCayley_adj' _ _ _).mpr
  rcases h' with ⟨i,he,_⟩ | ⟨i,he,_⟩
  · exact ⟨hn,s i,⟨i,rfl⟩,.inl he⟩
  · exact ⟨hn,s i,⟨i,rfl⟩,.inr he.symm⟩

def paint (hd : Directions s) (f : I × G → Bool) : (chosen s f).EdgeLabeling I :=
  (color hd).pullback (Hom.ofLE (chosen_le s f))

theorem incident (hd : Directions s) (f : I × G → Bool) {x y : G}
    (h : (chosen s f).Adj x y) {i : I} (hc : (paint hd f).get x y h = i) :
    (x * s i = y ∧ f (i,x) = false) ∨ (y * s i = x ∧ f (i,x) = true) := by
  change (color hd).get x y (chosen_le s f h) = i at hc
  rcases ((fromRel_adj _ _ _).mp h).2 with ⟨j,he,hf,_⟩ | ⟨j,he,_,hf⟩
  · have eq : j = i := (get_color hd (chosen_le s f h) (a := (j,true)) he).symm.trans hc
    exact eq ▸ Or.inl ⟨he,hf⟩
  · have eq : j = i := (get_color hd (chosen_le s f h) (a := (j,false))
      (mul_inv_eq_iff_eq_mul.mpr he.symm)).symm.trans hc
    exact eq ▸ Or.inr ⟨he,hf⟩

theorem proper_paint (hd : Directions s) (f : I × G → Bool) : Proper (paint hd f) := by
  intro x y z h h' hn he
  rcases incident hd f h he with ⟨hy,hb⟩|⟨hy,hb⟩ <;>
    rcases incident hd f h' rfl with ⟨hz,hb'⟩|⟨hz,hb'⟩
  · exact hn (hy.symm.trans hz)
  · exact Bool.false_ne_true (hb.symm.trans hb')
  · exact Bool.false_ne_true (hb'.symm.trans hb)
  · exact hn (mul_right_cancel (hy.trans hz.symm))

theorem paint_colors (hd : Directions s) (f : I × G → Bool) {x y : G}
    (p : (chosen s f).Walk x y) :
    colors (paint hd f) p = colors (color hd) (p.mapLe (chosen_le s f)) := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [colors,ih]
    rfl

theorem paint_repetition [DecidableEq I] {M : ℕ} (hm : Minimal M s) (f : I × G → Bool) :
    Repetition (paint hm.toDirections f) M := by
  intro x p hp i
  rw [paint_colors]
  exact (minimal_graph hm.toDirections M).mp hm x _ (hp.mapLe (chosen_le s f)) i

end Graphs

section Conclusion
variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I] {s : I → G}

/-- A finite quantitative implication. Neither the ambient Cayley graph nor
the selected subgraph needs to be connected. -/
theorem thin {M : ℕ} (hm : Minimal M s) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (hα : ((graph s).indepNum : ℝ) ≤ η ^ 2 / 64 * Fintype.card G) :
    ∃ (D : SimpleGraph G) (C : D.EdgeLabeling I), D ≤ graph s ∧ Proper C ∧
      Repetition C M ∧ (D.indepNum : ℝ) < η * Fintype.card G := by
  obtain ⟨f,hf⟩ := choose_bits hm.toDirections hη hη' hα
  refine ⟨chosen s f,paint hm.toDirections f,chosen_le _ _,proper_paint _ _,paint_repetition hm _,?_⟩
  obtain ⟨A,hA⟩ := exists_isNIndepSet_indepNum (G := chosen s f)
  rw [← hA.card_eq]
  by_contra! h
  obtain ⟨i,x,hx,hy,h0,h1⟩ := hf _ h
  have hn := (adj_gen hm.toDirections x i).ne
  exact (isIndepSet_iff _).mp hA.isIndepSet hx hy hn
    ((fromRel_adj _ _ _).mpr ⟨hn,.inl ⟨i,rfl,h0,h1⟩⟩)

omit [Group G] [Fintype I] [DecidableEq I] in
theorem chromatic (D : SimpleGraph G) {k : ℕ} (hk : 0 < k)
    (h : (D.indepNum : ℝ) < (k : ℝ)⁻¹ * Fintype.card G) :
    (k : ℕ∞) ≤ D.chromaticNumber := by
  apply le_chromaticNumber_iff_coloring.mpr
  intro m C
  have hcard : Fintype.card G ≤ m * D.indepNum := by
    have hu : ∀ i : Fin m, #(univ.filter fun x => C x = i) ≤ D.indepNum := by
      intro i
      apply IsIndepSet.card_le_indepNum
      rw [isIndepSet_iff]
      intro x hx y hy _ he
      exact C.valid he (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm)
    have hs := sum_le_sum (s := univ) (fun i _ => hu i)
    rw [sum_card_fiberwise_eq_card_filter] at hs
    simpa using hs
  have ha := mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr hk)
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k).ne', one_mul] at ha
  have he : k * D.indepNum < Fintype.card G := by exact_mod_cast ha
  exact (Nat.lt_of_mul_lt_mul_right (he.trans_le hcard)).le

/-- With threshold 1/k the graph has chromatic number at least k. -/
theorem proper_example {M k : ℕ} (hm : Minimal M s) (hk : 0 < k)
    (hα : ((graph s).indepNum : ℝ) ≤ ((k : ℝ)⁻¹)^2 / 64 * Fintype.card G) :
    ∃ (D : SimpleGraph G) (C : D.EdgeLabeling I), Proper C ∧ Repetition C M ∧
      (D.indepNum : ℝ) < (k : ℝ)⁻¹ * Fintype.card G ∧ (k : ℕ∞) ≤ D.chromaticNumber := by
  obtain ⟨D,C,_,hp,hr,hi⟩ := thin hm (by positivity : 0 < (k : ℝ)⁻¹)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hk)) hα
  exact ⟨D,C,hp,hr,hi,chromatic D hk hi⟩

end Conclusion

end
end MultiplicityAudit.Thinning
