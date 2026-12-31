import Positioning.Alphabet.AlphabetCut
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Positioning.Differences.Determinant
/-!
The distinct-spectrum condition from multiplicity.tex has vanishing cost
at each fixed dimension. All determinants are taken on polynomial input,
including the characteristic pencil before dividing by det Q.
-/
namespace MultiplicityAudit.AlphabetCut
open Multiplicity.Differences Multiplicity.Layers
open Matrix Polynomial Finset Multiplicity.Words Multiplicity.Words.Construction
open scoped Matrix BigOperators Classical
noncomputable section

variable {F W I : Type*} [Field F] [AddCommMonoid W] {n d e : ℕ}

def CoeffDegree (d : ℕ) (f : W → F[X]) := ∀ j, Degree d (fun w => (f w).coeff j)

theorem coeff_const (d : ℕ) (P : F[X]) : CoeffDegree d (fun _ : W => P) :=
  fun _ => constant _ _

theorem coeff_embed {f : W → F} (h : Degree d f) :
    CoeffDegree d (fun x => C (f x)) := by
  intro j
  simp only [coeff_C]
  by_cases hj : j = 0
  · simpa only [hj,ite_true] using h
  · simp only [hj,ite_false]
    exact constant _ _

theorem CoeffDegree.mul {f g : W → F[X]} (h : CoeffDegree d f) (k : CoeffDegree e g) :
    CoeffDegree (d+e) (fun w => f w * g w) := by
  intro j
  simp only [coeff_mul]
  exact Degree.sum _ _ (fun i _ => (h i.1).mul (k i.2))

theorem CoeffDegree.sub {f g : W → F[X]} (h : CoeffDegree d f) (k : CoeffDegree d g) :
    CoeffDegree d (fun w => f w - g w) := by
  intro j
  simp only [coeff_sub]
  exact (h j).sub (k j)

theorem coeff_prod [DecidableEq I] (s : Finset I) (f : I → W → F[X])
    (h : ∀ i ∈ s, CoeffDegree d (f i)) :
    CoeffDegree (d*s.card) (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact coeff_const _ _
  | @insert i s hi ih =>
    rw [forall_mem_insert] at h
    simp only [card_insert_of_notMem hi,prod_insert hi,Nat.mul_succ]
    rw [Nat.add_comm]
    exact h.1.mul (ih h.2)

theorem coeff_det [Fintype I] [DecidableEq I] (M : W → Matrix I I F[X])
    (h : ∀ i j, CoeffDegree d (fun w => M w i j)) :
    CoeffDegree (d * Fintype.card I) (fun w => (M w).det) := by
  intro j
  simp only [Matrix.det_apply',finsetSum_coeff]
  apply Degree.sum
  intro σ _
  have hh := coeff_prod univ (fun i w => M w (σ i) i) (fun i _ => h _ _)
  rw [card_univ] at hh
  have he := (coeff_const (W := W) 0 (↑(↑(Equiv.Perm.sign σ) : ℤ) : F[X])).mul hh
  rw [zero_add] at he
  exact he j

theorem resultant_degree {f : W → F[X]} (h : CoeffDegree d f) (n : ℕ) :
    Degree (d*(n+n)) (fun w => resultant (f w) (derivative (f w)) n n) := by
  have hd : CoeffDegree d (fun w => derivative (f w)) := by
    intro j
    simp only [coeff_derivative]
    exact (h _).scale_right _
  have he : Entries d (fun w => sylvester (f w) (derivative (f w)) n n) := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester,of_apply,Fin.addCases_left]
      by_cases hj : i.val ∈ Set.Icc j.val (j.val + n)
      · simp only [hj,ite_true]; exact hd _
      · simp only [hj,ite_false]; exact constant _ _
    | right j =>
      simp only [sylvester,of_apply,Fin.addCases_right]
      by_cases hj : i.val ∈ Set.Icc j.val (j.val + n)
      · simp only [hj,ite_true]; exact h _
      · simp only [hj,ite_false]; exact constant _ _
  simpa only [Fintype.card_fin,resultant] using he.det

theorem resultant_test {f : F[X]} (hf : f ≠ 0) (hn : f.natDegree = n) :
    resultant f (derivative f) n n ≠ 0 ↔ f.Separable := by
  have h := (natDegree_derivative_le f).trans (Nat.sub_le _ _)
  have he := resultant_add_right_deg f (derivative f) f.natDegree
    (derivative f).natDegree (f.natDegree - (derivative f).natDegree) le_rfl
  rw [Nat.add_sub_of_le h] at he
  have hnz := pow_ne_zero (f.natDegree - (derivative f).natDegree)
    (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hf)
  rw [← hn,he,ne_eq,mul_eq_zero,or_iff_right hnz,resultant_eq_zero_iff]
  simp [hf,separable_def]


def pencil (Q R : Mat (Fin n) F) : F[X] :=
  (scalar (Fin n) X * C.mapMatrix Q - C.mapMatrix R).det

theorem pencil_eq (Q R : Mat (Fin n) F) (hQ : IsUnit Q.det) :
    pencil Q R = (R * Q⁻¹).charpoly * C Q.det := by
  rw [pencil,charpoly,charmatrix,C.map_det,← det_mul,sub_mul,← map_mul,
      Matrix.mul_assoc,nonsing_inv_mul _ hQ,mul_one]

theorem pencil_degree {Q R : W → Mat (Fin n) F} (hQ : Entries 1 Q) (hR : Entries 1 R) :
    CoeffDegree n (fun w => pencil (Q w) (R w)) := by
  unfold pencil
  rw (occs := .pos [1]) [show n = 1 * Fintype.card (Fin n) by simp]
  apply coeff_det
  intro i j
  simp only [Matrix.sub_apply,scalar_apply,diagonal_mul,RingHom.mapMatrix_apply,
    Matrix.map_apply]
  have h := (coeff_const (W := W) 0 (X : F[X])).mul (coeff_embed (hQ i j))
  rw [zero_add] at h
  exact h.sub (coeff_embed (hR i j))

theorem adj_degree {Q : W → Mat (Fin n) F} (hQ : Entries 1 Q) :
    Entries n (fun w => (Q w).adjugate) := by
  intro i j
  simp only [adjugate_apply]
  have he : Entries 1 (fun w => (Q w).updateRow j (Pi.single i 1)) := by
    intro k l
    simp only [updateRow_apply]
    by_cases hj : k = j
    · simp only [hj,ite_true]; exact constant _ _
    · simp only [hj,ite_false]; exact hQ _ _
  simpa only [one_mul,Fintype.card_fin] using he.det

theorem pow_degree {A : W → Mat (Fin n) F} (h : Entries d A) (l : ℕ) :
    Entries (d*l) (fun w => A w ^ l) := by
  induction l with
  | zero => simp only [pow_zero]; exact entries_const _ _
  | succ l ih =>
    simp only [pow_succ,Nat.mul_succ]
    exact ih.mul h

theorem krylov_degree {A : W → Mat (Fin n) F} (h : Entries d A) {v : W → Fin n → F}
    (hv : ∀ i, Degree 1 (fun w => v w i)) :
    Entries (d*n+1) (fun w => krylov (A w) (v w)) := by
  intro i j
  have he := (pow_degree h (j : ℕ)).mono (Nat.mul_le_mul_left d (Nat.le_of_lt j.isLt))
  simp only [krylov,of_apply,mulVec,dotProduct]
  exact Degree.sum _ _ (fun k _ => (he i k).mul (hv k))

theorem krylov_smul (A : Mat (Fin n) F) (v : Fin n → F) (a : F) :
    (krylov (a • A) v).det = (∏ j : Fin n, a^(j:ℕ)) * (krylov A v).det := by
  rw [← det_mul_row (fun j : Fin n => a^(j:ℕ))]
  congr 1
  ext i j
  simp only [krylov,of_apply,smul_pow,smul_mulVec,Pi.smul_apply,smul_eq_mul]

theorem cyclic_of_adjugate (Q R : Mat (Fin n) F) (v : Fin n → F) (hQ : IsUnit Q.det)
    (h : (krylov (R * Q.adjugate) v).det ≠ 0) : IsUnit (krylov (R * Q⁻¹) v).det := by
  rw [nonsing_inv_apply _ hQ,Matrix.mul_smul,krylov_smul,isUnit_iff_ne_zero]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ =>
    pow_ne_zero _ (Units.ne_zero _)) h

def test (v : Triple (Fin n) F) :=
  v.2.1.det * (krylov (v.2.2 * v.2.1.adjugate) v.1).det *
    resultant (pencil v.2.1 v.2.2) (derivative (pencil v.2.1 v.2.2)) n n

def testDegree (n : ℕ) := n + ((1+n)*n+1)*n + n*(n+n)

theorem test_degree {v : W → Triple (Fin n) F}
    (hv : ∀ i, Degree 1 (fun w => (v w).1 i))
    (hQ : Entries 1 (fun w => (v w).2.1)) (hR : Entries 1 (fun w => (v w).2.2)) :
    Degree (testDegree n) (fun w => test (v w)) := by
  have hh := krylov_degree (hR.mul (adj_degree hQ)) hv
  have hu := (hQ.det.mul hh.det).mul (resultant_degree (pencil_degree hQ hR) n)
  simpa only [Fintype.card_fin,Nat.one_mul,testDegree,test] using hu

theorem test_nonzero {a : Fin n → F} (ha : Function.Injective a) :
    test ((fun _ => 1),1,diagonal a) ≠ 0 := by
  have he : pencil (1 : Mat (Fin n) F) (diagonal a) = (diagonal a).charpoly := by
    rw [pencil_eq _ _ (by simp)]
    simp
  let x : Triple (Fin n) F := ((fun _ => 1),1,diagonal a)
  have hc : (krylov (x.2.2 * x.2.1.adjugate) x.1).det ≠ 0 := by
    change (krylov (diagonal a * (1 : Mat (Fin n) F).adjugate) (fun _ => 1)).det ≠ 0
    rw [adjugate_one,mul_one]
    exact (diagonal_cyclic ha).ne_zero
  have hp : (pencil x.2.1 x.2.2).Separable := by
    rw [show pencil x.2.1 x.2.2 = _ from he,charpoly_diagonal]
    exact separable_prod_X_sub_C_iff.mpr ha
  have hn : (pencil x.2.1 x.2.2).natDegree = n := by
    rw [show pencil x.2.1 x.2.2 = _ from he,charpoly_natDegree_eq_dim,Fintype.card_fin]
  have hz : pencil x.2.1 x.2.2 ≠ 0 := he.symm ▸ (charpoly_monic (diagonal a)).ne_zero
  exact mul_ne_zero (mul_ne_zero (show x.2.1.det ≠ 0 by simp [x]) hc)
    ((resultant_test hz hn).mpr hp)

theorem test_imp {x : Triple (Fin n) F} (hq : x.2.1.IsSymm) (hr : x.2.2.IsSymm)
    (h : test x ≠ 0) : Admissible x ∧ (x.2.2 * x.2.1⁻¹).charpoly.Separable := by
  simp only [test,ne_eq,mul_eq_zero,not_or] at h
  have hu := isUnit_iff_ne_zero.mpr h.1.1
  refine ⟨⟨hq,hr,hu,cyclic_of_adjugate _ _ _ hu h.1.2⟩,?_⟩
  have hh := h.2
  rw [pencil_eq _ _ hu] at hh
  have hn := natDegree_mul_C (p := (x.2.2 * x.2.1⁻¹).charpoly) h.1.1
  rw [charpoly_natDegree_eq_dim,Fintype.card_fin] at hn
  exact ((resultant_test (mul_ne_zero (charpoly_monic _).ne_zero
    (C_ne_zero.mpr h.1.1)) hn).mp hh).of_mul_left


/-- The probability space before either determinant restriction. -/
def symmetricSpace (n : ℕ) (F : Type*) [Field F] : Submodule F (Triple (Fin n) F) where
  carrier := {x | x.2.1.IsSymm ∧ x.2.2.IsSymm}
  zero_mem' := ⟨isSymm_zero,isSymm_zero⟩
  add_mem' := fun h g => ⟨h.1.add g.1,h.2.add g.2⟩
  smul_mem' := fun c _ h => ⟨h.1.smul c,h.2.smul c⟩

abbrev Raw (n p : ℕ) [Fact p.Prime] := ↥(symmetricSpace n (ZMod p))

variable {p : ℕ} [Fact p.Prime]

def bad (x : Raw n p) := test x.val = 0

theorem bad_bound (hp : n ≤ p) :
    (Fintype.card {x : Raw n p // bad x} : ℝ) / Fintype.card (Raw n p) ≤
      Multiplicity.Differences.failure p (testDegree n) := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (ZMod p) by simpa [ZMod.card])
  let x : Raw n p := ⟨((fun _ => 1),1,diagonal a),isSymm_one,isSymm_diagonal _⟩
  have ht : Degree (testDegree n) (fun w : Raw n p => test w.val) :=
    test_degree (fun _ => linear _ (fun _ _ => rfl))
      (fun _ _ => linear _ (fun _ _ => rfl)) (fun _ _ => linear _ (fun _ _ => rfl))
  have hz := Multiplicity.Differences.roots ht ⟨x,test_nonzero a.injective⟩
  change (𝔼 w : Raw n p, flag (bad w)) ≤ _ at hz
  rw [Fintype.expect_eq_sum_div_card] at hz
  simp only [flag,sum_boole] at hz
  rw [Fintype.card_subtype]
  exact hz

def inclRaw (a : Alphabet n p) : Raw n p :=
  ⟨a.val, a.property.symmQ, a.property.symmR⟩

theorem raw_bound : Fintype.card (Alphabet n p) ≤ Fintype.card (Raw n p) :=
  Fintype.card_le_of_injective inclRaw fun _ _ h => Subtype.ext (congrArg (fun z : Raw n p => z.val) h)

def keep (a : {x : Raw n p // ¬bad x} × K n p) : {i : Label n p // distinct n p i} :=
  let ht := test_imp (x := a.1.val.val) a.1.val.property.1 a.1.val.property.2 a.1.property
  ⟨(⟨a.1.val.val,ht.1⟩,a.2),ht.2⟩

theorem keep_bound :
    Fintype.card {x : Raw n p // ¬bad x} * Fintype.card (K n p) ≤
      Fintype.card {i : Label n p // distinct n p i} := by
  rw [← Fintype.card_prod]
  refine Fintype.card_le_of_injective keep ?_
  intro x y h
  exact Prod.ext (Subtype.ext (Subtype.ext (congrArg (fun z => z.val.1.val) h)))
    (congrArg (fun z => z.val.2) h)

private theorem fraction_bound {x y a b c : ℕ} (h : x ≤ a) (k : y ≤ b*c)
    (hba : b ≤ a) (hb : 0 < b) (hc : 0 < c) (hle : (a-x)*c ≤ y) :
    ((↑(b*c-y) : ℝ) / (b*c : ℕ)) ≤ (x : ℝ) / a := by
  have hy : ((a:ℝ)-x)*c ≤ y := by
    have hu := Nat.cast_le (α := ℝ) |>.mpr hle
    rw [Nat.cast_mul,Nat.cast_sub h] at hu
    exact hu
  have ha : 0 < a := hb.trans_le hba
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hba' : (b:ℝ) ≤ a := by exact_mod_cast hba
  have hx : (x:ℝ) ≤ a := by exact_mod_cast h
  have hh := mul_le_mul_of_nonneg_right hba'
    (mul_nonneg (sub_nonneg.mpr hx) hc'.le)
  have he := mul_le_mul_of_nonneg_left hy ha'.le
  rw [Nat.cast_sub k,Nat.cast_mul,div_le_div_iff₀ (by positivity) ha']
  nlinarith only [hh,he]

theorem removed_le (hp : n ≤ p) :
    removed n p ≤ Multiplicity.Differences.failure p (testDegree n) := by
  let _ := alphabet_nonempty n p hp
  have h := keep_bound (n := n) (p := p)
  rw [Fintype.card_subtype_compl] at h
  have k := Fintype.card_subtype_le (distinct n p)
  rw [show Fintype.card (Label n p) = _ from Fintype.card_prod _ _] at k
  unfold removed loss
  rw [Fintype.card_subtype_compl,show Fintype.card (Label n p) = _ from Fintype.card_prod _ _]
  exact le_trans (fraction_bound (Fintype.card_subtype_le _) k raw_bound
    Fintype.card_pos Fintype.card_pos h) (bad_bound hp)

open Filter

theorem negligible : Negligible := by
  intro n _ _ ε hε
  obtain ⟨r, hr⟩ := eventually_atTop.mp
    ((failure_limit (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop) (testDegree n)).eventually_lt_const hε)
  exact ⟨r+n, fun p hp _ => (removed_le (n := n) (p := p) (by omega)).trans
    (hr p (by omega)).le⟩

/-- At fixed rank the larger project alphabet and the distinct-spectrum
alphabet have exactly the same vanishing comparison obligation. -/
theorem vanishing_iff_distinct (M : ℕ) : Vanishing M ↔ CutVanishing M :=
  vanishing_iff M negligible

end
end MultiplicityAudit.AlphabetCut
