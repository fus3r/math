import Positioning.Words.Exponential

/-! A letter lives in its own copy of the input vector space. -/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

variable [DecidableEq I] {i : I} {w : Text I D}

def put (i : I) (X : D → F) : I × D → F := fun a => if a.1 = i then X a.2 else 0

@[simp] theorem put_here (i : I) (X : D → F) (d : D) : put i X (i,d) = X d := by simp [put]

theorem put_smul (i : I) (c : F) (X : D → F) :
    put i (c • X) = c • put i X := by
  funext a
  by_cases h : a.1 = i <;> simp [put,h]

@[simp] theorem put_zero (i : I) : put i (0 : D → F) = 0 := by ext; simp [put]

theorem exp_pure {X : D → F} (h : rawExp (put i X) w ≠ 0) : Pure i w := by
  intro a ha
  by_contra hn
  obtain ⟨u,v,rfl⟩ := mem_iff_append.mp ha
  exact h (by simp [rawExp,put,hn,tensor_append,tensor_cons])

def letter (m : ℕ) (i : I) (X : D → F) := Record.cut m (rawExp (put i X)) (exp_nil _)

theorem letter_coeff (X : D → F) (hw : Allowed m w) :
    (letter m i X).coeff w = rawExp (put i X) w := Record.cut_eq hw

theorem letter_pure {X : D → F} (h : (letter m i X).coeff w ≠ 0) : Pure i w := by
  have hw : Allowed m w := by by_contra hn; exact h (Record.zero _ w hn)
  rw [letter_coeff _ hw] at h
  exact exp_pure h

theorem letter_first (hm : 0 < m) (i : I) (X : D → F) (a : I × D) :
    (letter m i X).coeff [a] = put i X a := by
  rw [letter_coeff _ (short hm),exp_single]

@[simp] theorem letter_zero (i : I) : letter m i (0 : D → F) = 1 := by
  apply Record.eq_of_coeff
  intro w hw
  rw [letter_coeff _ hw,put_zero,raw_zero,Record.one_coeff]

omit [DecidableEq I] in
theorem Pure.bound (hp : Pure i w) (h : Allowed m w) : w.length ≤ m := by
  have he := h.bound {i} (fun x hx => Finset.mem_singleton.mpr (hp _ hx))
  simpa using he

theorem letter_add (h : CharOK F m) (i : I) (X : D → F) (a b : F) :
    letter m i (a • X) * letter m i (b • X) = letter m i ((a+b) • X) := by
  unfold letter
  rw [Record.cut_mul]
  apply Record.eq_of_coeff
  intro w hw
  rw [Record.cut_eq hw,Record.cut_eq hw]
  by_cases hp : Pure i w
  · rw [put_smul,put_smul,put_smul,exp_sum h (hp.bound hw)]
  · have hh : rawExp (put i ((a+b) • X)) w = 0 := by
      by_contra hn; exact hp (exp_pure hn)
    rw [hh]
    by_contra hn
    obtain ⟨u,v,rfl,hu,hv⟩ := conv_nonzero hn
    apply hp
    intro x hx
    exact (mem_append.mp hx).elim (exp_pure hu x) (exp_pure hv x)

theorem letter_inv (h : CharOK F m) (i : I) (X : D → F) :
    (letter m i X)⁻¹ = letter m i (-X) := by
  apply inv_eq_of_mul_eq_one_right
  have hn : (-1:F) • X = -X := by ext; simp
  have hz : (0:F) • X = 0 := by ext; simp
  have ho : (1:F) • X = X := by ext; simp
  simpa only [ho,hn,add_neg_cancel,hz,letter_zero] using letter_add h i X 1 (-1)

end
end Multiplicity.Words

