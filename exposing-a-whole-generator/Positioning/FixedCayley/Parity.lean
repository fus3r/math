import Positioning.FixedCayley.Substitution

/-! The distinguished generator has index zero. Even and odd refer
to its multiplicity modulo two in a reduced word. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n : ℕ} {u v : Word} {X Y : FieldOp n} {F G : TreeOp}

def signWord : Word →* ℝˣ :=
  FreeGroup.lift fun j => if j = 0 then -1 else 1

def EvenAt (n : ℕ) (u : Word) := Uses n u ∧ signWord u = 1
def OddAt (n : ℕ) (u : Word) := Uses n u ∧ signWord u = -1
def Avoids (u : Word) : Prop := ∀ j ∈ u.toWord, j.1 ≠ 0
def Away (n : ℕ) (u : Word) := EvenAt n u ∧ Avoids u

theorem Avoids.inv (h : Avoids u) : Avoids u⁻¹ := by
  intro j hj
  rw [FreeGroup.toWord_inv,FreeGroup.invRev,List.mem_reverse,List.mem_map] at hj
  obtain ⟨i,hi,rfl⟩ := hj
  exact h i hi

theorem Avoids.mul (h : Avoids u) (h' : Avoids v) : Avoids (u*v) := by
  intro j hj
  exact (List.mem_append.mp ((FreeGroup.toWord_mul_sublist u v).subset hj)).elim (h j) (h' j)

theorem even_language (n : ℕ) : Language (EvenAt n) where
  one := ⟨uses_one _,map_one _⟩
  mul := fun _ _ h h' => ⟨h.1.mul h'.1,by rw [map_mul,h.2,h'.2,one_mul]⟩

theorem away_language (n : ℕ) : Language (Away n) where
  one := ⟨(even_language n).one,by simp [Avoids]⟩
  mul := fun _ _ h h' => ⟨(even_language n).mul _ _ h.1 h'.1,h.2.mul h'.2⟩

theorem away_of {j : ℕ} (hj : j < n) (hj' : j ≠ 0) : Away n (FreeGroup.of j) :=
  ⟨⟨uses_of hj,by simp [signWord,hj']⟩,by simp [Avoids,hj']⟩

theorem Away.inv (h : Away n u) : Away n u⁻¹ :=
  ⟨⟨h.1.1.inv,by rw [map_inv,h.1.2,inv_one]⟩,h.2.inv⟩

theorem odd_zero (n : ℕ) : OddAt (n+1) (FreeGroup.of 0) :=
  ⟨uses_of (Nat.succ_pos n),by simp [signWord]⟩

theorem OddAt.inv (h : OddAt n u) : OddAt n u⁻¹ :=
  ⟨h.1.inv,by rw [map_inv,h.2];simp⟩

abbrev PairedEven {n : ℕ} (X : FieldOp n) (F : TreeOp) := Approx True (EvenAt n) X F
abbrev PairedOdd {n : ℕ} (X : FieldOp n) (F : TreeOp) := Approx True (OddAt n) X F

theorem PairedEven.coupled (h : PairedEven X F) : Coupled X F :=
  h.mono fun _ h => h.1

theorem PairedOdd.coupled (h : PairedOdd X F) : Coupled X F :=
  h.mono fun _ h => h.1

theorem PairedEven.even (h : PairedEven X F) (hy : PairedEven Y G) :
    PairedEven (X*Y) (F*G) := h.mul hy (even_language _).mul

theorem PairedEven.odd (h : PairedEven X F) (hy : PairedOdd Y G) :
    PairedOdd (X*Y) (F*G) :=
  h.mul hy fun _ _ hu hv => ⟨hu.1.mul hv.1,by rw [map_mul,hu.2,hv.2,one_mul]⟩

theorem PairedOdd.even (h : PairedOdd X F) (hy : PairedEven Y G) :
    PairedOdd (X*Y) (F*G) :=
  h.mul hy fun _ _ hu hv => ⟨hu.1.mul hv.1,by rw [map_mul,hu.2,hv.2,mul_one]⟩

theorem PairedOdd.odd (h : PairedOdd X F) (hy : PairedOdd Y G) :
    PairedEven (X*Y) (F*G) :=
  h.mul hy fun _ _ hu hv => ⟨hu.1.mul hv.1,by rw [map_mul,hu.2,hv.2,neg_mul_neg,one_mul]⟩

theorem PairedOdd.vanish (h : PairedOdd X F) : mean F = 0 := by
  apply h.mean_zero
  rintro ⟨_,he⟩
  rw [map_one] at he
  have hh := congrArg (fun x : ℝˣ => (x:ℝ)) he
  norm_num at hh

end
end FixedCayley
