import Positioning.Words.Alternating

/-!
Maintain the first block while reading a walk from right to left.
Equal consecutive directions merge. The leading run length is stored
as a natural number to exclude cancellation in the characteristic.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

variable [DecidableEq I] {i : I} {x y : Record m I D F} {n : ℕ} {X Y : D → F}

def Run (i : I) (n : ℕ) (X : D → F) (x : Record m I D F) : Prop :=
  X ≠ 0 ∧ ∃ (r : ℕ) (l : List (D → F)) (k : ℕ) (z : Record m I D F),
    0 < r ∧ r + l.length + k ≤ n ∧ (X::l).IsChain Apart ∧
    Seen i (· ≠ i) k z ∧ x = line m i (((r:F) • X)::l) * z

theorem Run.start (hx : X ≠ 0) (hy : Seen i (· ≠ i) n y) :
    Run i (n+1) X (letter m i X * y) :=
  ⟨hx,1,[],n,y,by decide,by simp [Nat.add_comm],.singleton _,hy,by simp⟩

theorem Run.show_term (h : Run i n X x) (hn : 2*n ≤ m)
    (hf : CharOK F m) (hm : 2 ≤ m) : Seen i (· = i) n x := by
  obtain ⟨hx,r,l,k,z,hr,hl,hc,hz,rfl⟩ := h
  have he := hf r hr (by omega)
  have hx' : (r:F) • X ≠ 0 := by
    obtain ⟨d,hd⟩ := Function.ne_iff.mp hx
    exact fun hu => mul_ne_zero he hd (congrFun hu d)
  exact hz.head hn hf hm hx'
    (Apart.change_first hc (fun _ ha => ha.scale he)) (by omega)

theorem Run.prepend (h : Run i n Y y) (hn : 2*(n+1) ≤ m)
    (hf : CharOK F m) (hx : X ≠ 0) (ha : Apart X Y ∨ X = Y) :
    Run i (n+1) X (letter m i X * y) := by
  obtain ⟨hy,r,l,k,z,hr,hl,hc,hz,rfl⟩ := h
  rcases ha with ha | rfl
  · have he := hf r hr (by omega)
    have hu : Apart X ((r:F) • Y) := by
      obtain ⟨a,b,hd⟩ := ha
      refine ⟨a,b,?_⟩
      rw [show det X ((r:F) • Y) a b = (r:F) * det X Y a b by
        simp only [det,Pi.smul_apply,smul_eq_mul]; ring]
      exact mul_ne_zero he hd
    exact ⟨hx,1,((r:F) • Y)::l,k,z,by decide,by rw [length_cons]; omega,
      .cons_cons hu (Apart.change_first hc fun _ ha' => ha'.scale he),hz,by simp [mul_assoc]⟩
  · refine ⟨hx,r+1,l,k,z,by omega,by omega,hc,hz,?_⟩
    have he := letter_add hf i X 1 r
    rw [one_smul,add_comm] at he
    rw [line_cons,line_cons,← mul_assoc,← mul_assoc,he,Nat.cast_succ,mul_assoc]

end
end Multiplicity.Words

