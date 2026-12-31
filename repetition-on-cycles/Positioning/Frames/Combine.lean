import Positioning.Frames.Twist

/-! Combine two evaluations in disjoint blocks. Each is still
accessible by a readout supported on its own block, and joint
readouts add the observations. -/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M F : Type} [CommRing F] [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

variable {S : Type} [Fintype S] [DecidableEq S]

theorem merge_base (P : Base A B N F) (Q : Base A B M F)
    {e : N → S} {f : M → S} (he : Function.Injective e) (hf : Function.Injective f)
    (hd : ∀ i j, e i ≠ f j) :
    ∃ R : Base A B S F, Extends P R e ∧ Extends Q R f := by
  have hd' (i : B × N) (j : B × M) : copies B e i ≠ copies B f j :=
    fun h => hd i.2 j.2 (congrArg Prod.snd h)
  let a := fun i => padded (copies_inj he) (P.1 i) * padded (copies_inj hf) (Q.1 i)
  let b := fun i => enlarge e (P.2 i) * enlarge f (Q.2 i)
  refine ⟨(a,b),⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i
    change (enlarge (copies B e) (P.1 i).val * enlarge (copies B f) (Q.1 i).val) * inc F (copies B e) = _
    rw [Matrix.mul_assoc,enlarge_other (fun j i => (hd' i j).symm),enlarge_act (copies_inj he)]
  · intro i
    change (enlarge e (P.2 i) * enlarge f (Q.2 i)) * inc F e = _
    rw [Matrix.mul_assoc,enlarge_other (fun j i => (hd i j).symm),enlarge_act he]
  · intro i
    change (enlarge (copies B e) (P.1 i).val * enlarge (copies B f) (Q.1 i).val) * inc F (copies B f) = _
    rw [Matrix.mul_assoc,enlarge_act (copies_inj hf),← Matrix.mul_assoc,enlarge_other hd']
  · intro i
    change (enlarge e (P.2 i) * enlarge f (Q.2 i)) * inc F f = _
    rw [Matrix.mul_assoc,enlarge_act hf,← Matrix.mul_assoc,enlarge_other hd]

theorem injection_move {P : Base A B N F} {Q : Base A B M F} {e : N → M}
    (h : Extends P Q e) (g : Op A B) (U : Matrix C (B × M) F) (x : Triple (B × N) F) :
    push U (push (act Q g).val (push (inc F (copies B e)) x)) =
      push (U * inc F (copies B e)) (push (act P g).val x) := by
  rw [push_mul (act Q g).val,h.act_eq,← push_mul,push_mul U]

theorem combine (D : Pattern A B I J) (P : Params A B I N F) (Q : Params A B I M F)
    {e : N → S} {f : M → S} (he : Function.Injective e) (hf : Function.Injective f)
    (hd : ∀ i j, e i ≠ f j) :
    ∃ R : Params A B I S F, ∀ (U : Matrix C (B × N) F) (V : Matrix C (B × M) F),
      ∃ W, observed D R W = observed D P U + observed D Q V := by
  obtain ⟨R,hP,hQ⟩ := merge_base P.1 Q.1 he hf hd
  let E := inc F (copies B e)
  let G := inc F (copies B f)
  let t := fun i => push E (P.2 i) + push G (Q.2 i)
  refine ⟨(R,t),fun U V => ⟨U * Eᵀ + V * Gᵀ,?_⟩⟩
  have hd' (i : B × N) (j : B × M) : copies B e i ≠ copies B f j :=
    fun h => hd i.2 j.2 (congrArg Prod.snd h)
  have he' : (U * Eᵀ + V * Gᵀ) * E = U := by
    unfold E G
    rw [Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      inc_self (copies_inj he),inc_disjoint (fun j i => (hd' i j).symm),
      Matrix.mul_one,Matrix.mul_zero,add_zero]
  have hf' : (U * Eᵀ + V * Gᵀ) * G = V := by
    unfold E G
    rw [Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,inc_disjoint hd',
      inc_self (copies_inj hf),Matrix.mul_one,Matrix.mul_zero,zero_add]
  funext ⟨j,i⟩
  simp only [observed,moved,t,Pi.add_apply,map_add,encode_add]
  rw [injection_move hP,injection_move hQ,he',hf']

end
end Multiplicity.Frames

