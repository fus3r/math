import Positioning.Words.Wedge
import Positioning.Words.Letter

/-!
A block of s adjacent nonproportional letters leaves a nonzero term
of degree 2s−2 if s ≥ 2. A singleton uses degree one. The probe
retains a nonzero first derivative to feed the next induction step.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

def block : List (A → F) → Raw A F
  | [] => delta
  | X::l => conv (rawExp X) (block l)

theorem block_probe (h : CharOK F m) (hm : 2 ≤ m)
    {X : A → F} {l : List (A → F)} (hc : (X::l).IsChain Apart) :
    ∃ (p : List (A × A)) (c : ℕ → F), p.length = l.length ∧ c 0 ≠ 0 ∧ c 1 ≠ 0 ∧
      Along (probe p (block (X::l))) X c := by
  induction l generalizing X with
  | nil =>
    rw [block,block,conv_delta]
    exact ⟨[],_,rfl,by simp,by simp,exp_along X⟩
  | cons Y l ih =>
    obtain ⟨⟨a,b,hd⟩,hu⟩ := isChain_cons_cons.mp hc
    obtain ⟨p,c,hp,_,hc',ha⟩ := ih hu
    refine ⟨(a,b)::p,_,by simp [hp],?_,?_,prepend (X := X) ha a b⟩
    · exact div_ne_zero (mul_ne_zero hc' hd) (h.factorial (by omega))
    · exact div_ne_zero (mul_ne_zero hc' hd) (h.factorial hm)

theorem block_detect (h : CharOK F m) (hm : 2 ≤ m)
    {X : A → F} {l : List (A → F)} (hx : X ≠ 0) (hc : (X::l).IsChain Apart) :
    ∃ w, w ≠ [] ∧ w.length ≤ 2*(l.length+1) ∧ block (X::l) w ≠ 0 := by
  by_cases hn : l = []
  · subst l
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hx
    exact ⟨[a],by simp,by simp,by rw [block,block,conv_delta,exp_single]; exact ha⟩
  obtain ⟨p,c,hp,hc',_,ha⟩ := block_probe h hm hc
  have he : probe p (block (X::l)) [] ≠ 0 := by simpa [ha []] using hc'
  obtain ⟨w,hw,hh⟩ := probe_detect _ _ _ he
  rw [length_nil,hp] at hw
  have := length_pos_iff.mpr hn
  exact ⟨w,length_pos_iff.mp (by omega),by omega,hh⟩

theorem Apart.scale {X Y : A → F} (h : Apart X Y) {c : F} (hc : c ≠ 0) :
    Apart (c • X) Y := by
  obtain ⟨a,b,hd⟩ := h
  exact ⟨a,b,by simpa only [det,Pi.smul_apply,smul_eq_mul,mul_sub,mul_assoc]
    using mul_ne_zero hc hd⟩

theorem Apart.change_first {X Y : A → F} {l : List (A → F)}
    (h : (X::l).IsChain Apart) (hc : ∀ Z, Apart X Z → Apart Y Z) :
    (Y::l).IsChain Apart := by
  cases l with
  | nil => exact .singleton _
  | cons Z l =>
    rw [isChain_cons_cons] at h ⊢
    exact ⟨hc _ h.1,h.2⟩

end
end Multiplicity.Words

