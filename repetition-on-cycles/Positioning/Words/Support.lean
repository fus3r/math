import Positioning.Words.Block

/-! Private subalphabets, including the two alphabets for gap detection. -/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

def On (P : I → Prop) (x : Record m I D F) : Prop :=
  ∀ w, x.coeff w ≠ 0 → ∀ a ∈ w, P a.1

variable {P : I → Prop} {x y : Record m I D F} {i : I}

theorem On.mono {Q : I → Prop} (h : On P x) (h' : ∀ i, P i → Q i) : On Q x :=
  fun _ hw _ ha => h' _ (h _ hw _ ha)

theorem On.one (P : I → Prop) : On P (1 : Record m I D F) := by
  intro w hw a ha
  cases w with
  | nil => simp at ha
  | cons => exact (hw rfl).elim

theorem On.mul (hx : On P x) (hy : On P y) : On P (x*y) := by
  intro w hw a ha
  have hh : Allowed m w := by by_contra hn; exact hw (Record.zero _ w hn)
  rw [Record.mul_coeff _ _ hh] at hw
  obtain ⟨u,v,rfl,hu,hv⟩ := conv_nonzero hw
  exact (mem_append.mp ha).elim (hx _ hu _) (hy _ hv _)

variable [DecidableEq I]

theorem On.letter_mem (hp : P i) (X : D → F) : On P (letter m i X) :=
  fun _ hw a ha => (letter_pure hw a ha).symm ▸ hp

def line (m : ℕ) (i : I) (l : List (D → F)) : Record m I D F := (l.map (letter m i)).prod

@[simp] theorem line_nil : line m i ([] : List (D → F)) = 1 := rfl
@[simp] theorem line_cons (X : D → F) (l : List (D → F)) :
    line m i (X::l) = letter m i X * line m i l := by simp [line]

theorem line_pure (l : List (D → F)) : On (· = i) (line m i l) := by
  induction l with
  | nil => exact On.one _
  | cons X l ih => rw [line_cons]; exact (On.letter_mem (P := (· = i)) (i := i) rfl X).mul ih

theorem line_coeff (l : List (D → F)) {w : Text I D} (hw : Allowed m w) :
    (line m i l).coeff w = block (l.map (put i)) w := by
  induction l generalizing w with
  | nil => rfl
  | cons X l ih =>
    rw [line_cons,Record.mul_coeff _ _ hw,map_cons,block]
    exact conv_congr (fun _ hv => letter_coeff X (hw.infix hv)) (fun _ hv => ih (hw.infix hv))

theorem Apart.put {X Y : D → F} (h : Apart X Y) (i : I) :
    Apart (Words.put i X) (Words.put i Y) := by
  obtain ⟨a,b,hd⟩ := h
  exact ⟨(i,a),(i,b),by simpa [det] using hd⟩

theorem line_witness (h : CharOK F m) (hm : 2 ≤ m) (i : I)
    {X : D → F} {l : List (D → F)} (hx : X ≠ 0) (hc : (X::l).IsChain Apart)
    (hl : 2*(l.length+1) ≤ m) :
    ∃ w, w ≠ [] ∧ w.length ≤ 2*(l.length+1) ∧ (line m i (X::l)).coeff w ≠ 0 := by
  have hx' : put i X ≠ 0 := by
    intro he
    exact hx (funext fun d => by simpa using congrFun he (i,d))
  have hc' : (put i X :: l.map (put i)).IsChain Apart :=
    (List.isChain_map (put i)).mpr (hc.imp (fun _ _ h' => h'.put i))
  obtain ⟨w,hn,hw,he⟩ := block_detect h hm hx' hc'
  rw [length_map] at hw
  exact ⟨w,hn,hw,by rw [line_coeff _ (short (hw.trans hl)),map_cons]; exact he⟩

end
end Multiplicity.Words

