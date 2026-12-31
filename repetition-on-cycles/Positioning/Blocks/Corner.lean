import Positioning.Blocks.Column

/-! Embedding one unrestricted matrix as a diagonal block. We track
cost in the ambient special linear group through this embedding. -/
namespace Multiplicity.Blocks
open Finset Words
open Matrix hiding col
open Frames (col col_other col_self shear)
open scoped Matrix Classical
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

variable {f : GroupSeminorm (Big B N F)} {d : ℝ} {g : Big B N F} {s : Finset B} {i j : B}

def corner (i : B) (a : Mat N F) : Mat (B × N) F :=
  Frames.enlarge (fun k : N => (i,k)) a

theorem corner_det (i : B) (a : Mat N F) : (corner i a).det = a.det :=
  Frames.enlarge_det (fun _ _ h => congrArg Prod.snd h) a

theorem corner_same (i : B) (a : Mat N F) : corner i a * col F N i = col F N i * a :=
  Frames.enlarge_act (fun _ _ h => congrArg Prod.snd h) a

theorem corner_other (h : i ≠ j) (a : Mat N F) : corner i a * col F N j = col F N j :=
  Frames.enlarge_other (fun _ _ e => h (congrArg Prod.fst e)) a

theorem col_ext {P Q : Mat (B × N) F}
    (h : ∀ i : B, P * col F N i = Q * col F N i) : P = Q := by
  ext u v
  obtain ⟨i,k⟩ := v
  have he := h i
  rw [Frames.col,Frames.mul_inc,Frames.mul_inc] at he
  exact congrArg (fun M => M u k) he

theorem corner_mul (i : B) (a b : Mat N F) :
    corner i (a*b) = corner i a * corner i b := by
  apply col_ext
  intro j
  by_cases hij : i = j
  · subst j
    rw [Matrix.mul_assoc,corner_same,corner_same,← Matrix.mul_assoc (corner i a),corner_same,Matrix.mul_assoc]
  rw [Matrix.mul_assoc,corner_other hij,corner_other hij,corner_other hij]

def Price (f : GroupSeminorm (Big B N F)) (i : B) (a : Mat N F) (d : ℝ) :=
  ∃ g : Big B N F, g.val = corner i a ∧ f g ≤ d

theorem Price.mul {a b : Mat N F} {c : ℝ} (ha : Price f i a d) (hb : Price f i b c) :
    Price f i (a*b) (d+c) := by
  obtain ⟨x,hx,hx'⟩ := ha
  obtain ⟨y,hy,hy'⟩ := hb
  exact ⟨x*y,by rw [SpecialLinearGroup.coe_mul,hx,hy,corner_mul],
    (map_mul_le_add f _ _).trans (add_le_add hx' hy')⟩

theorem Price.bound {a : Mat N F} (h : Price f i a d) (hg : g.val = corner i a) :
    f g ≤ d := by
  obtain ⟨x,hx,hx'⟩ := h
  rwa [show g = x from Subtype.ext (hg.trans hx.symm)]

theorem last (h : Done {j} g) (h0 : ∀ i, i ≠ j → block g i j = 0) :
    g.val = corner j (block g j j) := by
  ext u v
  obtain ⟨i,k⟩ := u
  obtain ⟨l,r⟩ := v
  suffices he : block g i l = (col F N i)ᵀ * (corner j (block g j j) * col F N l) by
    rw [← entry,he,← Matrix.mul_assoc,Frames.col,Frames.col,Frames.inc_mul,Frames.mul_inc]
    rfl
  by_cases hj : j = l
  · subst l
    rw [corner_same,← Matrix.mul_assoc]
    by_cases hi : i = j
    · rw [hi,col_self,Matrix.one_mul]
    rw [h0 i hi,col_other hi,Matrix.zero_mul]
  rw [corner_other hj,h l (by simp [Ne.symm hj])]
  split
  · subst l
    exact (col_self _).symm
  exact (col_other ‹_›).symm

end
end Multiplicity.Blocks

