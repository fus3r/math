import Positioning.Words.Letter
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.Perm.Basic

/-!
Alphabet permutations preserve the two-sided truncation and act by
automorphisms. Both the core action and the symmetry of the involution
version are instances of this construction.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

def pair (p : Equiv.Perm I) (q : Equiv.Perm D) (a : I × D) : I × D := (p a.1,q a.2)

variable (p : Equiv.Perm I) (q : Equiv.Perm D)

@[simp] theorem pair_inv (w : Text I D) :
    (w.map (pair p q)).map (pair p⁻¹ q⁻¹) = w := by simp [map_map,Function.comp_def,pair]

@[simp] theorem pair_inv' (w : Text I D) :
    (w.map (pair p⁻¹ q⁻¹)).map (pair p q) = w := by simp [map_map,Function.comp_def,pair]

theorem Allowed.rename {w : Text I D} (h : Allowed m w) : Allowed m (w.map (pair p q)) := by
  intro v hv s hs
  have hh := hv.map (pair p⁻¹ q⁻¹)
  rw [pair_inv] at hh
  have hu : Over (s.map p.symm.toEmbedding) (v.map (pair p⁻¹ q⁻¹)) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    exact Finset.mem_map.mpr ⟨b.1,hs _ hb,rfl⟩
  simpa only [length_map,Finset.card_map] using h _ hh _ hu

theorem conv_map (f g : Raw A F) (e : D → A) (w : List D) :
    conv f g (w.map e) = conv (fun v => f (v.map e)) (fun v => g (v.map e)) w := by
  induction w generalizing f with
  | nil => rfl
  | cons x w ih =>
    rw [map_cons,conv_cons,conv_cons,ih]
    rfl

def rename (x : Record m I D F) : Record m I D F where
  coeff := fun w => x.coeff (w.map (pair p⁻¹ q⁻¹))
  base := x.base
  zero w h := x.zero _ (fun h' => h (by simpa only [pair_inv'] using h'.rename p q))

theorem rename_mul (x y : Record m I D F) :
    rename p q (x*y) = rename p q x * rename p q y := by
  apply Record.eq_of_coeff
  intro w hw
  change (x*y).coeff (w.map (pair p⁻¹ q⁻¹)) = _
  rw [Record.mul_coeff _ _ (hw.rename _ _),Record.mul_coeff _ _ hw,conv_map]
  rfl

theorem rename_comp (a : Equiv.Perm I) (b : Equiv.Perm D) (x : Record m I D F) :
    rename p q (rename a b x) = rename (p*a) (q*b) x := by
  ext w
  simp [rename,map_map,Function.comp_def,pair]
  rfl

@[simp] theorem rename_one (x : Record m I D F) : rename 1 1 x = x := by
  ext w
  simp [rename,show pair (1 : Equiv.Perm I) (1 : Equiv.Perm D) = id by rfl]

def change (p : Equiv.Perm I) (q : Equiv.Perm D) : MulAut (Record m I D F) where
  toFun := rename p q
  invFun := rename p⁻¹ q⁻¹
  left_inv x := by simp [rename_comp]
  right_inv x := by simp [rename_comp]
  map_mul' := rename_mul p q

end
end Multiplicity.Words

