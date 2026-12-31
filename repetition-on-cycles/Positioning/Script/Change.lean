import Positioning.Script.Directions

/-! A paired evaluation subgroup transfers arbitrary identities. The
second evaluation may rotate or erase an entire key class, and may
replace an isolated input by a generator. -/
namespace Multiplicity.Script
open Models Stack Finset
open Frames (Op Pattern)
open scoped BigOperators Classical
noncomputable section

variable {A B M J L I G H : Type} [Group G] [Group H] {k : ℕ}

def shiftBy (K : Subgroup G) (r : Option K) (x : G) : G :=
  match r with
  | none => 1
  | some g => moved g x

def Linked (x y : I → G) : Prop :=
  ∃ R : Subgroup (G × G), (∀ i, (x i,y i) ∈ R) ∧ ∀ z, ((1:G),z) ∈ R → z = 1

structure Chart (A B I : Type) {G : Type} [Group G] (K : Subgroup G) where
  θ : Op A B →* G
  v : I → G
  opts : I → Set G

namespace Chart
variable {X : Type} {K : Subgroup G} (C : Chart A B I K)

def entry (i : I) (o : Op A B) : G := moved (C.θ o) (C.v i)

def Matches (D : Pattern A B I X) (r : X → Option K) (y : X → G) : Prop :=
  (∀ i j, Frames.key D i = Frames.key D j → r i = r j) ∧
  ∀ j, (Frames.Isolated D j ∧ y j ∈ C.opts (D.label j)) ∨
    y j = shiftBy K (r j) (C.entry (D.label j) (D.op j))

def Rule (S : Finset (Op A B)) : Prop :=
  ∀ {X : Type} [Fintype X] (D : Pattern A B I X), (∀ j, D.op j ∈ S) →
    ∀ (r : X → Option K) (y : X → G), C.Matches D r y →
      Linked (fun j => C.entry (D.label j) (D.op j)) y

end Chart

structure Data {W : Walk G (Base A M) J} (D : Directions A B M)
    (C : Core W.joint) (Y : L → G) (s : Idx A M J → Set G)
    extends Chart A B (Picks A M J L) C.K where
  shift : ∀ i, (C.shift i : G) = θ (D.dir i.1)
  atom : ∀ i, C.atom i = sign i.1.1.2 (toChart.entry (.inl (pos i)) (D.offset i.1))
  inputs : ∀ i, s i = opts (.inl (pos i))
  inv : ∀ i, ∀ x ∈ opts (.inl i), x⁻¹ ∈ opts (.inl i)
  one : ∀ i, 1 ∈ opts (.inl i)
  old : ∀ l, Y l = 1 ∨ Y l = (v (.inr (l,false)))⁻¹ * v (.inr (l,true))

theorem sign_sign (b : Bool) (x : G) : sign b (sign b x) = x := by cases b <;> simp [sign]

theorem moved_sign (g : G) (b : Bool) (x : G) : moved g (sign b x) = sign b (moved g x) := by
  cases b <;> simp [sign,moved,mul_assoc]

end
end Multiplicity.Script

