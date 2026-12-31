import Positioning.Differences.Calculus

/-! Elementary calculus for an upper bound on the additive degree. -/
namespace Multiplicity.Differences
open Finset
open scoped BigOperators Classical
noncomputable section

variable {W F I : Type*} [AddCommMonoid W] [Field F] {m n : ℕ} {f g : W → F}

def Degree (d : ℕ) (f : W → F) := Vanish (d+1) f

theorem Degree.mono (h : Degree m f) (hn : m ≤ n) : Degree n f :=
  Vanish.mono h (Nat.succ_le_succ hn)

theorem constant (d : ℕ) (a : F) : Degree d (fun _ : W => a) :=
  (vanish_const a).mono (by omega)

theorem linear (f : W → F) (h : ∀ a b, f (a+b) = f a + f b) : Degree 1 f :=
  vanish_linear _ h

theorem Degree.add (h : Degree m f) (k : Degree m g) :
    Degree m (fun x => f x + g x) := Vanish.add h k

theorem Degree.sub (h : Degree m f) (k : Degree m g) :
    Degree m (fun x => f x - g x) := Vanish.sub h k

theorem Degree.mul (h : Degree m f) (k : Degree n g) :
    Degree (m+n) (fun x => f x * g x) :=
  (Vanish.product h k).mono (by omega)

theorem Degree.scale (h : Degree m f) (c : F) : Degree m (fun x => c * f x) :=
  ((constant 0 c).mul h).mono (by omega)

theorem Degree.scale_right (h : Degree m f) (c : F) : Degree m (fun x => f x * c) :=
  h.mul (constant 0 c)

theorem Degree.sum (s : Finset I) (a : I → W → F) (h : ∀ i ∈ s, Degree m (a i)) :
    Degree m (fun x => ∑ i ∈ s, a i x) := Vanish.sum s a h

theorem Degree.prod (s : List I) (a : I → W → F) (h : ∀ i ∈ s, Degree m (a i)) :
    Degree (m*s.length) (fun x => (s.map (fun i => a i x)).prod) := by
  induction s with
  | nil => exact constant _ 1
  | cons i s ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.mul_succ]
    rw [Nat.add_comm]
    exact h.1.mul (ih h.2)

theorem Degree.comp {W' : Type*} [AddCommMonoid W'] (h : Degree m f) (L : W' → W)
    (hL : ∀ x y, L (x+y) = L x + L y) : Degree m (fun x => f (L x)) := by
  unfold Degree at *
  generalize m+1 = d at *
  induction d generalizing f with
  | zero => exact fun x => h _
  | succ d ih =>
    intro a
    unfold delta
    simp only [hL]
    exact ih (h.step (L a))

end
end Multiplicity.Differences
