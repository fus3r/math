import Positioning.Script.Support

/-! Composition, cancellation and path multiplication for matched pairs. -/
namespace Multiplicity.Script
open Models Stack Finset
open Frames (Op Pattern)
open scoped BigOperators Classical
noncomputable section

variable {A B M J L I G H : Type} [Group G] [Group H] {k : ℕ}

def Pair (R : Subgroup (G × G)) (x y : G) : Prop := (x,y) ∈ R

namespace Pair
variable {R : Subgroup (G × G)} {a b c d : G}

theorem one (R : Subgroup (G × G)) : Pair R 1 1 := R.one_mem
theorem mul (ha : Pair R a b) (hc : Pair R c d) : Pair R (a*c) (b*d) :=
  R.mul_mem ha hc
theorem inv (ha : Pair R a b) : Pair R a⁻¹ b⁻¹ := R.inv_mem ha
theorem oriented (ha : Pair R a b) (t : Bool) : Pair R (sign t a) (sign t b) := by
  cases t
  · exact ha.inv
  · exact ha

theorem turn (ha : Pair R a b) (hc : Pair R c d) :
    Pair R (transport a c) (transport b d) := (ha.inv.mul hc).mul ha

theorem path {x y : Path G k} (h : ∀ i, Pair R (x i) (y i)) :
    Pair R (join x) (join y) := by
  induction k with
  | zero => exact one R
  | succ k ih =>
    rw [join,join]
    exact (h 0).mul (ih fun i => h i.succ)

theorem agree (hR : ∀ z, ((1:G),z) ∈ R → z = 1) (ha : Pair R a b) (hc : Pair R c d)
    (he : a = c) : b = d := by
  have hh := ha.inv.mul hc
  rw [he,inv_mul_cancel] at hh
  exact inv_mul_eq_one.mp (hR _ hh)

end Pair

theorem map_join (φ : G →* H) (p : Path G k) :
    φ (join p) = join (fun i => φ (p i)) := by
  induction k with
  | zero => exact map_one _
  | succ k ih => rw [join,join,map_mul,ih]

namespace Data
variable {W : Walk G (Base A M) J} {D : Directions A B M}
    {C : Core W.joint} {Y : L → G} {s : Idx A M J → Set G}
    (P : Data D C Y s)

theorem full (b : Path (Base A M) k) (i : Path J k) (t : Fin k) :
    C.full (zip b i) t = sign (b t).1.2
      (P.entry (.inl (pos (b t,i t))) (D.location b t)) := by
  simp only [Core.full,Core.apply,before_subgroup,Core.shifts,P.shift,P.atom,zip,
    Chart.entry,Directions.location,map_mul,before_map,moved_mul,moved_sign]

include P in
theorem ratio (b : Path (Base A M) k) (i j : Path J k) :
    W.run b i * (W.run b j)⁻¹ = join (C.full (zip b i)) * (join (C.full (zip b j)))⁻¹ := by
  rw [← W.joint_run,← W.joint_run,C.route,C.route]
  simp only [P.shift,zip,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

end Data

end
end Multiplicity.Script

