import Positioning.Differences.Determinant

/-! Simultaneous nonvanishing over sufficiently large prime fields. -/
namespace Multiplicity.Differences
open Finset ZMod AddChar
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {W : Type*} [AddCommGroup W] {p : ℕ} [Fact p.Prime] [Module (ZMod p) W]
open Layers

theorem simultaneous [Fintype W] {a b : ℕ} {f g : W → ZMod p}
    (h : Degree a f) (k : Degree b g) (hf : ∃ x, f x ≠ 0) (hg : ∃ x, g x ≠ 0)
    (hp : failure p a + failure p b < 1) : ∃ x, f x ≠ 0 ∧ g x ≠ 0 := by
  by_contra ht
  have he (x : W) : 1 ≤ flag (f x = 0) + flag (g x = 0) := by
    have hh := fun h k => ht ⟨x,h,k⟩
    unfold flag
    split <;> split <;> norm_num
    exact False.elim (hh (by assumption) (by assumption))
  have hu := expect_le_expect (s := univ) (fun x _ => he x)
  rw [Fintype.expect_const,expect_add_distrib] at hu
  exact hp.not_ge (hu.trans (add_le_add (roots h hf) (roots k hg)))

variable {N : Type*} [DecidableEq N] [Fintype N] {d : ℕ}

theorem determinant_degree : Degree (Fintype.card N) (fun A : Matrix N N (ZMod p) => A.det) := by
  have h : Entries 1 (fun A : Matrix N N (ZMod p) => A) :=
    fun _ _ => linear _ (fun _ _ => rfl)
  simpa only [one_mul] using h.det

theorem extend {f : Matrix N N (ZMod p) → ZMod p} (h : Degree d f)
    (hn : 2*(d+1) ≤ Fintype.card N) (hp : failure p d + failure p (Fintype.card N) < 1)
    (hz : ∀ A, A.det = 1 → f A = 0) : ∀ A, f A = 0 := by
  by_contra! hh
  obtain ⟨A,hf,ha⟩ := simultaneous h determinant_degree hh
    ⟨1,by simp⟩ hp
  exact hf (extend_invertible h hn hz A ha)

open Filter Topology

theorem large (a b : ℕ) :
    ∀ᶠ p : ℕ in atTop, failure p a + failure p b < 1 := by
  have he := (failure_limit tendsto_id a).add (failure_limit tendsto_id b)
  exact he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)+0 < 1))

end
end Multiplicity.Differences
