import Positioning.Layers.Orbit

/-! A bound for the mass of one transition, including off-diagonal entries. -/
namespace Multiplicity.Layers
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X Y I D K : Type*}

variable [Fintype X] [Group K] [Fintype K] {ρ : K →* Equiv.Perm X} {t : ℝ}

omit [Fintype X] in
theorem Sparse.shift {x : X} (h : Sparse ρ t x) (g : K) : Sparse ρ t (ρ g x) := by
  intro y
  refine Eq.trans_le (Fintype.expect_equiv (Equiv.mulRight g) _
    (fun k => flag (ρ k x = y)) ?_) (h y)
  intro k
  change _ = flag (ρ (k*g) x = y)
  rw [map_mul,Equiv.Perm.mul_apply]

variable [Fintype I] [Nonempty I] {s : I → K} {ε : ℝ}

theorem point_bound (he : 0 ≤ ε) (hs : Mixing s ε) (ht : 0 ≤ t)
    {x : X} (hx : Sparse ρ t x) : Sparse (fun i => ρ (s i)) ((ε + 2*t)*2) x := by
  intro y
  by_cases hy : ∃ k : K, ρ k x = y
  · obtain ⟨k,hk⟩ := hy
    let T : Finset X := {x,y}
    let f := Cayley.ind T
    have hc : T.card ≤ 2 := (card_insert_le x {y}).trans (by simp)
    have ht' : (support f).card ≤ 2 := (card_le_card (t := T) (by
      intro z hz
      by_contra hn
      exact mem_support.mp hz (Cayley.ind_of_notMem hn))).trans hc
    have hm : mass f ≤ 2 := by
      unfold mass f
      simp only [sq,Cayley.ind_sq]
      have hsum : ∑ z, Cayley.ind T z = ∑ z ∈ T, (1:ℝ) := by simp [Cayley.ind]
      rw [hsum]; simpa using (show (T.card : ℝ) ≤ 2 by exact_mod_cast hc)
    have hu : ∀ z, f z ≠ 0 → Sparse ρ t z := by
      intro z hz
      have ha : z ∈ T := by by_contra hn; exact hz (Cayley.ind_of_notMem hn)
      rcases mem_insert.mp ha with rfl | ha
      · exact hx
      · rw [mem_singleton.mp ha,← hk]; exact hx.shift k
    have hn (z) := Cayley.ind_nonneg T z
    have hcap : ε + t * (support f).card ≤ ε + 2*t := by
      rw [mul_comm 2]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast ht') ht) _
    refine le_trans ?_ ((orbit_bound ρ he hs ht hn hu).trans
      (mul_le_mul hcap hm (mass_pos f) (by positivity)))
    refine expect_le_expect fun i _ => ?_
    have hl := single_le_sum (s := univ) (f := fun z => f z * f (ρ (s i) z))
      (fun z _ => mul_nonneg (hn _) (hn _)) (mem_univ x)
    refine le_trans ?_ hl
    by_cases hz : ρ (s i) x = y
    · simp [flag,hz,f,T]
    · rw [flag_false hz]; exact mul_nonneg (hn _) (hn _)
  · have hh (i : I) : ρ (s i) x ≠ y := fun h => hy ⟨_,h⟩
    simp only [flag_false (hh _),Fintype.expect_const]
    positivity

end
end Multiplicity.Layers

