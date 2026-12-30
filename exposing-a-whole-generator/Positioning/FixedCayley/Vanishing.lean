import Positioning.FixedCayley.TopCoeff

/-! Interpolate a nonzero polynomial in three entries vanishing on a
small set of group elements. We index its monomials by a finite box. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {p : Prime} {D : ℕ}

abbrev Powers (D : ℕ) := Fin (D+1) × Fin (D+1) × Fin (D+1)

def weight (i : Powers D) := i.1.val + i.2.1.val + i.2.2.val

theorem weight_le (i : Powers D) : weight i ≤ 3*D := by unfold weight;omega

def coordinate (i : Powers D) (g : SL p) : Fp p :=
  (-g 0 1)^i.1.val * (-g 1 1)^i.2.1.val * (g 0 0)^i.2.2.val

theorem powers_card (D : ℕ) : Fintype.card (Powers D) = (D+1)^3 := by
  simp only [Powers,Fintype.card_prod,Fintype.card_fin];ring

theorem interpolate (S : Finset (SL p)) (h : S.card < (D+1)^3) :
    ∃ (s : Finset (Powers D)) (c : Powers D → Fp p), s.Nonempty ∧
      (∀ i ∈ s, c i ≠ 0) ∧ ∀ g ∈ S, ∑ i ∈ s, c i * coordinate i g = 0 := by
  let v : Powers D → (↥S → Fp p) := fun i g => coordinate i g.val
  have hn : ¬ LinearIndependent (Fp p) v := by
    intro he
    have hh := he.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_coe,powers_card] at hh
    exact h.not_ge hh
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨univ.filter (fun i => c i ≠ 0),c,⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,
    fun j hj => (mem_filter.mp hj).2,?_⟩
  intro g hg
  rw [sum_filter_of_ne (by intro j _ hj he; exact hj (by rw [he,zero_mul]))]
  exact (Finset.sum_apply ⟨g,hg⟩ univ (fun j => c j • v j)).symm.trans
    (congrFun hc ⟨g,hg⟩)

theorem TopCoeff.sum_top {K I : Type} [Field K] (s : Finset I)
    (a : I → K) (f : I → K → K) (w : I → ℕ) {m k : ℕ} (hm : 0 < m)
    (hw : ∀ i ∈ s, w i ≤ k) (h : ∀ i ∈ s, TopCoeff (m*w i) (a i) (f i)) :
    TopCoeff (m*k) (∑ i ∈ s with w i = k, a i) (fun x => ∑ i ∈ s, f i x) := by
  rw [sum_filter]
  apply TopCoeff.sum
  intro i hi
  split
  next he => rw [← he]; exact h i hi
  next he => exact (h i hi).raise (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (hw i hi) he) hm)

end
end FixedCayley
