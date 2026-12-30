import Positioning.FixedCayley.Centralizer

/-! A polynomial chart of SL₂ with one affine coordinate. At nonzero
top right entry its inverse is unique. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {p : Prime}

abbrev Parameters (p : Prime) := Fp p × Fp p × Fp p

def chart (l r s : Fp p) : SL p :=
  ⟨!![1+s*r,-s; l-r+s*l*r,1-s*l],by simp [Matrix.det_fin_two];ring⟩

def pack (t : Parameters p) := chart t.1 t.2.1 t.2.2
def unpack (g : SL p) : Parameters p :=
  ((g 1 1-1)/g 0 1, (1-g 0 0)/g 0 1, -g 0 1)

theorem unpack_pack {t : Parameters p} (h : t.2.2 ≠ 0) : unpack (pack t) = t := by
  obtain ⟨l,r,s⟩ := t
  change s ≠ 0 at h
  simp [unpack,pack,chart]
  constructor <;> field_simp

theorem pack_unpack {g : SL p} (h : g 0 1 ≠ 0) : pack (unpack g) = g := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pack,unpack,chart] <;> field_simp
  all_goals first | ring1 | linear_combination sl_det g

theorem chart_inv (l r s : Fp p) : (chart l r s)⁻¹ = chart r l (-s) := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [chart] <;> ring

theorem parameters_card (p : Prime) : Fintype.card (Parameters p) = (p:ℕ)^3 := by
  simp only [Parameters,Fp,Fintype.card_prod,ZMod.card]
  ring

theorem miss_card (p : Prime) :
    (univ.filter fun g : SL p => g 0 1 = 0).card ≤ (p:ℕ)^2 := by
  have he : Fintype.card (Fp p × Fp p) = (p:ℕ)^2 := by
    rw [Fintype.card_prod,ZMod.card,pow_two]
  refine le_trans (card_le_card_of_injOn (t := univ) (fun g : SL p => (g 0 0,g 1 0))
    (fun _ _ => mem_univ _) ?_) (by rw [card_univ,he])
  intro g hg u hu hh
  have h₁ := (mem_filter.mp hg).2
  have h₂ := (mem_filter.mp hu).2
  have h₃ : g 0 0 = u 0 0 := congrArg Prod.fst hh
  have h₄ : g 1 0 = u 1 0 := congrArg Prod.snd hh
  have hd := sl_det g
  have hd' := sl_det u
  rw [h₁,h₃,zero_mul,sub_zero] at hd
  rw [h₂,zero_mul,sub_zero] at hd'
  have hn : u 0 0 ≠ 0 := by intro hw; simp [hw] at hd'
  have h₅ := mul_left_cancel₀ hn (hd.trans hd'.symm)
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> first | assumption | exact h₁.trans h₂.symm

theorem chart_zero_card (p : Prime) :
    (univ.filter fun t : Parameters p => t.2.2 = 0).card ≤ (p:ℕ)^2 := by
  refine le_trans (card_le_card_of_injOn (t := univ) (fun t : Parameters p => (t.1,t.2.1))
    (fun _ _ => mem_univ _) ?_) (by rw [card_univ,Fintype.card_prod,ZMod.card,pow_two])
  rintro ⟨l,r,s⟩ h ⟨l',r',s'⟩ h' he
  simp only [mem_coe,mem_filter,mem_univ,true_and,Prod.mk.injEq] at h h' he ⊢
  exact ⟨he.1,he.2,h.trans h'.symm⟩

end
end FixedCayley
