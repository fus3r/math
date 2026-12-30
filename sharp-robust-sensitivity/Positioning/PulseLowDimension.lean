import Positioning.PulseBlocks

/-! Removing coordinates can preserve the absolute top coefficient. Adding
ignored coordinates then yields a fixed-level lower bound in any dimension. -/
namespace Pulse.Lower
open Strip Finset
noncomputable section

variable {n d s : ℕ}

private def ins (b : Bool) (x : Word n) : Word (n+1) :=
  Fin.cons (α := fun _ => Bool) b x

private def cubeIso (n : ℕ) : (Bool × Word n) ≃ Word (n+1) :=
  ⟨fun p => ins p.1 p.2, fun q => (q 0, Fin.tail q),
   by rintro ⟨b,x⟩; simp [ins], fun q => Fin.cons_self_tail q⟩

private theorem cubeIso_apply (b : Bool) (x : Word n) : cubeIso n (b,x) = ins b x := rfl

private theorem flip_other_row (b : Bool) (x : Word n) (i : Fin n) :
    Strip.flip i.succ (ins b x) = ins b (Strip.flip i x) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Strip.flip,ins,Ne.symm (Fin.succ_ne_zero i)]
  · simp [Strip.flip,ins]

private theorem flip_lead (b : Bool) (x : Word n) :
    Strip.flip 0 (ins b x) = ins (!b) x := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [Strip.flip,ins]

private theorem sens_split (f : Word (n+1) → Bool) (b : Bool) (x : Word n) :
    sens f (ins b x) =
      (if f (ins (!b) x) ≠ f (ins b x) then 1 else 0) + sens (f ∘ ins b) x := by
  simp only [sens,card_filter,Fin.sum_univ_succ,flip_other_row,flip_lead,Function.comp_apply]

private theorem wal_split (b : Bool) (x : Word n) :
    wal univ (ins b x) = val b * wal univ x := by
  rw [wal,Fin.prod_univ_succ]
  rfl

private theorem full_split (f : Word (n+1) → Bool) :
    coeff f univ = (coeff (f ∘ ins false) univ - coeff (f ∘ ins true) univ) / 2 := by
  rw [coeff,← Equiv.sum_comp (cubeIso n) (fun x => val (f x) * wal univ x),
    Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [cubeIso_apply,wal_split,coeff,Function.comp_apply,
    val,Bool.false_eq_true,ite_true,ite_false,neg_one_mul,mul_neg,sum_neg_distrib,
    one_mul,pow_succ]
  ring!

private theorem choose_slice (f : Word (n+1) → Bool) :
    ∃ b, coeff f univ ^ 2 ≤ coeff (f ∘ ins b) univ ^ 2 := by
  rw [full_split]
  let a := coeff (f ∘ ins false) univ
  let c := coeff (f ∘ ins true) univ
  by_cases h : a^2 ≤ c^2
  · refine ⟨true,?_⟩
    change ((a-c)/2)^2 ≤ c^2
    nlinarith [sq_nonneg (a+c)]
  · refine ⟨false,?_⟩
    change ((a-c)/2)^2 ≤ a^2
    nlinarith [sq_nonneg (a+c)]

theorem restrict_top (hd : d ≤ n) (f : Word n → Bool) (hs : ∀ x, sens f x ≤ s) :
    ∃ g : Word d → Bool, (∀ x, sens g x ≤ s) ∧ coeff f univ ^ 2 ≤ coeff g univ ^ 2 := by
  induction hd with
  | refl => exact ⟨f,hs,le_rfl⟩
  | @step n hn ih =>
    obtain ⟨b,hb⟩ := choose_slice f
    have hu (x : Word n) : sens (f ∘ ins b) x ≤ s := by
      have hh := hs (ins b x)
      rw [sens_split] at hh
      omega
    obtain ⟨g,hg,he⟩ := ih (f ∘ ins b) hu
    exact ⟨g,hg,hb.trans he⟩

private def pad (f : Word n → Bool) (x : Word (n+1)) := f (Fin.tail x)

private theorem pad_sens (f : Word n → Bool) (hs : ∀ x, sens f x ≤ s)
    (x : Word (n+1)) : sens (pad f) x ≤ s := by
  obtain ⟨⟨b,y⟩,rfl⟩ := (cubeIso n).surjective x
  change sens (pad f) (ins b y) ≤ s
  rw [sens_split]
  have he (c : Bool) : pad f ∘ ins c = f := by funext z; simp [pad,ins]
  rw [he]
  simpa [pad,ins] using hs y

private theorem pad_wal (b : Bool) (x : Word n) (S : Finset (Fin n)) :
    wal (S.image Fin.succ) (ins b x) = wal S x := by
  rw [wal,prod_image (Fin.succ_injective _).injOn]
  rfl

private theorem pad_coeff (f : Word n → Bool) (S : Finset (Fin n)) :
    coeff (pad f) (S.image Fin.succ) = coeff f S := by
  rw [coeff,← Equiv.sum_comp (cubeIso n) (fun x => val (pad f x) * wal (S.image Fin.succ) x),
    Fintype.sum_prod_type,Fintype.sum_bool]
  have h (b) (x : Word n) : pad f (ins b x) = f x := by simp [pad,ins]
  simp only [cubeIso_apply,pad_wal,h,coeff,pow_succ]
  ring

theorem extend_top (hd : d ≤ n) (f : Word d → Bool) (hs : ∀ x, sens f x ≤ s) :
    ∃ (g : Word n → Bool) (S : Finset (Fin n)), (∀ x, sens g x ≤ s) ∧
      S.card = d ∧ coeff g S = coeff f univ := by
  induction hd with
  | refl => exact ⟨f,univ,hs, by simp,rfl⟩
  | @step n hn ih =>
    obtain ⟨g,S,hg,he,hu⟩ := ih
    refine ⟨pad g,S.image Fin.succ,pad_sens g hg,?_,(pad_coeff g S).trans hu⟩
    rw [card_image_of_injective _ (Fin.succ_injective _),he]

end
end Pulse.Lower
