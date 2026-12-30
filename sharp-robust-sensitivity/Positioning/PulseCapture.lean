import Positioning.PulseRec
import Positioning.PulseEnergy
import Mathlib.Tactic.Positivity

/-! Energy on a prescribed set of internal labels. A birth is compressed from
the signed toggle operator because the number of registered labels increases. -/
namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

def energy (v : Finset (Fin n) → Word n → ℝ) : ℝ :=
  ∑ L, ∑ y, (v L y)^2

def cut (D : Finset (Fin n)) (v : Finset (Fin n) → Word n → ℝ)
    (L : Finset (Fin n)) (y : Word n) : ℝ :=
  if L ⊆ D then v L y else 0

@[simp] theorem cut_univ (v : Finset (Fin n) → Word n → ℝ) : cut univ v = v := by
  funext L y
  simp [cut]

variable {f : Word n → Bool} {A : ℕ → Word n → Prop} {x y : Word n}
    {R D L : Finset (Fin n)} {p : List Step} {a : Step}

theorem cut_ne {v : Finset (Fin n) → Word n → ℝ} (hn : cut D v L y ≠ 0) :
    L ⊆ D ∧ v L y ≠ 0 := by
  by_cases h : L ⊆ D
  · exact ⟨h,by simpa [cut,h] using hn⟩
  · exact (hn (by simp [cut,h])).elim

theorem cut_snoc (hn : cut D (dp f A x R (p ++ [a])) L y ≠ 0) :
    cut D (dp f A x R (p ++ [a])) L y =
      ∑ i ∈ keys R L a, edge f i y * cut D (dp f A x R p) (prior L i a) (Strip.flip i y) := by
  obtain ⟨hl,hd⟩ := cut_ne hn
  rw [cut, ite_eq_left hl, dp_snoc hd]
  refine sum_congr rfl fun i _ => ?_
  have h : prior L i a ⊆ D := by
    cases a with
    | birth => exact (erase_subset _ _).trans hl
    | cross | ret => exact hl
  rw [cut,ite_eq_left h]

theorem cut_plain {b : ℕ} (ha : a ≠ .birth)
    (hb : ∀ L y, cut D (dp f A x R (p ++ [a])) L y ≠ 0 → (keys R L a).card ≤ b) :
    energy (cut D (dp f A x R (p ++ [a]))) ≤ (b:ℝ) * energy (cut D (dp f A x R p)) := by
  let v := cut D (dp f A x R p)
  let w := cut D (dp f A x R (p ++ [a]))
  rw [energy,energy,mul_sum]
  refine sum_le_sum fun L _ => ?_
  by_cases hz : ∀ y, w L y = 0
  · change (∑ y, (w L y)^2) ≤ (b:ℝ) * ∑ y, (v L y)^2
    simp only [hz, zero_pow (by decide : (2:ℕ) ≠ 0), sum_const_zero]
    positivity
  push Not at hz
  obtain ⟨z,hz⟩ := hz
  refine le_trans ?_ ((plain_energy f (keys R L a) (v L)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb L z hz)) (sum_nonneg fun _ _ => sq_nonneg _)))
  refine sum_le_sum fun y _ => ?_
  by_cases hn : cut D (dp f A x R (p ++ [a])) L y = 0
  · rw [hn,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _
  rw [cut_snoc hn]
  have hp (i : Fin n) : prior L i a = L := by cases a <;> first | contradiction | rfl
  simp only [hp,v,le_refl]

theorem cut_cross :
    energy (cut D (dp f A x R (p ++ [.cross]))) ≤
      (R.card:ℝ) * energy (cut D (dp f A x R p)) :=
  cut_plain (by decide) (fun _ _ _ => le_rfl)

theorem cut_ret {m : ℕ} (hm : p.count .birth ≤ m) :
    energy (cut D (dp f A x R (p ++ [.ret]))) ≤
      (m:ℝ) * energy (cut D (dp f A x R p)) := by
  apply cut_plain (by decide)
  intro L y hn
  have he := (dp_support (cut_ne hn).2).2.1
  simpa [keys,he] using hm

theorem cut_birth :
    energy (cut D (dp f A x R (p ++ [.birth]))) ≤
      (D.card:ℝ) * energy (cut D (dp f A x R p)) := by
  refine le_trans ?_ (lifted_energy f D (cut D (dp f A x R p)))
  refine sum_le_sum fun L _ => sum_le_sum fun y _ => ?_
  by_cases hn : cut D (dp f A x R (p ++ [.birth])) L y = 0
  · rw [hn,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _
  obtain ⟨hl,hd⟩ := cut_ne hn
  have hL : L.card = p.count .birth + 1 := by
    simpa using (dp_support hd).2.1
  rw [cut_snoc hn,keys]
  apply le_of_eq
  congr 1
  refine Eq.trans ?_ (sum_subset hl ?_)
  · refine sum_congr rfl fun i hi => ?_
    rw [prior,toggle,ite_eq_left hi]
  · intro i _ hi
    have hz : cut D (dp f A x R p) (toggle i L) (Strip.flip i y) = 0 := by
      by_contra hn'
      have he := (dp_support (cut_ne hn').2).2.1
      rw [toggle,ite_eq_right hi,card_insert_of_notMem hi] at he
      omega
    rw [hz,mul_zero]

theorem cut_nil :
    energy (cut D (dp f A x R [])) ≤ 1 := by
  classical
  calc
    _ ≤ ∑ L : Finset (Fin n), ∑ y : Word n,
        if L = ∅ then (if y = x then (1:ℝ) else 0) else 0 := by
      refine sum_le_sum fun L _ => sum_le_sum fun y _ => ?_
      by_cases hn : cut D (dp f A x R []) L y = 0
      · rw [hn]
        split_ifs <;> simp
      obtain ⟨_,he⟩ := cut_ne hn
      obtain ⟨w,hm,hl,hy,_⟩ := dp_alive he
      have hw : w = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [← mark_length R ∅ w,hm]
        rfl
      subst w
      rw [seen_nil] at hl
      rw [endpt] at hy
      subst L y
      simp only [cut,empty_subset,ite_true,dp,List.length_nil,words,sum_singleton,wt]
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      simp

end
end Pulse
