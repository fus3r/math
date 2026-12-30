import Positioning.FixedCayley.Probability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Marginals of the product counting law. An injection may pick the next
generator as a distinguished letter without conditioning on its value. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {m n : ℕ}

theorem avg_injection [Nonempty X] {e : I → J} (he : Function.Injective e)
    (f : (I → X) → ℝ) :
    avg (fun g : J → X => f (g ∘ e)) = avg f := by
  classical
  let C := (Set.range e)ᶜ
  let a : I ⊕ ↥C ≃ J :=
    (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl ↥C)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let b := (a.symm.arrowCongr (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow I ↥C X)
  have h (g : J → X) : (b g).1 = g ∘ e := rfl
  calc
    _ = avg (fun t : (I → X) × (↥C → X) => f t.1) :=
      avg_equiv b _ _ fun g => congrArg f (h g).symm
    _ = _ := by simp only [avg_prod, avg_const]

theorem fraction_injection [Nonempty X] {e : I → J} (he : Function.Injective e)
    (P : (I → X) → Prop) :
    fraction (fun g : J → X => P (g ∘ e)) = fraction P := by
  rw [fraction_avg, fraction_avg]
  exact avg_injection he (fun g => ind (P g))

theorem avg_snoc (f : (Fin (n+1) → X) → ℝ) :
    avg f = avg (fun g : Fin n → X => avg (fun y : X => f (Fin.snoc g y))) := by
  let e := (Equiv.prodComm (Fin n → X) X).trans (Fin.snocEquiv (fun _ => X))
  rw [← avg_prod (fun t : (Fin n → X) × X => f (Fin.snoc t.1 t.2))]
  exact (avg_equiv e _ f fun _ => rfl).symm

abbrev Draw (n : ℕ) := Σ p : Prime, Sample p n

def pick (e : Fin m → Fin n) (t : Draw n) : Draw m := ⟨t.1, t.2 ∘ e⟩

theorem tendsto_pick {e : Fin m → Fin n} (he : Function.Injective e) :
    Tendsto (pick e) (draws n) (draws m) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [hp_iff]
  change Tendsto _ _ _ at hs
  exact hs.congr fun p => (fraction_injection (X := SL p) he
    (fun g => (⟨p,g⟩ : Draw m) ∈ s)).symm

def history (h : m ≤ n) (g : Fin n → X) : Fin m → X :=
  g ∘ Fin.castLE h

theorem tendsto_history (h : m ≤ n) :
    Tendsto (fun t : Draw n => (⟨t.1, history h t.2⟩ : Draw m)) (draws n) (draws m) :=
  tendsto_pick (e := Fin.castLE h) (Fin.castLE_injective h)

omit [Fintype X]

@[simp] theorem history_self (g : Fin n → X) (h : n ≤ n) : history h g = g := rfl

theorem history_history {i : ℕ} (h : m ≤ n) (hi : i ≤ m) (g : Fin n → X) :
    history hi (history h g) = history (hi.trans h) g := rfl

theorem history_snoc (g : Fin n → X) (x : X) (h : m ≤ n) :
    history (h.trans (Nat.le_succ n)) (Fin.snoc g x) = history h g := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ => X) x g (Fin.castLE h i)

theorem snoc_history (g : Fin (n+1) → X) :
    Fin.snoc (history (Nat.le_succ n) g) (g (Fin.last n)) = g := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
  · rw [Fin.snoc_castSucc]; rfl

theorem hp_of_cost {Ω : Prime → Type} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)]
    {P : Sigma Ω → Prop} {C a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ p in growingPrimes,
      fraction (fun x : Ω p => ¬P ⟨p,x⟩) ≤ C * size p ^ (-a)) :
    ∀ᶠ t in hp Ω, P t := by
  rw [hp_iff_failure]
  have hc := ((tendsto_rpow_neg_atTop ha).comp grow).const_mul C
  rw [mul_zero] at hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => fraction_nonneg _) h

theorem absorb {α : Type} {l : Filter α} {x : α → ℝ} (hx : Tendsto x l atTop)
    (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ t in l, C * x t ^ a ≤ x t ^ b := by
  have hh := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp hx
  filter_upwards [hx.eventually (eventually_gt_atTop 0),
    hh.eventually (eventually_ge_atTop C)] with t ht h
  change C ≤ x t ^ (b - a) at h
  rwa [Real.rpow_sub ht, le_div_iff₀ (Real.rpow_pos_of_pos ht _)] at h

theorem absorb_prime (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ p in growingPrimes, C * size p ^ a ≤ size p ^ b :=
  absorb grow C hab

end
end FixedCayley
