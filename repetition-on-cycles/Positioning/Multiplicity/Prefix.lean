import Positioning.Multiplicity.Boxes

/-!
Conjugating a test by a list of private factors. The comparison lemma
allows earlier silent factors to be discarded one at a time.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable {k : ℕ}

theorem transport_mul (a b y : G) : transport (a*b) y = transport b (transport a y) := by
  unfold transport; group

@[simp] theorem transport_one (y : G) : transport 1 y = y := by simp [transport]

theorem transport_inj (a : G) : Function.Injective (transport a) := by
  intro x y he
  simpa only [← transport_mul,mul_inv_cancel,transport_one] using congrArg (transport a⁻¹) he

theorem before_next (u : Path G (k+1)) (i : Fin k) :
    before u i.succ = before u i.castSucc * u i.castSucc := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero => rw [before_succ, Fin.castSucc_zero,before_zero,before_zero,one_mul,mul_one]
    | succ i =>
      rw [before_succ, ih, Fin.castSucc_succ, before_succ, mul_assoc]

theorem before_last (u : Path G (k+1)) :
    join u = before u (Fin.last k) * u (Fin.last k) := by
  induction k with
  | zero => simp [join]
  | succ k ih =>
    rw [join,ih,← Fin.succ_last,before_succ,mul_assoc]

def state (y : G) (u : Path G k) (t : Fin k) := transport (before u t) y

theorem sync (y : G) (u v : Path G k) (t : Fin k)
    (h : ∀ i < t, state y u i = state y v i →
      transport (u i) (state y u i) = transport (v i) (state y v i)) :
    state y u t = state y v t := by
  cases k with
  | zero => exact t.elim0
  | succ k =>
    induction t using Fin.induction with
    | zero => simp [state]
    | succ i ih =>
      have he := h i.castSucc Fin.castSucc_lt_succ
        (ih fun j hj => h j (hj.trans Fin.castSucc_lt_succ))
      simpa only [state,before_next,transport_mul] using he

theorem state_congr (y : G) {u v : Path G k} (t : Fin k) (h : ∀ i < t, u i = v i) :
    state y u t = state y v t :=
  sync y u v t fun i hi e => by rw [e,h i hi]

theorem compare_letter (y : G) {u v : Path G k} (t : Fin k)
    (hs : ∀ i, i ≠ t → u i = v i)
    (he : transport (join u) y = transport (join v) y) :
    transport (u t) (state y u t) = transport (v t) (state y u t) := by
  induction k generalizing y with
  | zero => exact t.elim0
  | succ k ih =>
    rw [join,join,transport_mul,transport_mul] at he
    cases t using Fin.cases with
    | zero =>
      have ht : (fun i : Fin k => u i.succ) = fun i => v i.succ :=
        funext fun i => hs _ (Fin.succ_ne_zero i)
      rw [ht] at he
      simpa [state] using transport_inj _ he
    | succ t =>
      rw [← hs 0 (Fin.succ_ne_zero _).symm] at he
      simpa only [state,before_succ,transport_mul] using
        ih (transport (u 0) y) (u := fun i => u i.succ) (v := fun i => v i.succ) t
          (fun i hi => hs _ (fun h => hi (Fin.succ_inj.mp h))) he


end
end Multiplicity

