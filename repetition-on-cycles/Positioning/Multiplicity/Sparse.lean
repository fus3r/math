import Positioning.Multiplicity.Cells
import Positioning.Multiplicity.Difference

/-!
The unrestricted sparse part of §8. After detaching the inputs outside
D, we fix D and the active positions. The remaining letters can be
averaged independently with no constraints on their projected words.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

namespace Channel
variable {I : Type*} {k : ℕ} [DecidableEq I] (U : Channel G I)

variable [Fintype L] [Fintype I] (ρ : Rep G E) (Y : L → G)

omit [DecidableEq I] in
theorem out_sum {X : Type*} (S : Finset X) (f : X → L → Path I k → ℝ)
    (c : L → ℝ) (x : E) :
    U.out ρ Y (fun l p => ∑ i ∈ S, f i l p) c x = ∑ i ∈ S, U.out ρ Y (f i) c x := by
  simp only [out,sum_smul,avg_sum,smul_sum]

omit [DecidableEq I] in
theorem out_mul (a : ℝ) (f : L → Path I k → ℝ) (c : L → ℝ) (x : E) :
    U.out ρ Y (fun l p => a * f l p) c x = a • U.out ρ Y f c x := by
  simp only [out,mul_smul,avg_smul]
  simp_rw [smul_comm _ a,avg_smul]

omit [DecidableEq I] in
theorem out_sub (f g : L → Path I k → ℝ) (c : L → ℝ) (x : E) :
    U.out ρ Y (fun l p => f l p - g l p) c x = U.out ρ Y f c x - U.out ρ Y g c x := by
  simp only [out,sub_smul,avg_sub,smul_sub]

abbrev Activity (I L : Type*) (k : ℕ) := Finset (Fin k) → L → Path I k → Finset (Fin k)

def part (A : Activity I L k) (D S : Finset (Fin k)) (l : L) (p : Path I k) : ℝ :=
  if A D l p = S then U.cost p else 0

def sparse (A : Activity I L k) (D : Finset (Fin k)) (l : L) (p : Path I k) : ℝ :=
  if 2 * #(A D l p) < k then U.cost p else 0

def fewSets (k : ℕ) := univ.filter (fun S : Finset (Fin k) => 2 * #S < k)

omit [Group G] [Fintype L] [Fintype I] [DecidableEq I] in
theorem sparse_eq (A : Activity I L k) (D : Finset (Fin k)) (l : L) (p : Path I k) :
    U.sparse A D l p = ∑ S ∈ fewSets k, U.part A D S l p := by
  simp [sparse,part,fewSets,sum_ite_eq]

def Predictable (rev : Equiv.Perm I) (quiet : G → I → Prop) (A : Activity I L k) : Prop :=
  ∀ D ∈ smallCuts k, ∀ S ∈ fewSets k, ∀ z l,
    Nonempty (U.Box rev quiet (Y l) (U.part A D S l) (D ∪ S) z)

variable [Nonempty L] [Nonempty I] {Y : L → G} {rev : Equiv.Perm I}
    {quiet : G → I → Prop} {A : Activity I L k}
    {γ σ : ℝ} {m : ℕ} {c : L → ℝ} {x : E}

def overhead (I : Type*) [Fintype I] [DecidableEq I] (k : ℕ) (σ : ℝ) : ℝ :=
  Fintype.card (Path (Finset I) k) * (k * σ)

theorem sparse_bound (hγ : 0 < γ) (hγ' : γ ≤ 1) (hσ : 0 ≤ σ) (hU : U.Reversal rev)
    (hp : U.Damped ρ rev quiet Y k (2^m) ((γ^4)^(2^m)*σ))
    (hA : U.Predictable Y rev quiet A) (hc : Mask Y c) (hx : ‖x‖ ≤ 1)
    {D : Finset (Fin k)} (hd : D ∈ smallCuts k) :
    ‖U.out ρ Y (U.sparse A D) c x‖ ≤ 2^k * (γ^k + overhead I k σ) := by
  have he : U.sparse A D = fun l p => ∑ S ∈ fewSets k, U.part A D S l p :=
    funext fun l => funext (U.sparse_eq A D l)
  have ht : (#(fewSets k) : ℝ) ≤ 2^k := by
    exact_mod_cast (show #(fewSets k) ≤ 2^k by simpa using card_le_univ (fewSets k))
  rw [he,out_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by unfold overhead; positivity))
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro S hs
  have he' : k ≤ 4 * #((D ∪ S)ᶜ) := by
    have := (mem_filter.mp hd).2
    have := (mem_filter.mp hs).2
    have := card_union_le D S
    rw [card_compl,Fintype.card_fin]; omega
  refine (U.boxes ρ (hA D hd S hs) (by positivity) (pow_le_one₀ hγ.le hγ') hσ hU hp hc hx).trans ?_
  rw [← pow_mul]
  exact add_le_add_left (pow_le_pow_of_le_one hγ.le hγ' he') _

omit [Nonempty L] [Nonempty I] [DecidableEq I] in
/-- Truncating the finite differences costs at most 4^k. -/
theorem truncated_bound {F : Finset (Fin k) → L → Path I k → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ A ∈ smallCuts k, ‖U.out ρ Y (F A) c x‖ ≤ e) :
    ‖U.out ρ Y (fun l p => truncate (fun A => F A l p)) c x‖ ≤ 4^k * e := by
  unfold truncate diff
  rw [out_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right small_weight he))
  rw [sum_mul]
  refine sum_le_sum fun D hD => ?_
  rw [out_sum,← nsmul_eq_mul]
  refine (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun A ha => ?_)
  rw [out_mul,norm_smul,Real.norm_eq_abs,abs_mul,abs_paritySign,abs_paritySign,one_mul,one_mul]
  exact h _ (mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt
    (Nat.mul_le_mul_left 4 (card_le_card (mem_powerset.mp ha))) (mem_filter.mp hD).2⟩)

end Channel

end
end Multiplicity

