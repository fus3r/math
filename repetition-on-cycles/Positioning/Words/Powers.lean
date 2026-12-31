import Positioning.Words.Differential
import Positioning.Differences.Period

/-! Polynomial powers and exponent p for the local record groups. -/
namespace Multiplicity.Words
open List
open scoped Classical
noncomputable section

variable {F I D : Type*} [Field F] {m : ℕ} {w : Text I D}
open Differences

theorem power_degree (x : Record m I D F) (w : Text I D) :
    Degree w.length (fun k : ℕ => (x^k).coeff w) := by
  induction w using (measure (fun w : Text I D => w.length)).wf.induction with
  | h w ih =>
    by_cases hw : Allowed m w
    · by_cases hn : 0 < w.length
      · intro a
        have he (k : ℕ) : (x^(k+a)).coeff w - (x^k).coeff w =
            (x^a).coeff w + Record.lower (x^k) (x^a) w := by
          rw [pow_add,Record.triangular _ _ hw hn]; ring
        unfold Differences.delta
        simp only [he]
        apply Vanish.add ((vanish_const _).mono hn)
        apply Vanish.sum (cuts w) (fun j k => (x^k).coeff (w.take j) * (x^a).coeff (w.drop j))
        intro j hj
        have ht := (cut_lengths hj).2.1
        exact Vanish.mono ((ih _ ht).scale_right _) ht
      · have hb : w = [] := by simpa using hn
        subst w
        simp only [Record.base]
        exact constant _ _
    · simp only [Record.zero _ w hw]
      exact constant _ _

theorem Length.exponent {L p : ℕ} [Fact p.Prime] [CharP F p]
    {H : Subgroup (Record m I D F)} (h : Length H L) (hp : L < p)
    {x : Record m I D F} (hx : x ∈ H) : x^p = 1 := by
  apply Record.eq_of_coeff
  intro w _
  by_cases hw : L < w.length
  · rw [h _ (H.pow_mem hx p) _ hw,h _ H.one_mem _ hw]
  · have hh := periodic (p := p) (Vanish.mono (power_degree x w) (by omega))
    simpa only [pow_zero] using hh

end
end Multiplicity.Words
