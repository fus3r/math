import Positioning.FixedCayley.FreshList
import Positioning.FixedCayley.ShortWords
import Mathlib.Tactic.Group

/-! Conditional nonconcentration for the ratio of two fresh evaluations
of any fixed word. The old tuple belongs to a single event independent
of both the small set and the fresh variables. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open FreeGroup
variable {p : Prime} {n : ℕ} {f f' : SL p → SL p} {C : ℝ} {w : Word}

theorem Spread.translate (h : Spread (ratioMap f) C) (A B : SL p)
    (he : ∀ y, f' y = A * f y * B) : Spread (ratioMap f') C := by
  intro D S hs
  let T := S.image (fun g => B*g*B⁻¹)
  refine (fraction_mono ?_).trans (h D T (card_image_le.trans_lt hs))
  intro t ht
  have hh : B*ratioMap f' t*B⁻¹ = ratioMap f t := by
    simp only [ratioMap,he];group
  rw [← hh]
  exact mem_image_of_mem _ ht

def wordMap (g : Sample p n) (w : Word) (x : SL p) := evaluate (Fin.snoc g x) w

theorem word_spread_at (hw : Fresh n w) (g : Sample p n)
    (hs : Separated g (w.toWord.length:ℝ)) :
    Spread (ratioMap (wordMap g w)) (40*w.toWord.length+16) := by
  obtain ⟨P,b,f,B,_,_,hd,he⟩ :=
    split_word (L := w.toWord) hs isReduced_toWord hw.1 hw.2
  apply hd.spread.translate (listEval (padded g) P) B
  intro y
  rw [← he,freshList,listEval,mk_toWord]
  rfl

theorem word_spread (hw : Fresh n w) :
    ∀ᶠ t in draws n, Spread (ratioMap (wordMap t.2 w)) (40*w.toWord.length+16) := by
  filter_upwards [separated_fixed n w.toWord.length] with t ht
  exact word_spread_at hw t.2 ht

end
end FixedCayley
