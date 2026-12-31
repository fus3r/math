import Positioning.Script.Real

/-! Transfer subgroup membership along a finite catalogue, using a
zero matrix for erasure and a core matrix for a rotation. -/
namespace Multiplicity.Script
open Models Stack Finset
open Frames (Op Pattern)
open scoped BigOperators Classical
noncomputable section

variable {A B M J L I G H : Type} [Group G] [Group H] {k : ℕ}

open Words
variable {N T X : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N]
  [DecidableEq T] {p m : ℕ} [Fact p.Prime]

omit [Fintype B] [DecidableEq B] in
theorem nonisolated {D : Pattern A B I X} {i j : X} (h : Frames.key D j = Frames.key D i)
    (hi : ¬ Frames.Isolated D i) : ¬ Frames.Isolated D j := by
  intro hj
  exact hi fun a ha => (hj a (ha.trans h.symm)).trans (hj i h.symm).symm

theorem law [Finite T] {P : Frames.Params A B I N (ZMod p)} {S : Finset (Op A B)}
    (hP : Frames.Rule m S P) (label : I → T) :
    Law (root m T (B × N) p) (Frames.act P.1) (fun i => gen m (label i) (P.2 i))
      (fun i => opts m (B × N) p (label i)) S := by
  intro X _ D ho r hr y hy H hg w hw
  rw [inputs_eq,gen_eval] at hw
  have hh (j : X) : ∃ v, y j = gen m (label (D.label j)) v ∧
      (¬ Frames.Isolated D j → v = Frames.push (turn (r j)) (Frames.moved D P j)) := by
    rcases hy j with ⟨hj,v,hv⟩|hj
    · exact ⟨v,hv.symm,fun hn => (hn hj).elim⟩
    rw [inputs_eq,gen_spin] at hj
    exact ⟨_,hj,fun _ => rfl⟩
  choose v hv hv' using hh
  have hm : Frames.Variation D P v := by
    intro t
    by_cases ht : Frames.Isolated D t
    · exact .inl ht
    right
    refine ⟨turn (r t),fun j hj => ?_⟩
    rw [hv' _ (nonisolated hj ht),hr _ _ hj]
  rw [show y = (fun j => gen m ((label ∘ D.label) j) (v j)) from funext hv,gen_eval]
  apply hP D ho label v hm w (H.comap (embed m T (B × N) p))
  intro g
  rw [Subgroup.mem_comap,embed,← Layers.conjugate_inl]
  exact (Subgroup.mem_normalizer_iff.mp (hg.stable g) _).mp hw

end
end Multiplicity.Script

