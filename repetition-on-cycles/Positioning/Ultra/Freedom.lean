import Positioning.Ultra.Path

/-! The finite frame-change implication passes to the limit at each
fixed template and path length. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G : ℕ → Type} [∀ i, Group (G i)] {I J L : Type}
variable {B : Type} {k : ℕ}
namespace Fibres
variable {W : Bundle G B J L} (V : Fibres W)

open Stack
variable {A : Type} [DecidableEq A] (dir : B → A × Bool) (N : ℕ)

theorem freedom {Y : ∀ i, L → G i}
    (h : ∀ᶠ i in along, (V.core i).Freedom dir N (Y i) (V.gens i) k) :
    V.limitCore.Freedom dir N (pushed Y) V.inputs k := by
  intro l hy p u v hu hv he t ht ht' hcut g r hr hr' x hx
  obtain ⟨g',hg'⟩ := internal_surj (D := fun i => (V.core i).K) g
  obtain ⟨r',hr''⟩ := V.path r
  have h₁ : ∀ᶠ i in along, ∀ j, (tail (Core.projDir dir) (zip p u) j).toWord.length ≤ N →
      r' i j = g' i := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : (tail (Core.projDir dir) (zip p u) j).toWord.length ≤ N
    · exact (push_sub_eq (a := fun i => r' i j) (b := g')
        (by rw [hr'',hg',hr j hj])).mono fun _ e _ => e
    exact .of_forall fun _ h' => (hj h').elim
  have h₂ : ∀ᶠ i in along, ∀ j d, sameEdge (Core.projDir dir) (zip p u) j d →
      r' i j = r' i d := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun d => ?_
    by_cases hj : sameEdge (Core.projDir dir) (zip p u) j d
    · exact (push_sub_eq (a := fun i => r' i j) (b := fun i => r' i d)
        (by rw [hr'',hr'',hr' j d hj])).mono fun _ e _ => e
    exact .of_forall fun _ h' => (hj h').elim
  have h₃ : x ∈ V.inputs (p t,u t) := by
    rcases Set.mem_insert_iff.mp hx with rfl | hh
    · exact V.one_mem _
    exact hh
  obtain ⟨z,rfl,hz⟩ := h₃
  have hy' : ∀ᶠ i in along, Y i l ≠ 1 := Ultra.neg.mp (mt push_one.mpr hy)
  rw [V.full,V.full,push_join (fun i => (V.core i).full (zip p u)),
    push_join (fun i => (V.core i).full (zip p v)),pushed,push_transport,push_transport,push_eq] at he
  rw [V.rotate _ r r' hr'',V.rotate _ r r' hr'',← hg',pushed,push_moved,
    push_edit (fun i => (V.core i).rotate (zip p u) (r' i)),
    push_join (G := G) (k := k) (fun i => Function.update ((V.core i).rotate (zip p u) (r' i)) t (z i)),
    push_join (fun i => (V.core i).rotate (zip p v) (r' i)),push_transport,push_transport,push_eq]
  filter_upwards [h,hy',W.weight p u,W.weight p v,he,h₁,h₂,hz] with i hi hyi hui hvi hei hri hr'i hzi
  exact hi l hyi p u v (by rwa [hui]) (by rwa [hvi]) hei t ht ht' hcut (g' i) (r' i)
    hri hr'i _ (Set.mem_insert_of_mem _ hzi)

theorem template (f : Test B J)
    (h : ∀ᶠ i in along, (V.core i).Freedom dir N (f.eval (W.walk i) (W.old i)) (V.gens i) k) :
    V.limitCore.Freedom dir N (f.eval W.joint W.tests) V.inputs k := by
  rw [show f.eval W.joint W.tests = pushed (fun i => f.eval (W.walk i) (W.old i)) from
    funext (W.eval f)]
  exact V.freedom dir N h

end Fibres

end
end Multiplicity.Ultra

