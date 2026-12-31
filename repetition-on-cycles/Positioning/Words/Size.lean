import Positioning.Words.Evaluation

/-!
Bound the order of the genuine private subgroup by p to an exponent
independent of p. Record the polynomial probes on a fixed grid. The
ambient group of arbitrary functions on the dual has no such bound.
-/
namespace Multiplicity.Words
open Frames Differences Module Finset
open scoped BigOperators Classical
noncomputable section

variable {N I T : Type*} [Fintype N] [DecidableEq T] {m p k L : ℕ} [Fact p.Prime]

abbrev Tests (I N : Type*) (L : ℕ) :=
  Σ k : Fin (L+1), (Fin k.val → I) × Grid (Fin k.val × Coord N) L

variable [Fintype I] (label : I → T)

def answers (x : Space m T N p) (a : Tests I N L) :=
  value x (label ∘ a.2.1) (node (ZMod p) a.2.2)

variable {label} {x y : Space m T N p} {s : Finset T}

omit [Fintype I] in
theorem answers_value (hx : x ∈ letters m s N p) (hy : y ∈ letters m s N p)
    (he : answers label x = answers (L := L) label y) (hk : k ≤ L) (b : Fin k → I)
    (z : Fin k × Coord N → ZMod p) :
    value x (label ∘ b) z = value y (label ∘ b) z := by
  have hh := ((value_degree hx (label ∘ b)).sub (value_degree hy (label ∘ b))).mono hk
  apply sub_eq_zero.mp
  apply grid (separate hh) _ z
  intro i
  exact sub_eq_zero.mpr (congrFun he ⟨⟨k,Nat.lt_succ_of_le hk⟩,b,i⟩)

theorem realize (w : Text T (Dual (ZMod p) (Triple N (ZMod p)))) (h : ∀ a ∈ w, a.1 ∈ univ.image label) :
    ∃ (b : Fin w.length → I) (z : Fin w.length × Coord N → ZMod p),
      ∀ x : Space m T N p, value x (label ∘ b) z = x.coeff w := by
  choose b _ hb using fun i => mem_image.mp (h _ (w.get_mem i))
  obtain ⟨z,hz⟩ := rows_surjective (fun i => (w.get i).2)
  refine ⟨b,z,fun x => ?_⟩
  change x.coeff ((probes (label ∘ b) p).map (Words.pull (rows z))) = _
  rw [probes,List.map_ofFn]
  have he : (Words.pull (rows z)) ∘ (fun i => ((label ∘ b) i,LinearMap.proj i)) = w.get := by
    funext i
    exact Prod.ext (hb i) (hz i)
  rw [he,List.ofFn_get]

theorem answers_inj (hL : (m+1)^Fintype.card I ≤ L) :
    Function.Injective (fun x : letters m (univ.image label) N p => answers (L := L) label x.val) := by
  intro x y he
  apply Subtype.ext
  apply Record.eq_of_coeff
  intro w _
  by_contra hn
  have hu : ∀ a ∈ w, a.1 ∈ univ.image label := by
    by_cases h : x.val.coeff w = 0
    · exact generated_on y.property w ((Ne.symm hn).trans_eq h)
    · exact generated_on x.property w h
  have hk : w.length ≤ L := by
    by_contra! h
    have hh := length_le (m := m) (N := N) (p := p)
      ((Nat.pow_le_pow_right (by omega) (card_image_le (s := univ) (f := label))).trans hL)
    exact hn ((hh _ x.property w h).trans (hh _ y.property w h).symm)
  obtain ⟨b,z,hz⟩ := realize (m := m) w hu
  exact hn ((hz _).symm.trans ((answers_value x.property y.property he hk b z).trans (hz _)))

theorem size (label : I → T) (hL : (m+1)^Fintype.card I ≤ L) :
    Nat.card (letters m (univ.image label) N p) ≤ p ^ Nat.card (Tests I N L) := by
  have hh := Nat.card_le_card_of_injective _ (answers_inj (N := N) (p := p) (label := label) hL)
  rwa [Nat.card_fun,Nat.card_zmod] at hh
end
end Multiplicity.Words
