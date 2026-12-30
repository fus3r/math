import Positioning.FixedCayley.ApproxBounds

/-! Closure of the simultaneous polynomial evaluations. When only
support in the finite models is needed we can discard the free norm
condition by taking the parameter `sync` to be False. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n : ℕ} {P Q R : Word → Prop} {X Y : FieldOp n} {F G : TreeOp} {sync : Prop}

def Approx (sync : Prop) (P : Word → Prop) (X : FieldOp n) (F : TreeOp) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y G, Poly P Y G ∧ Close X Y ε ∧ (sync → ‖F-G‖ ≤ ε)

def Supported (P : Word → Prop) (X : FieldOp n) : Prop := ∃ F, Approx False P X F

theorem Poly.approx (h : Poly P X F) : Approx sync P X F :=
  fun _ hε => ⟨_,_,h,Close.refl _ hε.le,fun _ => by rw [sub_self,norm_zero]; exact hε.le⟩

theorem Approx.bounded (h : Approx sync P X F) : Bounded X := by
  obtain ⟨_,_,hp,hc,-⟩ := h 1 one_pos
  exact hc.bounded hp.bounded

theorem Approx.both (h : Approx sync P X F) :
    ∃ a : ℝ, 0 < a ∧ ‖F‖ ≤ a ∧ ∀ᶠ t in draws n, ∀ i, ‖X t i‖ ≤ a := by
  obtain ⟨a,ha,hx⟩ := h.bounded
  exact ⟨max a ‖F‖,lt_max_of_lt_left ha,le_max_right _ _,
    hx.mono fun _ ht i => (ht i).trans (le_max_left _ _)⟩

theorem Approx.forget (h : Approx sync P X F) : Supported P X := by
  refine ⟨F,fun ε he => ?_⟩
  obtain ⟨_,_,hp,hc,-⟩ := h ε he
  exact ⟨_,_,hp,hc,False.elim⟩

theorem Approx.mono (h : Approx sync P X F) (hp : ∀ w, P w → Q w) : Approx sync Q X F := by
  intro ε he
  obtain ⟨_,_,hu,hc,hs⟩ := h ε he
  exact ⟨_,_,hu.mono hp,hc,hs⟩

theorem Approx.lift (h : Approx sync P X F) (hp : ∀ w, P w → Uses n w) :
    Approx sync P (prior X) F := by
  intro ε he
  obtain ⟨_,_,hu,hc,hs⟩ := h ε he
  exact ⟨_,_,hu.lift hp,hc.lift,hs⟩

theorem Approx.add (h : Approx sync P X F) (h' : Approx sync P Y G) :
    Approx sync P (X+Y) (F+G) := by
  intro ε he
  obtain ⟨_,_,hu,hc,hs⟩ := h _ (half_pos he)
  obtain ⟨_,_,hv,hd,ht⟩ := h' _ (half_pos he)
  refine ⟨_,_,hu.add hv,(hc.add hd).weaken (add_halves ε).le,fun s => ?_⟩
  rw [add_sub_add_comm]
  exact (norm_add_le_of_le (hs s) (ht s)).trans_eq (add_halves _)

theorem Approx.sub (h : Approx sync P X F) (h' : Approx sync P Y G) :
    Approx sync P (X-Y) (F-G) := by
  intro ε he
  obtain ⟨_,_,hu,hc,hs⟩ := h _ (half_pos he)
  obtain ⟨_,_,hv,hd,ht⟩ := h' _ (half_pos he)
  refine ⟨_,_,hu.sub hv,(hc.sub hd).weaken (add_halves ε).le,fun s => ?_⟩
  rw [sub_sub_sub_comm]
  exact (norm_sub_le_of_le (hs s) (ht s)).trans_eq (add_halves _)

theorem Approx.smul (h : Approx sync P X F) (r : ℝ) :
    Approx sync P (r • X) (r • F) := by
  intro ε he
  have hr : 0 < |r| + 1 := by positivity
  obtain ⟨_,_,hu,hc,hs⟩ := h _ (div_pos he hr)
  have he' : |r| * (ε/(|r|+1)) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ hr]; nlinarith
  refine ⟨_,_,hu.smul r,(hc.smul r).weaken he',fun s => ?_⟩
  rw [← smul_sub]
  exact (norm_scaled (hs s) r).trans he'

theorem Approx.mul (h : Approx sync P X F) (h' : Approx sync Q Y G)
    (hp : ∀ u v, P u → Q v → R (u*v)) : Approx sync R (X*Y) (F*G) := by
  obtain ⟨a,ha,hF,hx⟩ := h.both
  obtain ⟨b,hb,hG,hy⟩ := h'.both
  intro ε he
  let d := min 1 (ε/(a+b+1))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := min_le_left _ _
  have he' : d*(a+b+1) ≤ ε := (le_div_iff₀ (by positivity : 0 < a+b+1)).mp (min_le_right _ _)
  obtain ⟨_,_,hu,hc,hs⟩ := h _ hd
  obtain ⟨_,_,hv,he,ht⟩ := h' _ hd
  exact ⟨_,_,hu.mul hv hp,(hc.mul he hx hy hd').weaken he',fun s =>
    (norm_difference_prod hF hG (hs s) (ht s) hd').trans he'⟩

theorem Approx.limit
    (h : ∀ ε : ℝ, 0 < ε → ∃ Y G, Approx sync P Y G ∧ Close X Y ε ∧ (sync → ‖F-G‖ ≤ ε)) :
    Approx sync P X F := by
  intro ε he
  obtain ⟨Y,G,hu,hc,hs⟩ := h _ (half_pos he)
  obtain ⟨Z,H,hv,hd,ht⟩ := hu _ (half_pos he)
  refine ⟨_,_,hv,(hc.trans hd).weaken (add_halves ε).le,fun s => ?_⟩
  rw [← sub_add_sub_cancel F G H]
  exact (norm_add_le_of_le (hs s) (ht s)).trans_eq (add_halves _)

theorem Approx.center (h : Approx True (Uses n) X F) :
    Approx True (OldPart n) (X - mean F • (1 : FieldOp n)) (F - mean F • (1 : TreeOp)) := by
  intro ε he
  obtain ⟨Y,G,hu,hc,hs⟩ := h _ (half_pos he)
  have hb := (mean_diff F G).trans (hs trivial)
  refine ⟨_,_,hu.center,?_,fun _ => ?_⟩
  · have hm : Close (mean F • (1 : FieldOp n)) (mean G • 1) (ε/2) := by
      apply Eventually.of_forall
      intro t i
      simp only [Pi.smul_apply,Pi.one_apply,← sub_smul]
      exact (norm_scalar _).trans hb
    exact (hc.sub hm).weaken (add_halves ε).le
  · rw [sub_sub_sub_comm,← sub_smul]
    exact (norm_sub_le_of_le (hs trivial) ((norm_scalar _).trans hb)).trans_eq (add_halves _)

end
end FixedCayley
