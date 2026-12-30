import Positioning.FixedCayley.Direction
import Positioning.FixedCayley.Distinct
import Positioning.FixedCayley.Words

/-! A common affine shift in every letter. A reduced word of length m
has a nonzero coefficient at degree m in the upper right entry. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open FreeGroup
variable {p : Prime} {n : ℕ}

def oriented {G : Type} [Group G] (g : G) (b : Bool) := bif b then g else g⁻¹
def listEval {G : Type} [Group G] (f : ℕ → G) (L : List Symbol) : G := lift f (mk L)

theorem listEval_cons {G : Type} [Group G] (f : ℕ → G) (i : Symbol) (L : List Symbol) :
    listEval f (i::L) = oriented (f i.1) i.2 * listEval f L := by
  simp only [listEval,lift_mk,List.map_cons,List.prod_cons,oriented]

@[simp] theorem listEval_nil {G : Type} [Group G] (f : ℕ → G) : listEval f [] = 1 := by
  simp [listEval]

theorem listEval_append {G : Type} [Group G] (f : ℕ → G) (L R : List Symbol) :
    listEval f (L++R) = listEval f L * listEval f R := by
  simp [listEval,lift_mk]

def frameLine (t : Frames p n) (x : Fp p) : Sample p n :=
  fun i => pack (frameShift n x t i)

def face (t : Frames p n) (i : Symbol) : Fp p :=
  if hi : i.1 < n then axis t (⟨i.1,hi⟩,i.2) else 0
def reverseFace (t : Frames p n) (i : Symbol) := face t (i.1,!i.2)

theorem line_top (t : Frames p n) (i : Symbol) (hi : i.1 < n) :
    ∃ a : Fp p, a ≠ 0 ∧ MatrixTop 1 (rankMatrix a (face t i) (reverseFace t i))
      (fun x => oriented (padded (frameLine t x) i.1) i.2) := by
  obtain ⟨i,b⟩ := i
  simp only [padded,face,reverseFace,dite_eq_left hi]
  let a := t ⟨i,hi⟩
  have he := MatrixTop.chart_top a.1 a.2.1 a.2.2
  cases b
  · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,he.inv⟩
  · exact ⟨1,one_ne_zero,he⟩

theorem face_join {t : Frames p n} (ht : Function.Injective (axis t))
    {i j : Symbol} (hi : i.1 < n) (hj : j.1 < n) (hr : i.1 = j.1 → i.2 = j.2) :
    reverseFace t i ≠ face t j := by
  simp only [reverseFace,face,dite_eq_left hi,dite_eq_left hj]
  intro he
  have hh := ht he
  have ha : i.1 = j.1 := congrArg (fun z => z.1.val) hh
  have hb : (!i.2) = j.2 := congrArg Prod.snd hh
  rw [← hr ha] at hb
  exact Bool.not_ne_self _ hb

theorem list_top {t : Frames p n} (ht : Function.Injective (axis t))
    (i : Symbol) (L : List Symbol) (hr : IsReduced (i::L))
    (hu : ∀ j ∈ i::L, j.1 < n) :
    ∃ a r : Fp p, a ≠ 0 ∧ MatrixTop (i::L).length (rankMatrix a (face t i) r)
      (fun x => listEval (padded (frameLine t x)) (i::L)) := by
  induction L generalizing i with
  | nil =>
    simp only [listEval_cons,listEval_nil,mul_one]
    obtain ⟨a,ha,he⟩ := line_top t i (hu i (List.mem_cons_self ..))
    exact ⟨a,_,ha,he⟩
  | cons j L ih =>
    obtain ⟨hh,htail⟩ := List.isChain_cons_cons.mp hr
    have hi := hu i (List.mem_cons_self ..)
    have hj := hu j (by simp)
    obtain ⟨a,ha,h₁⟩ := line_top t i hi
    obtain ⟨b,r,hb,h₂⟩ := ih j htail (fun u h => hu u (List.mem_cons_of_mem _ h))
    have hc := face_join ht hi hj hh
    have he := h₁.mul h₂
    rw [rankMatrix_mul,add_comm 1] at he
    refine ⟨_,r,mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hc),?_⟩
    simpa only [listEval_cons,List.length_cons] using he

theorem word_rare {t : Frames p n} (ht : Function.Injective (axis t)) (w : Word)
    (hu : Uses n w) (hw : w ≠ 1) :
    fraction (fun x => evaluate (frameLine t x) w 0 1 = 0) ≤ w.toWord.length / size p := by
  have hr : IsReduced w.toWord := isReduced_toWord
  have he (x : Fp p) : evaluate (frameLine t x) w =
      listEval (padded (frameLine t x)) w.toWord := by rw [listEval,mk_toWord];rfl
  unfold Uses at hu
  simp only [he]
  have hn := mt toWord_eq_nil_iff.mp hw
  cases h : w.toWord with
  | nil => exact (hn h).elim
  | cons i L =>
    rw [h] at hr hu
    obtain ⟨a,r,ha,h₁⟩ := list_top ht i L hr hu
    exact (h₁ 0 1).rare (neg_ne_zero.mpr ha)

end
end FixedCayley
