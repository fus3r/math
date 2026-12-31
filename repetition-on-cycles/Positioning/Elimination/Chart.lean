import Positioning.Elimination.Bound

/-! A fixed list of transvections with one independent field
parameter per position covers all of SL, with no excluded chart. -/
namespace Multiplicity.Elimination
open Matrix
open scoped Classical
noncomputable section

variable {N F : Type*} [DecidableEq N] [Fintype N] [Field F]

def pulse (b : N × N) (t : F) : SL N F :=
  if h : b.1 ≠ b.2 then row h t else 1

@[simp] theorem pulse_zero (b : N × N) : pulse b (0:F) = 1 := by
  unfold pulse
  split
  · exact SpecialLinearGroup.transvection_coeff_zero _
  · rfl

def sweepList (l : List (N × N)) (x : N × N → F) : SL N F :=
  (l.map (fun b => pulse b (x b))).prod

def sweep (x : N × N → F) := sweepList Finset.univ.toList x

@[simp] theorem sweepList_zero (l : List (N × N)) : sweepList l (0 : N × N → F) = 1 := by
  simp only [sweepList,Pi.zero_apply,pulse_zero,List.prod_map_one]

theorem sweepList_single (l : List (N × N)) (hl : l.Nodup) {b : N × N} (t : F) :
    sweepList l (Pi.single b t) = if b ∈ l then pulse b t else 1 := by
  induction l with
  | nil => simp [sweepList]
  | cons a l ih =>
    obtain ⟨ha,h⟩ := List.nodup_cons.mp hl
    change pulse a ((Pi.single b t : N × N → F) a) * sweepList l (Pi.single b t) = _
    rw [ih h]
    by_cases hb : b = a
    · subst b; simp [ha]
    · simp [Ne.symm hb,hb]

theorem sweep_basic {A : SL N F} (h : Basic A) : ∃ t, sweep t = A := by
  obtain ⟨i,j,hij,c,rfl⟩ := h
  refine ⟨Pi.single (i,j) c,?_⟩
  rw [sweep,sweepList_single _ (Finset.nodup_toList _)]
  simp [pulse,hij]

abbrev Inputs (N F : Type*) (r : ℕ) := Fin r → N × N → F

def cover : (r : ℕ) → Inputs N F r → SL N F
  | 0, _ => 1
  | r+1, t => sweep (t 0) * cover r (Fin.tail t)

theorem cover_list {r : ℕ} (l : List (SL N F)) (hl : l.length ≤ r)
    (ht : ∀ a ∈ l, Basic a) : ∃ t, cover r t = l.prod := by
  induction r generalizing l with
  | zero =>
    have : l = [] := by simpa using hl
    exact ⟨0,by rw [this]; rfl⟩
  | succ r ih =>
    cases l with
    | nil =>
      obtain ⟨t,he⟩ := ih [] (by simp) (by simp)
      refine ⟨Fin.cons 0 t,?_⟩
      simp only [cover,Fin.tail_cons,Fin.cons_zero,he,sweep,sweepList_zero,one_mul]
    | cons a l =>
      rw [List.forall_mem_cons] at ht
      obtain ⟨x,hx⟩ := sweep_basic ht.1
      obtain ⟨t,he⟩ := ih l (by simpa using hl) ht.2
      refine ⟨Fin.cons x t,?_⟩
      simp only [cover,Fin.tail_cons,Fin.cons_zero,he,hx,List.prod_cons]

abbrev Domain (N F : Type*) [Fintype N] := Inputs N F (count (Fintype.card N))

def chart (t : Domain N F) := cover (count (Fintype.card N)) t

theorem chart_surjective : Function.Surjective (chart (N := N) (F := F)) := by
  intro A
  obtain ⟨l,hl,h,rfl⟩ := factor A
  exact cover_list l hl h

end
end Multiplicity.Elimination
