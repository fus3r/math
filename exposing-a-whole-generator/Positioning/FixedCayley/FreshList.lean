import Positioning.FixedCayley.FreshDirection
import Positioning.FixedCayley.ShortTrace

/-! Splitting a reduced word into its initial old segment, a part
running from first to last occurrence of the fresh letter, and a
constant final factor. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open FreeGroup
variable {p : Prime} {n i : ℕ} {L P : List Symbol} {g : Sample p n} {b c : Bool}

def oldList (n : ℕ) (L : List Symbol) := ∀ j ∈ L, j.1 < n

theorem padded_snoc_old (g : Sample p n) (x : SL p) (h : i < n) :
    padded (Fin.snoc g x) i = padded g i := by
  rw [padded,padded,dite_eq_left h,dite_eq_left (h.trans (Nat.lt_succ_self _))]
  exact Fin.snoc_castSucc (α := fun _ => SL p) x g ⟨i,h⟩

theorem padded_snoc_last (g : Sample p n) (x : SL p) : padded (Fin.snoc g x) n = x := by
  rw [padded,dite_eq_left (Nat.lt_succ_self _)]
  exact Fin.snoc_last (α := fun _ => SL p) x g

def freshList (g : Sample p n) (L : List Symbol) (x : SL p) :=
  listEval (padded (Fin.snoc g x)) L

theorem freshList_old (g : Sample p n) (h : oldList n L) (x : SL p) :
    freshList g L x = listEval (padded g) L := by
  simp only [freshList,listEval,lift_mk]
  congr 1
  exact List.map_congr_left fun j hj => by rw [padded_snoc_old g x (h j hj)]

theorem freshList_cons (g : Sample p n) (b : Bool) (x : SL p) :
    freshList g ((n,b)::L) x = oriented x b * freshList g L x := by
  rw [freshList,listEval_cons];simp only [padded_snoc_last];rfl

theorem prefix_join (hs : Separated g (L.length:ℝ)) (hr : IsReduced ((n,b)::L))
    (hP : P ++ [(n,c)] <+: L) (ho : oldList n P) :
    b = c ∨ listEval (padded g) P 0 1 ≠ 0 := by
  by_cases hn : P = []
  · left
    subst P
    obtain ⟨R,rfl⟩ := hP
    exact (List.isChain_cons_cons.mp hr).1 rfl
  · right
    have hh := (List.prefix_append P [(n,c)]).trans hP
    have he : (mk P).toWord = P := toWord_mk.trans (IsReduced.reduce_eq (hr.of_cons.prefix hh))
    apply hs (mk P)
    · rw [Uses,he];exact ho
    · exact mt toWord_eq_nil_iff.mpr (by rwa [he])
    · rw [he];exact Nat.cast_le.mpr hh.length_le

def SplitWord (g : Sample p n) (L : List Symbol) :=
  ∃ (P : List Symbol) (b : Bool) (f : SL p → SL p) (B : SL p),
    P ++ [(n,b)] <+: L ∧ oldList n P ∧ Directed f b L.length ∧
    ∀ x, freshList g L x = listEval (padded g) P * f x * B

theorem split_word (hs : Separated g (L.length:ℝ))
    (hr : IsReduced L) (hu : oldList (n+1) L) (hy : ¬oldList n L) : SplitWord g L := by
  induction L with
  | nil => exact (hy (by simp [oldList])).elim
  | cons i L ih =>
    have hi := hu i (List.mem_cons_self ..)
    have ht : oldList (n+1) L := fun j hj => hu j (List.mem_cons_of_mem _ hj)
    have ht' : Separated g (L.length:ℝ) := by
      intro w hw hn hl
      exact hs w hw hn (hl.trans (Nat.cast_le.mpr (by simp)))
    by_cases hn : i.1 < n
    · have hL : ¬oldList n L := by
        intro he
        apply hy
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact hn
        · exact he j hj
      obtain ⟨P,b,f,B,hP,ho,hf,he⟩ := ih ht' hr.of_cons ht hL
      refine ⟨i::P,b,f,B,List.cons_prefix_cons.mpr ⟨rfl,hP⟩,?_,hf.mono (by simp),?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact hn
        · exact ho j hj
      · intro x
        rw [freshList,listEval_cons,padded_snoc_old g x hn,listEval_cons]
        change _ * freshList g L x = _
        rw [he];simp only [mul_assoc]
    obtain ⟨j,b⟩ := i
    have hj : j = n := by simp only at hi hn; omega
    subst j
    by_cases hL : oldList n L
    · refine ⟨[],b,fun y => oriented y b,listEval (padded g) L,
        ⟨L,rfl⟩,by simp [oldList],.single _ _ (by simp),?_⟩
      intro x
      rw [freshList_cons,freshList_old g hL,listEval_nil,one_mul]
    obtain ⟨P,c,f,B,hP,ho,hf,he⟩ := ih ht' hr.of_cons ht hL
    have hj := prefix_join ht' hr hP ho
    refine ⟨[],b,_,B,⟨L,rfl⟩,by simp [oldList],hf.cons hj,?_⟩
    intro x
    rw [freshList_cons,he,listEval_nil,one_mul];simp only [mul_assoc]

end
end FixedCayley
