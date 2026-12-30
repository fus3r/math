import Mathlib.GroupTheory.FreeGroup.Reduce

/-! A common alphabet numbered from zero. The first n symbols are old
when the fresh symbol is n. The reduced word of an alternating product
cannot lose that symbol at a join with a nonidentity old word. -/
namespace FixedCayley
open FreeGroup
noncomputable section

abbrev Word := FreeGroup ℕ
abbrev Symbol := ℕ × Bool

def Uses (n : ℕ) (g : Word) : Prop := ∀ j ∈ g.toWord, j.1 < n
def Fresh (n : ℕ) (g : Word) : Prop := Uses (n+1) g ∧ ¬Uses n g
def OldPart (n : ℕ) (g : Word) : Prop := Uses n g ∧ g ≠ 1
def Starts (n : ℕ) (g : Word) : Prop := ∃ b, g.toWord.head? = some (n,b)
def Ends (n : ℕ) (g : Word) : Prop := ∃ b, g.toWord.getLast? = some (n,b)
def Outer (n : ℕ) (g : Word) : Prop := Uses (n+1) g ∧ Starts n g ∧ Ends n g

variable {n m : ℕ} {u v w : Word}

theorem uses_one (n : ℕ) : Uses n 1 := by simp [Uses]
theorem uses_of (h : m < n) : Uses n (of m) := by simpa [Uses]
theorem Uses.mono (h : Uses n u) (hn : n ≤ m) : Uses m u :=
  fun i hi => (h i hi).trans_le hn

theorem Uses.mul (h : Uses n u) (h' : Uses n v) : Uses n (u*v) := by
  intro j hj
  exact (List.mem_append.mp ((toWord_mul_sublist u v).subset hj)).elim (h j) (h' j)

theorem Uses.inv (h : Uses n u) : Uses n u⁻¹ := by
  intro j hj
  rw [toWord_inv,invRev,List.mem_reverse,List.mem_map] at hj
  obtain ⟨i,hi,rfl⟩ := hj
  exact h i hi

theorem Fresh.left (h : Fresh n v) (hu : Uses n u) : Fresh n (u*v) := by
  refine ⟨(hu.mono (Nat.le_succ n)).mul h.1,fun hs => h.2 ?_⟩
  simpa only [inv_mul_cancel_left] using hu.inv.mul hs

theorem Fresh.right (h : Fresh n u) (hv : Uses n v) : Fresh n (u*v) := by
  refine ⟨h.1.mul (hv.mono (Nat.le_succ n)),fun hs => h.2 ?_⟩
  simpa only [mul_inv_cancel_right] using hs.mul hv.inv

theorem Starts.fresh (hs : Starts n u) (hu : Uses (n+1) u) : Fresh n u := by
  obtain ⟨b,hb⟩ := hs
  exact ⟨hu,fun h => (Nat.lt_irrefl n) (h (n,b) (List.mem_of_mem_head? hb))⟩

theorem Outer.fresh (h : Outer n u) : Fresh n u := h.2.1.fresh h.1

theorem word_append (h : ∀ i ∈ u.toWord.getLast?, ∀ j ∈ v.toWord.head?, i.1 ≠ j.1) :
    (u*v).toWord = u.toWord ++ v.toWord := by
  rw [toWord_mul]
  apply IsReduced.reduce_eq
  exact List.isChain_append.mpr ⟨isReduced_toWord,isReduced_toWord,fun i hi j hj he =>
    (h i hi j hj he).elim⟩

theorem append_old_right (hu : Ends n u) (hv : Uses n v) :
    (u*v).toWord = u.toWord ++ v.toWord := by
  obtain ⟨b,hb⟩ := hu
  apply word_append
  intro i hi j hj
  have he : i = (n,b) := Option.some.inj (hi.symm.trans hb)
  rw [he]
  exact (hv _ (List.mem_of_mem_head? hj)).ne'

theorem append_old_left (hu : Uses n u) (hv : Starts n v) :
    (u*v).toWord = u.toWord ++ v.toWord := by
  obtain ⟨b,hb⟩ := hv
  apply word_append
  intro i hi j hj
  have he : j = (n,b) := Option.some.inj (hj.symm.trans hb)
  rw [he]
  exact (hu _ (List.mem_of_mem_getLast? hi)).ne

theorem outer_join (hu : Outer n u) (hv : OldPart n v) (hw : Outer n w) :
    Outer n (u*v*w) := by
  have hn := mt toWord_eq_nil_iff.mp hv.2
  obtain ⟨b,hb⟩ := hu.2.1
  obtain ⟨c,hc⟩ := hw.2.2
  have he : (u*v*w).toWord = (u.toWord ++ v.toWord) ++ w.toWord := by
    have hh : (u*v*w).toWord = (u*v).toWord ++ w.toWord := by
      apply word_append
      intro i hi j hj
      rw [append_old_right hu.2.2 hv.1,List.getLast?_append,List.getLast?_eq_some_getLast hn] at hi
      obtain ⟨d,hd⟩ := hw.2.1
      have he : j = (n,d) := Option.some.inj (hj.symm.trans hd)
      rw [he]
      have hlast : i ∈ v.toWord.getLast? := by rw [List.getLast?_eq_some_getLast hn]; exact hi
      exact (hv.1 _ (List.mem_of_mem_getLast? hlast)).ne
    rw [hh,append_old_right hu.2.2 hv.1]
  refine ⟨(hu.1.mul (hv.1.mono (Nat.le_succ n))).mul hw.1,⟨b,?_⟩,c,?_⟩
  · rw [he,List.head?_append,List.head?_append,hb]; rfl
  · rw [he,List.getLast?_append,hc]; rfl

theorem outer_pow (n j : ℕ) (hj : j ≠ 0) : Outer n (of n ^ j) := by
  simp only [Outer,Uses,Starts,Ends,toWord_of_pow,List.mem_replicate,List.head?_replicate,
    List.getLast?_replicate,ite_eq_right hj]
  exact ⟨fun i hi => by rw [hi.2]; exact Nat.lt_succ_self _,⟨true,rfl⟩,true,rfl⟩

theorem outer_inv_pow (n j : ℕ) (hj : j ≠ 0) : Outer n ((of n)⁻¹ ^ j) := by
  rw [inv_pow]
  simp only [Outer,Uses,Starts,Ends,toWord_inv,toWord_of_pow,invRev,List.map_replicate,
    List.reverse_replicate,List.mem_replicate,List.head?_replicate,List.getLast?_replicate,
    ite_eq_right hj]
  exact ⟨fun i hi => by rw [hi.2]; exact Nat.lt_succ_self _,⟨false,rfl⟩,false,rfl⟩

theorem outer_of (n : ℕ) : Outer n (of n) := by simpa using outer_pow n 1 (by decide)
theorem outer_inv (n : ℕ) : Outer n (of n)⁻¹ := by simpa using outer_inv_pow n 1 (by decide)

section Evaluation
variable {G : Type} [Group G]

def padded (g : Fin n → G) (j : ℕ) : G := if hj : j < n then g ⟨j,hj⟩ else 1
def evaluate (g : Fin n → G) : Word →* G := lift (padded g)

@[simp] theorem eval_of (g : Fin n → G) (j : Fin n) : evaluate g (of j.val) = g j := by
  rw [evaluate,lift_apply_of,padded,dite_eq_left j.isLt]

theorem eval_last (g : Fin (n+1) → G) : evaluate g (of n) = g (Fin.last n) :=
  eval_of g (Fin.last n)

theorem eval_congr {f g : ℕ → G} (h : ∀ j ∈ u.toWord, f j.1 = g j.1) :
    lift f u = lift g u := by
  have hh : lift f (mk u.toWord) = lift g (mk u.toWord) := by
    rw [lift_mk,lift_mk]
    congr 1
    exact List.map_congr_left fun j hj => by rw [h _ hj]
  rwa [mk_toWord] at hh

end Evaluation
end
end FixedCayley
