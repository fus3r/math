import Positioning.PulseRoot
import Positioning.PulseTerminal

namespace Pulse
open Strip Finset Classical
noncomputable section
variable {n : ℕ}

abbrev Labels (n : ℕ) := Finset (Fin n) × Finset (Fin n) × Finset (Fin n)

def used (z : Labels n) : Finset (Fin n) := z.1 ∪ z.2.1 ∪ z.2.2

def apart (z : Labels n) : Prop :=
  Disjoint z.1 z.2.1 ∧ Disjoint z.1 z.2.2 ∧ Disjoint z.2.1 z.2.2

open Classical in
def parts (U : Finset (Fin n)) : Finset (Labels n) :=
  (U.powerset ×ˢ U.powerset ×ˢ U.powerset).filter (fun z => used z = U ∧ apart z)

@[simp] theorem mem_parts {U : Finset (Fin n)} {z : Labels n} :
    z ∈ parts U ↔ used z = U ∧ apart z := by
  rw [parts, mem_filter]
  exact ⟨And.right, fun hz => ⟨by
    rw [← hz.1]
    simp only [mem_product, mem_powerset, used]
    exact ⟨subset_union_left.trans subset_union_left, subset_union_right.trans subset_union_left,
      subset_union_right⟩, hz⟩⟩

theorem parts_card (U : Finset (Fin n)) : (parts U).card ≤ 8^U.card := by
  refine (card_filter_le _ _).trans ?_
  simp only [card_product, card_powerset, ← mul_pow]
  exact le_rfl

theorem parts_sum {U : Finset (Fin n)} {z : Labels n} (hz : z ∈ parts U) :
    z.1.card + z.2.1.card + z.2.2.card = U.card := by
  obtain ⟨hu,h₁,h₂,h₃⟩ := mem_parts.mp hz
  rw [← hu, used, card_union_of_disjoint (disjoint_union_left.mpr ⟨h₂,h₃⟩),
    card_union_of_disjoint h₁]

def tags (a b : List (Fin n)) : Labels n :=
  (a.toFinset ∩ b.toFinset, a.toFinset \ b.toFinset, b.toFinset \ a.toFinset)

theorem tags_parts {a b : List (Fin n)} {U : Finset (Fin n)}
    (hw : a ++ b.reverse ∈ walks U) : tags a b ∈ parts U := by
  have he := (mem_walks.mp hw).2.1
  rw [List.toFinset_append,List.toFinset_reverse] at he
  rw [mem_parts, ← he]
  simp only [tags, apart, used, disjoint_left, mem_inter, mem_sdiff]
  refine ⟨?_,?_,?_,?_⟩
  · ext i
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  all_goals tauto

theorem walk_counts {w : List (Fin n)} {U : Finset (Fin n)} (h : w ∈ walks U) (i : Fin n) :
    w.count i = if i ∈ U then 2 else 0 := by
  obtain ⟨_,hs,ht⟩ := mem_walks.mp h
  split
  · exact ht i ‹_›
  · exact List.count_eq_zero_of_not_mem (by simpa [← hs] using ‹i ∉ U›)

theorem tags_counts {a b : List (Fin n)} {U : Finset (Fin n)}
    (hw : a ++ b.reverse ∈ walks U) :
    counts (tags a b).1 (tags a b).2.1 a ∧ counts (tags a b).1 (tags a b).2.2 b := by
  constructor <;> intro i
  all_goals
    have hc := walk_counts hw i
    rw [List.count_append,List.count_reverse] at hc
    simp only [tags, mem_inter, mem_sdiff, List.mem_toFinset, ← List.count_pos_iff]
    split_ifs at * <;> omega

theorem tag_unique {a b : List (Fin n)} {z : Labels n}
    (hd : apart z) (ha : counts z.1 z.2.1 a) (hb : counts z.1 z.2.2 b) :
    tags a b = z := by
  obtain ⟨h₁,h₂,h₃⟩ := hd
  have h (i : Fin n) : i ∈ a ∧ i ∈ b ↔ i ∈ z.1 := by
    rw [← List.count_pos_iff, ← List.count_pos_iff, ha, hb]
    by_cases hr : i ∈ z.1
    · simp [hr]
    · by_cases hi : i ∈ z.2.1
      · simp [hr, hi, disjoint_left.mp h₃ hi]
      · simp [hr, hi]
  have he : a.toFinset ∩ b.toFinset = z.1 := by
    ext i
    simp [h i]
  have hs : a.toFinset \ b.toFinset = seen z.1 a := by
    ext i
    simp [← he]
    tauto
  have ht : b.toFinset \ a.toFinset = seen z.1 b := by
    ext i
    simp [← he]
    tauto
  rw [tags, he, hs, ht, counts_seen h₁ ha, counts_seen h₂ hb]

theorem counts_walk {a b : List (Fin n)} {U : Finset (Fin n)} {z : Labels n}
    (hz : z ∈ parts U) (ha : counts z.1 z.2.1 a) (hb : counts z.1 z.2.2 b) :
    a ++ b.reverse ∈ walks U := by
  have hsum := parts_sum hz
  obtain ⟨hu,h₁,h₂,h₃⟩ := mem_parts.mp hz
  have hc (i : Fin n) : (a ++ b.reverse).count i = if i ∈ U then 2 else 0 := by
    rw [List.count_append, List.count_reverse, ha, hb, ← hu]
    simp only [used, mem_union]
    by_cases h : i ∈ z.1
    · simp [h]
    · by_cases hi : i ∈ z.2.1
      · simp [h, hi, disjoint_left.mp h₃ hi]
      · simp [h, hi]
  rw [mem_walks]
  refine ⟨?_, ?_, fun i hi => by rw [hc, ite_eq_left hi]⟩
  · rw [List.length_append, List.length_reverse, counts_length h₁ ha, counts_length h₂ hb]
    omega
  · ext i
    rw [List.mem_toFinset, ← List.count_pos_iff, hc]
    split <;> simp [*]

end
end Pulse
