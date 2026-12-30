import Positioning.PulseSplit

namespace Pulse
open Strip Finset Classical
noncomputable section

variable {n : ℕ}

instance : Fintype Step where
  elems := {.cross,.birth,.ret}
  complete := by intro z; cases z <;> simp

def ternary (j : ℕ) := (univ : Finset (Fin j → Step)).image List.ofFn

@[simp] theorem mem_ternary {j : ℕ} {p : List Step} : p ∈ ternary j ↔ p.length = j := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact List.length_ofFn
  · intro h
    subst j
    exact mem_image.mpr ⟨p.get, mem_univ _, List.ofFn_get _⟩

@[simp] theorem card_ternary (j : ℕ) : (ternary j).card = 3^j := by
  rw [ternary, card_image_of_injective _ List.ofFn_injective, card_univ, Fintype.card_fun,
    Fintype.card_fin, show Fintype.card Step = 3 from by decide]

abbrev PairPattern := List Step × List Step
def patterns (d h : ℕ) := ternary h ×ˢ ternary (d-h)

@[simp] theorem mem_patterns {d h : ℕ} {p : PairPattern} :
    p ∈ patterns d h ↔ p.1.length = h ∧ p.2.length = d-h := by
  simp [patterns]

theorem card_patterns {d h : ℕ} (hh : h ≤ d) : (patterns d h).card = 3^d := by
  simp [patterns, ← pow_add, Nat.add_sub_of_le hh]

abbrev PartsWithPattern (n : ℕ) := PairPattern × Labels n
abbrev PairWord (n : ℕ) := List (Fin n) × List (Fin n)
abbrev Pack (n : ℕ) := (_ : PartsWithPattern n) × PairWord n

def pairs (A : ℕ → Word n → Prop) (x : Word n) (d h : ℕ)
    (p : PairPattern) (z : Labels n) : Finset (PairWord n) :=
  halves (leftTest A x h z.1.card) x z.1 z.2.1 p.1 ×ˢ
  halves (rightTest A d) x z.1 z.2.2 p.2

def packs (A : ℕ → Word n → Prop) (x : Word n) (U : Finset (Fin n)) (d h : ℕ) :
    Finset (Pack n) :=
  (patterns d h ×ˢ parts U).sigma (fun j => pairs A x d h j.1 j.2)

def picked (A : ℕ → Word n → Prop) (x : Word n) (U : Finset (Fin n)) (d h : ℕ) :=
  (walks U).filter (fun w => tests A x w ∧ earliest d (height x w) h)

def bundle (a b : List (Fin n)) : Pack n :=
  let z := tags a b
  ⟨((mark z.1 ∅ a,mark z.1 ∅ b),z), (a,b)⟩

def expandAt (h : ℕ) (w : List (Fin n)) : Pack n := bundle (w.take h) (w.drop h).reverse

def joinParts (j : Pack n) := j.2.1 ++ j.2.2.reverse

@[simp] theorem join_expand (h : ℕ) (w : List (Fin n)) :
    joinParts (expandAt h w) = w := by simp [joinParts,expandAt,bundle]

theorem expand_left {a b : List (Fin n)} :
    expandAt a.length (a ++ b.reverse) = bundle a b := by simp [expandAt]

variable {A : ℕ → Word n → Prop} {x : Word n} {U : Finset (Fin n)} {d h : ℕ}

theorem bundle_mem {a b : List (Fin n)}
    (hw : a ++ b.reverse ∈ picked A x U (a.length+b.length) a.length) :
    bundle a b ∈ packs A x U (a.length+b.length) a.length := by
  obtain ⟨hw,ht⟩ := mem_filter.mp hw
  have hp := tags_parts hw
  obtain ⟨ha,hb⟩ := tags_counts hw
  obtain ⟨⟨ca,ta⟩,⟨cb,tb⟩⟩ := (split_tests A (endpt_walk x hw) _
    (congrArg Finset.card (counts_delta x ha))).mp ht
  obtain ⟨h₁,h₂,_⟩ := (mem_parts.mp hp).2
  simp only [bundle, packs, mem_sigma, pairs, mem_product, mem_patterns, mark_length,
    Nat.add_sub_cancel_left, mem_halves]
  exact ⟨⟨⟨trivial,trivial⟩,hp⟩,⟨h₁,ha,trivial,ca,ta⟩,h₂,hb,trivial,cb,tb⟩

theorem expand_mem (hd : d = 2 * U.card) (hh : h ≤ d)
    {w : List (Fin n)} (hw : w ∈ picked A x U d h) : expandAt h w ∈ packs A x U d h := by
  have hl := (mem_walks.mp (mem_filter.mp hw).1).1
  have aux (a b : List (Fin n)) (ha : h = a.length) (he : w = a ++ b.reverse) :
      expandAt h w ∈ packs A x U d h := by
    have H : d = a.length+b.length := by rw [he,List.length_append,List.length_reverse] at hl; omega
    rw [H,ha,he,expand_left]
    apply bundle_mem
    rwa [H,ha,he] at hw
  exact aux (w.take h) (w.drop h).reverse (by simp [Nat.min_eq_left (show h ≤ w.length by omega)])
    (by simp)

theorem join_mem (hd : d = 2 * U.card) {j : Pack n} (hj : j ∈ packs A x U d h) :
    joinParts j ∈ picked A x U d h ∧ expandAt h (joinParts j) = j := by
  rcases j with ⟨⟨p,z⟩,a,b⟩
  simp only [packs,mem_sigma,mem_product,mem_patterns,pairs,mem_halves] at hj
  obtain ⟨⟨⟨hp,_⟩,hz⟩,⟨_,ha,ma,ca,ta⟩,_,hb,mb,cb,tb⟩ := hj
  have hw := counts_walk hz ha hb
  have he := (mem_walks.mp hw).1
  rw [List.length_append, List.length_reverse] at he
  have h₁ : h = a.length := by rw [← hp, ← ma, mark_length]
  have h₂ : d = a.length+b.length := hd.trans he.symm
  rw [h₁,h₂]
  rw [h₁] at ta
  rw [h₂] at tb
  constructor
  · apply mem_filter.mpr
    exact ⟨hw,(split_tests A (endpt_walk x hw) _
      (congrArg Finset.card (counts_delta x ha))).mpr ⟨⟨ca,ta⟩,cb,tb⟩⟩
  · change expandAt a.length (a ++ b.reverse) = _
    rw [expand_left]
    simp only [bundle,tag_unique (mem_parts.mp hz).2 ha hb,ma,mb]

end
end Pulse
