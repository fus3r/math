import Positioning.Words.Powers
import Positioning.LocalMix.Projection

/-! The length filtration on the word group bounds the lower central
series, uniformly in the number of ambient labels. -/
namespace Multiplicity.Words
open List
open scoped Classical
noncomputable section

variable {F I D : Type*} [Field F] {m : ℕ} {w : Text I D}

open scoped commutatorElement

def depth (m : ℕ) (I D F : Type*) [Field F] (r : ℕ) : Subgroup (Record m I D F) where
  carrier := {x | ∀ w, 0 < w.length → w.length ≤ r → x.coeff w = 0}
  one_mem' := fun _ h _ => Record.unit_coeff h
  mul_mem' {x y} hx hy := by
    change ∀ w, 0 < w.length → w.length ≤ r → x.coeff w = 0 at hx
    change ∀ w, 0 < w.length → w.length ≤ r → y.coeff w = 0 at hy
    intro w h hr
    by_cases hw : Allowed m w
    · rw [Record.triangular _ _ hw h,hx _ h hr,hy _ h hr,Record.lower_eq_zero_left _
        (fun v hv hl => hx _ hv (hl.le.trans hr)),add_zero,add_zero]
    · exact Record.zero _ _ hw
  inv_mem' {x} hx := by
    change ∀ w, 0 < w.length → w.length ≤ r → x.coeff w = 0 at hx
    intro w h hr
    by_cases hw : Allowed m w
    · have he := Record.triangular x x⁻¹ hw h
      rw [mul_inv_cancel,Record.unit_coeff h,hx _ h hr,Record.lower_eq_zero_left _
        (fun v hv hl => hx _ hv (hl.le.trans hr)),add_zero,zero_add] at he
      exact he.symm
    · exact Record.zero _ _ hw

variable {x y : Record m I D F} {r : ℕ}

theorem mem_depth : x ∈ depth m I D F r ↔
    ∀ w, 0 < w.length → w.length ≤ r → x.coeff w = 0 := Iff.rfl

theorem depth_mono {t : ℕ} (h : r ≤ t) : depth m I D F t ≤ depth m I D F r :=
  fun _ hx w hp hr => (mem_depth.mp hx) w hp (hr.trans h)

@[simp] theorem depth_zero : depth m I D F 0 = ⊤ := by
  apply top_unique
  intro x _
  exact mem_depth.mpr fun _ h hh => False.elim (Nat.not_le.mpr h hh)

theorem depth_add (hx : x ∈ depth m I D F r) (y : Record m I D F)
    (hn : 0 < w.length) (hr : w.length ≤ r+1) :
    (x*y).coeff w = x.coeff w + y.coeff w ∧
    (y*x).coeff w = y.coeff w + x.coeff w := by
  by_cases hw : Allowed m w
  · have hh (v : Text I D) (hv : 0 < v.length) (hl : v.length < w.length) :=
      mem_depth.mp hx v hv (by omega)
    rw [Record.triangular _ _ hw hn,Record.triangular _ _ hw hn,
      Record.lower_eq_zero_left _ hh,Record.lower_eq_zero_right _ hh,add_zero,add_zero]
    trivial
  · simp only [Record.zero _ _ hw,add_zero,and_self]

theorem depth_comm (hx : x ∈ depth m I D F r) (y : Record m I D F) :
    ⁅x,y⁆ ∈ depth m I D F (r+1) := by
  apply mem_depth.mpr
  intro w hn hr
  rw [show ⁅x,y⁆ = (x*y)*(y*x)⁻¹ by rw [commutatorElement_def]; group]
  refine Eq.trans (Record.quotient ?_) (Record.unit_coeff hn)
  intro v hv
  by_cases hh : 0 < v.length
  · obtain ⟨h₁,h₂⟩ := depth_add hx y hh (hv.trans hr)
    rw [h₁,h₂,add_comm]
  · have he : v = [] := by simpa using hh
    simp [he]

instance depth_normal : (depth m I D F r).Normal where
  conj_mem x hx y := by
    have hc := depth_mono (Nat.le_succ r) (depth_comm hx y)
    have ht := (depth m I D F r).mul_mem ((depth m I D F r).inv_mem hc) hx
    rw [commutatorElement_def,show (x*y*x⁻¹*y⁻¹)⁻¹*x = y*x*y⁻¹ by group] at ht
    exact ht

theorem central_depth (H : Subgroup (Record m I D F)) (r : ℕ) :
    H.lowerCentralSeries r ≤ depth m I D F r := by
  induction r with
  | zero => rw [depth_zero]; exact le_top
  | succ r ih =>
    rw [Subgroup.lowerCentralSeries_succ,Subgroup.commutator_le]
    exact fun _ hx y _ => depth_comm (ih hx) y

theorem Length.trivial {H : Subgroup (Record m I D F)} {L : ℕ}
    (h : Length H L) (hx : x ∈ H) (hd : x ∈ depth m I D F L) : x = 1 := by
  by_contra ht
  obtain ⟨w,_,hn,hx'⟩ := Record.witness ht
  rcases le_or_gt w.length L with hl|hl
  · exact hx' (mem_depth.mp hd _ (length_pos_iff.mpr hn) hl)
  · exact hx' (h _ hx _ hl)

theorem Length.short {H : Subgroup (Record m I D F)} {L p : ℕ} [Fact p.Prime] [CharP F p]
    (h : Length H L) (hp : L < p) : LocalMix.Short H p L where
  exponent _ hx := h.exponent hp hx
  depth := by
    apply eq_bot_iff.mpr
    intro y hy
    have hx : y ∈ H := H.lowerCentralSeries_antitone (Nat.zero_le (L+1)) hy
    exact Subgroup.mem_bot.mpr (h.trivial hx
      (depth_mono (Nat.le_succ _) (central_depth _ _ hy)))

end
end Multiplicity.Words
