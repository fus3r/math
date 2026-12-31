import Positioning.LocalMix.Separate
import Mathlib.Data.Nat.Log

/-! Integer ranks of private subgroups in finite models. Each
strict inclusion costs at least a factor p, even for nonnormal
subgroups. -/
namespace Multiplicity.LocalMix
open Subgroup
open scoped Classical
noncomputable section

variable {G : Type*} [Group G] [Finite G] {p d : ℕ} [Fact p.Prime] {A B H : Subgroup G}

theorem Short.growth (h : Short B p d) (hab : A < B) :
    Nat.card A * p ≤ Nat.card B := by
  obtain ⟨χ,hχ,ha,g,hg⟩ := separate h (D := A.subgroupOf B)
    (fun he => hab.not_ge (subgroupOf_eq_top.mp he))
  have hp (n : ℕ) : χ (g^n) = (n : ZMod p) * χ g := by
    induction n with
    | zero => simpa using hχ 1 1
    | succ n ih => rw [pow_succ,hχ,ih,Nat.cast_succ,add_mul,one_mul]
  let f : A × ZMod p → B := fun z => inclusion hab.le z.1 * g^z.2.val
  have he (x : A) (t : ZMod p) : χ (f (x,t)) = t * χ g := by
    change χ (inclusion hab.le x * g^t.val) = _
    rw [hχ,ha _ x.property,hp,ZMod.natCast_zmod_val,zero_add]
  have hi : Function.Injective f := by
    rintro ⟨x,t⟩ ⟨y,u⟩ hy
    have hh := congrArg χ hy
    rw [he,he] at hh
    obtain rfl := mul_right_cancel₀ hg hh
    exact Prod.ext (inclusion_injective hab.le
      (mul_right_cancel (b := g^t.val) hy)) rfl
  have hn := Nat.card_le_card_of_injective f hi
  rwa [Nat.card_prod,Nat.card_zmod] at hn

def rank (p : ℕ) (H : Subgroup G) := Nat.log p (Nat.card H)

theorem Short.strict (h : Short H p d) (hb : B ≤ H) (hab : A < B) : rank p A < rank p B := by
  have he := Nat.log_mono_right (b := p) ((h.mono hb).growth hab)
  rw [Nat.log_mul_base (Fact.out : p.Prime).one_lt Nat.card_pos.ne'] at he
  exact he

theorem rank_bound {r : ℕ} (h : Nat.card H ≤ p^r) (ha : A ≤ H) : rank p A ≤ r := by
  have hh := Nat.log_mono_right (b := p) ((Subgroup.card_le_of_le ha).trans h)
  rwa [Nat.log_pow (Fact.out : p.Prime).one_lt] at hh

end
end Multiplicity.LocalMix
