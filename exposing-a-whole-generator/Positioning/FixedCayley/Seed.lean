import Positioning.FixedCayley.Moment
import Positioning.FixedCayley.Window
import Positioning.FixedCayley.Limit

/-! Initial rank control for all scalar paths with a bounded collection
of preliminary weights, including both signs at the empty start. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {s n k : ℕ} {a : Weights}

def ShortTest (k : ℕ) := ∀ n, n ≤ 2*k → ∀ᶠ t in draws n, ShortAt k t

theorem light_small (hk : 64 ≤ k) : light k ≤ 1/8 := by
  have hh : 64 ≤ (k:ℝ) := by exact_mod_cast hk
  have hb : 1/(k:ℝ) ≤ (1/8:ℝ)^2 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [(light_sq_upper (by omega : 4 ≤ k)).trans hb]

theorem mass_succ (a : Weights) (n : ℕ) : mass a (n+1) = mass a n + |a n| := by
  rw [mass,sum_range_succ,mass]

theorem Path.mass_add (h : Path k s a) (j : ℕ) :
    mass a (s+j) = mass a s + j * light k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,mass_succ,ih,h.weights (s+j) (by omega),Nat.cast_succ,add_mul,one_mul,
      add_assoc]

theorem Path.wall_add (h : Path k s a) (hk : 2 ≤ k) (j : ℕ) :
    wall a (s+j) = wall a s + j * step k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,wall_succ,ih,increment_light hk (h.weights (s+j) (by omega)),
      Nat.cast_succ,add_mul,one_mul,add_assoc]

theorem increment_abs (a : ℝ) : increment a ≤ 2*|a| := by
  rw [increment,sub_le_iff_le_add,sqrt_le_left (by positivity)]
  nlinarith [sq_abs a,abs_nonneg a]

theorem wall_le_mass (a : Weights) (n : ℕ) : wall a n ≤ 1+2*mass a n := by
  rw [wall,mass,mul_sum]
  exact add_le_add_right (sum_le_sum fun _ _ => increment_abs _) _

theorem Path.wall_bound (h : Path k s a) (hk : 2 ≤ k) (hn : s ≤ n) (hn' : n ≤ s+k) :
    wall a n ≤ 4 := by
  have hb := barrier_le_three hk (by omega : n-s ≤ k)
  rw [barrier] at hb
  have hh := h.wall_add hk (n-s)
  rw [Nat.add_sub_of_le hn] at hh
  linarith [wall_le_mass a s,h.small]

theorem Path.mass_bound (h : Path k s a) (hk : 64 ≤ k) (hn : s ≤ n) (hn' : n ≤ s+k) :
    mass a n * 2 ≤ (k:ℝ) := by
  have hh := h.mass_add (n-s)
  rw [Nat.add_sub_of_le hn] at hh
  have hn'' : ((n-s:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast (show n-s ≤ k by omega)
  linarith [h.small,mul_le_mul_of_nonneg_left (light_small hk) (Nat.cast_nonneg (n-s)),
    cast_two (k := k) (by omega)]

theorem Path.seed (h : Path k s a) (hk : 64 ≤ k) (ht : ShortTest k) : Seed a s k 14 := by
  intro n hn hn'
  have hc : Manageable k (pathOp a n) (treeWalk a n) := by
    have h₀ : 0 < k := by omega
    refine (Expansion.walk a n).mono (show 0 < k^4 by positivity) ?_
    have hl : (k:ℝ) ≤ (k:ℝ)^4 := le_self_pow₀ (cast_large (by omega)).le (by decide)
    linarith [h.mass_bound hk hn hn',add_one_le_exp ((k:ℝ)^4)]
  have he := hc.seed (by omega) (ht n (by have := h.length;omega)) (pathOp_sa a n)
    (treeWalk_norm a n) (wall_one a n) ((h.wall_bound (by omega) hn hn').trans (by norm_num))
  exact he

theorem Short.initial (h : Short) : InitialEstimate 14 := by
  filter_upwards [h,eventually_ge_atTop 64] with k ht hk u hu
  exact (path_empty hu).seed hk ht

end
end FixedCayley
