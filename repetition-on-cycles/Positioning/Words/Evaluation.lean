import Positioning.Frames.Observation
import Positioning.Frames.Grid
import Positioning.Words.Extension

/-!
Scalar coordinates for the genuine private subgroup. Even though a
word record stores a function on all dual inputs, on a fixed sequence
of labels this function has degree at most the length in the entries
of the dual inputs.
-/
namespace Multiplicity.Words
open Frames Differences Module Finset
open scoped BigOperators Classical
noncomputable section

variable {N I T : Type*} [Fintype N] [DecidableEq T] {m p k L : ℕ} [Fact p.Prime]

def functional (z : Coord N → ZMod p) : Dual (ZMod p) (Triple N (ZMod p)) :=
  ∑ i, z i • extract (ZMod p) i

theorem functional_surjective :
    Function.Surjective (functional (N := N) (p := p)) := by
  intro l
  let L := l.comp (decode (ZMod p) N)
  refine ⟨fun i => L (Pi.single i 1),?_⟩
  apply LinearMap.ext
  intro v
  have he : l v = L (∑ i, encode v i • (Pi.single i 1 : Coord N → ZMod p)) := by
    simp only [← Pi.single_smul',smul_eq_mul,mul_one,univ_sum_single]
    rfl
  rw [he,functional,LinearMap.sum_apply,map_sum]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

def rows (z : Fin k × Coord N → ZMod p) : Triple N (ZMod p) →ₗ[ZMod p] (Fin k → ZMod p) :=
  LinearMap.pi (fun i => functional (fun t => z (i,t)))

theorem rows_surjective (q : Fin k → Dual (ZMod p) (Triple N (ZMod p))) :
    ∃ z, ∀ i, (rows z).dualMap (LinearMap.proj i) = q i := by
  choose v hv using fun i => functional_surjective (q i)
  exact ⟨fun it => v it.1 it.2,hv⟩

theorem rows_degree (v : Triple N (ZMod p)) :
    Differences.Coordinates (ZMod p) 1
      (fun z : Fin k × Coord N → ZMod p => rows z v) := by
  apply vector
  intro i
  apply Differences.linear
  intro x y
  change functional (fun t => x (i,t) + y (i,t)) v = _ + _
  simp only [functional,rows,add_smul,sum_add_distrib,LinearMap.pi_apply,LinearMap.add_apply]

def probes (b : Fin k → T) (p : ℕ) [Fact p.Prime] :
    Text T (Dual (ZMod p) (Fin k → ZMod p)) :=
  List.ofFn (fun i => (b i,LinearMap.proj i))

def value (x : Space m T N p) (b : Fin k → T) (z : Fin k × Coord N → ZMod p) :=
  (applyLinear (rows z) m T x).coeff (probes b p)

theorem value_degree {s : Finset T} {x : Space m T N p} (hx : x ∈ letters m s N p)
    (b : Fin k → T) : Degree k (value x b) := by
  have he : (probes b p).length = k := List.length_ofFn
  by_cases hk : 0 < k
  · have hh := substitution_curve (P := fun z : Fin k × Coord N → ZMod p => rows z)
      hx rows_degree (probes b p) (he.symm ▸ hk)
    unfold Order at hh
    rw [he,one_mul,Nat.sub_zero] at hh
    exact hh
  · have ht : probes b p = [] := List.length_eq_zero_iff.mp (by omega)
    unfold value; simp only [ht,Record.base]
    exact constant _ _
end
end Multiplicity.Words
