import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_25273

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  { gates := [
      ⟨GateOp.and, [2, 0]⟩,
      ⟨GateOp.or, [1, 4]⟩,
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.or, [1, 0]⟩,
      ⟨GateOp.and, [8, 9]⟩,
      ⟨GateOp.not, [10]⟩,
      ⟨GateOp.and, [7, 11]⟩,
      ⟨GateOp.or, [6, 12]⟩,
      ⟨GateOp.or, [5, 13]⟩,
      ⟨GateOp.not, [14]⟩
    ],
    output := 15 }

theorem fanInTwo : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

theorem evaluation : ∀ i j : Fin 6,
    circuit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2147609 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_25273

theorem PEqualNP.Outside.L_meta_25273 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147609 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_25273.circuit,
    PEqualNP.Outside.L_meta_25273.fanInTwo, by decide,
    PEqualNP.Outside.L_meta_25273.evaluation⟩
