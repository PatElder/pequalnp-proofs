import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_162702

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18446744073456906464 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_162702

theorem PEqualNP.Outside.L_meta_162702 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073456906464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_162702.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_162702.witness],
    by decide,
    PEqualNP.Outside.L_meta_162702.witness_eval⟩
