import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159765

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (17361640665347273523 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_159765

theorem PEqualNP.Outside.L_meta_159765 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361640665347273523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_159765.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159765.witness],
    by decide,
    PEqualNP.Outside.L_meta_159765.witness_eval⟩
