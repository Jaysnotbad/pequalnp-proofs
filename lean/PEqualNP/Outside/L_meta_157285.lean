import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157285_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [11, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157285_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157285 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361640450346250325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157285_aux.witness, PEqualNP.Outside.L_meta_157285_aux.h_fan, by decide +kernel, by decide +kernel⟩
