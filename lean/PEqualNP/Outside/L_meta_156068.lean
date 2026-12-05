import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156068_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [9, 4]⟩,
    ⟨GateOp.and, [11, 10]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156068_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156068 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027743748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156068_aux.witness, PEqualNP.Outside.L_meta_156068_aux.h_fan, by decide +kernel, by decide +kernel⟩
