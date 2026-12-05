import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150889_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [8, 0]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.and, [11, 9]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150889_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150889 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641735638159633 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150889_aux.witness, PEqualNP.Outside.L_meta_150889_aux.h_fan, by decide +kernel, by decide +kernel⟩
