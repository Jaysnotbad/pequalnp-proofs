import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158285_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 0]⟩,
    ⟨GateOp.and, [2, 1]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [11, 10]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158285_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158285 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15420278943567102144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158285_aux.witness, PEqualNP.Outside.L_meta_158285_aux.h_fan, by decide +kernel, by decide +kernel⟩
