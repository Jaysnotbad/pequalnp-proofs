import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157273_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [7, 1]⟩,
    ⟨GateOp.and, [8, 6]⟩,
    ⟨GateOp.or, [9, 0]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157273_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157273 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422724877106195114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157273_aux.witness, PEqualNP.Outside.L_meta_157273_aux.h_fan, by decide +kernel, by decide +kernel⟩
