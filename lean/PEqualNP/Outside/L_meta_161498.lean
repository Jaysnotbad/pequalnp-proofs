import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161498_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.and, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_161498_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_161498 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6129680567827955712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_161498_aux.witness, PEqualNP.Outside.L_meta_161498_aux.h_fan, by decide +kernel, by decide +kernel⟩
