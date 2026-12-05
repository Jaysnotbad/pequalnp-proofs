import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151410_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.and, [7, 6]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [9, 8]⟩,
    ⟨GateOp.or, [10, 4]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151410_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151410 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743665687654560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_151410_aux.witness, PEqualNP.Outside.L_meta_151410_aux.h_fan, by decide +kernel, by decide +kernel⟩
