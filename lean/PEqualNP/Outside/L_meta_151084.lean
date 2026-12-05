import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151084_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [8, 1]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.and, [4, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151084_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151084 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829509151318933504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_151084_aux.witness, PEqualNP.Outside.L_meta_151084_aux.h_fan, by decide +kernel, by decide +kernel⟩
