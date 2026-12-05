import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149030_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.and, [7, 4]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.or, [10, 8]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149030_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149030 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073423216640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149030_aux.witness, PEqualNP.Outside.L_meta_149030_aux.h_fan, by decide +kernel, by decide +kernel⟩
