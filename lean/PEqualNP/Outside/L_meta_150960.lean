import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150960_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 0]⟩,
    ⟨GateOp.and, [2, 0]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.and, [8, 1]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.or, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150960_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150960 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072275143168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150960_aux.witness, PEqualNP.Outside.L_meta_150960_aux.h_fan, by decide +kernel, by decide +kernel⟩
