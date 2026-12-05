import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160361_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [9, 3]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_160361_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_160361 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966872316575743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_160361_aux.witness, PEqualNP.Outside.L_meta_160361_aux.h_fan, by decide +kernel, by decide +kernel⟩
