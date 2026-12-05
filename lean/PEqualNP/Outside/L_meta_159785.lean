import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159785_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [9, 5]⟩,
    ⟨GateOp.or, [2, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159785_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159785 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17654098444411793648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_159785_aux.witness, PEqualNP.Outside.L_meta_159785_aux.h_fan, by decide +kernel, by decide +kernel⟩
