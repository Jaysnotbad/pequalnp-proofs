import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159694_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [8, 7]⟩,
    ⟨GateOp.or, [9, 2]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159694_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159694 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085032214234460400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_159694_aux.witness, PEqualNP.Outside.L_meta_159694_aux.h_fan, by decide +kernel, by decide +kernel⟩
