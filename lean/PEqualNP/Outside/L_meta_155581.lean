import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155581_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 2]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [9, 3]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_155581_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155581 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422817648416587690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_155581_aux.witness, PEqualNP.Outside.L_meta_155581_aux.h_fan, by decide +kernel, by decide +kernel⟩
