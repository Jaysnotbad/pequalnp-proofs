import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149250_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [2, 1]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [8, 6]⟩,
    ⟨GateOp.or, [9, 3]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149250_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149250 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859423350656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149250_aux.witness, PEqualNP.Outside.L_meta_149250_aux.h_fan, by decide +kernel, by decide +kernel⟩
