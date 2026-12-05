import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155351_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.or, [7, 7]⟩,
    ⟨GateOp.or, [8, 3]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_155351_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155351 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (62487440549347327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_155351_aux.witness, PEqualNP.Outside.L_meta_155351_aux.h_fan, by decide +kernel, by decide +kernel⟩
