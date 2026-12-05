import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151025_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 0]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [6, 3]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [5, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151025_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151025 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069548804096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_151025_aux.witness, PEqualNP.Outside.L_meta_151025_aux.h_fan, by decide +kernel, by decide +kernel⟩
