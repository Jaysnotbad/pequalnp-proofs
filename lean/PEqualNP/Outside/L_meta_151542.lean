import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151542_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [8, 0]⟩,
    ⟨GateOp.or, [2, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151542_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151542 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209519168248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_151542_aux.witness, PEqualNP.Outside.L_meta_151542_aux.h_fan, by decide +kernel, by decide +kernel⟩
