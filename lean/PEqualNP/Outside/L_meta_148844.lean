import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148844_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.or, [1, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_148844_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148844 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225166972042923212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_148844_aux.witness, PEqualNP.Outside.L_meta_148844_aux.h_fan, by decide +kernel, by decide +kernel⟩
