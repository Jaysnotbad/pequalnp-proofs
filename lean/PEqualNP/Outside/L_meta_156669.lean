import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156669_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [7, 3]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [9, 0]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156669_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156669 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135743008682 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156669_aux.witness, PEqualNP.Outside.L_meta_156669_aux.h_fan, by decide +kernel, by decide +kernel⟩
