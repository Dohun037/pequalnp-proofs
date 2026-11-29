import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70000

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 11]⟩,
    ⟨.and, [5, 10]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [8, 4]⟩,
    ⟨.or, [13, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_70000

theorem PEqualNP.Outside.L_meta_70000 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672801 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70000.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_70000.witness]
