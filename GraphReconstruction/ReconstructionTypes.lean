module

public import GraphReconstruction.Colouring

@[expose] public section

namespace GraphReconstruction

/-- Colourings used by the graph-reconstruction problem. -/
abbrev VertexColouring (n : ℕ) (m : ℕ+) := Fin n → Fin (m : ℕ)

end GraphReconstruction
