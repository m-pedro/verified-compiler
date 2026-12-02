import VerifiedCompiler

def main : IO Unit := do
  let sample : Expr :=
    .add (.mul (.add (.var "x") (.const 0)) (.const 1))
         (.mul (.var "y") (.const 0))
  IO.println s!"Raw AST:        {repr sample}"
  IO.println s!"Simplified AST: {repr sample.simplify}"
