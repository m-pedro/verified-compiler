import VerifiedCompiler

def main : IO Unit := do
  let sample : Expr :=
    .sub (.mul (.add (.var "x") (.const 0)) (.const 1))
         (.sub (.var "y") (.var "y"))
  IO.println s!"Raw AST:        {repr sample}"
  IO.println s!"Simplified AST: {repr sample.simplify}"
