inductive Expr where
  | const (n : Int)
  | var   (name : String)
  | add   (e1 e2 : Expr)
  | mul   (e1 e2 : Expr)
  deriving Repr, DecidableEq

def Expr.eval (env : String → Int) : Expr → Int
  | .const n   => n
  | .var x     => env x
  | .add e1 e2 => e1.eval env + e2.eval env
  | .mul e1 e2 => e1.eval env * e2.eval env

def simplifyStep : Expr → Expr
  | .add (.const a) (.const b) => .const (a + b)
  | .add e (.const 0)          => e
  | .add (.const 0) e          => e
  | .mul (.const a) (.const b) => .const (a * b)
  | .mul e (.const 1)          => e
  | .mul (.const 1) e          => e
  | .mul _ (.const 0)          => .const 0
  | .mul (.const 0) _          => .const 0
  | e                          => e

def Expr.simplify : Expr → Expr
  | .add e1 e2 => simplifyStep (.add e1.simplify e2.simplify)
  | .mul e1 e2 => simplifyStep (.mul e1.simplify e2.simplify)
  | e          => e

theorem simplifyStep_sound (env : String → Int) (e : Expr) :
    (simplifyStep e).eval env = e.eval env := by
  unfold simplifyStep
  split <;> simp [Expr.eval]

theorem simplify_sound (env : String → Int) (e : Expr) :
    e.simplify.eval env = e.eval env := by
  induction e with
  | const _ | var _ => rfl
  | add e1 e2 ih1 ih2 =>
      simp [Expr.simplify, simplifyStep_sound, Expr.eval, ih1, ih2]
  | mul e1 e2 ih1 ih2 =>
      simp [Expr.simplify, simplifyStep_sound, Expr.eval, ih1, ih2]
