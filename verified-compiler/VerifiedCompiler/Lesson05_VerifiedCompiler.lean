/-!
# Lesson 5 (Capstone): Formally Verifying a Compiler Optimization Pass

Every concept from Lessons 1–4 now comes together in one place:
  * **Lesson 1 (`def`, `#eval`, `Int`):** Executable AST interpreter & rewriter
  * **Lesson 2 (`rfl`, `rw`, `omega`):** Leaf equalities & integer ring arithmetic
  * **Lesson 3 (`Prop`, hypotheses):** Universal soundness guarantees (`∀ env e`)
  * **Lesson 4 (`inductive`, `induction`, `<;>`):** Recursive ASTs & tree induction

Open the **Lean InfoView** (`Cmd+Shift+Enter`) and step through `simplifyStep_sound`
and `simplify_sound` to watch Lean verify every compiler rewrite rule!
-/

-- ============================================================================
-- 1. Compiler IR / Expression AST (`Expr`)
-- ============================================================================
-- Mirrors `IRNode` from `tensor-compiler`, now extended with subtraction (`sub`)!
inductive Expr where
  | const (n : Int)
  | var   (name : String)
  | add   (e1 e2 : Expr)
  | sub   (e1 e2 : Expr)
  | mul   (e1 e2 : Expr)
  deriving Repr, DecidableEq


-- ============================================================================
-- 2. Reference Semantics (`Expr.eval`)
-- ============================================================================
-- Defines the ground-truth runtime meaning of every AST node under any
-- variable assignment `env : String → Int`.
def Expr.eval (env : String → Int) : Expr → Int
  | .const n   => n
  | .var x     => env x
  | .add e1 e2 => e1.eval env + e2.eval env
  | .sub e1 e2 => e1.eval env - e2.eval env
  | .mul e1 e2 => e1.eval env * e2.eval env


-- ============================================================================
-- 3. Single-Node Peephole Rewriter (`simplifyStep`)
-- ============================================================================
-- Notice `sub`: on mathematical integers `Int` (where `NaN` and `Inf` do not
-- exist!), both `e - 0 -> e` AND `e1 == e2 -> 0` are 100% sound!
def simplifyStep : Expr → Expr
  | .add (.const a) (.const b) => .const (a + b) -- Constant fold: a + b
  | .add e (.const 0)          => e              -- Identity:      x + 0 -> x
  | .add (.const 0) e          => e              -- Identity:      0 + x -> x
  | .sub (.const a) (.const b) => .const (a - b) -- Constant fold: a - b
  | .sub e (.const 0)          => e              -- Identity:      x - 0 -> x
  | .sub e1 e2                 =>
      if e1 == e2 then .const 0 else .sub e1 e2  -- Cancellation:  x - x -> 0
  | .mul (.const a) (.const b) => .const (a * b) -- Constant fold: a * b
  | .mul e (.const 1)          => e              -- Identity:      x * 1 -> x
  | .mul (.const 1) e          => e              -- Identity:      1 * x -> x
  | .mul _ (.const 0)          => .const 0       -- Annihilation:  x * 0 -> 0
  | .mul (.const 0) _          => .const 0       -- Annihilation:  0 * x -> 0
  | e                          => e


-- ============================================================================
-- 4. Bottom-Up Compiler Pass (`Expr.simplify`)
-- ============================================================================
-- Simplifies child subtrees first (post-order traversal), then applies
-- `simplifyStep` at the parent node so cascading folds collapse in one pass!
def Expr.simplify : Expr → Expr
  | .add e1 e2 => simplifyStep (.add e1.simplify e2.simplify)
  | .sub e1 e2 => simplifyStep (.sub e1.simplify e2.simplify)
  | .mul e1 e2 => simplifyStep (.mul e1.simplify e2.simplify)
  | e          => e

-- Live check in InfoView: `((x + 0) * 1) - (y - y)` simplifies all the way to `x`!
#eval (Expr.sub
        (.mul (.add (.var "x") (.const 0)) (.const 1))
        (.sub (.var "y") (.var "y"))).simplify
-- Output: Expr.var "x"


-- ============================================================================
-- 5. New Tactic Spotlight: `split` + Soundness Proofs
-- ============================================================================
/-
How do we verify `simplifyStep` when it has 12 pattern-match & `if` branches?
  * `unfold simplifyStep` exposes the pattern match in the goal.
  * `split` automatically generates one subgoal per branch (including both
    `if e1 == e2` true/false paths!).
  * `<;> simp [Expr.eval]` simplifies `Expr.eval` across every branch.
  * For the `e1 == e2` self-subtraction branch, `rename_i h` grabs the equality
    hypothesis so `simp` + `omega` finishes `x - x = 0`!
-/

theorem simplifyStep_sound (env : String → Int) (e : Expr) :
    (simplifyStep e).eval env = e.eval env := by
  unfold simplifyStep
  split
  all_goals simp_all [Expr.eval]

-- Main Capstone Theorem: Full Bottom-Up Pass Soundness
theorem simplify_sound (env : String → Int) (e : Expr) :
    e.simplify.eval env = e.eval env := by
  induction e with
  | const _ | var _ =>
      rfl
  | add e1 e2 ih1 ih2 =>
      simp [Expr.simplify, simplifyStep_sound, Expr.eval, ih1, ih2]
  | sub e1 e2 ih1 ih2 =>
      simp [Expr.simplify, simplifyStep_sound, Expr.eval, ih1, ih2]
  | mul e1 e2 ih1 ih2 =>
      simp [Expr.simplify, simplifyStep_sound, Expr.eval, ih1, ih2]


-- ============================================================================
-- 6. Hands-On Capstone Exercises (3 Exercises)
-- ============================================================================
/-
HOW TO PRACTICE IN VS CODE:
Replace the body of each theorem below with `sorry`, inspect the InfoView (`⊢`),
and prove each compiler property yourself!
-/

-- Exercise 1: Concrete End-to-End Reduction Check with `rfl`
-- Verify that simplifying `(x - x) + (y * 1)` produces literally `Expr.var "y"`.
theorem ex1_simplify_concrete :
    (Expr.add (.sub (.var "x") (.var "x")) (.mul (.var "y") (.const 1))).simplify
    = .var "y" := by
  rfl

-- Exercise 2: Running `simplify` TWICE preserves evaluation (`Idempotent Semantics`)
-- Hint: Use `rw [simplify_sound]` twice! (No `induction` needed—reuse your theorem!)
theorem ex2_simplify_twice_sound (env : String → Int) (e : Expr) :
    e.simplify.simplify.eval env = e.eval env := by
  rw [simplify_sound]
  rw [simplify_sound]

-- Exercise 3: Prove an Optimizer Equivalence Helper (`e + e` vs `2 * e`)
-- Suppose a future strength-reduction pass rewrites `e + e` into `2 * e`.
-- Prove using `Expr.eval` and `omega` that both expressions always evaluate identically!
theorem ex3_double_rewrite_sound (env : String → Int) (e : Expr) :
    (Expr.mul (.const 2) e).eval env = (Expr.add e e).eval env := by
  simp [Expr.eval]
  omega
