/-!
# Lesson 2: Reading the InfoView (`⊢`) & Your First Tactics (`rfl`, `rw`, `omega`)

Open this file in VS Code and press `Cmd+Shift+Enter` (or click the `∀` icon)
to view the **Lean InfoView** side-by-side. Click line-by-line inside each `by`
block to watch the proof state transform in real time!
-/

-- ============================================================================
-- 1. Reading the InfoView (`⊢` — The Turnstile)
-- ============================================================================
/-
When you click inside a `by` block, the InfoView displays two sections:
  1. **Hypotheses (above `⊢`):** Your given variables and known facts.
  2. **Goal (after `⊢`):** The exact statement you still need to prove.
     (Tip: Type `⊢` in Lean with `\|-`, though Lean prints it for you!)

Once a tactic solves the goal, the InfoView celebrates with: `No goals` 🎉
-/

-- ============================================================================
-- 2. `rfl` (Reflexivity — Definitional Equality)
-- ============================================================================
-- `rfl` closes any goal of the form `A = B` when Lean can compute or unfold
-- both sides down to the exact same expression.

theorem calc_equality : 2 + 3 * 4 = 14 := by
  rfl

def double (n : Nat) : Nat := n + n

theorem double_five : double 5 = 10 := by
  -- Lean automatically unfolds `double 5` to `5 + 5`, computes `10`, and sees `10 = 10`.
  rfl

-- Notice: `n + 0` is defined in Lean's standard library to reduce directly to `n`,
-- so `rfl` can prove `n + 0 = n` for ANY `n`!
-- (By contrast, `0 + n = n` does NOT reduce by definition alone — see `omega` below!)
theorem add_zero_def (n : Nat) : n + 0 = n := by
  rfl


-- ============================================================================
-- 3. `rw` (Rewriting with Known Equations)
-- ============================================================================
-- Suppose you are given a hypothesis `h : a = b`.
--   * `rw [h]`   replaces every `a` in the goal with `b` (left-to-right).
--   * `rw [← h]` replaces every `b` in the goal with `a` (right-to-left; type `\<-`).
-- Note: If after rewriting both sides become identical, `rw` automatically runs `rfl`!

theorem rewrite_forward (x y : Int) (h : x = y + 2) : x + 5 = (y + 2) + 5 := by
  -- Place your cursor BEFORE and AFTER `rw [h]` in VS Code:
  -- Before: `⊢ x + 5 = y + 2 + 5`
  -- After : `No goals` (substituted `x` with `y + 2`, then closed via `rfl`!)
  rw [h]

theorem rewrite_chain (a b c : Int) (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1]
  rw [h2]

theorem rewrite_backward (x y : Int) (h : y = x + 10) : x + 10 = y := by
  -- `← h` rewrites right-hand side `x + 10` into left-hand side `y` (type `\<-` for `←`)
  rw [← h]


-- ============================================================================
-- 4. `omega` (Linear Integer & Natural Arithmetic Solver)
-- ============================================================================
-- Nobody wants to manually rearrange `(a + b) + c = c + (b + a)` step by step.
-- `omega` is Lean 4's built-in decision procedure for linear `Nat` and `Int`
-- equations and inequalities (`=`, `≠`, `<`, `≤`, `+`, `-`, multiplication by constants).

theorem zero_add_auto (n : Nat) : 0 + n = n := by
  omega

theorem algebra_rearrange (x y : Int) : (x + y) * 2 - y = 2 * x + y := by
  omega

theorem inequality_chain (a b c : Int) (h1 : a < b) (h2 : b ≤ c) : a + 1 ≤ c := by
  -- `omega` automatically reads hypotheses `h1` and `h2` from the context!
  omega


-- ============================================================================
-- 5. Hands-On Practice: 3 Small Exercises
-- ============================================================================
/-
HOW TO PRACTICE INTERACTIVELY IN VS CODE:
To keep GitHub Actions (`axiom-audit`) green, working solutions are included below.
For each exercise:
  1. Replace the tactic body with `sorry` (watch the yellow warning appear).
  2. Inspect the `⊢` goal in the InfoView.
  3. Prove it yourself without peeking until `No goals` appears!
-/

-- Exercise 1: Unfold & compute with `rfl`
def triple (n : Int) : Int := n + n + n

theorem ex1_triple_four : triple 4 = 12 := by
  rfl

-- Exercise 2: Substitute hypotheses `hx` and `hy` using `rw`
-- Challenge: Try solving this ONLY with `rw` (no `omega`!), either on two lines
-- or in one step via `rw [hx, hy]`, followed by `rfl` if needed.
theorem ex2_substitute_both (x y z : Int) (hx : x = z) (hy : y = z) :
    x + y = z + z := by
  rw [hx, hy]

-- Exercise 3: Combine `rw` + `omega`!
-- Note: `f` is an unknown function (`Int → Int`), so `omega` alone doesn't know
-- how to simplify `f a` until you relate `a` or rewrite `hf`, OR let `rw` align `f`!
-- Hint: First prove `b = a + 3` or rewrite `hb` into the goal, then finish!
theorem ex3_function_and_math (f : Int → Int) (a b : Int)
    (hb : b = a + 3) (hf : f (a + 3) = 42) :
    f b + 8 = 50 := by
  rw [hb]
  rw [hf]
  rfl
