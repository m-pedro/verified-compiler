/-!
# Lesson 4: Custom `inductive` Types, `cases`, and Structural `induction`

Open this file in VS Code and press `Cmd+Shift+Enter` (or click `∀`) to watch
how `cases` and `induction` split proofs into clean, bite-sized subgoals—just
like the AST proofs in `Basic.lean`!
-/

-- ============================================================================
-- 1. Finite `inductive` Types (Enums) & `cases`
-- ============================================================================
-- In Rust, Swift, or OCaml, these are called enums or algebraic data types.
inductive Light where
  | red
  | yellow
  | green
  deriving Repr, DecidableEq

-- Pattern matching must cover every constructor (Lean checks exhaustiveness!):
def Light.next : Light → Light
  | .red    => .green
  | .green  => .yellow
  | .yellow => .red

#eval Light.red.next   -- Output: Light.green

-- Proving a property for EVERY value of an enum with `cases`:
-- Cycling a traffic light 3 times always returns to the starting color!
theorem light_cycle_three (c : Light) : c.next.next.next = c := by
  cases c
  · rfl   -- Case `red`:    `red.next.next.next` computes to `red`
  · rfl   -- Case `yellow`: `yellow.next.next.next` computes to `yellow`
  · rfl   -- Case `green`:  `green.next.next.next` computes to `green`

-- Pro tip: `<;>` ("then on ALL subgoals") collapses those 3 identical `rfl`
-- lines into a single one-liner—just like `split <;> simp` in `Basic.lean`!
theorem light_cycle_three_short (c : Light) : c.next.next.next = c := by
  cases c <;> rfl


-- ============================================================================
-- 2. Recursive `inductive` Types & Structural `induction` on `Nat`
-- ============================================================================
/-
Remember in Lesson 2 when `rfl` proved `n + 0 = n` instantly, yet failed on
`0 + n = n`? Now you can prove `0 + n = n` from scratch—without `omega`!

Under the hood, `Nat` is defined inductively with just two constructors:
  * `zero`   (`0`)
  * `succ k` (`k + 1`)

`induction n with` gives you:
  1. **Base case (`zero`):** Prove the theorem for `0`.
  2. **Inductive step (`succ k ih`):** Assume the theorem already holds for `k`
     (your **inductive hypothesis** `ih`), and prove it holds for `k + 1`!
-/

theorem zero_add_by_induction (n : Nat) : 0 + n = n := by
  induction n with
  | zero =>
      -- Goal: `⊢ 0 + 0 = 0`
      rfl
  | succ k ih =>
      -- Hypothesis `ih : 0 + k = k`
      -- Goal: `⊢ 0 + (k + 1) = k + 1`
      -- Note: Lean defines `a + (k + 1)` as `(a + k) + 1`, so `rw [Nat.add_succ]`
      -- exposes `0 + k`, allowing `rw [ih]` to finish!
      rw [Nat.add_succ]
      rw [ih]


-- ============================================================================
-- 3. Tree Induction (Direct Warm-Up for `Expr` in Lesson 5!)
-- ============================================================================
-- Compiler ASTs are trees! Notice how `induction t` automatically gives you an
-- inductive hypothesis (`ihL`, `ihR`) for EVERY child subtree!

inductive BinTree where
  | leaf (val : Nat)
  | node (left right : BinTree)
  deriving Repr

-- Mirror (flip left & right subtrees recursively)
def BinTree.mirror : BinTree → BinTree
  | .leaf v     => .leaf v
  | .node l r   => .node r.mirror l.mirror

-- Count total leaves in the tree
def BinTree.leafCount : BinTree → Nat
  | .leaf _     => 1
  | .node l r   => l.leafCount + r.leafCount

-- Theorem 1: Mirroring any binary tree TWICE restores the exact original tree!
theorem mirror_mirror (t : BinTree) : t.mirror.mirror = t := by
  induction t with
  | leaf v =>
      rfl
  | node l r ihL ihR =>
      -- `simp` unfolds `BinTree.mirror` and applies `ihL : l.mirror.mirror = l`
      -- and `ihR : r.mirror.mirror = r` automatically!
      simp [BinTree.mirror, ihL, ihR]

-- Theorem 2: Mirroring a tree preserves its leaf count!
-- (Compare this directly to `simplify_sound` in `Basic.lean`: transforming a tree
--  while proving a numerical invariant stays unchanged!)
theorem leafCount_mirror (t : BinTree) : t.mirror.leafCount = t.leafCount := by
  induction t with
  | leaf _ =>
      rfl
  | node l r ihL ihR =>
      simp [BinTree.mirror, BinTree.leafCount, ihL, ihR]
      omega


-- ============================================================================
-- 4. Hands-On Practice: 3 Small Exercises
-- ============================================================================
/-
HOW TO PRACTICE IN VS CODE:
Replace the body of each theorem below with `sorry`, inspect the InfoView (`⊢`),
and solve each one step-by-step!
-/

-- Exercise 1: Prove a boolean double-negation identity using `cases`!
def flipBool : Bool → Bool
  | true  => false
  | false => true

theorem ex1_flip_twice (b : Bool) : flipBool (flipBool b) = b := by
  cases b <;> rfl

-- Exercise 2: Prove `sumUpTo` stays ≥ `n` or prove list-like recursion on `Nat`!
-- Here we double a number recursively and prove `recDouble n = 2 * n` by induction:
def recDouble : Nat → Nat
  | 0     => 0
  | k + 1 => recDouble k + 2

theorem ex2_recDouble_correct (n : Nat) : recDouble n = 2 * n := by
  induction n with
  | zero =>
      rfl
  | succ k ih =>
      simp [recDouble, ih]
      omega

-- Exercise 3: Tree sum invariance under `mirror` (just like an AST evaluator!)
def BinTree.sumValues : BinTree → Nat
  | .leaf v   => v
  | .node l r => l.sumValues + r.sumValues

theorem ex3_sumValues_mirror (t : BinTree) : t.mirror.sumValues = t.sumValues := by
  induction t with
  | leaf _ =>
      rfl
  | node l r ihL ihR =>
      simp [BinTree.mirror, BinTree.sumValues, ihL, ihR]
      omega
