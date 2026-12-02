/-!
# Lesson 1: Expressions, Types, and Functions in Lean 4

Open this file in VS Code and press `Cmd+Shift+Enter` (or click the `∀` icon
in the top-right corner) to open the **Lean InfoView** panel!

Move your cursor onto any `#eval` or `#check` line below to see Lean's live reply.
-/

-- 1. `#eval` runs Lean like an interactive calculator:
#eval 2 + 3 * 10
#eval "Hello, " ++ "Lean 4!"
#eval (10 : Int) - 25

-- Note on `Nat` (Natural Numbers: 0, 1, 2, ...):
-- Because `Nat` cannot go below zero, `3 - 10` truncates at `0`!
-- Use `Int` whenever you want negative numbers.
#eval (3 : Nat) - 10   -- Evaluates to 0
#eval (3 : Int) - 10   -- Evaluates to -7

-- 2. `#check` asks Lean: "What is the type of this expression?" without running it:
#check (42 : Nat)
#check (-7 : Int)
#check true && false
#check String.append

-- 3. Defining constants and functions with `def`:
def greeting : String := "Welcome to Lean 4"

def square (n : Nat) : Nat :=
  n * n

def addThree (a b c : Int) : Int :=
  a + b + c

#eval square 9
#eval addThree 10 (-4) 6
#check square  -- Notice the arrow type: `square (n : Nat) : Nat`

-- 4. Conditionals (`if ... then ... else ...` always return a value):
def maxNat (a b : Nat) : Nat :=
  if a >= b then a else b

#eval maxNat 14 29

-- 5. Tiny Self-Check Proof Preview (Lesson 2 teaser!):
-- `rfl` stands for "reflexivity" (`X = X` after computing both sides).
theorem square_four : square 4 = 16 := by
  rfl
