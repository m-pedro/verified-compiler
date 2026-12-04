/-!
# Lesson 3: Logic, Hypotheses, and Connectives (`Prop`, `intro`, `exact`, `apply`, `∧`, `∨`)

Open this file in VS Code and press `Cmd+Shift+Enter` (or click `∀`) to open
the **Lean InfoView** panel side-by-side. Click line-by-line inside each `by`
block to watch hypotheses move above `⊢` and goals split or close!

### Quick Unicode Cheat Sheet for This Lesson
* `→` : `\to` or `\r`       (Implies: "if P then Q")
* `∧` : `\and`              (Logical AND)
* `∨` : `\or`               (Logical OR)
* `⟨` : `\<`   and `⟩` : `\>` (Angle brackets for building pairs)
-/

-- ============================================================================
-- 1. `Prop`: Logical Statements as Types
-- ============================================================================
/-
In Lean, every logical claim (`2 + 2 = 4`, `x > 0`, `P → Q`) has type `Prop`
(short for *Proposition*).
Under the **Curry-Howard Correspondence** ("Propositions as Types"):
  * A proposition `P : Prop` is a **type**.
  * A proof `h : P` is a **value** of that type!
  * An implication `P → Q` is literally a **function** taking a proof of `P`
    and returning a proof of `Q`!
-/
#check (2 + 2 = 4 : Prop)


-- ============================================================================
-- 2. `intro` and `exact` ("Assume P, show Q")
-- ============================================================================
-- * `intro h` : Moves the left side of `P → Q` above the `⊢` line as `h : P`.
-- * `exact h` : Closes the goal `⊢ P` when you already hold `h : P`!

theorem implies_self (P : Prop) : P → P := by
  intro hp     -- Goal changes from `⊢ P → P` to `hp : P ⊢ P`
  exact hp     -- Exact match! `No goals`

theorem ignore_unused (P Q : Prop) : P → Q → P := by
  -- Note: `P → Q → P` groups right-to-left as `P → (Q → P)`
  intro hp hq  -- Introduces both assumptions at once!
  exact hp


-- ============================================================================
-- 3. `apply` (Reasoning Backward Through Implications)
-- ============================================================================
-- Suppose your goal is `⊢ Q` and you have an implication `h : P → Q`.
-- Running `apply h` says: "To prove `Q`, it suffices to prove `P`!"
-- The goal transforms backward from `⊢ Q` into `⊢ P`.

theorem modus_ponens (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  apply hpq    -- Goal changes from `⊢ Q` to `⊢ P`
  exact hp     -- Closes `⊢ P`!

theorem chain_implications (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) : P → R := by
  intro hp     -- Goal: `⊢ R`
  apply h2     -- Goal becomes: `⊢ Q`
  apply h1     -- Goal becomes: `⊢ P`
  exact hp     -- Done!


-- ============================================================================
-- 4. Logical AND (`P ∧ Q`) — Splitting Goals vs. Unpacking Hypotheses
-- ============================================================================
-- * When `∧` is in the **GOAL** (`⊢ P ∧ Q`):
--     Use `constructor` to split into two subgoals (`⊢ P` and `⊢ Q`),
--     OR `exact ⟨hp, hq⟩` if you already have proofs of both!
-- * When `∧` is a **HYPOTHESIS** (`h : P ∧ Q`):
--     Unpack it with `obtain ⟨hp, hq⟩ := h` (or `h.left` and `h.right`).

theorem build_and (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  constructor
  · exact hp   -- Focused bullet `·` (type `\.`) solves subgoal 1: `⊢ P`
  · exact hq   -- Solves subgoal 2: `⊢ Q`

theorem and_swap (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  obtain ⟨hp, hq⟩ := h   -- Unpacks `h : P ∧ Q` into `hp : P` and `hq : Q`
  exact ⟨hq, hp⟩         -- One-line pair builder!


-- ============================================================================
-- 5. Logical OR (`P ∨ Q`) — Picking a Side vs. Case Analysis
-- ============================================================================
-- * When `∨` is in the **GOAL** (`⊢ P ∨ Q`):
--     Pick whichever side you can prove using `left` (`⊢ P`) or `right` (`⊢ Q`).
-- * When `∨` is a **HYPOTHESIS** (`h : P ∨ Q`):
--     You don't know which side holds, so you must prove the goal holds in
--     BOTH cases using `rcases h with hp | hq`.

theorem prove_or_left (P Q : Prop) (hp : P) : P ∨ Q := by
  left         -- Commits to proving the left side: `⊢ P`
  exact hp

theorem or_swap (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp | hq
  · right      -- Case 1 (`hp : P`): prove `Q ∨ P` via its right branch (`P`)
    exact hp
  · left       -- Case 2 (`hq : Q`): prove `Q ∨ P` via its left branch (`Q`)
    exact hq


-- ============================================================================
-- 6. Hands-On Practice: 3 Small Exercises
-- ============================================================================
/-
HOW TO PRACTICE IN VS CODE:
Replace the body of each theorem below with `sorry`, inspect the InfoView (`⊢`),
and reconstruct the proof step-by-step until `No goals` appears!
-/

-- Exercise 1: Implication chaining with `intro`, `apply`, and `exact`
theorem ex1_three_step_chain (A B C D : Prop)
    (h1 : A → B) (h2 : B → C) (h3 : C → D) : A → D := by
  intro ha
  apply h3
  apply h2
  apply h1
  exact ha

-- Exercise 2: Unpack nested `∧` with `obtain` and rebuild with `constructor` (or `⟨..., ...⟩`)
theorem ex2_and_assoc_forward (P Q R : Prop) (h : (P ∧ Q) ∧ R) : P ∧ (Q ∧ R) := by
  obtain ⟨⟨hp, hq⟩, hr⟩ := h
  exact ⟨hp, ⟨hq, hr⟩⟩

-- Exercise 3: Combine `rcases` (for `∨`) with `apply`!
-- If BOTH `P` implies `R` and `Q` implies `R`, and we know `P ∨ Q`, then `R` must hold!
theorem ex3_or_elim (P Q R : Prop) (h_or : P ∨ Q) (hpr : P → R) (hqr : Q → R) : R := by
  rcases h_or with hp | hq
  · apply hpr
    exact hp
  · apply hqr
    exact hq
