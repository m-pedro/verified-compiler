# verified-compiler (Lean 4 Beginner Tutorial -> Verified AST)

[![Lean CI](https://github.com/m-pedro/verified-compiler/actions/workflows/ci.yml/badge.svg)](https://github.com/m-pedro/verified-compiler/actions/workflows/ci.yml)

A hands-on, 5-lesson **Lean 4 Tutorial for Beginners** that builds from `#eval`, types, and your very first two-line proofs up to a machine-checked compiler optimization pass—verified automatically on every push via the Lean 4 kernel (`axiom-audit` CI).

---

## Completed 5-Lesson Beginner Tutorial

- [x] **Lesson 1 (`VerifiedCompiler/Lesson01_EvalAndTypes.lean`):** `#eval`, `#check`, `Nat` vs. `Int`, functions (`def`), and `if/then/else`
- [x] **Lesson 2 (`VerifiedCompiler/Lesson02_FirstProofs.lean`):** Reading the InfoView (`⊢`), proving equalities with `rfl`, rewriting (`rw`), and `omega`
- [x] **Lesson 3 (`VerifiedCompiler/Lesson03_LogicAndHypotheses.lean`):** `Prop`, `intro`, `exact`, `apply`, and logical `And` (`∧`) / `Or` (`∨`) proofs
- [x] **Lesson 4 (`VerifiedCompiler/Lesson04_TypesAndInduction.lean`):** Custom `inductive` data types, pattern matching, `cases`, and `induction`
- [x] **Lesson 5 — Capstone (`VerifiedCompiler/Lesson05_VerifiedCompiler.lean`):** Full `Expr` AST (`add`, `sub`, `mul`), peephole folding (`x + 0 → x`, `x - x → 0`, `x * 0 → 0`), `split`, and inductive soundness proofs

---

## Quickstart

### 1. Open Interactively in VS Code (Recommended)
1. Install the **`leanprover.lean4`** extension in VS Code.
2. Open this folder (`~/verified-compiler`) and walk through `Lesson01` → `Lesson05` in `VerifiedCompiler/`.
3. Press **`Cmd+Shift+Enter`** (macOS) or click the **`∀`** icon in the top-right corner to open the **Lean InfoView**, then step through each proof line-by-line.

### 2. Build & Run the Native Compiled Binary

```bash
lake build
lake exe verified-compiler
```

Example output:

```text
Raw AST:        Expr.sub (Expr.mul (Expr.add (Expr.var "x") (Expr.const 0)) (Expr.const 1)) (Expr.sub (Expr.var "y") (Expr.var "y"))
Simplified AST: Expr.var "x"
```

---

## Repository Structure

```text
verified-compiler/
├── .github/workflows/ci.yml                    # Automated Lean 4 build & kernel axiom-audit CI
├── lakefile.toml                               # Lake package & executable configuration
├── lean-toolchain                              # Pinned Lean 4 compiler version
├── Main.lean                                   # Native executable entry point
├── VerifiedCompiler.lean                       # Root module importing Lessons 1–5
└── VerifiedCompiler/
    ├── Lesson01_EvalAndTypes.lean              # Lesson 1: Expressions, types & functions
    ├── Lesson02_FirstProofs.lean               # Lesson 2: InfoView (⊢), rfl, rw & omega
    ├── Lesson03_LogicAndHypotheses.lean        # Lesson 3: Prop, intro, apply, And (∧) & Or (∨)
    ├── Lesson04_TypesAndInduction.lean         # Lesson 4: Inductive types, cases & induction
    ├── Lesson05_VerifiedCompiler.lean          # Lesson 5 Capstone: Verified AST simplifier
    └── Basic.lean                              # Compatibility re-export of Lesson 5
```
