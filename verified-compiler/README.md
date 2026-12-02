# verified-compiler

[![Lean CI](https://github.com/m-pedro/verified-compiler/actions/workflows/ci.yml/badge.svg)](https://github.com/m-pedro/verified-compiler/actions/workflows/ci.yml)

Formally verified compiler optimization passes built in **Lean 4**—pairing executable AST rewrite passes with machine-checked soundness theorems that guarantee zero semantic drift across all inputs.

Inspired by `Lean-MLIR` and `Alive2`, this repository serves as a formal companion to [`tensor-compiler`](https://github.com/m-pedro/tensor-compiler), replacing randomized unit tests on compiler passes with mathematical proofs verified by the Lean 4 kernel (`axiom-audit` enforced in CI).

---

## Repository Structure

```text
verified-compiler/
├── .github/workflows/ci.yml    # Automated Lean 4 build & kernel axiom-audit CI
├── lakefile.toml               # Lake package & executable configuration
├── lean-toolchain              # Pinned Lean 4 compiler version
├── Main.lean                   # Native executable entry point (`lake exe`)
├── VerifiedCompiler.lean       # Root library module imports
└── VerifiedCompiler/
    └── Basic.lean              # Expression AST, evaluator, simplifier & soundness proofs
```

---

## Verified Passes & Theorems (Current)

| Component | Definition / Theorem | Guarantee |
| :--- | :--- | :--- |
| **IR & Semantics** | `Expr`, `Expr.eval` | Reference big-step semantics over arbitrary variable environments `String → Int` |
| **Peephole Rewriter** | `simplifyStep` | Constant folding (`a + b`, `a * b`), additive/multiplicative identities (`x + 0 → x`, `x * 1 → x`), and zero annihilation (`x * 0 → 0`) |
| **Bottom-Up Pass** | `Expr.simplify` | Recursive post-order AST simplification compiled to native C via Lean 4 |
| **Step Soundness** | `simplifyStep_sound` | `∀ env e, (simplifyStep e).eval env = e.eval env` |
| **Pass Soundness** | `simplify_sound` | `∀ env e, e.simplify.eval env = e.eval env` (proven by structural induction, zero `sorry`) |

---

## Quickstart

### 1. Build & Verify All Proofs

```bash
lake build
```

### 2. Run the Native Compiled Binary

```bash
lake exe verified-compiler
```

Example output:

```text
Raw AST:        Expr.add (Expr.mul (Expr.add (Expr.var "x") (Expr.const 0)) (Expr.const 1)) (Expr.mul (Expr.var "y") (Expr.const 0))
Simplified AST: Expr.var "x"
```

---

## Incremental Verification Roadmap

- [x] **Milestone 1 (`VerifiedCompiler/Basic.lean`):** Integer expression AST, constant/identity peephole folding, and structural induction soundness proof
- [ ] **Milestone 2 (`VerifiedCompiler/FloatPass.lean`):** IEEE-754 `NaN`/`Inf` counterexamples (`x - x ≠ 0`) and verified fast-math (`isFinite`) preconditions
- [ ] **Milestone 3 (`VerifiedCompiler/BitVecPass.lean`):** Hardware 32-bit register (`BitVec 32`) peephole rewrites verified via `bv_decide` SAT/SMT bit-blasting
- [ ] **Milestone 4 (`VerifiedCompiler/DCE.lean`):** Scoped `let`-binding IR and formally verified Dead Code Elimination (`DCE`)
