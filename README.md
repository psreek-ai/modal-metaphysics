# modal-metaphysics

**A Zero-Dependency Python Propositional Modal Tableau Prover & Higher-Order Kripke Model Finder Auditing 1,000 Years of *A Priori* Metaphysics.**

> **[Launch the Live Kripke Possible-Worlds Laboratory →](https://psreek-ai.github.io/modal-metaphysics/)**  
> *Toggle modal axioms (`K`, `T`, `B`, `S4`, `S5`), inspect minimal countermodels, test the Reverse Ontological Parody, and watch Gödel (1970) break, Scott (1972) collapse free will, and Anderson (1990) restore contingency live in your browser.*

---

## What It Machine-Verifies (Zero External Libraries)

[`auditor.py`](auditor.py) implements two independent formal verification engines in pure Python standard library:

1. **Analytic Semantic Tableau Prover & Minimal Kripke Countermodel Finder** across all 5 standard modal logics (`K`, `T`, `B`, `S4`, `S5`).
2. **Exact Finite Higher-Order Quantified Modal Logic (HOML) Model Finder** auditing the full lineage of Kurt Gödel's ontological proof and its modern fixes.

### Run the Audit Yourself (< 1 second)

```bash
git clone https://github.com/psreek-ai/modal-metaphysics.git
cd modal-metaphysics
python3 auditor.py
```

Verified output:

```text
==============================================================================
PART 1: PROPOSITIONAL MODAL AUDIT (ANSELM / PLANTINGA / PARODY / FITCH)
==============================================================================

[1A] Anselm / Plantinga Modal Ontological Argument: □(G → □G), ◇G  ⊢  □G
  K : INVALID (minimal 2-world countermodel: edges=[[0, 0], [0, 1]], V=[[], ['G']])
  T : INVALID (minimal 2-world countermodel: edges=[[0, 0], [0, 1], [1, 1]], V=[[], ['G']])
  B : VALID (tableau closed in 3 branches)
  S4: INVALID (minimal 2-world countermodel: edges=[[0, 0], [0, 1], [1, 1]], V=[[], ['G']])
  S5: VALID (tableau closed in 3 branches)

[1B] Reverse Ontological Parody in S5: □(G → □G), ◇¬G  ⊢  □¬G
  S5: VALID (tableau closed in 3 branches)
  => S5 forces an exact logical symmetry: ◇G proves □G, while ◇¬G proves □¬G!

[1C] Fitch's Paradox of Knowability (1963) in minimal modal logic K:
  All truths knowable ⊢ (p → Kp) [Omniscience Collapse!]: VALID (closed in 5 branches)

==============================================================================
PART 2: HIGHER-ORDER MODAL LOGIC AUDIT (GÖDEL 1970 → SCOTT 1972 → ANDERSON 1990)
==============================================================================
  Gödel (1970 Original — 1 world, 1 indiv)         => UNSAT (0 models — INCONSISTENT / COLLAPSED)
  Gödel (1970 Original — 2 worlds, 1 indiv)        => UNSAT (0 models — INCONSISTENT / COLLAPSED)
  Gödel (1970 Original — 2 worlds, 2 indiv)        => UNSAT (0 models — INCONSISTENT / COLLAPSED)
  Scott (1972 Emendation — 1 world, 1 indiv)       => 1 models | □∃x G(x) PROVED | MODAL COLLAPSE
  Scott (1972 Emendation — 2 worlds, 1 indiv)      => UNSAT (0 models — INCONSISTENT / COLLAPSED)
  Scott (1972 Emendation — 2 worlds, 2 indiv)      => UNSAT (0 models — INCONSISTENT / COLLAPSED)
  Anderson (1990 Emendation — 1 world, 1 indiv)    => 1 models | □∃x G(x) PROVED | MODAL COLLAPSE
  Anderson (1990 Emendation — 2 worlds, 1 indiv)   => 1 models | □∃x G(x) PROVED | CONTINGENCY PRESERVED!
  Anderson (1990 Emendation — 2 worlds, 2 indiv)   => 2 models | □∃x G(x) PROVED | CONTINGENCY PRESERVED!
  Anderson minus A3 (Leibniz Boundary — 2w, 2d)    => 80 models | □∃x G(x) REFUTED (countermodel found!) | CONTINGENCY PRESERVED!
```

---

## Key Philosophical Findings Verified Automatically

| System Audited | Machine Verdict | Meaning |
| :--- | :--- | :--- |
| **Anselm / Plantinga** | Valid in `B` & `S5`; **Invalid** in `K`, `T`, `S4` | The proof depends crucially on **symmetry** of possibility (`p → □◇p`), not just reflexivity or transitivity. |
| **Reverse Parody (Gaunilo / Oppy)** | **Valid in `S5`** | Assuming `◇¬G` ("it is possible God doesn't exist") proves `□¬G` with the exact same 3-branch tableau! Logic alone cannot decide between `◇G` and `◇¬G`. |
| **Fitch's Paradox (1963)** | **Valid in minimal `K`** | Even in the weakest modal logic, "every truth can be known" (`∀p. p → ◇Kp`) collapses into "every truth is already known" (`∀p. p → Kp`). |
| **Gödel's Original (1970)** | **UNSAT (Inconsistent)** | Independently reproduces Benzmüller & Woltzenlogel Paleo's (2013) discovery: Gödel's original essence definition (`∀φ. φ(x) → □∀y (ψ(y) → φ(y))` without `ψ(x)`) makes the empty property an essence of every object, triggering a contradiction. |
| **Dana Scott's Fix (1972)** | **Consistent, but Modal Collapse** | Adding `ψ(x)` fixes the inconsistency and proves `□∃x G(x)`, **but** forces Sobel's **Modal Collapse** (`∀p. p → □p`): every true fact becomes logically necessary, leaving zero multi-world contingent models. |
| **C. Anthony Anderson (1990)** | **Consistent + Contingency Survives** | Weakening `A1` (`P(φ) → ¬P(¬φ)`) and redefining essence (`E*`) and Godlikeness (`G*`) preserves `□∃x G*(x)` **and** yields explicit 2-world S5 models containing genuine contingent facts (`∃p. p ∧ ◇¬p`). |
| **Leibniz's Boundary (`Anderson − A3`)** | **80 Countermodels Found** | Dropping Axiom `A3` ("Godlikeness is a positive property") immediately permits consistent S5 countermodels where `□∃x G*(x)` is **false**, isolating the exact axiom carrying the metaphysical load. |

---

## Repository Layout

- [`auditor.py`](auditor.py) — Pure Python standard-library modal tableau prover, Kripke countermodel synthesizer, and finite HOML model finder.
- [`index.html`](index.html) — Live interactive Kripke Possible-Worlds Metaphysics Laboratory (hosted on GitHub Pages).
- [`Makefile`](Makefile) — Convenience targets (`make audit`, `make clean`).

## License

MIT — see [`LICENSE`](LICENSE).
