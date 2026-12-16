# A Resonance in the Ridge-Volume Rigidity of Convex Bipyramids (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [English Paper PDF (3 pages)](paper/bipyramid_resonance_paper.pdf) · [中文版 PDF (2 pages)](paper/bipyramid_resonance_paper_zh.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md)

An unconditional, **pure-Mathlib Lean 4.36.0** formalization and manuscript **refuting the convex simplicial polytope infinitesimal rigidity extension in Section 5.2 of Cruickshank–Jackson–Tanigawa** (*Combinatorica* 46:23, 2026, `10.1007/s00493-026-00218-x`): for every dimension $d \ge 4$, in the normalized convex bipyramid family over a regular $(d-1)$-simplex with $(d-2)$-face volume measurements, the space of nontrivial infinitesimal flexes modulo Euclidean motions has exact dimension $d(d-3)/2$ when both squared apex heights equal $1/d$, and collapses to $0$ (infinitesimally rigid) whenever either height deviates from $1/\sqrt{d}$. *(Special convex realizations, not counterexamples to generic closed-manifold Conjecture 2.)*

---

## Main Formalized Targets

- **6 verified native targets** (`BP`, zero custom project constants): `BP.bipyramid_resonance`, `BP.convex_bipyramid`, `BP.tuned_witness`, `BP.rational_gram_derivative`, `BP.rational_four_cycle`, `BP.real_four_cycle`.

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

Download the binary-free cross-platform kernel bundle `BipyramidResonance-4.36.0-kernel.zip` (33.28 MB) from **GitHub Release (`v1.0.0`)**, unzip it, and run with official **Lean 4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Python 3.10+:

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

Expected verified output (exit code `0`):
- `SHA-256 5356368b78fdfdf113f952c3773812fd1b9be26ef747a7bd72c4b947ed7ab858` (`bipyramid-resonance.jsonl`, 214,676,146 bytes, 24,763 theorem entries)
- Axioms strictly `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution` · `leanchecker exit 0`

---

## Verification Summary & AI Contribution Statement

- **Proof corpus**: 16 pure-Mathlib Lean 4.36.0 modules, zero `sorry`, zero custom axioms.
- **AI Contribution Statement**: This work was conducted through human–AI collaboration. The mathematical proofs and Lean 4 formalization were developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex) purely over Mathlib. **Gemini 4 Neon** (via Antigravity) assisted with independent auditing, binary-free cross-platform verification-kit packaging, manuscript editing, the Chinese edition, and repository setup. The human author directed problem selection, workflow orchestration, independent verification, and academic integrity review, and assumes responsibility for the published results.
