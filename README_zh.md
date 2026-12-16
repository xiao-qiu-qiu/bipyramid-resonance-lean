# 凸双锥脊体积刚性的精确共振（Lean 4）

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#核验摘要与-ai-贡献声明)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#核验摘要与-ai-贡献声明)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [English README](README.md) · [英文论文 PDF (3 页)](paper/bipyramid_resonance_paper.pdf) · [中文版 PDF (2 页)](paper/bipyramid_resonance_paper_zh.pdf) · [独立核验指南](verify/AGENT_VERIFY_GUIDE.md)

本项目使用 **Lean 4.36.0 + 纯 Mathlib** 无条件形式化并**完整否定 Cruickshank–Jackson–Tanigawa (*Combinatorica* 46:23, 2026, §5.2) 关于凸单纯多面体非泛型无穷小刚性的推广**：对每个维数 $d \ge 4$，在正 $(d-1)$-单纯形上构造的归一化凸双锥族（测 $(d-2)$-维面体积）中，当且仅当两边锥高平方同时等于 $1/d$ 时，模欧氏运动的非平凡无穷小柔性维数精确等于 $d(d-3)/2$；只要任意一边偏离即恢复无穷小刚性。（属非泛型凸实现反例，非泛型闭流形 Conjecture 2 反例。）

---

## 核心形式化入口

- **6 条顶层原生定理**（`BP`，零项目自定义常量）：`BP.bipyramid_resonance`、`BP.convex_bipyramid`、`BP.tuned_witness`、`BP.rational_gram_derivative`、`BP.rational_four_cycle`、`BP.real_four_cycle`。

---

## 零依赖离线内核复验（无需安装 Mathlib / Lake）

从 **GitHub Release (`v1.0.0`)** 下载无二进制跨平台内核包 `BipyramidResonance-4.36.0-kernel.zip`（33.28 MB），解压后使用官方 **Lean 4.36.0** 与 Python 3.10+ 运行：

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

预期核验输出（退出码 `0`）：
- `SHA-256 5356368b78fdfdf113f952c3773812fd1b9be26ef747a7bd72c4b947ed7ab858`（`bipyramid-resonance.jsonl`，214,676,146 字节，24,763 条定理）
- 公理严格限定为 `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution` · `leanchecker exit 0`

---

## 核验摘要与 AI 贡献声明

- **证明语料规模**：16 个纯 Mathlib Lean 4.36.0 模块，零 `sorry`、零自定义公理。
- **AI 贡献声明**：本研究通过人机协作完成。核心数学证明与纯 Mathlib 的 Lean 4 形式化工作**主要由 AI 系统完成**（GPT-6.3-Astra，经由 Dots 与 Codex）；**Gemini 4 Neon**（经由 Antigravity）协助完成独立审计、无二进制跨平台验算包封装、论文排版、中文版编写与仓库整理。人类作者负责选题定向、工作流编排、独立复核及学术规范把关，并对公开发布的全部内容负责。
