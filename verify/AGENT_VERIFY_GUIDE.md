# Independent Verification Guide — A Resonance in the Ridge-Volume Rigidity of Convex Bipyramids (Lean 4)

## Fast-Track Offline Kernel Replay (Zero Mathlib / Lake Needed)

1. Install official **Lean 4.36.0** (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and **Python 3.10+**.
2. Download and unzip `BipyramidResonance-4.36.0-kernel.zip` (33.28 MB, SHA-256 `0233a2ae7c4fe38c70442decf7b56ee3ecf76586aae8b89dcd7034ebaf430be1`).
3. Run from the extracted root directory:

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

### Expected Output (Exit Code `0`)
- `SHA-256 5356368b78fdfdf113f952c3773812fd1b9be26ef747a7bd72c4b947ed7ab858` (`bipyramid-resonance.jsonl`, 214,676,146 bytes, 24,763 theorem entries)
- **6 verified native targets** (`BP`, zero custom project constants): `BP.bipyramid_resonance`, `BP.convex_bipyramid`, `BP.tuned_witness`, `BP.rational_gram_derivative`, `BP.rational_four_cycle`, `BP.real_four_cycle`.
- `Axioms Classical.choice, Quot.sound, propext` · `Lean default kernel accepts the solution` · `leanchecker exit 0`
