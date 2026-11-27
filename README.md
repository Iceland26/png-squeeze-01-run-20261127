# png-squeeze-01 — Lossless PNG Squeezer

[![make.fun bounty](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/Iceland26/png-squeeze-01-run-20261127/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/Iceland26/png-squeeze-01-run-20261127/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

Entry for [make.fun's "Squeeze screenshots into the smallest PNG, 27 November 2026" bounty](https://make.fun/bounty/png-squeeze-01-run-20261127) ($100, 50 places).

`main.ts` (Node 22, no dependencies, no network) reads each `/input/<id>/image.png`
(1280×720 RGBA screenshot) and writes a lossless `/output/<id>/image.png`:

- **Colour-type reduction per instance** — palette (type 3) for ≤256 colours,
  grey (type 0) for grey images, alpha dropped (type 2) when opaque, `tRNS`
  when a single transparent key applies.
- **Adaptive row filters** — per-row choice among fixed, minsum, pair-sum and
  brute-force (level-4 deflate cost after the previous 32 KiB) filters.
- **Optimal-parsing deflate** — lazy matching seeds Huffman lengths, then a
  shortest-path (DP) re-parse in 256 KiB blocks; the optimal stream is used
  only when it is smaller than zlib level 9 *and* inflate-verifies
  byte-identical, otherwise zlib level 9 is the fallback. Fully deterministic.

## Run locally

```sh
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=/tmp/out node main.ts
```

## Scores (official kit scorer)

- Practice set: **719,205 / 1,000,000**
- Fresh holdout set (drawn with the kit generator, never tuned on): **723,788 / 1,000,000**
- House baseline (fixed-paeth 1.0.0): ~420,000 · scale replica: ~667,000 ·
  reference: ~760,000–790,000
- Runtime for 8 instances: ~36 s CPU, deterministic (two runs byte-identical).
