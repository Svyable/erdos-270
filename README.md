# Erdős Problem 270 — every-value series + linear irrationality

Unconditional classical formalization (port + corollaries), Palomar-style
package. **Not novel mathematics, not conditional.** Open monotone
variant NOT claimed.

Theorems (exact formal-conjectures statements, main `9c07ad10`):
- `Erdos270.erdos_270` — negative answer
- `Erdos270.erdos_270.variants.every_value` — every `α > 0` occurs (Crmarić–Kovač)
- `Erdos270.erdos_270.variants.linear` — `Irrational (series id)`

Lean proof of every-value by Codex / GPT-5.6 Sol, ported in
`Solution/Port.lean` (plby/lean-proofs `src/latest`, v4.33.0, Apache-2.0
header). Linear case proved in `Solution.lean` by denominator
divisibility (`D(m+1)/D(m) = 2(2m+1)`). No Palomar entry for 270 in the
full scan of 2026-12-11 (2,580 entries). Palomar submission is Sven's click.

## License

Apache License 2.0 — see `LICENSE`. Attribution and license scope
for copied/ported material: see `NOTICE.md`.
