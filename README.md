# erdos-699-pow2-lean

Standalone zero-Mathlib Lean 4.37.1 formalization unconditionally eliminating the `k = 1` infinite families `n = 2^e + 1` and `n = 2^e + 2` (for all `e >= 3`) for Erdos Problem #699 at index `i = 3`.

Author: Jarett Dunn (`@staccoverflow`).

## Context and Exact Scope

Erdos Problem #699 asks whether for all `1 <= i < j <= n / 2`, there exists a prime `p >= i` dividing `gcd(C(n, i), C(n, j))`.

In Arshad Shaik (2026) / `formal-conjectures` (`FC#12809`), the `i = 3` shape theorem shows that any counterexample `(n, 3, j)` with `3 < j <= n / 2` must have a prime power `2^e` dividing `n`, `n - 1`, or `n - 2` with `16 * (n - 1)^3 <= 27 * (2^e)^4`.

This repository proves unconditionally in Lean 4.37.1 (with zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`, and standard axioms only) that no counterexample exists for:

- `n = 2^e + 1` for all `e >= 3` and all `4 <= j <= (2^e + 1) / 2` (`Erdos699Pow2.erdos699_three_pow2_add1`).
- `n = 2^e + 2` for all `e >= 3` and all `4 <= j <= (2^e + 2) / 2` (`Erdos699Pow2.erdos699_three_pow2_add2`).

This covers the `k = 1` infinite families `n = 2^e + 1` and `n = 2^e + 2` only. It does not claim a full resolution of Erdos #699 or `i = 3` for arbitrary `k`.

## Proof Outline

The proof uses only elementary absorption identities for binomial coefficients (no Kummer or Lucas theorems):

1. If `q | n` and `gcd(q, C(n, j)) = 1`, then `q | j`.
2. If `p` is prime, `p | n - 1`, and `p \nmid C(n, j)`, then `p | j` or `p | j - 1`.
3. If `p` is prime, `p | n - 2`, and `p \nmid C(n, j)`, then `p | j`, `p | j - 1`, or `p | j - 2`.

Combined with elementary parity and modulo-8 arguments showing that `2^e + 1` is never a pure power of `3` (for `e >= 4`) or `5` (for `e >= 3`), every case leads to a small divisibility contradiction (`p | 1, 2, 4, 5` for `p >= 5` or `p >= 7`).

## Verification

Toolchain: Lean `4.37.1`.

```sh
lean -DautoImplicit=false Erdos699Pow2.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom audit output from `Erdos699Pow2.lean`:

- `Erdos699Pow2.erdos699_three_pow2_add1`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699Pow2.erdos699_three_pow2_add2`: `[propext, Classical.choice, Quot.sound]`

No `sorry`, no `native_decide`, no custom axioms, no Mathlib, and no warnings.

## License

MIT. See [LICENSE](LICENSE).
