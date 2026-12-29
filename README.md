> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-699-pow2-lean

Standalone zero-Mathlib Lean 4.37.1 formalization unconditionally eliminating the `k = 1` infinite families `n = 2^e + 1` and `n = 2^e + 2` (for all `e >= 3`) for Erdos Problem #699 at index `i = 3`.

Author: Jarett Dunn (`@staccoverflow`).

## Context and Exact Scope

Erdos Problem #699 asks whether for all `1 <= i < j <= n / 2`, there exists a prime `p >= i` dividing `gcd(C(n, i), C(n, j))`.

In Arshad Shaik (2026) / `arshad3e/erdos-699-index-3` (`doi:10.5281/zenodo.25439464`, `formal-conjectures` `FC#12809`), the `i = 3` shape theorem shows that any counterexample `(n, 3, j)` with `3 < j <= n / 2` must have a prime power `2^e` dividing `n`, `n - 1`, or `n - 2` with `16 * (n - 1)^3 <= 27 * (2^e)^4` (and verifies all `n <= 3.3 * 10^24` computationally). The Lean files in this repository are strictly complementary: they unconditionally eliminate entire infinite families for all `e` (not just bounded `n`).

This repository proves unconditionally in Lean 4.37.1 (with zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`, and standard axioms only) that no counterexample exists for:

- `n = 2^e + 1` for all `e >= 3` and all `4 <= j <= (2^e + 1) / 2` (`Erdos699Pow2.erdos699_three_pow2_add1`).
- `n = 2^e + 2` for all `e >= 3` and all `4 <= j <= (2^e + 2) / 2` (`Erdos699Pow2.erdos699_three_pow2_add2`).

This covers the `k = 1` infinite families `n = 2^e + 1` and `n = 2^e + 2` only. It does not claim a full resolution of Erdos #699 or `i = 3` for arbitrary `k`.

## Files

- `Erdos699Pow2.lean`: unconditionally eliminates `n = 2^e + 1` and `n = 2^e + 2` for all `e >= 3` and `4 <= j <= n / 2` (`erdos699_three_pow2_add1`, `erdos699_three_pow2_add2`).
- `Erdos699PrimePow.lean`: unconditionally eliminates all `k = 1` odd prime-power families `p^e | n - r` with `n < 2 * p^e` (including `n = p^e + r`), for all primes `p >= 3` with `p >= 5` or `e >= 2`, all `r in {0, 1, 2}`, and all `4 <= j <= n / 2` (`erdos699_three_prime_pow_dvd`, `erdos699_three_prime_pow_add`).
- `Erdos699General.lean`: proves the general Erdos-Szekeres (`p > i`) theorem for all `n, i, j` with `1 <= i < j <= n / 2` and `gcd(n, i!) = 1` (`erdos699_coprime_fact`), plus the `i = 3` infinite families `n = 2^e + 3` (`erdos699_three_pow2_add3`, `p > 3`) and `n = 2^e - 1` (`erdos699_three_pow2_sub1`, `p >= 3`) for all `e >= 3`.
- `Erdos699GenI.lean`: generalizes to all `i >= 1`, all primes `p >= i` with `i < p` or `e >= 2`, all `r < i`, all `n` with `p^e | n - r` and `n < 2 * p^e` (including `n = p^e + r`), and all `i <= j <= n / 2` (`erdos699_gen_i_prime_pow_dvd`, `erdos699_gen_i_prime_pow_add`).
- `Erdos699K2.lean`: unconditionally eliminates all `k = 2` odd prime-power families `n = 2 * p^e + r` at `i = 3`, for all primes `p >= 3` with `p >= 5` or `e >= 2`, all `r in {0, 1, 2}`, and all `4 <= j <= (2 * p^e + r) / 2` (`erdos699_three_k2_prime_pow`).
- `Erdos699K3.lean`: unconditionally eliminates all `k = 3` odd prime-power families `n = 3 * p^e + r` at `i = 3`, for all primes `p >= 3` with `p >= 5` or `e >= 2`, all `r in {0, 1, 2}`, and all `4 <= j <= (3 * p^e + r) / 2` (`erdos699_three_k3_prime_pow`).
- `Erdos699I4K2.lean`: unconditionally eliminates all `k = 2` prime-power families `n = 2 * p^e + r` at `i = 4`, for all primes `p >= 5`, `e >= 1`, all `r in {0, 1, 2, 3}`, and all `5 <= j <= (2 * p^e + r) / 2` (`erdos699_four_k2_prime_pow`).
- `Erdos699GenIK2.lean`: generalizes `k = 2` to all `i >= 2`, all primes `p > i`, `e >= 1`, `r < i`, proving the unconditional reduction `p | choose n i /\ (p | choose n j \/ exists t <= r / 2, j = p^e + t)` (`erdos699_gen_i_k2_reduction`) plus exact witness-conditional theorems for `n = 2 * p^e` (`erdos699_gen_i_k2_r0`) and `n = 2 * p^e + 1` (`erdos699_gen_i_k2_r1`).
- `Erdos699K4.lean`: unconditionally eliminates all `k = 4` odd prime-power families `n = 4 * p^e + r` at `i = 3`, for all primes `p >= 3` with `p >= 5` or `e >= 2`, all `r in {0, 1, 2}`, and all `4 <= j <= (4 * p^e + r) / 2` (`erdos699_three_k4_prime_pow`).
- `Erdos699GenIGenM.lean`: unifies ALL `i >= 2` and ALL `m >= 1` (`k = 1, 2, 3, 4, ...`) prime-power reductions `n = m * p^e + r` (`p > i`, `e >= 1`, `r < i`, `i < j <= n / 2`), proving `p | choose n i /\ (p | choose n j \/ exists c t, 1 <= c /\ 2 * c <= m /\ t <= r /\ j = c * p^e + t)` (`erdos699_gen_i_gen_m_reduction`), the unconditional `m = 1` corollary (`erdos699_gen_i_m1_cor`), and the exact witness-closing theorem (`erdos699_gen_i_gen_m_witness`).

This covers the infinite families above only. It does not claim a full resolution of Erdos #699 or `i = 3` for arbitrary `k`.

## Proof Outline

The proof uses only elementary absorption identities for binomial coefficients (no Kummer or Lucas theorems):

1. If `q | n` and `gcd(q, C(n, j)) = 1`, then `q | j`.
2. If `p` is prime, `p | n - 1`, and `p \nmid C(n, j)`, then `p | j` or `p | j - 1`.
3. If `p` is prime, `p | n - 2`, and `p \nmid C(n, j)`, then `p | j`, `p | j - 1`, or `p | j - 2`.

For `Erdos699Pow2.lean`, elementary parity and modulo-8 arguments show that `2^e + 1` is never a pure power of `3` (`e >= 4`) or `5` (`e >= 3`), forcing a small divisibility contradiction. For `Erdos699PrimePow.lean`, prime-power absorption forces `p^e | j - t` for some `t <= r`, contradicting `2 <= j - t <= n / 2 < p^e`.

## Verification

Toolchain: Lean `4.37.1`.

```sh
lean -DautoImplicit=false Erdos699Pow2.lean
lean -DautoImplicit=false Erdos699PrimePow.lean
lean -DautoImplicit=false Erdos699General.lean
lean -DautoImplicit=false Erdos699GenI.lean
lean -DautoImplicit=false Erdos699K2.lean
lean -DautoImplicit=false Erdos699K3.lean
lean -DautoImplicit=false Erdos699I4K2.lean
lean -DautoImplicit=false Erdos699GenIK2.lean
lean -DautoImplicit=false Erdos699K4.lean
lean -DautoImplicit=false Erdos699GenIGenM.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom audit output:

- `Erdos699Pow2.erdos699_three_pow2_add1`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699Pow2.erdos699_three_pow2_add2`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699PrimePow.erdos699_three_prime_pow_dvd`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699PrimePow.erdos699_three_prime_pow_add`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699General.erdos699_coprime_fact`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699General.erdos699_three_pow2_add3`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699General.erdos699_three_pow2_sub1`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699GenI.erdos699_gen_i_prime_pow_dvd`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699GenI.erdos699_gen_i_prime_pow_add`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699K2.erdos699_three_k2_prime_pow`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699K3.erdos699_three_k3_prime_pow`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699I4K2.erdos699_four_k2_prime_pow`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699GenIK2.erdos699_gen_i_k2_reduction`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699GenIK2.erdos699_gen_i_k2_r0`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699GenIK2.erdos699_gen_i_k2_r1`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699K4.erdos699_three_k4_prime_pow`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699GenIGenM.erdos699_gen_i_gen_m_reduction`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699GenIGenM.erdos699_gen_i_m1_cor`: `[propext, Classical.choice, Quot.sound]`
- `Erdos699GenIGenM.erdos699_gen_i_gen_m_witness`: `[propext, Classical.choice, Quot.sound]`

No `sorry`, no `native_decide`, no custom axioms, no Mathlib, and no warnings.

## License

MIT. See [LICENSE](LICENSE).
