> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# OEIS A400792 (Lean 4.37.1)

Standalone, zero-import Lean `4.37.1` formalization targeting `google-deepmind/formal-conjectures#12833` (OEIS A400792: coprimality-balanced greedy sequence).

Author: [@staccoverflow](https://x.com/staccoverflow)

## Contents

- `OEISA400792.lean` (`334` lines, `13,843` bytes, SHA256 `c3da72b5120540227a04b01fd15a21b9fb9061f886241d0105562c094e4eb683`)
  - Zero imports (no Mathlib, no Std)
  - Zero `sorry`, zero `native_decide`, zero errors, zero warnings under `-DautoImplicit=false`

## Proved Theorems

1. `OeisA400792.isSeq_pos`: Every term `a n` (`n >= 1`) satisfies `0 < a n`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
2. `OeisA400792.isSeq_injective`: Every `a` satisfying `IsSeq a` is injective on `N >= 1`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
3. `OeisA400792.isSeq_unique`: Any two sequences satisfying `IsSeq` agree on all `n >= 1`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
4. `OeisA400792.exists_next_term_product`: For any `n >= 2` and `a` with `a 1 = 1` and `1 < a i` for `2 <= i <= n - 1`, the explicit witness `(prefixMax a (n - 1) + 1) * prefixProd a (n - 1)` satisfies `IsNextTerm a n`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
5. `OeisA400792.prime_entry_iff`: For any unused prime `p` (with `0 < a i` for `1 <= i <= n - 1`), `IsNextTerm a n p <-> ltCount a (n - 1) p = gtMultCount a (n - 1) p + 1`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
6. `OeisA400792.prefix_16_ok`: Kernel-verified first 16 terms `[1, 2, 4, 6, 3, 12, 8, 10, 18, 14, 16, 24, 9, 30, 20, 5]`.
   Axioms: none (`0` axioms).

## Docstring Note

The `.lean` file is kept byte-for-byte identical to the audited build. At line 26, the header comment mentions `countLt` and `countMultGt`; the actual Lean definition names are `ltCount` and `gtMultCount`.

## Honest Scope

This formalization proves positivity, injectivity (the first half of `oeis_a400792_is_permutation`), uniqueness, unconditional existence of every next term via the product witness, the exact prime entry criterion, and the kernel-verified 16-term prefix. Surjectivity of OEIS A400792 onto `N >= 1` remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA400792.lean
shasum -a 256 -c SHA256SUMS.txt
```
