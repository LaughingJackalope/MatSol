# MatSol — Universal Multi-Radix Ulam Spiral Theorems in Lean 4

Machine-checked **Lean 4** (`v4.36.0` + Mathlib) generalizations extending Thomas Gauntt's whitepaper, *Multi-Radix Arithmetic Resonance, Chiral Diagonal Factorization, and Cyclotomic Sub-Spiral Invariants on the Ulam Spiral* (2026), from finite-base kernel verifications (`B ∈ {10, 12, 16, 20, 60}`) to **arbitrary radices `B`**, **arbitrary odd primes `p`**, and **arbitrary cyclotomic block levels `B^m + 1`**.

All theorems compile with **zero `sorry`s** and depend solely on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`).

---

## Modules & Main Theorems

### 1. [`MatSol/ChiralCRT.lean`](MatSol/ChiralCRT.lean) — Arbitrary-Radix Chiral Factorization & Bateman–Horn Bridge
Lifts Sections 1–2 of the whitepaper from five specific bases to all composite radices `B` and all odd primes `p`:

| Theorem | Statement |
| :--- | :--- |
| `ulamNorth_NW` … `ulamSouth_SW` | Exact chiral parity split across all 8 Ulam diagonal wedges: `b ≡ 0 (mod 4)` on `\` vs `b ≡ 2 (mod 4)` on `/`. |
| `endingCount_mul_of_coprime` | **Universal CRT Factorization**: for any coprime `m, n ≥ 1`, `E_{m·n}(Q) = E_m(Q) · E_n(Q)`. |
| `endingCount_two`, `endingCount_four_*`, `endingCount_sixteen_*` | Exact 2-adic chiral switch (`E₂ = 1`, `E₄ ∈ {1, 2}`, `E₁₆ ∈ {2, 8}`). |
| `endingCount_odd_prime` | **Exact Odd-Prime Bateman–Horn Bridge**: for every odd prime `p`, `E_p(Q) = if ω_p(Q) = 0 then (p + 1) / 2 else (p - 1) / 2`, directly linking the diagonal color count to the Bateman–Horn local root count `ω_p(Q)`. |
| `endingCount_odd_prime_lt_totient`, `endingCount_strict_ceiling_of_prime_factor` | **Universal Hard Ceiling**: for every prime `p ≥ 5` (and every composite radix `B = m·p` with `gcd(m, p) = 1`), `E_B(Q) < φ(B)` — generalizing the Base-20 (`3/4`) and Base-60 (`12/16`) ceilings to all primes `p ≥ 5`. |
| `base10_spectrum` … `base60_hard_ceiling` | Complete five-radix classification `{10, 12, 16, 20, 60}` derived as immediate corollaries. |

---

### 2. [`MatSol/ChebyshevRoots.lean`](MatSol/ChebyshevRoots.lean) — Universal Chebyshev Root Multiplicity & Shell-Lock Dichotomy
Lifts Section 3 to arbitrary unit groups `(ℤ/Bℤ)ˣ` and arbitrary bases `B`:

| Theorem | Statement |
| :--- | :--- |
| `sqRootCount_eq_of_isSquare`, `card_unitSquares_mul_sqRootCount` | Every square `a ∈ (ℤ/Bℤ)ˣ²` absorbs the exact same multiplicity `R_B(a) = R_B(1)` (non-squares absorb `0`), and `|(ℤ/Bℤ)ˣ²| · R_B(1) = φ(B)`. |
| `sqRootCount_one_mul_of_coprime` | CRT multiplicativity: `R_{m·n}(1) = R_m(1) · R_n(1)` for coprime `m, n`. |
| `sqRootCount_one_odd_prime_pow` | For every odd prime `p` and `e ≥ 1`: `R_{p^e}(1) = 2`. |
| `sqRootCount_one_two_pow` | For every `k ≥ 3`: `R_{2^k}(1) = 4` (with `R₁ = R₂ = 1`, `R₄ = 2`). |
| `sqRootCount_one_base12` … `sqRootCount_one_base240` | Recovers Bases `12, 16, 20, 60` (`4, 4, 4, 8` roots) and proves new high-concentration predictions: **Base 120** (`16` roots on just **2** QRs out of `32`) and **Base 240** (`16` roots on `4` QRs out of `64`). |
| `nwShellLock_of_four_mul_sq`, `nwShellLock_iff_even_of_not_isSquare` | **Universal Shell-Lock Dichotomy**: `B^L` locks to `(-r + 1, r)` for all `L ≥ 1` whenever `B = 4m²`, and strictly for even `L` whenever `4 ∣ B` with `B / 4` non-square. |

---

### 3. [`MatSol/CyclotomicTraps.lean`](MatSol/CyclotomicTraps.lean) — Universal Shield-vs.-Trap & Generalized `B^m + 1` Cyclotomic Tower
Lifts Section 4 into Mathlib's `Nat.ofDigits` / `Nat.digits` API (aligning with `PaperLib.NumberTheory.RestrictedDigits` / Maynard's restricted-digits framework) and extends exact cancellation from `B + 1` to every cyclotomic block level `B^m + 1`:

| Theorem | Statement |
| :--- | :--- |
| `digits_topTwoVal`, `notMem_digits_topTwoVal_of_lt` | Exact round-trip with `Nat.digits B`, confirming omission of all digits `< B - 2`. |
| `topTwoVal_modEq_sub_one`, `topTwoVal_not_dvd_sub_one` | **Universal `Φ₁(B) = B - 1` Shield**: for every `B ≥ 3` and any non-repunit with `< B - 1` occurrences of `B - 2`, `(B - 1) ∤ topTwoVal B bits` (instantiating mod `19`, `31`, `59`, `127` in one line). |
| `altDigitSum_even_eq_altBitSum`, `altDigitSum_odd_eq` | Exact integer cancellation of the `(B - 2)` base offset on even lengths and exact `(B - 2)` offset on odd lengths. |
| `dvd_add_one_iff_even`, `dvd_add_one_iff_odd`, `dvd_add_one_radix_invariant` | **Universal Radix-Independence**: whenever `(L + 1) / 2 + 3 < B + 1`, divisibility by `B + 1` depends solely on `altBitSum bits` (proving why Base 16 mod `17` and Base 60 mod `61` hit the exact same lattice cells). |
| `topTwoVal_flatten_even_blocks_modEq`, `dvd_pow_add_one_of_altBitBlockSum_zero`, `dvd_pow_add_one_of_double_block` | **Generalized Cyclotomic Tower `B^m + 1`**: for *any* block width `m ≥ 1`, the `(B - 2) · repunit B m` offset cancels identically in `ℤ` on even-block strings modulo `B^m + 1` — unifying the entire Base-16 Fermat cascade (`17, 257, 65537`) and Base-60 (`61, 3601`) under one theorem. |

---

## Building & Verifying

Requires [`elan`](https://github.com/leanprover/elan) (Lean `v4.36.0`).

```bash
lake exe cache get
lake build
```

To audit axioms directly:

```bash
lake env lean MatSol/Audit.lean
```
