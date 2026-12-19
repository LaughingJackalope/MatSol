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
| `topTwoVal_flatten_even_blocks_modEq`, `dvd_pow_add_one_of_altBitBlockSum_zero`, `dvd_pow_add_one_of_double_block` | **Generalized Cyclotomic Tower `B^m + 1` (Even Blocks)**: for *any* block width `m ≥ 1`, the `(B - 2) · repunit B m` offset cancels identically in `ℤ` on even-block strings modulo `B^m + 1`. |
| `laneCoeff`, `topTwoVal_modEq_lanePoly`, `dvd_pow_add_one_iff_lanes_zero`, `dvd_pow_add_one_radix_invariant` | **Grand Universal `B^m + 1` Coefficient-Lane Theorem (All Lengths `L`, All `m ≥ 1`)**: using `((B-2)+β_j)B^j = (β_j-2)B^j + B^{j+1}` and `B^k ≡ (-1)^{k/m} B^{k%m} (mod B^m+1)`, reduces `topTwoVal B bits` to `m` purely integer, radix-independent lane coefficients `c_t`. Whenever `|c_t| < B` for all `t`, `(B^m + 1) ∣ topTwoVal B bits ↔ ∀ t, c_t = 0`. Unifies **every** same-cell invariant across arbitrary lengths `L`: `m=1` (`27,974`), `m=2` (`8,191`), `m=3` (`3,423`), `m=4` (`1,684` — `65537` vs `12,960,001`), and `m=8` (`208`). |

---

## Experimental Follow-Ups (`601 × 601` Spiral, `N = 361,201`)

1. **Color-Count → Prime-Density Law (Bateman–Horn Bridge)** across all `804` unbiased odd pure-quadratic outward rays (`L ≥ 100`):
   - Chirality alone (`\` vs `/`): `0.17177` vs `0.17081` (no density difference; `ω₂ = 0` on all odd rays).
   - Mod 3: `E₃ = 2` (`0.25727`) vs `E₃ = 1` (`0.12830`) → **`2.005×`** (theory: `2×`); extremes `ω₃ = 0` vs `ω₃ = 2`: **`3.036×`** (theory: `3×`).
   - Mod 5: `E₅ = 3` (`0.21320`) vs `E₅ = 2` (`0.14329`) → **`1.488×`** (theory: `1.5×`); extremes `ω₅ = 0` vs `ω₅ = 2`: **`1.656×`** (theory: `1.667×`).
   - Base-60 `\` (`2 → 6` colors): `0.10542 → 0.31649` (**`3.002×`**); `/` (`4 → 12` colors): `0.11066 → 0.32160` (**`2.906×`**); extremes `(ω₃, ω₅) = (0,0)` vs `(2,2)`: **`4.892×`** (theory: `5×`).
2. **Base 120 Chebyshev Concentration (`φ(120) = 32`, `QRs = {01, 49}`, `R₁₂₀ = 16`)**:
   - `{01, 49}` rank **`#1` and `#2` dead last** out of all `32` prime endings at both `x = 361,201` (`944, 924` vs `948–984`, `3.062%` deficit vs class mean) and `x = 10⁷` (`20,672, 20,647` vs `20,703–20,855`, `0.522%` deficit vs `0.211%` in Base 60).
   - Observed QR-deficit / NQR-surplus asymmetry matches theory to two decimals: **`15.00 : 1`** in Base 120 vs **`7.00 : 1`** in Base 60.
3. **Universal `B^m + 1` Same-Cell Invariants (`180,600` even indices, `L ≤ 18`, `B ∈ {16, 20, 60}`)**:
   - Symmetric difference between `B = 16`, `B = 20`, `B = 60`, and the pure binary zero-lane set is **`0`** for every tested `m`: `m = 1` (`27,974`), `m = 2` (`8,191`, also exact for `B = 10, 12, 14, 24, 26, 36`), `m = 3` (`3,423`), `m = 4` (`1,684`), and `m = 8` (`208`).

---

## Interactive Explorer — [`explorer/index.html`](explorer/index.html)

**Prime Ray Rainbow Explorer** is a zero-dependency, single-file offline web app (inspired by the `/agents/` thread) tying all three theorem families into interactive visuals:

1. **Ray Rainbow**: explore `Q(m) = 4m² + bm + c` in Bases `10, 12, 16, 20, 60, 120` (barcode matrix or growing spiral), live `E_B(Q) / φ(B)` ceiling badge, `ωₚ(Q) ∈ {0, 1, 2}` local factor panel, live empirical vs. Bateman–Horn density curve, **Extreme Contrast Compare** (`(0,0)` vs `(2,2)`), **Eyeball Challenge**, and one-click PNG export.
2. **Chebyshev Race**: live animated prime race up to `X = 2,000,000` in Bases `12, 16, 20, 60, 120`, highlighting quadratic residues (`{01, 49}`) and watching the `7:1` → `15:1` asymmetry emerge.
3. **`Bᵐ + 1` Lane Invariance**: exact `BigInt` top-two-digit sub-spiral where toggling between Bases `10, 12, 14, 16, 20, 24, 26, 36, 60` keeps the exact same cells lit up, with a hover/click cell inspector and live `laneCoeff` bar diagram.

Open `explorer/index.html` directly in any browser (no build step required).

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
