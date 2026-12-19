import MatSol.ChiralCRT
import MatSol.ChebyshevRoots
import MatSol.CyclotomicTraps

/-!
# MatSol — Universal Multi-Radix Ulam Spiral Theorems in Lean 4

Root module re-exporting all three formalization modules extending Gauntt (2026),
*Multi-Radix Arithmetic Resonance, Chiral Diagonal Factorization, and Cyclotomic
Sub-Spiral Invariants on the Ulam Spiral*, to arbitrary radices `B`, arbitrary odd
primes `p`, and arbitrary cyclotomic block levels `B^m + 1`:

* `MatSol.ChiralCRT` — Ulam spiral chirality, arbitrary-radix CRT factorization,
  exact odd-prime Bateman–Horn bridge, and universal hard ceiling for all `p ≥ 5`.
* `MatSol.ChebyshevRoots` — Universal quadratic-residue root-multiplicity formula
  `R_B(a)` in `(ℤ/Bℤ)ˣ` and positional `B^L` NW-shell lock dichotomy.
* `MatSol.CyclotomicTraps` — Universal `{B - 2, B - 1}` digit-sum shield,
  radix-independent `B + 1` cancellation, and generalized `B^m + 1` cyclotomic tower.
-/
