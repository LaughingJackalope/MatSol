import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# General-Radix Chiral Diagonal Factorization & Bateman–Horn Bridge

This module generalizes Sections 1–2 of *Multi-Radix Arithmetic Resonance, Chiral Diagonal
Factorization, and Cyclotomic Sub-Spiral Invariants on the Ulam Spiral* (Gauntt, 2026) from
the five concrete bases `{10, 12, 16, 20, 60}` to **arbitrary radices** `B` and **arbitrary
odd primes** `p`.

## Main results

1. **Chiral Parity Split (`ulam_*_step`)**: Outward NW–SE (`\`) Ulam diagonals have linear
   coefficient `b ≡ 0 [ZMOD 4]`, whereas NE–SW (`/`) diagonals have `b ≡ 2 [ZMOD 4]`.
2. **Universal CRT Factorization (`endingCount_mul_of_coprime`)**: For any coprime `m, n ≥ 1`
   and any quadratic `Q(m) = 4m² + bm + c`,
   `endingCount (m * n) b c = endingCount m b c * endingCount n b c`.
3. **2-Adic Chiral Switch (`endingCount_two`, `endingCount_four_*`, `endingCount_sixteen_*`)**:
   Exact dichotomy between `b ≡ 0 (mod 4)` (`\`) and `b ≡ 2 (mod 4)` (`/`).
4. **Universal Odd-Prime Spectrum & Bateman–Horn Bridge (`endingCount_odd_prime`)**: For every
   odd prime `p`, letting `omegaP p b c` count the roots of `Q(m) ≡ 0 (mod p)` (the Bateman–Horn
   local factor `ω_p(Q)`),
   `endingCount p b c = if omegaP p b c = 0 then (p + 1) / 2 else (p - 1) / 2`.
5. **Universal Hard Ceiling (`endingCount_odd_prime_lt_totient`)**: For every prime `p ≥ 5`,
   `endingCount p b c ≤ (p + 1) / 2 < p - 1 = Nat.totient p`, generalizing the Base-20 (`3/4`)
   and Base-60 (`12/16`) ceilings to every radix with a prime factor `p ≥ 5`.
-/

namespace MatSol.ChiralCRT

/-! ### 1. Ulam Spiral Side Parameterizations and Chiral Parity Split -/

/-- North side of Chebyshev shell `r`: `Φ(x, r) = 4r² - r - x + 1`. -/
def ulamNorth (x r : ℤ) : ℤ := 4 * r ^ 2 - r - x + 1

/-- West side of Chebyshev shell `r`: `Φ(-r, y) = 4r² + r - y + 1`. -/
def ulamWest (y r : ℤ) : ℤ := 4 * r ^ 2 + r - y + 1

/-- South side of Chebyshev shell `r`: `Φ(x, -r) = 4r² + 3r + x + 1`. -/
def ulamSouth (x r : ℤ) : ℤ := 4 * r ^ 2 + 3 * r + x + 1

/-- East side of Chebyshev shell `r`: `Φ(r, y) = 4r² - 3r + y + 1`. -/
def ulamEast (y r : ℤ) : ℤ := 4 * r ^ 2 - 3 * r + y + 1

/-- Global parity invariant on all four sides: `Φ(x, y) ≡ x + y + 1 (mod 2)`. -/
theorem ulamNorth_parity (x r : ℤ) : ulamNorth x r ≡ x + r + 1 [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]; unfold ulamNorth; refine ⟨x + r - 2 * r ^ 2, ?_⟩; ring

theorem ulamWest_parity (y r : ℤ) : ulamWest y r ≡ -r + y + 1 [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]; unfold ulamWest; refine ⟨y - r - 2 * r ^ 2, ?_⟩; ring

theorem ulamSouth_parity (x r : ℤ) : ulamSouth x r ≡ x + (-r) + 1 [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]; unfold ulamSouth; refine ⟨-2 * r - 2 * r ^ 2, ?_⟩; ring

theorem ulamEast_parity (y r : ℤ) : ulamEast y r ≡ r + y + 1 [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]; unfold ulamEast; refine ⟨2 * r - 2 * r ^ 2, ?_⟩; ring

-- NW–SE (`\`) outward diagonal steps: linear coefficient `b ∈ {8r₀, 8r₀ ± 4} ≡ 0 (mod 4)`.

theorem ulamNorth_NW (x₀ r₀ m : ℤ) :
    ulamNorth (x₀ - m) (r₀ + m) = 4 * m ^ 2 + (8 * r₀) * m + ulamNorth x₀ r₀ := by
  unfold ulamNorth; ring

theorem ulamWest_NW (y₀ r₀ m : ℤ) :
    ulamWest (y₀ + m) (r₀ + m) = 4 * m ^ 2 + (8 * r₀) * m + ulamWest y₀ r₀ := by
  unfold ulamWest; ring

theorem ulamSouth_SE (x₀ r₀ m : ℤ) :
    ulamSouth (x₀ + m) (r₀ + m) = 4 * m ^ 2 + (8 * r₀ + 4) * m + ulamSouth x₀ r₀ := by
  unfold ulamSouth; ring

theorem ulamEast_SE (y₀ r₀ m : ℤ) :
    ulamEast (y₀ - m) (r₀ + m) = 4 * m ^ 2 + (8 * r₀ - 4) * m + ulamEast y₀ r₀ := by
  unfold ulamEast; ring

-- NE–SW (`/`) outward diagonal steps: linear coefficient `b ∈ {8r₀ ± 2} ≡ 2 (mod 4)`.

theorem ulamNorth_NE (x₀ r₀ m : ℤ) :
    ulamNorth (x₀ + m) (r₀ + m) = 4 * m ^ 2 + (8 * r₀ - 2) * m + ulamNorth x₀ r₀ := by
  unfold ulamNorth; ring

theorem ulamEast_NE (y₀ r₀ m : ℤ) :
    ulamEast (y₀ + m) (r₀ + m) = 4 * m ^ 2 + (8 * r₀ - 2) * m + ulamEast y₀ r₀ := by
  unfold ulamEast; ring

theorem ulamWest_SW (y₀ r₀ m : ℤ) :
    ulamWest (y₀ - m) (r₀ + m) = 4 * m ^ 2 + (8 * r₀ + 2) * m + ulamWest y₀ r₀ := by
  unfold ulamWest; ring

theorem ulamSouth_SW (x₀ r₀ m : ℤ) :
    ulamSouth (x₀ - m) (r₀ + m) = 4 * m ^ 2 + (8 * r₀ + 2) * m + ulamSouth x₀ r₀ := by
  unfold ulamSouth; ring

theorem nwse_coeff_mod_four (r₀ : ℤ) :
    (8 * r₀) % 4 = 0 ∧ (8 * r₀ + 4) % 4 = 0 ∧ (8 * r₀ - 4) % 4 = 0 := by
  omega

theorem nesw_coeff_mod_four (r₀ : ℤ) :
    (8 * r₀ - 2) % 4 = 2 ∧ (8 * r₀ + 2) % 4 = 2 := by
  omega

/-! ### 2. Algebraic Coprime Ending Sets and Universal CRT Factorization -/

/-- The Ulam diagonal quadratic `Q(m) = 4m² + bm + c` evaluated in `ZMod n`. -/
def diagQuad {n : ℕ} (b c : ℤ) (m : ZMod n) : ZMod n :=
  4 * m ^ 2 + (b : ZMod n) * m + (c : ZMod n)

/-- The algebraic coprime ending set `ℰ_n^alg(Q) = {Q(m) mod n : gcd(Q(m), n) = 1}`. -/
noncomputable def coprimeEndingSet (n : ℕ) [NeZero n] (b c : ℤ) : Finset (ZMod n) :=
  (Finset.univ.image (diagQuad (n := n) b c)).filter IsUnit

/-- The diagonal ending-count invariant `E_n(Q) = |ℰ_n^alg(Q)|`. -/
noncomputable def endingCount (n : ℕ) [NeZero n] (b c : ℤ) : ℕ :=
  (coprimeEndingSet n b c).card

theorem mem_coprimeEndingSet {n : ℕ} [NeZero n] {b c : ℤ} {y : ZMod n} :
    y ∈ coprimeEndingSet n b c ↔ (∃ x : ZMod n, diagQuad b c x = y) ∧ IsUnit y := by
  simp [coprimeEndingSet]

/-- Any ring homomorphism preserves `diagQuad b c`. -/
lemma map_diagQuad {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (b c : ℤ) (x : R) :
    f (4 * x ^ 2 + (b : R) * x + (c : R)) = 4 * (f x) ^ 2 + (b : S) * (f x) + (c : S) := by
  simp [map_add, map_mul, map_pow, map_intCast, map_ofNat]

/-- **Universal CRT Factorization (Theorem 2.1 for arbitrary coprime moduli)**:
For any coprime `m, n ≥ 1`, `E_{m·n}(Q) = E_m(Q) · E_n(Q)`. -/
theorem endingCount_mul_of_coprime {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (b c : ℤ) :
    endingCount (m * n) b c = endingCount m b c * endingCount n b c := by
  classical
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder h
  have hdiag : ∀ x : ZMod (m * n),
      e (diagQuad b c x) = (diagQuad b c (e x).1, diagQuad b c (e x).2) := by
    intro x
    ext
    · simpa [diagQuad] using
        map_diagQuad ((RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom) b c x
    · simpa [diagQuad] using
        map_diagQuad ((RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom) b c x
  have hmem : ∀ y : ZMod (m * n),
      y ∈ coprimeEndingSet (m * n) b c ↔
        e y ∈ coprimeEndingSet m b c ×ˢ coprimeEndingSet n b c := by
    intro y
    rw [mem_coprimeEndingSet, Finset.mem_product, mem_coprimeEndingSet, mem_coprimeEndingSet]
    have hunit : IsUnit y ↔ IsUnit (e y).1 ∧ IsUnit (e y).2 := by
      have heu : IsUnit y ↔ IsUnit (e y) :=
        ⟨fun hu => hu.map e.toRingHom, fun hu => by simpa using hu.map e.symm.toRingHom⟩
      rw [heu, Prod.isUnit_iff]
    constructor
    · rintro ⟨⟨x, rfl⟩, hy⟩
      have hy' := hunit.mp hy
      rw [hdiag x] at hy' ⊢
      exact ⟨⟨⟨(e x).1, rfl⟩, hy'.1⟩, ⟨⟨(e x).2, rfl⟩, hy'.2⟩⟩
    · rintro ⟨⟨⟨x₁, hx₁⟩, hu₁⟩, ⟨⟨x₂, hx₂⟩, hu₂⟩⟩
      refine ⟨⟨e.symm (x₁, x₂), ?_⟩, hunit.mpr ⟨hu₁, hu₂⟩⟩
      apply e.injective
      rw [hdiag, e.apply_symm_apply, hx₁, hx₂]
  have hcard :
      (coprimeEndingSet (m * n) b c).card =
        ((coprimeEndingSet m b c) ×ˢ (coprimeEndingSet n b c)).card := by
    refine Finset.card_bij (fun y _ => e y) (fun y hy => (hmem y).mp hy)
      (fun y₁ _ y₂ _ h => e.injective h) ?_
    intro p hp
    refine ⟨e.symm p, (hmem (e.symm p)).mpr ?_, e.apply_symm_apply p⟩
    simpa using hp
  simpa [endingCount, Finset.card_product] using hcard

/-! ### 3. The 2-Adic Chiral Switch (`k ∈ {1, 2, 4}`) -/

/-- Computable form of `endingCount` using `Nat.Coprime y.val n` for decidable finite checks. -/
def endingCountComp (n : ℕ) [NeZero n] (b c : ZMod n) : ℕ :=
  ((Finset.univ.image (fun m : ZMod n => 4 * m ^ 2 + b * m + c)).filter
    (fun y => Nat.Coprime y.val n)).card

private lemma endingCount_eq_comp (n : ℕ) [NeZero n] (b c : ℤ) :
    endingCount n b c = endingCountComp n (b : ZMod n) (c : ZMod n) := by
  classical
  simp only [endingCount, coprimeEndingSet, endingCountComp]
  congr 1
  ext y
  simp only [Finset.mem_filter]
  have hfun : diagQuad (n := n) b c = fun m : ZMod n => 4 * m ^ 2 + (b : ZMod n) * m + (c : ZMod n) :=
    rfl
  rw [hfun]
  have hu : IsUnit y ↔ y.val.Coprime n := by
    have := ZMod.isUnit_iff_coprime y.val n
    simpa [ZMod.natCast_zmod_val] using this
  rw [hu]

private lemma intCast_mod_zmod (n : ℕ) (x : ℤ) : ((x % (n : ℤ) : ℤ) : ZMod n) = (x : ZMod n) := by
  rw [ZMod.intCast_eq_intCast_iff]
  exact Int.mod_modEq x n

/-- `k = 1` (e.g. Base 10): Chirality is invisible mod 2 (`E₂ = 1` on both `\` and `/`). -/
theorem endingCount_two (b c : ℤ) (hc : c % 2 = 1) :
    endingCount 2 b c = 1 := by
  rw [endingCount_eq_comp, ← intCast_mod_zmod 2 b, ← intCast_mod_zmod 2 c]
  norm_num only
  rw [hc]
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hb with h | h <;> rw [h] <;> decide

/-- `k = 2` (Bases 12, 20, 60): On NW–SE (`\`) rays (`b ≡ 0 mod 4`), `Q(m) mod 4` is constant
(`E₄ = 1`). -/
theorem endingCount_four_nwse (b c : ℤ) (hb : b % 4 = 0) (hc : c % 2 = 1) :
    endingCount 4 b c = 1 := by
  rw [endingCount_eq_comp, ← intCast_mod_zmod 4 b, ← intCast_mod_zmod 4 c]
  norm_num only
  rw [hb]
  have hc4 : c % 4 = 1 ∨ c % 4 = 3 := by omega
  rcases hc4 with h | h <;> rw [h] <;> decide

/-- `k = 2` (Bases 12, 20, 60): On NE–SW (`/`) rays (`b ≡ 2 mod 4`), `Q(m) mod 4` alternates
between `1` and `3`, doubling every odd-prime spectrum (`E₄ = 2`). -/
theorem endingCount_four_nesw (b c : ℤ) (hb : b % 4 = 2) (hc : c % 2 = 1) :
    endingCount 4 b c = 2 := by
  rw [endingCount_eq_comp, ← intCast_mod_zmod 4 b, ← intCast_mod_zmod 4 c]
  norm_num only
  rw [hb]
  have hc4 : c % 4 = 1 ∨ c % 4 = 3 := by omega
  rcases hc4 with h | h <;> rw [h] <;> decide

/-- `k = 4` (Base 16): On NW–SE (`\`) rays (`b ≡ 0 mod 4`), 100% of odd rays are strictly
dichromatic (`E₁₆ = 2`). -/
theorem endingCount_sixteen_nwse (b c : ℤ) (hb : b % 4 = 0) (hc : c % 2 = 1) :
    endingCount 16 b c = 2 := by
  rw [endingCount_eq_comp, ← intCast_mod_zmod 16 b, ← intCast_mod_zmod 16 c]
  norm_num only
  have hb16 : b % 16 = 0 ∨ b % 16 = 4 ∨ b % 16 = 8 ∨ b % 16 = 12 := by omega
  have hc16 : c % 16 = 1 ∨ c % 16 = 3 ∨ c % 16 = 5 ∨ c % 16 = 7 ∨
      c % 16 = 9 ∨ c % 16 = 11 ∨ c % 16 = 13 ∨ c % 16 = 15 := by omega
  rcases hb16 with h₁ | h₁ | h₁ | h₁ <;>
    rcases hc16 with h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | h₂ <;>
    rw [h₁, h₂] <;> decide

/-- `k = 4` (Base 16): On NE–SW (`/`) rays (`b ≡ 2 mod 4`), 100% of odd rays are strictly
octachromatic (`E₁₆ = 8`), visiting all 8 odd hex digits. -/
theorem endingCount_sixteen_nesw (b c : ℤ) (hb : b % 4 = 2) (hc : c % 2 = 1) :
    endingCount 16 b c = 8 := by
  rw [endingCount_eq_comp, ← intCast_mod_zmod 16 b, ← intCast_mod_zmod 16 c]
  norm_num only
  have hb16 : b % 16 = 2 ∨ b % 16 = 6 ∨ b % 16 = 10 ∨ b % 16 = 14 := by omega
  have hc16 : c % 16 = 1 ∨ c % 16 = 3 ∨ c % 16 = 5 ∨ c % 16 = 7 ∨
      c % 16 = 9 ∨ c % 16 = 11 ∨ c % 16 = 13 ∨ c % 16 = 15 := by omega
  rcases hb16 with h₁ | h₁ | h₁ | h₁ <;>
    rcases hc16 with h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | h₂ <;>
    rw [h₁, h₂] <;> decide

/-! ### 4. Universal Odd-Prime Spectrum & Bateman–Horn Bridge -/

/-- The Bateman–Horn local root count `ω_p(Q) = |{m ∈ ℤ/pℤ : 4m² + bm + c ≡ 0 (mod p)}|`. -/
noncomputable def omegaP (p : ℕ) [NeZero p] (b c : ℤ) : ℕ :=
  (Finset.univ.filter (fun m : ZMod p => diagQuad b c m = 0)).card

/-- For any odd prime `p`, the squaring map on `ZMod p` has image size `(p + 1) / 2`. -/
theorem card_image_sq_zmod_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (Finset.univ.image (fun x : ZMod p => x ^ 2)).card = (p + 1) / 2 := by
  classical
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact hp2 (le_antisymm hle hge)
  -- Partition `ZMod p` by fibers of `x ↦ x ^ 2`:
  -- fiber of `0` has size 1; fiber of every nonzero square has size 2.
  let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  have h0S : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hfiber_zero : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0)).card = 1 := by
    have : Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0) = {0} := by
      ext x; simp
    rw [this, Finset.card_singleton]
  have hfiber_nz : ∀ y ∈ S.erase 0,
      (Finset.univ.filter (fun x : ZMod p => x ^ 2 = y)).card = 2 := by
    intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hy).2
    have ha0 : a ≠ 0 := by rintro rfl; exact hy0 (by simp)
    have hneq : a ≠ -a := by
      intro h
      have h2a : (2 : ZMod p) * a = 0 := by
        calc (2 : ZMod p) * a = a + a := two_mul a
          _ = a + -a := by nth_rw 2 [h]
          _ = 0 := add_neg_cancel a
      rcases mul_eq_zero.mp h2a with h2 | ha
      · exact h2ne h2
      · exact ha0 ha
    have hset : Finset.univ.filter (fun x : ZMod p => x ^ 2 = a ^ 2) = {a, -a} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hset, Finset.card_pair hneq]
  have hsum : (Finset.univ : Finset (ZMod p)).card =
      ∑ y ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = y)).card := by
    have := Finset.card_eq_sum_card_image (fun x : ZMod p => x ^ 2) Finset.univ
    simpa [S] using this
  have hsum' : p = 1 + (S.card - 1) * 2 := by
    rw [Finset.card_univ, ZMod.card, ← Finset.add_sum_erase _ _ h0S, hfiber_zero,
      Finset.sum_congr rfl hfiber_nz, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem h0S] at hsum
    exact hsum
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  show S.card = (p + 1) / 2
  omega

/-- For any odd prime `p`, the image of the diagonal quadratic `Q(m) = 4m² + bm + c` in `ZMod p`
always has exact cardinality `(p + 1) / 2`. -/
theorem card_image_diagQuad_odd_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (b c : ℤ) :
    (Finset.univ.image (diagQuad (n := p) b c)).card = (p + 1) / 2 := by
  classical
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) (Fact.out : p.Prime).two_le)
  have h8ne : (8 : ZMod p) ≠ 0 := by
    have : (8 : ZMod p) = 2 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h2ne
  have h16ne : (16 : ZMod p) ≠ 0 := by
    have : (16 : ZMod p) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2ne
  -- Completing the square: `16 * Q(m) = (8m + b)² - (b² - 16c)`.
  let Δ : ZMod p := (b : ZMod p) ^ 2 - 16 * (c : ZMod p)
  let affine : ZMod p → ZMod p := fun x => (16 : ZMod p)⁻¹ * (x - Δ)
  have haff_inj : Function.Injective affine := by
    intro x y hxy
    have h1 : x - Δ = y - Δ := mul_left_cancel₀ (inv_ne_zero h16ne) hxy
    exact sub_left_inj.mp h1
  let shift : ZMod p → ZMod p := fun m => 8 * m + (b : ZMod p)
  have hshift_surj : Function.Surjective shift := by
    intro y
    refine ⟨(8 : ZMod p)⁻¹ * (y - (b : ZMod p)), ?_⟩
    simp only [shift]
    rw [← mul_assoc, mul_inv_cancel₀ h8ne, one_mul, sub_add_cancel]
  have hcomp : ∀ m : ZMod p, diagQuad b c m = affine ((shift m) ^ 2) := by
    intro m
    simp only [diagQuad, affine, shift, Δ]
    apply mul_left_cancel₀ h16ne
    rw [← mul_assoc, mul_inv_cancel₀ h16ne, one_mul]
    ring
  have himg : Finset.univ.image (diagQuad (n := p) b c) =
      (Finset.univ.image (fun x : ZMod p => x ^ 2)).image affine := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨(shift m) ^ 2, ⟨shift m, rfl⟩, (hcomp m).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨m, rfl⟩ := hshift_surj x
      exact ⟨m, hcomp m⟩
  rw [himg, Finset.card_image_of_injective _ haff_inj, card_image_sq_zmod_prime p hp2]

/-- **Universal Odd-Prime Spectrum & Bateman–Horn Bridge**:
For every odd prime `p` and every diagonal quadratic `Q(m) = 4m² + bm + c`,
`E_p(Q) = (p + 1) / 2` when `ω_p(Q) = 0` (no roots mod `p`), and
`E_p(Q) = (p - 1) / 2` when `ω_p(Q) > 0` (at least one root mod `p`). -/
theorem endingCount_odd_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (b c : ℤ) :
    endingCount p b c = if omegaP p b c = 0 then (p + 1) / 2 else (p - 1) / 2 := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcop : coprimeEndingSet p b c = (Finset.univ.image (diagQuad (n := p) b c)).erase 0 := by
    ext y
    simp only [coprimeEndingSet, Finset.mem_filter, Finset.mem_erase, isUnit_iff_ne_zero]
    tauto
  have h0_iff : (0 : ZMod p) ∈ Finset.univ.image (diagQuad (n := p) b c) ↔ omegaP p b c ≠ 0 := by
    simp [omegaP]
  have himg := card_image_diagQuad_odd_prime p hp2 b c
  rw [endingCount, hcop]
  split_ifs with hω
  · have hnot : (0 : ZMod p) ∉ Finset.univ.image (diagQuad (n := p) b c) := by
      rw [h0_iff]; exact not_not.mpr hω
    rw [Finset.erase_eq_of_notMem hnot, himg]
  · have hmem : (0 : ZMod p) ∈ Finset.univ.image (diagQuad (n := p) b c) := h0_iff.mpr hω
    rw [Finset.card_erase_of_mem hmem, himg]
    have hp_ge : 3 ≤ p := by
      have := (Fact.out : p.Prime).two_le; omega
    omega

/-- For every odd prime `p`, `E_p(Q)` takes only the two values `(p - 1) / 2` or `(p + 1) / 2`. -/
theorem endingCount_odd_prime_mem (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (b c : ℤ) :
    endingCount p b c = (p - 1) / 2 ∨ endingCount p b c = (p + 1) / 2 := by
  rw [endingCount_odd_prime p hp2 b c]
  split_ifs <;> simp

/-- **Universal Hard Ceiling Theorem**: For every prime `p ≥ 5`, no Ulam diagonal quadratic can
ever realize all `φ(p) = p - 1` coprime residue classes modulo `p`:
`E_p(Q) ≤ (p + 1) / 2 < p - 1 = φ(p)`. -/
theorem endingCount_odd_prime_lt_totient (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (b c : ℤ) :
    endingCount p b c ≤ (p + 1) / 2 ∧ endingCount p b c < Nat.totient p := by
  have hp2 : p ≠ 2 := by omega
  have htot : Nat.totient p = p - 1 := Nat.totient_prime (Fact.out : p.Prime)
  rcases endingCount_odd_prime_mem p hp2 b c with h | h <;> rw [h, htot] <;> omega

/-- General composite ceiling: any radix `B = m * p` with `p ≥ 5` prime and `m.Coprime p` has a
strict algebraic ceiling `E_B(Q) ≤ φ(m) * ((p + 1) / 2) < φ(B)`. -/
theorem endingCount_strict_ceiling_of_prime_factor {m p : ℕ} [NeZero m] [Fact p.Prime]
    (hp5 : 5 ≤ p) (hcop : m.Coprime p) (b c : ℤ) :
    endingCount (m * p) b c < Nat.totient (m * p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [endingCount_mul_of_coprime hcop, Nat.totient_mul hcop]
  have hm_le : endingCount m b c ≤ Nat.totient m := by
    calc endingCount m b c
        ≤ (Finset.univ.filter (fun y : ZMod m => IsUnit y)).card := by
          apply Finset.card_le_card
          intro y hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (mem_coprimeEndingSet.mp hy).2⟩
      _ = Fintype.card (ZMod m)ˣ := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun y hy => (Finset.mem_filter.mp hy).2.unit)
            (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ h => by simpa using congrArg Units.val h) ?_
          intro u _
          exact ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by ext; rfl⟩
      _ = Nat.totient m := ZMod.card_units_eq_totient m
  have hp_lt : endingCount p b c < Nat.totient p :=
    (endingCount_odd_prime_lt_totient p hp5 b c).2
  have hm_pos : 0 < Nat.totient m := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  calc endingCount m b c * endingCount p b c
      ≤ Nat.totient m * endingCount p b c := Nat.mul_le_mul_right _ hm_le
    _ < Nat.totient m * Nat.totient p := Nat.mul_lt_mul_of_pos_left hp_lt hm_pos

/-! ### 5. Instant Corollaries: Complete Five-Radix Classification (`B ∈ {10, 12, 16, 20, 60}`) -/

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem endingCount_three_mem (b c : ℤ) : endingCount 3 b c = 1 ∨ endingCount 3 b c = 2 := by
  simpa using endingCount_odd_prime_mem 3 (by decide) b c

theorem endingCount_five_mem (b c : ℤ) : endingCount 5 b c = 2 ∨ endingCount 5 b c = 3 := by
  simpa using endingCount_odd_prime_mem 5 (by decide) b c

/-- **Base 10 (`2 · 5`)**: Symmetric `{2, 3}` on both `\` and `/` (zero monochromatic rays). -/
theorem base10_spectrum (b c : ℤ) (hc : c % 2 = 1) :
    endingCount 10 b c = 2 ∨ endingCount 10 b c = 3 := by
  have h10 : endingCount 10 b c = endingCount 2 b c * endingCount 5 b c :=
    endingCount_mul_of_coprime (m := 2) (n := 5) (by decide) b c
  rw [h10, endingCount_two b c hc, one_mul]
  exact endingCount_five_mem b c

/-- **Base 12 (`4 · 3`)**: `{1, 2}` on `\` vs `{2, 4}` on `/` (count `3` forbidden!). -/
theorem base12_spectrum_nwse (b c : ℤ) (hb : b % 4 = 0) (hc : c % 2 = 1) :
    endingCount 12 b c = 1 ∨ endingCount 12 b c = 2 := by
  have h12 : endingCount 12 b c = endingCount 4 b c * endingCount 3 b c :=
    endingCount_mul_of_coprime (m := 4) (n := 3) (by decide) b c
  rw [h12, endingCount_four_nwse b c hb hc, one_mul]
  exact endingCount_three_mem b c

theorem base12_spectrum_nesw (b c : ℤ) (hb : b % 4 = 2) (hc : c % 2 = 1) :
    endingCount 12 b c = 2 ∨ endingCount 12 b c = 4 := by
  have h12 : endingCount 12 b c = endingCount 4 b c * endingCount 3 b c :=
    endingCount_mul_of_coprime (m := 4) (n := 3) (by decide) b c
  rw [h12, endingCount_four_nesw b c hb hc]
  rcases endingCount_three_mem b c with h | h <;> rw [h] <;> simp

/-- **Base 20 (`4 · 5`)**: Completely disjoint spectra `{2, 3}` on `\` vs `{4, 6}` on `/`. -/
theorem base20_spectrum_nwse (b c : ℤ) (hb : b % 4 = 0) (hc : c % 2 = 1) :
    endingCount 20 b c = 2 ∨ endingCount 20 b c = 3 := by
  have h20 : endingCount 20 b c = endingCount 4 b c * endingCount 5 b c :=
    endingCount_mul_of_coprime (m := 4) (n := 5) (by decide) b c
  rw [h20, endingCount_four_nwse b c hb hc, one_mul]
  exact endingCount_five_mem b c

theorem base20_spectrum_nesw (b c : ℤ) (hb : b % 4 = 2) (hc : c % 2 = 1) :
    endingCount 20 b c = 4 ∨ endingCount 20 b c = 6 := by
  have h20 : endingCount 20 b c = endingCount 4 b c * endingCount 5 b c :=
    endingCount_mul_of_coprime (m := 4) (n := 5) (by decide) b c
  rw [h20, endingCount_four_nesw b c hb hc]
  rcases endingCount_five_mem b c with h | h <;> rw [h] <;> simp

/-- **Base 60 (`12 · 5 = 4 · 3 · 5`)**: Tensor product `{2, 3, 4, 6}` on `\` vs
`{4, 6, 8, 12}` on `/`, with hard algebraic ceiling `12 < 16 = φ(60)`. -/
theorem base60_spectrum_nwse (b c : ℤ) (hb : b % 4 = 0) (hc : c % 2 = 1) :
    endingCount 60 b c ∈ ({2, 3, 4, 6} : Finset ℕ) := by
  have h60 : endingCount 60 b c = endingCount 12 b c * endingCount 5 b c :=
    endingCount_mul_of_coprime (m := 12) (n := 5) (by decide) b c
  rw [h60]
  rcases base12_spectrum_nwse b c hb hc with h1 | h1 <;>
    rcases endingCount_five_mem b c with h2 | h2 <;>
    rw [h1, h2] <;> decide

theorem base60_spectrum_nesw (b c : ℤ) (hb : b % 4 = 2) (hc : c % 2 = 1) :
    endingCount 60 b c ∈ ({4, 6, 8, 12} : Finset ℕ) := by
  have h60 : endingCount 60 b c = endingCount 12 b c * endingCount 5 b c :=
    endingCount_mul_of_coprime (m := 12) (n := 5) (by decide) b c
  rw [h60]
  rcases base12_spectrum_nesw b c hb hc with h1 | h1 <;>
    rcases endingCount_five_mem b c with h2 | h2 <;>
    rw [h1, h2] <;> decide

theorem base60_hard_ceiling (b c : ℤ) (hb : b % 2 = 0) (hc : c % 2 = 1) :
    endingCount 60 b c ≤ 12 := by
  have hb4 : b % 4 = 0 ∨ b % 4 = 2 := by omega
  rcases hb4 with h | h
  · have hm := base60_spectrum_nwse b c h hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  · have hm := base60_spectrum_nesw b c h hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega

end MatSol.ChiralCRT
