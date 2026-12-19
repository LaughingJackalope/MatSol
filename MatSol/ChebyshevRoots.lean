import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import MatSol.ChiralCRT

/-!
# Universal Chebyshev Root-Multiplicity Formula & Positional Shell-Lock Dichotomy

This module generalizes Section 3 of *Multi-Radix Arithmetic Resonance, Chiral Diagonal
Factorization, and Cyclotomic Sub-Spiral Invariants on the Ulam Spiral* (Gauntt, 2026)
to **arbitrary radices `B`**.

## Main results

1. **Uniformity on Squares (`sqRootCount_eq_of_isSquare`, `card_unitSquares_mul_sqRootCount`)**:
   Every quadratic residue `a ∈ (ℤ/Bℤ)ˣ` absorbs the exact same number of square roots
   `R_B(a) = R_B(1)` (while non-residues absorb `0`), and
   `|(ℤ/Bℤ)ˣ²| · R_B(1) = φ(B)`.
2. **CRT Multiplicativity (`sqRootCount_one_mul_of_coprime`)**:
   For coprime `m, n ≥ 1`, `R_{m·n}(1) = R_m(1) · R_n(1)`.
3. **Exact Prime-Power 2-Torsion Formula (`sqRootCount_one_odd_prime_pow`,
   `sqRootCount_one_two_pow`)**:
   - For every odd prime `p` and `e ≥ 1`: `R_{p^e}(1) = 2`.
   - For powers of `2`: `R_1(1) = 1`, `R_2(1) = 1`, `R_4(1) = 2`, and `R_{2^k}(1) = 4` for all `k ≥ 3`.
4. **Corollaries**: Instant recovery of Base 12 (`4` roots on `1` QR), Base 16/20 (`4` roots on
   `2` QRs), Base 60 (`8` roots on `2` QRs out of `16`), plus new high-concentration radices
   such as **Base 120** (`16` roots on just `2` QRs out of `32`) and **Base 240** (`16` roots on
   `4` QRs out of `64`).
5. **Universal Positional Shell-Lock Dichotomy (`nwShellLock_of_four_mul_sq`,
   `nwShellLock_iff_even_of_not_isSquare`)**:
   - If `B = 4m²` (`B ∈ {4, 16, 36, 64, 100, 256, ...}`), **every** power `B^L` (`L ≥ 1`)
     locks to the NW corner ray `(-r + 1, r)`.
   - If `4 ∣ B` and `B / 4` is non-square (`B ∈ {12, 20, 60, ...}`), `B^L` (`L ≥ 1`) locks to
     `(-r + 1, r)` **if and only if `L` is even**.
-/

namespace MatSol.ChebyshevRoots

/-! ### 1. Square-Root Multiplicity `R_B(a)` in `(ℤ/Bℤ)ˣ` -/

/-- Number of square roots of `a` in the unit group `(ℤ/Bℤ)ˣ`:
`R_B(a) = |{u ∈ (ℤ/Bℤ)ˣ : u² = a}|`. -/
def sqRootCount (B : ℕ) [NeZero B] (a : (ZMod B)ˣ) : ℕ :=
  (Finset.univ.filter (fun u : (ZMod B)ˣ => u ^ 2 = a)).card

/-- The set of quadratic residues `(ℤ/Bℤ)ˣ²` in the unit group. -/
def unitSquares (B : ℕ) [NeZero B] : Finset (ZMod B)ˣ :=
  Finset.univ.image (fun u : (ZMod B)ˣ => u ^ 2)

/-- Non-squares have `R_B(a) = 0`. -/
theorem sqRootCount_eq_zero_of_not_isSquare {B : ℕ} [NeZero B] {a : (ZMod B)ˣ}
    (ha : ¬ IsSquare a) : sqRootCount B a = 0 := by
  classical
  rw [sqRootCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ hu
  exact ha ⟨u, by rw [← sq, hu]⟩

/-- Every square `a ∈ (ℤ/Bℤ)ˣ²` has the exact same root multiplicity `R_B(a) = R_B(1)`. -/
theorem sqRootCount_eq_of_isSquare {B : ℕ} [NeZero B] {a : (ZMod B)ˣ}
    (ha : IsSquare a) : sqRootCount B a = sqRootCount B 1 := by
  classical
  obtain ⟨u₀, hu₀⟩ := ha
  have hu₀_sq : u₀ ^ 2 = a := by rw [sq, hu₀]
  unfold sqRootCount
  refine Finset.card_bij (fun u _ => u * u₀⁻¹) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mul_pow, hu.2, inv_pow, hu₀_sq, mul_inv_cancel]
  · intro u₁ _ u₂ _ h
    exact mul_right_cancel h
  · intro v hv
    rw [Finset.mem_filter] at hv
    refine ⟨v * u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [mul_pow, hv.2, one_mul, hu₀_sq]
    · simp

/-- Orbit-stabilizer identity: `|(ℤ/Bℤ)ˣ²| · R_B(1) = φ(B)`. -/
theorem card_unitSquares_mul_sqRootCount (B : ℕ) [NeZero B] :
    (unitSquares B).card * sqRootCount B 1 = Nat.totient B := by
  classical
  have hsum : (Finset.univ : Finset (ZMod B)ˣ).card =
      ∑ a ∈ unitSquares B, sqRootCount B a := by
    have := Finset.card_eq_sum_card_image (fun u : (ZMod B)ˣ => u ^ 2) Finset.univ
    simpa [unitSquares, sqRootCount] using this
  have hconst : ∀ a ∈ unitSquares B, sqRootCount B a = sqRootCount B 1 := by
    intro a ha
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
    exact sqRootCount_eq_of_isSquare ⟨u, sq u⟩
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, ZMod.card_units_eq_totient] at hsum
  exact hsum.symm

/-- **CRT Multiplicativity of 2-Torsion Units**:
For any coprime `m, n ≥ 1`, `R_{m·n}(1) = R_m(1) · R_n(1)`. -/
theorem sqRootCount_one_mul_of_coprime {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) :
    sqRootCount (m * n) 1 = sqRootCount m 1 * sqRootCount n 1 := by
  classical
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let e : (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
  have hmem : ∀ u : (ZMod (m * n))ˣ,
      u ^ 2 = 1 ↔ (e u).1 ^ 2 = 1 ∧ (e u).2 ^ 2 = 1 := by
    intro u
    constructor
    · intro hu
      have he : (e u) ^ 2 = 1 := by rw [← map_pow, hu, map_one]
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    · rintro ⟨h1, h2⟩
      apply e.injective
      rw [map_pow, map_one]
      exact Prod.ext h1 h2
  unfold sqRootCount
  have hcard :
      (Finset.univ.filter (fun u : (ZMod (m * n))ˣ => u ^ 2 = 1)).card =
        ((Finset.univ.filter (fun u : (ZMod m)ˣ => u ^ 2 = 1)) ×ˢ
         (Finset.univ.filter (fun v : (ZMod n)ˣ => v ^ 2 = 1))).card := by
    refine Finset.card_bij (fun u _ => e u) ?_ (fun u₁ _ u₂ _ hu => e.injective hu) ?_
    · intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      have h' := (hmem u).mp hu.2
      exact ⟨⟨Finset.mem_univ _, h'.1⟩, ⟨Finset.mem_univ _, h'.2⟩⟩
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      rw [hmem, e.apply_symm_apply]
      exact ⟨hp.1.2, hp.2.2⟩
  simpa [Finset.card_product] using hcard

/-! ### 2. Exact Prime-Power 2-Torsion Formulas -/

/-- For every odd prime `p` and exponent `e ≥ 1`, `u² = 1` in `(ℤ/p^eℤ)ˣ` has exact solutions
`{1, -1}`, so `R_{p^e}(1) = 2`. -/
theorem sqRootCount_one_odd_prime_pow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (e : ℕ) (he : 1 ≤ e) :
    sqRootCount (p ^ e) 1 = 2 := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hpe_ge3 : 3 ≤ p ^ e := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have h1_ne_neg1 : (1 : (ZMod (p ^ e))ˣ) ≠ -1 := by
    intro h
    have hv : (1 : ZMod (p ^ e)) = -1 := congrArg Units.val h
    have h2 : (2 : ZMod (p ^ e)) = 0 := by
      calc (2 : ZMod (p ^ e)) = 1 + 1 := by norm_num
        _ = 1 + -1 := by nth_rw 2 [hv]
        _ = 0 := add_neg_cancel 1
    have hdvd : p ^ e ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ e)).mp (by simpa using h2)
    have hle : p ^ e ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hset : Finset.univ.filter (fun u : (ZMod (p ^ e))ˣ => u ^ 2 = 1) = {1, -1} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hu
      have hval : (u.val : ZMod (p ^ e)) ^ 2 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu
      have hmul : (u.val - 1) * (u.val + 1) = 0 := by
        calc (u.val - 1) * (u.val + 1) = u.val ^ 2 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hval
      -- Lift to `ℤ`: `p^e ∣ (a - 1) * (a + 1)` with `a = u.val.val`.
      let a : ℤ := (u.val.val : ℤ)
      have ha_cast : (a : ZMod (p ^ e)) = u.val := by simp [a]
      have hprod0 : (((a - 1) * (a + 1) : ℤ) : ZMod (p ^ e)) = 0 := by
        simpa [ha_cast] using hmul
      have hdvd : ((p ^ e : ℕ) : ℤ) ∣ (a - 1) * (a + 1) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hprod0
      -- `p` cannot divide both `a - 1` and `a + 1` because their difference is `2`.
      have hcop : IsCoprime ((p : ℤ) ^ e) (a - 1) ∨ IsCoprime ((p : ℤ) ^ e) (a + 1) := by
        by_cases h1 : (p : ℤ) ∣ (a - 1)
        · right
          have h2 : ¬ ((p : ℤ) ∣ (a + 1)) := by
            intro h2
            have hdiff : (p : ℤ) ∣ ((a + 1) - (a - 1)) := dvd_sub h2 h1
            have hp_dvd2 : (p : ℤ) ∣ 2 := by simpa using hdiff
            have hp_nat : p ∣ 2 := Int.ofNat_dvd.mp hp_dvd2
            exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) hp_nat) hp.two_le)
          have hcop_p : IsCoprime (p : ℤ) (a + 1) :=
            (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr h2
          exact hcop_p.pow_left
        · left
          have hcop_p : IsCoprime (p : ℤ) (a - 1) :=
            (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr h1
          exact hcop_p.pow_left
      rw [Nat.cast_pow] at hdvd
      rcases hcop with hc | hc
      · right
        have hdvd2 : ((p ^ e : ℕ) : ℤ) ∣ (a + 1) := by
          rw [Nat.cast_pow]; exact hc.dvd_of_dvd_mul_left hdvd
        have hzero : ((a + 1 : ℤ) : ZMod (p ^ e)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd2
        ext
        simp only [Units.val_neg, Units.val_one]
        have : u.val + 1 = 0 := by simpa [ha_cast] using hzero
        exact eq_neg_of_add_eq_zero_left this
      · left
        have hdvd1 : ((p ^ e : ℕ) : ℤ) ∣ (a - 1) := by
          rw [Nat.cast_pow]; exact hc.dvd_of_dvd_mul_right hdvd
        have hzero : ((a - 1 : ℤ) : ZMod (p ^ e)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd1
        ext
        simp only [Units.val_one]
        have : u.val - 1 = 0 := by simpa [ha_cast] using hzero
        exact sub_eq_zero.mp this
    · rintro (rfl | rfl) <;> simp
  rw [sqRootCount, hset, Finset.card_pair h1_ne_neg1]

/-- Small powers of `2`: `R_1(1) = 1`, `R_2(1) = 1`, `R_4(1) = 2`. -/
theorem sqRootCount_one_one : sqRootCount 1 1 = 1 := by decide
theorem sqRootCount_one_two : sqRootCount 2 1 = 1 := by decide
theorem sqRootCount_one_four : sqRootCount 4 1 = 2 := by decide

/-- For every `k ≥ 3`, `u² = 1` in `(ℤ/2^kℤ)ˣ` has exact solutions `{±1, 2^{k-1} ± 1}`,
so `R_{2^k}(1) = 4`. -/
theorem sqRootCount_one_two_pow (k : ℕ) (hk : 3 ≤ k) :
    sqRootCount (2 ^ k) 1 = 4 := by
  classical
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  let h : ℕ := 2 ^ (k - 1)
  have h2h : 2 * h = 2 ^ k := by
    have : k = (k - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ, mul_comm]
  have hh_ge4 : 4 ≤ h := by
    have : 2 ≤ k - 1 := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) this
  have hsq_half : (h : ZMod (2 ^ k)) ^ 2 = 0 := by
    have hdvd : 2 ^ k ∣ h ^ 2 := by
      have : h ^ 2 = 2 ^ (2 * (k - 1)) := by rw [← pow_mul]; ring_nf
      rw [this]
      exact Nat.pow_dvd_pow 2 (by omega)
    simpa [Nat.cast_pow] using (ZMod.natCast_eq_zero_iff (h ^ 2) (2 ^ k)).mpr hdvd
  have h2h_zero : (2 : ZMod (2 ^ k)) * (h : ZMod (2 ^ k)) = 0 := by
    have : ((2 * h : ℕ) : ZMod (2 ^ k)) = 0 := by
      rw [h2h, ZMod.natCast_self]
    simpa [Nat.cast_mul] using this
  -- Define the 4 roots explicitly as units via their self-inverse property `x² = 1`.
  have hx1 : (1 : ZMod (2 ^ k)) ^ 2 = 1 := by ring
  have hx2 : (-1 : ZMod (2 ^ k)) ^ 2 = 1 := by ring
  have hx3 : ((h : ZMod (2 ^ k)) + 1) ^ 2 = 1 := by
    calc ((h : ZMod (2 ^ k)) + 1) ^ 2
        = (h : ZMod (2 ^ k)) ^ 2 + 2 * (h : ZMod (2 ^ k)) + 1 := by ring
      _ = 0 + 0 + 1 := by rw [hsq_half, h2h_zero]
      _ = 1 := by ring
  have hx4 : ((h : ZMod (2 ^ k)) - 1) ^ 2 = 1 := by
    calc ((h : ZMod (2 ^ k)) - 1) ^ 2
        = (h : ZMod (2 ^ k)) ^ 2 - 2 * (h : ZMod (2 ^ k)) + 1 := by ring
      _ = 0 - 0 + 1 := by rw [hsq_half, h2h_zero]
      _ = 1 := by ring
  let u1 : (ZMod (2 ^ k))ˣ := Units.mk 1 1 (by simp) (by simp)
  let u2 : (ZMod (2 ^ k))ˣ := Units.mk (-1) (-1) (by simp) (by simp)
  let u3 : (ZMod (2 ^ k))ˣ :=
    Units.mk ((h : ZMod (2 ^ k)) + 1) ((h : ZMod (2 ^ k)) + 1)
      (by simpa [sq] using hx3) (by simpa [sq] using hx3)
  let u4 : (ZMod (2 ^ k))ˣ :=
    Units.mk ((h : ZMod (2 ^ k)) - 1) ((h : ZMod (2 ^ k)) - 1)
      (by simpa [sq] using hx4) (by simpa [sq] using hx4)
  -- Show the filter set equals `{u1, u2, u3, u4}`.
  have hset : Finset.univ.filter (fun u : (ZMod (2 ^ k))ˣ => u ^ 2 = 1) = {u1, u2, u3, u4} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hu
      have hval : (u.val : ZMod (2 ^ k)) ^ 2 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu
      let a : ℕ := u.val.val
      have ha_lt : a < 2 ^ k := u.val.val_lt
      have ha_cast : (a : ZMod (2 ^ k)) = u.val := by simp [a]
      -- `2^k ∣ a^2 - 1 = (a - 1) * (a + 1)` in `ℤ`.
      have hprod0 : ((((a : ℤ) - 1) * ((a : ℤ) + 1) : ℤ) : ZMod (2 ^ k)) = 0 := by
        have : (u.val - 1) * (u.val + 1) = 0 := by
          calc (u.val - 1) * (u.val + 1) = u.val ^ 2 - 1 := by ring
            _ = 0 := sub_eq_zero.mpr hval
        simpa [ha_cast] using this
      have hdvd : ((2 ^ k : ℕ) : ℤ) ∣ ((a : ℤ) - 1) * ((a : ℤ) + 1) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hprod0
      -- `a` must be odd (otherwise `(a-1)(a+1)` is odd, contradicting `2^k ∣ ...`).
      have ha_odd : a % 2 = 1 := by
        by_contra hne
        have heven : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
        have h2dvd : (2 : ℤ) ∣ ((a : ℤ) - 1) * ((a : ℤ) + 1) :=
          dvd_trans (by
            have : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
            exact Int.ofNat_dvd.mpr this) hdvd
        obtain ⟨t, ht⟩ := heven
        obtain ⟨q, hq⟩ := h2dvd
        have h1 : ((a : ℤ) - 1) * ((a : ℤ) + 1) = 4 * (t : ℤ) ^ 2 - 1 := by
          rw [ht]; push_cast; ring
        have h2 : (2 : ℤ) * (2 * (t : ℤ) ^ 2 - q) = 1 := by linarith
        omega
      -- One of `a - 1`, `a + 1` is `2 mod 4`, so `h = 2^(k-1)` divides the other!
      have hdiv_or : (h : ℤ) ∣ ((a : ℤ) - 1) ∨ (h : ℤ) ∣ ((a : ℤ) + 1) := by
        have hmod4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
        rcases hmod4 with h1 | h3
        · -- `a + 1 = 2 * odd`, so `2^(k-1) ∣ a - 1`.
          left
          have hodd : ¬ (2 : ℤ) ∣ (((a : ℤ) + 1) / 2) := by omega
          have hcop : IsCoprime ((2 : ℤ) ^ (k - 1)) (((a : ℤ) + 1) / 2) :=
            ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp Nat.prime_two)).mpr hodd).pow_left
          have hdvd' : (2 : ℤ) ^ (k - 1) ∣ ((a : ℤ) - 1) * (((a : ℤ) + 1) / 2) := by
            have h2div : (a : ℤ) + 1 = 2 * (((a : ℤ) + 1) / 2) := by omega
            have hrewrite : ((a : ℤ) - 1) * ((a : ℤ) + 1) =
                2 * (((a : ℤ) - 1) * (((a : ℤ) + 1) / 2)) := by
              calc ((a : ℤ) - 1) * ((a : ℤ) + 1)
                  = ((a : ℤ) - 1) * (2 * (((a : ℤ) + 1) / 2)) := by rw [← h2div]
                _ = 2 * (((a : ℤ) - 1) * (((a : ℤ) + 1) / 2)) := by ring
            have h2k : ((2 ^ k : ℕ) : ℤ) = 2 * (2 : ℤ) ^ (k - 1) := by
              rw [← h2h, Nat.cast_mul]; simp [h]
            rw [h2k, hrewrite] at hdvd
            exact (Int.mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd
          have : (2 : ℤ) ^ (k - 1) ∣ ((a : ℤ) - 1) := hcop.dvd_of_dvd_mul_right hdvd'
          simpa [h] using this
        · -- `a - 1 = 2 * odd`, so `2^(k-1) ∣ a + 1`.
          right
          have hodd : ¬ (2 : ℤ) ∣ (((a : ℤ) - 1) / 2) := by omega
          have hcop : IsCoprime ((2 : ℤ) ^ (k - 1)) (((a : ℤ) - 1) / 2) :=
            ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp Nat.prime_two)).mpr hodd).pow_left
          have hdvd' : (2 : ℤ) ^ (k - 1) ∣ (((a : ℤ) - 1) / 2) * ((a : ℤ) + 1) := by
            have h2div : (a : ℤ) - 1 = 2 * (((a : ℤ) - 1) / 2) := by omega
            have hrewrite : ((a : ℤ) - 1) * ((a : ℤ) + 1) =
                2 * ((((a : ℤ) - 1) / 2) * ((a : ℤ) + 1)) := by
              calc ((a : ℤ) - 1) * ((a : ℤ) + 1)
                  = (2 * (((a : ℤ) - 1) / 2)) * ((a : ℤ) + 1) := by rw [← h2div]
                _ = 2 * ((((a : ℤ) - 1) / 2) * ((a : ℤ) + 1)) := by ring
            have h2k : ((2 ^ k : ℕ) : ℤ) = 2 * (2 : ℤ) ^ (k - 1) := by
              rw [← h2h, Nat.cast_mul]; simp [h]
            rw [h2k, hrewrite] at hdvd
            exact (Int.mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd
          have : (2 : ℤ) ^ (k - 1) ∣ ((a : ℤ) + 1) := hcop.dvd_of_dvd_mul_left hdvd'
          simpa [h] using this
      -- Since `0 ≤ a < 2h`, `h ∣ a - 1` gives `a ∈ {1, h + 1}` and `h ∣ a + 1` gives `a ∈ {h - 1, 2h - 1}`.
      have ha_lt_2h : (a : ℤ) < 2 * (h : ℤ) := by omega
      have hh_ge4' : (4 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh_ge4
      rcases hdiv_or with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hq0 : 0 ≤ q := by nlinarith
        have hq1 : q ≤ 1 := by nlinarith
        have hq01 : q = 0 ∨ q = 1 := by omega
        rcases hq01 with rfl | rfl
        · left; ext; rw [← ha_cast]; have : a = 1 := by omega
          simp [u1, this]
        · right; right; left; ext; rw [← ha_cast]; have : a = h + 1 := by omega
          simp [u3, this]
      · have hq1 : 1 ≤ q := by nlinarith
        have hq2 : q ≤ 2 := by nlinarith
        have hq12 : q = 1 ∨ q = 2 := by omega
        rcases hq12 with rfl | rfl
        · right; right; right; ext; rw [← ha_cast]
          have ha1 : a + 1 = h := by omega
          have hcast : ((a + 1 : ℕ) : ZMod (2 ^ k)) = (h : ZMod (2 ^ k)) := by rw [ha1]
          have : (a : ZMod (2 ^ k)) + 1 = (h : ZMod (2 ^ k)) := by simpa using hcast
          have : (a : ZMod (2 ^ k)) = (h : ZMod (2 ^ k)) - 1 := eq_sub_of_add_eq this
          simpa [u4] using this
        · right; left; ext; rw [← ha_cast]
          have ha1 : a + 1 = 2 ^ k := by omega
          have : (a : ZMod (2 ^ k)) + 1 = 0 := by
            have : ((a + 1 : ℕ) : ZMod (2 ^ k)) = 0 := by rw [ha1, ZMod.natCast_self]
            simpa using this
          simpa [u2] using eq_neg_of_add_eq_zero_left this
    · rintro (rfl | rfl | rfl | rfl)
      · ext; simp [u1]
      · ext; simp [u2]
      · ext; simpa [u3, sq] using hx3
      · ext; simpa [u4, sq] using hx4
  -- Show the 4 roots `{u1, u2, u3, u4}` are pairwise distinct (using `h ≥ 4`).
  have hcast_ne : ∀ x y : ℕ, x < 2 ^ k → y < 2 ^ k → x ≠ y →
      (x : ZMod (2 ^ k)) ≠ (y : ZMod (2 ^ k)) := by
    intro x y hx hy hxy hEq
    have hval := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hval
    exact hxy hval
  have hneg1 : (-1 : ZMod (2 ^ k)) = ((2 ^ k - 1 : ℕ) : ZMod (2 ^ k)) := by
    apply eq_of_sub_eq_zero
    have : ((2 ^ k - 1 : ℕ) : ZMod (2 ^ k)) + 1 = 0 := by
      have h1 : (2 ^ k - 1) + 1 = 2 ^ k := by omega
      have h2 : (((2 ^ k - 1) + 1 : ℕ) : ZMod (2 ^ k)) = 0 := by rw [h1, ZMod.natCast_self]
      push_cast at h2
      exact h2
    linear_combination -this
  have hsub1 : (h : ZMod (2 ^ k)) - 1 = ((h - 1 : ℕ) : ZMod (2 ^ k)) := by
    have h1 : (h - 1) + 1 = h := by omega
    have hcast : (((h - 1) + 1 : ℕ) : ZMod (2 ^ k)) = (h : ZMod (2 ^ k)) := by rw [h1]
    have : ((h - 1 : ℕ) : ZMod (2 ^ k)) + 1 = (h : ZMod (2 ^ k)) := by simpa using hcast
    exact (eq_sub_of_add_eq this).symm
  have hadd1 : (h : ZMod (2 ^ k)) + 1 = ((h + 1 : ℕ) : ZMod (2 ^ k)) := by simp
  have h12 : u1 ≠ u2 := by
    intro heq; have hv := congrArg Units.val heq
    simp only [u1, u2, hneg1] at hv
    exact hcast_ne 1 (2 ^ k - 1) (by omega) (by omega) (by omega) (by simpa using hv)
  have h13 : u1 ≠ u3 := by
    intro heq; have hv := congrArg Units.val heq
    simp only [u1, u3, hadd1] at hv
    exact hcast_ne 1 (h + 1) (by omega) (by omega) (by omega) (by simpa using hv)
  have h14 : u1 ≠ u4 := by
    intro heq; have hv := congrArg Units.val heq
    simp only [u1, u4, hsub1] at hv
    exact hcast_ne 1 (h - 1) (by omega) (by omega) (by omega) (by simpa using hv)
  have h23 : u2 ≠ u3 := by
    intro heq; have hv := congrArg Units.val heq
    simp only [u2, u3, hneg1, hadd1] at hv
    exact hcast_ne (2 ^ k - 1) (h + 1) (by omega) (by omega) (by omega) hv
  have h24 : u2 ≠ u4 := by
    intro heq; have hv := congrArg Units.val heq
    simp only [u2, u4, hneg1, hsub1] at hv
    exact hcast_ne (2 ^ k - 1) (h - 1) (by omega) (by omega) (by omega) hv
  have h34 : u3 ≠ u4 := by
    intro heq; have hv := congrArg Units.val heq
    simp only [u3, u4, hadd1, hsub1] at hv
    exact hcast_ne (h + 1) (h - 1) (by omega) (by omega) (by omega) hv
  rw [sqRootCount, hset]
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]),
      Finset.card_singleton]

/-! ### 3. Corollaries: Bases 12, 16, 20, 60, and High-Concentration Bases 120 & 240 -/

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem sqRootCount_one_base12 : sqRootCount 12 1 = 4 := by
  have h : sqRootCount 12 1 = sqRootCount 4 1 * sqRootCount 3 1 :=
    sqRootCount_one_mul_of_coprime (m := 4) (n := 3) (by decide)
  have h3 : sqRootCount 3 1 = 2 := by simpa using sqRootCount_one_odd_prime_pow 3 (by decide) 1 le_rfl
  rw [h, sqRootCount_one_four, h3]

theorem sqRootCount_one_base16 : sqRootCount 16 1 = 4 := by
  simpa using sqRootCount_one_two_pow 4 (by decide)

theorem sqRootCount_one_base20 : sqRootCount 20 1 = 4 := by
  have h : sqRootCount 20 1 = sqRootCount 4 1 * sqRootCount 5 1 :=
    sqRootCount_one_mul_of_coprime (m := 4) (n := 5) (by decide)
  have h5 : sqRootCount 5 1 = 2 := by simpa using sqRootCount_one_odd_prime_pow 5 (by decide) 1 le_rfl
  rw [h, sqRootCount_one_four, h5]

/-- **Base 60 (`4 · 3 · 5`)**: `8` square roots per QR, leaving only `2` QRs out of `16` prime
endings (`{01, 49}`). -/
theorem sqRootCount_one_base60 : sqRootCount 60 1 = 8 := by
  have h : sqRootCount 60 1 = sqRootCount 12 1 * sqRootCount 5 1 :=
    sqRootCount_one_mul_of_coprime (m := 12) (n := 5) (by decide)
  have h5 : sqRootCount 5 1 = 2 := by simpa using sqRootCount_one_odd_prime_pow 5 (by decide) 1 le_rfl
  rw [h, sqRootCount_one_base12, h5]

theorem card_unitSquares_base60 : (unitSquares 60).card = 2 := by
  have h := card_unitSquares_mul_sqRootCount 60
  rw [sqRootCount_one_base60, show Nat.totient 60 = 16 by decide] at h
  omega

/-- **New Prediction — Base 120 (`8 · 3 · 5`)**: `16` square roots piled onto **just 2** QRs
out of `32` prime endings (`{01, 49}`)! -/
theorem sqRootCount_one_base120 : sqRootCount 120 1 = 16 := by
  have h1 : sqRootCount 120 1 = sqRootCount 8 1 * sqRootCount 15 1 :=
    sqRootCount_one_mul_of_coprime (m := 8) (n := 15) (by decide)
  have h2 : sqRootCount 15 1 = sqRootCount 3 1 * sqRootCount 5 1 :=
    sqRootCount_one_mul_of_coprime (m := 3) (n := 5) (by decide)
  have h8 : sqRootCount 8 1 = 4 := by simpa using sqRootCount_one_two_pow 3 (by decide)
  have h3 : sqRootCount 3 1 = 2 := by simpa using sqRootCount_one_odd_prime_pow 3 (by decide) 1 le_rfl
  have h5 : sqRootCount 5 1 = 2 := by simpa using sqRootCount_one_odd_prime_pow 5 (by decide) 1 le_rfl
  rw [h1, h2, h8, h3, h5]

theorem card_unitSquares_base120 : (unitSquares 120).card = 2 := by
  have h := card_unitSquares_mul_sqRootCount 120
  rw [sqRootCount_one_base120, show Nat.totient 120 = 32 by decide] at h
  omega

/-- **New Prediction — Base 240 (`16 · 3 · 5`)**: `16` square roots on `4` QRs out of `64`. -/
theorem sqRootCount_one_base240 : sqRootCount 240 1 = 16 := by
  have h1 : sqRootCount 240 1 = sqRootCount 16 1 * sqRootCount 15 1 :=
    sqRootCount_one_mul_of_coprime (m := 16) (n := 15) (by decide)
  have h2 : sqRootCount 15 1 = sqRootCount 3 1 * sqRootCount 5 1 :=
    sqRootCount_one_mul_of_coprime (m := 3) (n := 5) (by decide)
  have h3 : sqRootCount 3 1 = 2 := by simpa using sqRootCount_one_odd_prime_pow 3 (by decide) 1 le_rfl
  have h5 : sqRootCount 5 1 = 2 := by simpa using sqRootCount_one_odd_prime_pow 5 (by decide) 1 le_rfl
  rw [h1, h2, sqRootCount_one_base16, h3, h5]

/-! ### 4. Universal Positional Shell-Lock Dichotomy (Section 3.2) -/

/-- The cell one step East of the NW corner of shell `r` equals `4r²`. -/
theorem ulamNorth_nw_east (r : ℤ) : MatSol.ChiralCRT.ulamNorth (-r + 1) r = 4 * r ^ 2 := by
  unfold MatSol.ChiralCRT.ulamNorth; ring

/-- **Universal Lock**: Whenever `B = 4m²` (`B ∈ {4, 16, 36, 64, 100, 256, ...}`), **every**
power `B^L` (`L ≥ 1`) locks to the NW corner ray `(-r + 1, r)` at `r = 2^(L-1) · m^L`. -/
theorem nwShellLock_of_four_mul_sq (m L : ℕ) (hL : 1 ≤ L) :
    4 * (2 ^ (L - 1) * m ^ L) ^ 2 = (4 * m ^ 2) ^ L := by
  have h2 : 4 * (2 ^ (L - 1)) ^ 2 = 4 ^ L := by
    calc 4 * (2 ^ (L - 1)) ^ 2
        = 4 * (2 ^ 2) ^ (L - 1) := by rw [← pow_mul, mul_comm (L - 1) 2, pow_mul]
      _ = 4 * 4 ^ (L - 1) := by norm_num
      _ = 4 ^ (L - 1 + 1) := by rw [pow_succ, mul_comm]
      _ = 4 ^ L := by rw [Nat.sub_add_cancel hL]
  have hm : (m ^ L) ^ 2 = (m ^ 2) ^ L := by rw [← pow_mul, mul_comm L 2, pow_mul]
  calc 4 * (2 ^ (L - 1) * m ^ L) ^ 2
      = (4 * (2 ^ (L - 1)) ^ 2) * (m ^ 2) ^ L := by rw [mul_pow, ← mul_assoc, hm]
    _ = 4 ^ L * (m ^ 2) ^ L := by rw [h2]
    _ = (4 * m ^ 2) ^ L := (mul_pow 4 (m ^ 2) L).symm

/-- **Even-Power Lock Dichotomy**: For any radix `B = 4q` where `q = B / 4` is **not** a perfect
square (`B ∈ {12, 20, 24, 28, 60, ...}`), `B^L` (`L ≥ 1`) locks to the NW corner ray `4r²`
**if and only if `L` is even**. -/
theorem nwShellLock_iff_even_of_not_isSquare {B L : ℕ} (h4 : 4 ∣ B)
    (hnsq : ¬ IsSquare (B / 4)) (hL : 1 ≤ L) :
    (∃ r : ℕ, 4 * r ^ 2 = B ^ L) ↔ Even L := by
  obtain ⟨q, rfl⟩ := h4
  have hq : ¬ IsSquare q := by simpa using hnsq
  have hq_pos : 0 < q := by
    by_contra h0
    have : q = 0 := by omega
    exact hq ⟨0, by simp [this]⟩
  constructor
  · rintro ⟨r, hr⟩
    by_contra hnot_even
    rw [Nat.not_even_iff_odd] at hnot_even
    obtain ⟨k, rfl⟩ := hnot_even
    -- `4 * r^2 = (4*q)^(2k+1) = 4 * q * ((4*q)^k)^2`, so `r^2 = q * ((4*q)^k)^2`.
    have hstep : (4 * q) ^ (2 * k + 1) = 4 * (q * ((4 * q) ^ k) ^ 2) := by
      rw [pow_succ, show 2 * k = k * 2 by omega, pow_mul]
      ring
    rw [hstep] at hr
    have hr2 : r ^ 2 = q * ((4 * q) ^ k) ^ 2 := by omega
    -- Therefore `(4*q)^k ∣ r`, so `q = (r / (4*q)^k)^2` is a perfect square!
    have hdvd_sq : ((4 * q) ^ k) ^ 2 ∣ r ^ 2 := ⟨q, by linarith⟩
    have hdvd : (4 * q) ^ k ∣ r := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd_sq
    obtain ⟨t, ht⟩ := hdvd
    have hpos : 0 < ((4 * q) ^ k) ^ 2 := by positivity
    have hqt : q = t ^ 2 := by
      have : ((4 * q) ^ k) ^ 2 * t ^ 2 = ((4 * q) ^ k) ^ 2 * q := by
        calc ((4 * q) ^ k) ^ 2 * t ^ 2 = ((4 * q) ^ k * t) ^ 2 := (mul_pow _ _ 2).symm
          _ = r ^ 2 := by rw [← ht]
          _ = q * ((4 * q) ^ k) ^ 2 := hr2
          _ = ((4 * q) ^ k) ^ 2 * q := mul_comm _ _
      exact (Nat.mul_left_cancel hpos this).symm
    exact hq ⟨t, by simpa [sq] using hqt⟩
  · rintro ⟨k, rfl⟩
    have hk : 1 ≤ k := by omega
    -- `r = 2^(2k - 1) * q^k` satisfies `4 * r^2 = (4*q)^(2k)`.
    refine ⟨2 ^ (2 * k - 1) * q ^ k, ?_⟩
    have h2 : 4 * (2 ^ (2 * k - 1)) ^ 2 = 4 ^ (k + k) := by
      calc 4 * (2 ^ (2 * k - 1)) ^ 2
          = 2 ^ 2 * 2 ^ (2 * (2 * k - 1)) := by rw [← pow_mul, mul_comm (2 * k - 1) 2]; norm_num
        _ = 2 ^ (2 + 2 * (2 * k - 1)) := (pow_add 2 _ _).symm
        _ = 2 ^ (2 * (k + k)) := by congr 1; omega
        _ = (2 ^ 2) ^ (k + k) := pow_mul 2 2 (k + k)
        _ = 4 ^ (k + k) := by norm_num
    have hqpow : (q ^ k) ^ 2 = q ^ (k + k) := by rw [← pow_mul, mul_two]
    calc 4 * (2 ^ (2 * k - 1) * q ^ k) ^ 2
        = (4 * (2 ^ (2 * k - 1)) ^ 2) * q ^ (k + k) := by rw [mul_pow, ← mul_assoc, hqpow]
      _ = 4 ^ (k + k) * q ^ (k + k) := by rw [h2]
      _ = (4 * q) ^ (k + k) := (mul_pow 4 q (k + k)).symm

end MatSol.ChebyshevRoots
