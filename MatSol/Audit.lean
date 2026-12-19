import MatSol

/-!
# Axiom Audit for `MatSol`

Verifies that every headline theorem in `MatSol` depends solely on Lean's standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero custom axioms).
-/

-- 1. Chiral CRT & Bateman–Horn Bridge
#print axioms MatSol.ChiralCRT.endingCount_mul_of_coprime
#print axioms MatSol.ChiralCRT.endingCount_sixteen_nwse
#print axioms MatSol.ChiralCRT.endingCount_sixteen_nesw
#print axioms MatSol.ChiralCRT.endingCount_odd_prime
#print axioms MatSol.ChiralCRT.endingCount_odd_prime_lt_totient
#print axioms MatSol.ChiralCRT.endingCount_strict_ceiling_of_prime_factor
#print axioms MatSol.ChiralCRT.base60_hard_ceiling

-- 2. Chebyshev Root Multiplicity & Shell Lock
#print axioms MatSol.ChebyshevRoots.sqRootCount_eq_of_isSquare
#print axioms MatSol.ChebyshevRoots.card_unitSquares_mul_sqRootCount
#print axioms MatSol.ChebyshevRoots.sqRootCount_one_mul_of_coprime
#print axioms MatSol.ChebyshevRoots.sqRootCount_one_odd_prime_pow
#print axioms MatSol.ChebyshevRoots.sqRootCount_one_two_pow
#print axioms MatSol.ChebyshevRoots.sqRootCount_one_base120
#print axioms MatSol.ChebyshevRoots.nwShellLock_of_four_mul_sq
#print axioms MatSol.ChebyshevRoots.nwShellLock_iff_even_of_not_isSquare

-- 3. Universal Shield-vs.-Trap & Cyclotomic Tower
#print axioms MatSol.CyclotomicTraps.digits_topTwoVal
#print axioms MatSol.CyclotomicTraps.topTwoVal_not_dvd_sub_one
#print axioms MatSol.CyclotomicTraps.altDigitSum_even_eq_altBitSum
#print axioms MatSol.CyclotomicTraps.dvd_add_one_radix_invariant
#print axioms MatSol.CyclotomicTraps.topTwoVal_flatten_even_blocks_modEq
#print axioms MatSol.CyclotomicTraps.dvd_pow_add_one_of_double_block
#print axioms MatSol.CyclotomicTraps.topTwoVal_modEq_lanePoly
#print axioms MatSol.CyclotomicTraps.dvd_pow_add_one_iff_lanes_zero
#print axioms MatSol.CyclotomicTraps.dvd_pow_add_one_radix_invariant
