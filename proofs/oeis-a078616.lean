import OMAStatements.S_oeis_a078616

/-!
# A078616: a(n) = Sum_{k=0..n} A010815(k) against ones in distinct partitions (false at n = 0)

Original proof: rexmhall09 (git author); this is a shorter version of it.

Statement. Let A010815(k) be the coefficient of q^k in Product_{m>=1} (1 - q^m), and let
a(n) = Sum_{k=0..n} A010815(k). Let onesOdd(n) be the number of parts equal to 1, summed over
the distinct partitions of n with an odd number of parts, and let onesEven(n) be the same sum
over the distinct partitions of n with an even number of parts. The claim is that
a(n) = onesOdd(n) - onesEven(n) for every n >= 0.

The claim is false. Counterexample at n = 0:

1. A010815(0) is the coefficient of q^0 in the empty product, which is 1. Hence a(0) = 1.
2. The only partition of 0 is the empty partition (`Nat.Partition.partition_zero_parts`), so it
   has no part equal to 1. Hence onesOdd(0) = 0 and onesEven(0) = 0.
3. So the right-hand side at n = 0 is 0 - 0 = 0, while a(0) = 1.
-/

open OMA.S_oeis_a078616 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078616.main) := fun h => by
  simpa [a, A010815, onesOdd, onesEven] using h 0
