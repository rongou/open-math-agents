import OMAReductions.R_oeis_a212279_R1
import Mathlib

namespace OMA.Sol_oeis_a212279_R1_H2

def Good (p : ℕ) : Prop := ∃ r : ℕ, r.Prime ∧ r % 4 = 1 ∧ p < r ∧ (r - p) ^ 2 + 1 ≤ p

theorem step (a b p : ℕ) (hp : a ≤ p) (hpb : p < b) (hb : b.Prime := by norm_num)
    (h4 : b % 4 = 1 := by norm_num) (hg : (b - a) ^ 2 < a := by norm_num) : Good p := by
  refine ⟨b, hb, h4, hpb, ?_⟩
  have : (b - p) ^ 2 ≤ (b - a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

theorem C2213 : ∀ p, 2213 ≤ p → p < 7841 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 2237 with h | h0
  · exact step 2213 2237 p (by assumption) h
  rcases Nat.lt_or_ge p 2281 with h | h0
  · exact step 2237 2281 p (by assumption) h
  rcases Nat.lt_or_ge p 2309 with h | h0
  · exact step 2281 2309 p (by assumption) h
  rcases Nat.lt_or_ge p 2357 with h | h0
  · exact step 2309 2357 p (by assumption) h
  rcases Nat.lt_or_ge p 2393 with h | h0
  · exact step 2357 2393 p (by assumption) h
  rcases Nat.lt_or_ge p 2441 with h | h0
  · exact step 2393 2441 p (by assumption) h
  rcases Nat.lt_or_ge p 2477 with h | h0
  · exact step 2441 2477 p (by assumption) h
  rcases Nat.lt_or_ge p 2521 with h | h0
  · exact step 2477 2521 p (by assumption) h
  rcases Nat.lt_or_ge p 2557 with h | h0
  · exact step 2521 2557 p (by assumption) h
  rcases Nat.lt_or_ge p 2593 with h | h0
  · exact step 2557 2593 p (by assumption) h
  rcases Nat.lt_or_ge p 2633 with h | h0
  · exact step 2593 2633 p (by assumption) h
  rcases Nat.lt_or_ge p 2677 with h | h0
  · exact step 2633 2677 p (by assumption) h
  rcases Nat.lt_or_ge p 2713 with h | h0
  · exact step 2677 2713 p (by assumption) h
  rcases Nat.lt_or_ge p 2753 with h | h0
  · exact step 2713 2753 p (by assumption) h
  rcases Nat.lt_or_ge p 2801 with h | h0
  · exact step 2753 2801 p (by assumption) h
  rcases Nat.lt_or_ge p 2837 with h | h0
  · exact step 2801 2837 p (by assumption) h
  rcases Nat.lt_or_ge p 2861 with h | h0
  · exact step 2837 2861 p (by assumption) h
  rcases Nat.lt_or_ge p 2909 with h | h0
  · exact step 2861 2909 p (by assumption) h
  rcases Nat.lt_or_ge p 2957 with h | h0
  · exact step 2909 2957 p (by assumption) h
  rcases Nat.lt_or_ge p 3001 with h | h0
  · exact step 2957 3001 p (by assumption) h
  rcases Nat.lt_or_ge p 3049 with h | h0
  · exact step 3001 3049 p (by assumption) h
  rcases Nat.lt_or_ge p 3089 with h | h0
  · exact step 3049 3089 p (by assumption) h
  rcases Nat.lt_or_ge p 3137 with h | h0
  · exact step 3089 3137 p (by assumption) h
  rcases Nat.lt_or_ge p 3181 with h | h0
  · exact step 3137 3181 p (by assumption) h
  rcases Nat.lt_or_ge p 3229 with h | h0
  · exact step 3181 3229 p (by assumption) h
  rcases Nat.lt_or_ge p 3257 with h | h0
  · exact step 3229 3257 p (by assumption) h
  rcases Nat.lt_or_ge p 3313 with h | h0
  · exact step 3257 3313 p (by assumption) h
  rcases Nat.lt_or_ge p 3361 with h | h0
  · exact step 3313 3361 p (by assumption) h
  rcases Nat.lt_or_ge p 3413 with h | h0
  · exact step 3361 3413 p (by assumption) h
  rcases Nat.lt_or_ge p 3469 with h | h0
  · exact step 3413 3469 p (by assumption) h
  rcases Nat.lt_or_ge p 3517 with h | h0
  · exact step 3469 3517 p (by assumption) h
  rcases Nat.lt_or_ge p 3557 with h | h0
  · exact step 3517 3557 p (by assumption) h
  rcases Nat.lt_or_ge p 3613 with h | h0
  · exact step 3557 3613 p (by assumption) h
  rcases Nat.lt_or_ge p 3673 with h | h0
  · exact step 3613 3673 p (by assumption) h
  rcases Nat.lt_or_ge p 3733 with h | h0
  · exact step 3673 3733 p (by assumption) h
  rcases Nat.lt_or_ge p 3793 with h | h0
  · exact step 3733 3793 p (by assumption) h
  rcases Nat.lt_or_ge p 3853 with h | h0
  · exact step 3793 3853 p (by assumption) h
  rcases Nat.lt_or_ge p 3889 with h | h0
  · exact step 3853 3889 p (by assumption) h
  rcases Nat.lt_or_ge p 3929 with h | h0
  · exact step 3889 3929 p (by assumption) h
  rcases Nat.lt_or_ge p 3989 with h | h0
  · exact step 3929 3989 p (by assumption) h
  rcases Nat.lt_or_ge p 4049 with h | h0
  · exact step 3989 4049 p (by assumption) h
  rcases Nat.lt_or_ge p 4093 with h | h0
  · exact step 4049 4093 p (by assumption) h
  rcases Nat.lt_or_ge p 4153 with h | h0
  · exact step 4093 4153 p (by assumption) h
  rcases Nat.lt_or_ge p 4217 with h | h0
  · exact step 4153 4217 p (by assumption) h
  rcases Nat.lt_or_ge p 4273 with h | h0
  · exact step 4217 4273 p (by assumption) h
  rcases Nat.lt_or_ge p 4337 with h | h0
  · exact step 4273 4337 p (by assumption) h
  rcases Nat.lt_or_ge p 4397 with h | h0
  · exact step 4337 4397 p (by assumption) h
  rcases Nat.lt_or_ge p 4457 with h | h0
  · exact step 4397 4457 p (by assumption) h
  rcases Nat.lt_or_ge p 4517 with h | h0
  · exact step 4457 4517 p (by assumption) h
  rcases Nat.lt_or_ge p 4561 with h | h0
  · exact step 4517 4561 p (by assumption) h
  rcases Nat.lt_or_ge p 4621 with h | h0
  · exact step 4561 4621 p (by assumption) h
  rcases Nat.lt_or_ge p 4673 with h | h0
  · exact step 4621 4673 p (by assumption) h
  rcases Nat.lt_or_ge p 4733 with h | h0
  · exact step 4673 4733 p (by assumption) h
  rcases Nat.lt_or_ge p 4801 with h | h0
  · exact step 4733 4801 p (by assumption) h
  rcases Nat.lt_or_ge p 4861 with h | h0
  · exact step 4801 4861 p (by assumption) h
  rcases Nat.lt_or_ge p 4909 with h | h0
  · exact step 4861 4909 p (by assumption) h
  rcases Nat.lt_or_ge p 4973 with h | h0
  · exact step 4909 4973 p (by assumption) h
  rcases Nat.lt_or_ge p 5021 with h | h0
  · exact step 4973 5021 p (by assumption) h
  rcases Nat.lt_or_ge p 5081 with h | h0
  · exact step 5021 5081 p (by assumption) h
  rcases Nat.lt_or_ge p 5113 with h | h0
  · exact step 5081 5113 p (by assumption) h
  rcases Nat.lt_or_ge p 5153 with h | h0
  · exact step 5113 5153 p (by assumption) h
  rcases Nat.lt_or_ge p 5209 with h | h0
  · exact step 5153 5209 p (by assumption) h
  rcases Nat.lt_or_ge p 5281 with h | h0
  · exact step 5209 5281 p (by assumption) h
  rcases Nat.lt_or_ge p 5333 with h | h0
  · exact step 5281 5333 p (by assumption) h
  rcases Nat.lt_or_ge p 5393 with h | h0
  · exact step 5333 5393 p (by assumption) h
  rcases Nat.lt_or_ge p 5449 with h | h0
  · exact step 5393 5449 p (by assumption) h
  rcases Nat.lt_or_ge p 5521 with h | h0
  · exact step 5449 5521 p (by assumption) h
  rcases Nat.lt_or_ge p 5581 with h | h0
  · exact step 5521 5581 p (by assumption) h
  rcases Nat.lt_or_ge p 5653 with h | h0
  · exact step 5581 5653 p (by assumption) h
  rcases Nat.lt_or_ge p 5717 with h | h0
  · exact step 5653 5717 p (by assumption) h
  rcases Nat.lt_or_ge p 5749 with h | h0
  · exact step 5717 5749 p (by assumption) h
  rcases Nat.lt_or_ge p 5821 with h | h0
  · exact step 5749 5821 p (by assumption) h
  rcases Nat.lt_or_ge p 5897 with h | h0
  · exact step 5821 5897 p (by assumption) h
  rcases Nat.lt_or_ge p 5953 with h | h0
  · exact step 5897 5953 p (by assumption) h
  rcases Nat.lt_or_ge p 6029 with h | h0
  · exact step 5953 6029 p (by assumption) h
  rcases Nat.lt_or_ge p 6101 with h | h0
  · exact step 6029 6101 p (by assumption) h
  rcases Nat.lt_or_ge p 6173 with h | h0
  · exact step 6101 6173 p (by assumption) h
  rcases Nat.lt_or_ge p 6229 with h | h0
  · exact step 6173 6229 p (by assumption) h
  rcases Nat.lt_or_ge p 6301 with h | h0
  · exact step 6229 6301 p (by assumption) h
  rcases Nat.lt_or_ge p 6373 with h | h0
  · exact step 6301 6373 p (by assumption) h
  rcases Nat.lt_or_ge p 6449 with h | h0
  · exact step 6373 6449 p (by assumption) h
  rcases Nat.lt_or_ge p 6529 with h | h0
  · exact step 6449 6529 p (by assumption) h
  rcases Nat.lt_or_ge p 6581 with h | h0
  · exact step 6529 6581 p (by assumption) h
  rcases Nat.lt_or_ge p 6661 with h | h0
  · exact step 6581 6661 p (by assumption) h
  rcases Nat.lt_or_ge p 6737 with h | h0
  · exact step 6661 6737 p (by assumption) h
  rcases Nat.lt_or_ge p 6793 with h | h0
  · exact step 6737 6793 p (by assumption) h
  rcases Nat.lt_or_ge p 6869 with h | h0
  · exact step 6793 6869 p (by assumption) h
  rcases Nat.lt_or_ge p 6949 with h | h0
  · exact step 6869 6949 p (by assumption) h
  rcases Nat.lt_or_ge p 7013 with h | h0
  · exact step 6949 7013 p (by assumption) h
  rcases Nat.lt_or_ge p 7069 with h | h0
  · exact step 7013 7069 p (by assumption) h
  rcases Nat.lt_or_ge p 7129 with h | h0
  · exact step 7069 7129 p (by assumption) h
  rcases Nat.lt_or_ge p 7213 with h | h0
  · exact step 7129 7213 p (by assumption) h
  rcases Nat.lt_or_ge p 7297 with h | h0
  · exact step 7213 7297 p (by assumption) h
  rcases Nat.lt_or_ge p 7369 with h | h0
  · exact step 7297 7369 p (by assumption) h
  rcases Nat.lt_or_ge p 7433 with h | h0
  · exact step 7369 7433 p (by assumption) h
  rcases Nat.lt_or_ge p 7517 with h | h0
  · exact step 7433 7517 p (by assumption) h
  rcases Nat.lt_or_ge p 7589 with h | h0
  · exact step 7517 7589 p (by assumption) h
  rcases Nat.lt_or_ge p 7673 with h | h0
  · exact step 7589 7673 p (by assumption) h
  rcases Nat.lt_or_ge p 7757 with h | h0
  · exact step 7673 7757 p (by assumption) h
  exact step 7757 7841 p (by assumption) h1

theorem C7841 : ∀ p, 7841 ≤ p → p < 17257 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 7901 with h | h0
  · exact step 7841 7901 p (by assumption) h
  rcases Nat.lt_or_ge p 7949 with h | h0
  · exact step 7901 7949 p (by assumption) h
  rcases Nat.lt_or_ge p 8017 with h | h0
  · exact step 7949 8017 p (by assumption) h
  rcases Nat.lt_or_ge p 8101 with h | h0
  · exact step 8017 8101 p (by assumption) h
  rcases Nat.lt_or_ge p 8161 with h | h0
  · exact step 8101 8161 p (by assumption) h
  rcases Nat.lt_or_ge p 8237 with h | h0
  · exact step 8161 8237 p (by assumption) h
  rcases Nat.lt_or_ge p 8317 with h | h0
  · exact step 8237 8317 p (by assumption) h
  rcases Nat.lt_or_ge p 8389 with h | h0
  · exact step 8317 8389 p (by assumption) h
  rcases Nat.lt_or_ge p 8461 with h | h0
  · exact step 8389 8461 p (by assumption) h
  rcases Nat.lt_or_ge p 8537 with h | h0
  · exact step 8461 8537 p (by assumption) h
  rcases Nat.lt_or_ge p 8629 with h | h0
  · exact step 8537 8629 p (by assumption) h
  rcases Nat.lt_or_ge p 8713 with h | h0
  · exact step 8629 8713 p (by assumption) h
  rcases Nat.lt_or_ge p 8761 with h | h0
  · exact step 8713 8761 p (by assumption) h
  rcases Nat.lt_or_ge p 8849 with h | h0
  · exact step 8761 8849 p (by assumption) h
  rcases Nat.lt_or_ge p 8941 with h | h0
  · exact step 8849 8941 p (by assumption) h
  rcases Nat.lt_or_ge p 9029 with h | h0
  · exact step 8941 9029 p (by assumption) h
  rcases Nat.lt_or_ge p 9109 with h | h0
  · exact step 9029 9109 p (by assumption) h
  rcases Nat.lt_or_ge p 9181 with h | h0
  · exact step 9109 9181 p (by assumption) h
  rcases Nat.lt_or_ge p 9257 with h | h0
  · exact step 9181 9257 p (by assumption) h
  rcases Nat.lt_or_ge p 9349 with h | h0
  · exact step 9257 9349 p (by assumption) h
  rcases Nat.lt_or_ge p 9437 with h | h0
  · exact step 9349 9437 p (by assumption) h
  rcases Nat.lt_or_ge p 9533 with h | h0
  · exact step 9437 9533 p (by assumption) h
  rcases Nat.lt_or_ge p 9629 with h | h0
  · exact step 9533 9629 p (by assumption) h
  rcases Nat.lt_or_ge p 9721 with h | h0
  · exact step 9629 9721 p (by assumption) h
  rcases Nat.lt_or_ge p 9817 with h | h0
  · exact step 9721 9817 p (by assumption) h
  rcases Nat.lt_or_ge p 9901 with h | h0
  · exact step 9817 9901 p (by assumption) h
  rcases Nat.lt_or_ge p 9973 with h | h0
  · exact step 9901 9973 p (by assumption) h
  rcases Nat.lt_or_ge p 10069 with h | h0
  · exact step 9973 10069 p (by assumption) h
  rcases Nat.lt_or_ge p 10169 with h | h0
  · exact step 10069 10169 p (by assumption) h
  rcases Nat.lt_or_ge p 10253 with h | h0
  · exact step 10169 10253 p (by assumption) h
  rcases Nat.lt_or_ge p 10337 with h | h0
  · exact step 10253 10337 p (by assumption) h
  rcases Nat.lt_or_ge p 10433 with h | h0
  · exact step 10337 10433 p (by assumption) h
  rcases Nat.lt_or_ge p 10529 with h | h0
  · exact step 10433 10529 p (by assumption) h
  rcases Nat.lt_or_ge p 10613 with h | h0
  · exact step 10529 10613 p (by assumption) h
  rcases Nat.lt_or_ge p 10709 with h | h0
  · exact step 10613 10709 p (by assumption) h
  rcases Nat.lt_or_ge p 10789 with h | h0
  · exact step 10709 10789 p (by assumption) h
  rcases Nat.lt_or_ge p 10889 with h | h0
  · exact step 10789 10889 p (by assumption) h
  rcases Nat.lt_or_ge p 10993 with h | h0
  · exact step 10889 10993 p (by assumption) h
  rcases Nat.lt_or_ge p 11093 with h | h0
  · exact step 10993 11093 p (by assumption) h
  rcases Nat.lt_or_ge p 11197 with h | h0
  · exact step 11093 11197 p (by assumption) h
  rcases Nat.lt_or_ge p 11273 with h | h0
  · exact step 11197 11273 p (by assumption) h
  rcases Nat.lt_or_ge p 11369 with h | h0
  · exact step 11273 11369 p (by assumption) h
  rcases Nat.lt_or_ge p 11437 with h | h0
  · exact step 11369 11437 p (by assumption) h
  rcases Nat.lt_or_ge p 11497 with h | h0
  · exact step 11437 11497 p (by assumption) h
  rcases Nat.lt_or_ge p 11597 with h | h0
  · exact step 11497 11597 p (by assumption) h
  rcases Nat.lt_or_ge p 11701 with h | h0
  · exact step 11597 11701 p (by assumption) h
  rcases Nat.lt_or_ge p 11801 with h | h0
  · exact step 11701 11801 p (by assumption) h
  rcases Nat.lt_or_ge p 11909 with h | h0
  · exact step 11801 11909 p (by assumption) h
  rcases Nat.lt_or_ge p 11981 with h | h0
  · exact step 11909 11981 p (by assumption) h
  rcases Nat.lt_or_ge p 12073 with h | h0
  · exact step 11981 12073 p (by assumption) h
  rcases Nat.lt_or_ge p 12161 with h | h0
  · exact step 12073 12161 p (by assumption) h
  rcases Nat.lt_or_ge p 12269 with h | h0
  · exact step 12161 12269 p (by assumption) h
  rcases Nat.lt_or_ge p 12377 with h | h0
  · exact step 12269 12377 p (by assumption) h
  rcases Nat.lt_or_ge p 12473 with h | h0
  · exact step 12377 12473 p (by assumption) h
  rcases Nat.lt_or_ge p 12577 with h | h0
  · exact step 12473 12577 p (by assumption) h
  rcases Nat.lt_or_ge p 12689 with h | h0
  · exact step 12577 12689 p (by assumption) h
  rcases Nat.lt_or_ge p 12781 with h | h0
  · exact step 12689 12781 p (by assumption) h
  rcases Nat.lt_or_ge p 12893 with h | h0
  · exact step 12781 12893 p (by assumption) h
  rcases Nat.lt_or_ge p 13001 with h | h0
  · exact step 12893 13001 p (by assumption) h
  rcases Nat.lt_or_ge p 13109 with h | h0
  · exact step 13001 13109 p (by assumption) h
  rcases Nat.lt_or_ge p 13217 with h | h0
  · exact step 13109 13217 p (by assumption) h
  rcases Nat.lt_or_ge p 13313 with h | h0
  · exact step 13217 13313 p (by assumption) h
  rcases Nat.lt_or_ge p 13421 with h | h0
  · exact step 13313 13421 p (by assumption) h
  rcases Nat.lt_or_ge p 13513 with h | h0
  · exact step 13421 13513 p (by assumption) h
  rcases Nat.lt_or_ge p 13613 with h | h0
  · exact step 13513 13613 p (by assumption) h
  rcases Nat.lt_or_ge p 13729 with h | h0
  · exact step 13613 13729 p (by assumption) h
  rcases Nat.lt_or_ge p 13841 with h | h0
  · exact step 13729 13841 p (by assumption) h
  rcases Nat.lt_or_ge p 13933 with h | h0
  · exact step 13841 13933 p (by assumption) h
  rcases Nat.lt_or_ge p 14033 with h | h0
  · exact step 13933 14033 p (by assumption) h
  rcases Nat.lt_or_ge p 14149 with h | h0
  · exact step 14033 14149 p (by assumption) h
  rcases Nat.lt_or_ge p 14249 with h | h0
  · exact step 14149 14249 p (by assumption) h
  rcases Nat.lt_or_ge p 14341 with h | h0
  · exact step 14249 14341 p (by assumption) h
  rcases Nat.lt_or_ge p 14449 with h | h0
  · exact step 14341 14449 p (by assumption) h
  rcases Nat.lt_or_ge p 14561 with h | h0
  · exact step 14449 14561 p (by assumption) h
  rcases Nat.lt_or_ge p 14669 with h | h0
  · exact step 14561 14669 p (by assumption) h
  rcases Nat.lt_or_ge p 14753 with h | h0
  · exact step 14669 14753 p (by assumption) h
  rcases Nat.lt_or_ge p 14869 with h | h0
  · exact step 14753 14869 p (by assumption) h
  rcases Nat.lt_or_ge p 14969 with h | h0
  · exact step 14869 14969 p (by assumption) h
  rcases Nat.lt_or_ge p 15077 with h | h0
  · exact step 14969 15077 p (by assumption) h
  rcases Nat.lt_or_ge p 15193 with h | h0
  · exact step 15077 15193 p (by assumption) h
  rcases Nat.lt_or_ge p 15313 with h | h0
  · exact step 15193 15313 p (by assumption) h
  rcases Nat.lt_or_ge p 15413 with h | h0
  · exact step 15313 15413 p (by assumption) h
  rcases Nat.lt_or_ge p 15497 with h | h0
  · exact step 15413 15497 p (by assumption) h
  rcases Nat.lt_or_ge p 15601 with h | h0
  · exact step 15497 15601 p (by assumption) h
  rcases Nat.lt_or_ge p 15661 with h | h0
  · exact step 15601 15661 p (by assumption) h
  rcases Nat.lt_or_ge p 15773 with h | h0
  · exact step 15661 15773 p (by assumption) h
  rcases Nat.lt_or_ge p 15889 with h | h0
  · exact step 15773 15889 p (by assumption) h
  rcases Nat.lt_or_ge p 16001 with h | h0
  · exact step 15889 16001 p (by assumption) h
  rcases Nat.lt_or_ge p 16097 with h | h0
  · exact step 16001 16097 p (by assumption) h
  rcases Nat.lt_or_ge p 16217 with h | h0
  · exact step 16097 16217 p (by assumption) h
  rcases Nat.lt_or_ge p 16333 with h | h0
  · exact step 16217 16333 p (by assumption) h
  rcases Nat.lt_or_ge p 16453 with h | h0
  · exact step 16333 16453 p (by assumption) h
  rcases Nat.lt_or_ge p 16573 with h | h0
  · exact step 16453 16573 p (by assumption) h
  rcases Nat.lt_or_ge p 16693 with h | h0
  · exact step 16573 16693 p (by assumption) h
  rcases Nat.lt_or_ge p 16741 with h | h0
  · exact step 16693 16741 p (by assumption) h
  rcases Nat.lt_or_ge p 16829 with h | h0
  · exact step 16741 16829 p (by assumption) h
  rcases Nat.lt_or_ge p 16937 with h | h0
  · exact step 16829 16937 p (by assumption) h
  rcases Nat.lt_or_ge p 17053 with h | h0
  · exact step 16937 17053 p (by assumption) h
  rcases Nat.lt_or_ge p 17137 with h | h0
  · exact step 17053 17137 p (by assumption) h
  exact step 17137 17257 p (by assumption) h1

theorem C17257 : ∀ p, 17257 ≤ p → p < 30841 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 17377 with h | h0
  · exact step 17257 17377 p (by assumption) h
  rcases Nat.lt_or_ge p 17497 with h | h0
  · exact step 17377 17497 p (by assumption) h
  rcases Nat.lt_or_ge p 17609 with h | h0
  · exact step 17497 17609 p (by assumption) h
  rcases Nat.lt_or_ge p 17737 with h | h0
  · exact step 17609 17737 p (by assumption) h
  rcases Nat.lt_or_ge p 17837 with h | h0
  · exact step 17737 17837 p (by assumption) h
  rcases Nat.lt_or_ge p 17957 with h | h0
  · exact step 17837 17957 p (by assumption) h
  rcases Nat.lt_or_ge p 18089 with h | h0
  · exact step 17957 18089 p (by assumption) h
  rcases Nat.lt_or_ge p 18217 with h | h0
  · exact step 18089 18217 p (by assumption) h
  rcases Nat.lt_or_ge p 18341 with h | h0
  · exact step 18217 18341 p (by assumption) h
  rcases Nat.lt_or_ge p 18461 with h | h0
  · exact step 18341 18461 p (by assumption) h
  rcases Nat.lt_or_ge p 18593 with h | h0
  · exact step 18461 18593 p (by assumption) h
  rcases Nat.lt_or_ge p 18713 with h | h0
  · exact step 18593 18713 p (by assumption) h
  rcases Nat.lt_or_ge p 18797 with h | h0
  · exact step 18713 18797 p (by assumption) h
  rcases Nat.lt_or_ge p 18917 with h | h0
  · exact step 18797 18917 p (by assumption) h
  rcases Nat.lt_or_ge p 19037 with h | h0
  · exact step 18917 19037 p (by assumption) h
  rcases Nat.lt_or_ge p 19157 with h | h0
  · exact step 19037 19157 p (by assumption) h
  rcases Nat.lt_or_ge p 19289 with h | h0
  · exact step 19157 19289 p (by assumption) h
  rcases Nat.lt_or_ge p 19421 with h | h0
  · exact step 19289 19421 p (by assumption) h
  rcases Nat.lt_or_ge p 19553 with h | h0
  · exact step 19421 19553 p (by assumption) h
  rcases Nat.lt_or_ge p 19681 with h | h0
  · exact step 19553 19681 p (by assumption) h
  rcases Nat.lt_or_ge p 19813 with h | h0
  · exact step 19681 19813 p (by assumption) h
  rcases Nat.lt_or_ge p 19949 with h | h0
  · exact step 19813 19949 p (by assumption) h
  rcases Nat.lt_or_ge p 20089 with h | h0
  · exact step 19949 20089 p (by assumption) h
  rcases Nat.lt_or_ge p 20201 with h | h0
  · exact step 20089 20201 p (by assumption) h
  rcases Nat.lt_or_ge p 20341 with h | h0
  · exact step 20201 20341 p (by assumption) h
  rcases Nat.lt_or_ge p 20477 with h | h0
  · exact step 20341 20477 p (by assumption) h
  rcases Nat.lt_or_ge p 20593 with h | h0
  · exact step 20477 20593 p (by assumption) h
  rcases Nat.lt_or_ge p 20717 with h | h0
  · exact step 20593 20717 p (by assumption) h
  rcases Nat.lt_or_ge p 20857 with h | h0
  · exact step 20717 20857 p (by assumption) h
  rcases Nat.lt_or_ge p 21001 with h | h0
  · exact step 20857 21001 p (by assumption) h
  rcases Nat.lt_or_ge p 21121 with h | h0
  · exact step 21001 21121 p (by assumption) h
  rcases Nat.lt_or_ge p 21221 with h | h0
  · exact step 21121 21221 p (by assumption) h
  rcases Nat.lt_or_ge p 21341 with h | h0
  · exact step 21221 21341 p (by assumption) h
  rcases Nat.lt_or_ge p 21481 with h | h0
  · exact step 21341 21481 p (by assumption) h
  rcases Nat.lt_or_ge p 21617 with h | h0
  · exact step 21481 21617 p (by assumption) h
  rcases Nat.lt_or_ge p 21757 with h | h0
  · exact step 21617 21757 p (by assumption) h
  rcases Nat.lt_or_ge p 21893 with h | h0
  · exact step 21757 21893 p (by assumption) h
  rcases Nat.lt_or_ge p 22037 with h | h0
  · exact step 21893 22037 p (by assumption) h
  rcases Nat.lt_or_ge p 22157 with h | h0
  · exact step 22037 22157 p (by assumption) h
  rcases Nat.lt_or_ge p 22277 with h | h0
  · exact step 22157 22277 p (by assumption) h
  rcases Nat.lt_or_ge p 22409 with h | h0
  · exact step 22277 22409 p (by assumption) h
  rcases Nat.lt_or_ge p 22549 with h | h0
  · exact step 22409 22549 p (by assumption) h
  rcases Nat.lt_or_ge p 22697 with h | h0
  · exact step 22549 22697 p (by assumption) h
  rcases Nat.lt_or_ge p 22817 with h | h0
  · exact step 22697 22817 p (by assumption) h
  rcases Nat.lt_or_ge p 22961 with h | h0
  · exact step 22817 22961 p (by assumption) h
  rcases Nat.lt_or_ge p 23081 with h | h0
  · exact step 22961 23081 p (by assumption) h
  rcases Nat.lt_or_ge p 23209 with h | h0
  · exact step 23081 23209 p (by assumption) h
  rcases Nat.lt_or_ge p 23357 with h | h0
  · exact step 23209 23357 p (by assumption) h
  rcases Nat.lt_or_ge p 23509 with h | h0
  · exact step 23357 23509 p (by assumption) h
  rcases Nat.lt_or_ge p 23633 with h | h0
  · exact step 23509 23633 p (by assumption) h
  rcases Nat.lt_or_ge p 23773 with h | h0
  · exact step 23633 23773 p (by assumption) h
  rcases Nat.lt_or_ge p 23917 with h | h0
  · exact step 23773 23917 p (by assumption) h
  rcases Nat.lt_or_ge p 24061 with h | h0
  · exact step 23917 24061 p (by assumption) h
  rcases Nat.lt_or_ge p 24197 with h | h0
  · exact step 24061 24197 p (by assumption) h
  rcases Nat.lt_or_ge p 24337 with h | h0
  · exact step 24197 24337 p (by assumption) h
  rcases Nat.lt_or_ge p 24481 with h | h0
  · exact step 24337 24481 p (by assumption) h
  rcases Nat.lt_or_ge p 24593 with h | h0
  · exact step 24481 24593 p (by assumption) h
  rcases Nat.lt_or_ge p 24749 with h | h0
  · exact step 24593 24749 p (by assumption) h
  rcases Nat.lt_or_ge p 24889 with h | h0
  · exact step 24749 24889 p (by assumption) h
  rcases Nat.lt_or_ge p 25037 with h | h0
  · exact step 24889 25037 p (by assumption) h
  rcases Nat.lt_or_ge p 25189 with h | h0
  · exact step 25037 25189 p (by assumption) h
  rcases Nat.lt_or_ge p 25321 with h | h0
  · exact step 25189 25321 p (by assumption) h
  rcases Nat.lt_or_ge p 25469 with h | h0
  · exact step 25321 25469 p (by assumption) h
  rcases Nat.lt_or_ge p 25621 with h | h0
  · exact step 25469 25621 p (by assumption) h
  rcases Nat.lt_or_ge p 25741 with h | h0
  · exact step 25621 25741 p (by assumption) h
  rcases Nat.lt_or_ge p 25889 with h | h0
  · exact step 25741 25889 p (by assumption) h
  rcases Nat.lt_or_ge p 26041 with h | h0
  · exact step 25889 26041 p (by assumption) h
  rcases Nat.lt_or_ge p 26189 with h | h0
  · exact step 26041 26189 p (by assumption) h
  rcases Nat.lt_or_ge p 26321 with h | h0
  · exact step 26189 26321 p (by assumption) h
  rcases Nat.lt_or_ge p 26449 with h | h0
  · exact step 26321 26449 p (by assumption) h
  rcases Nat.lt_or_ge p 26597 with h | h0
  · exact step 26449 26597 p (by assumption) h
  rcases Nat.lt_or_ge p 26737 with h | h0
  · exact step 26597 26737 p (by assumption) h
  rcases Nat.lt_or_ge p 26893 with h | h0
  · exact step 26737 26893 p (by assumption) h
  rcases Nat.lt_or_ge p 27017 with h | h0
  · exact step 26893 27017 p (by assumption) h
  rcases Nat.lt_or_ge p 27109 with h | h0
  · exact step 27017 27109 p (by assumption) h
  rcases Nat.lt_or_ge p 27253 with h | h0
  · exact step 27109 27253 p (by assumption) h
  rcases Nat.lt_or_ge p 27409 with h | h0
  · exact step 27253 27409 p (by assumption) h
  rcases Nat.lt_or_ge p 27541 with h | h0
  · exact step 27409 27541 p (by assumption) h
  rcases Nat.lt_or_ge p 27701 with h | h0
  · exact step 27541 27701 p (by assumption) h
  rcases Nat.lt_or_ge p 27817 with h | h0
  · exact step 27701 27817 p (by assumption) h
  rcases Nat.lt_or_ge p 27961 with h | h0
  · exact step 27817 27961 p (by assumption) h
  rcases Nat.lt_or_ge p 28109 with h | h0
  · exact step 27961 28109 p (by assumption) h
  rcases Nat.lt_or_ge p 28229 with h | h0
  · exact step 28109 28229 p (by assumption) h
  rcases Nat.lt_or_ge p 28393 with h | h0
  · exact step 28229 28393 p (by assumption) h
  rcases Nat.lt_or_ge p 28549 with h | h0
  · exact step 28393 28549 p (by assumption) h
  rcases Nat.lt_or_ge p 28697 with h | h0
  · exact step 28549 28697 p (by assumption) h
  rcases Nat.lt_or_ge p 28837 with h | h0
  · exact step 28697 28837 p (by assumption) h
  rcases Nat.lt_or_ge p 28961 with h | h0
  · exact step 28837 28961 p (by assumption) h
  rcases Nat.lt_or_ge p 29129 with h | h0
  · exact step 28961 29129 p (by assumption) h
  rcases Nat.lt_or_ge p 29297 with h | h0
  · exact step 29129 29297 p (by assumption) h
  rcases Nat.lt_or_ge p 29453 with h | h0
  · exact step 29297 29453 p (by assumption) h
  rcases Nat.lt_or_ge p 29581 with h | h0
  · exact step 29453 29581 p (by assumption) h
  rcases Nat.lt_or_ge p 29741 with h | h0
  · exact step 29581 29741 p (by assumption) h
  rcases Nat.lt_or_ge p 29881 with h | h0
  · exact step 29741 29881 p (by assumption) h
  rcases Nat.lt_or_ge p 30029 with h | h0
  · exact step 29881 30029 p (by assumption) h
  rcases Nat.lt_or_ge p 30197 with h | h0
  · exact step 30029 30197 p (by assumption) h
  rcases Nat.lt_or_ge p 30341 with h | h0
  · exact step 30197 30341 p (by assumption) h
  rcases Nat.lt_or_ge p 30509 with h | h0
  · exact step 30341 30509 p (by assumption) h
  rcases Nat.lt_or_ge p 30677 with h | h0
  · exact step 30509 30677 p (by assumption) h
  exact step 30677 30841 p (by assumption) h1

theorem C30841 : ∀ p, 30841 ≤ p → p < 49009 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 31013 with h | h0
  · exact step 30841 31013 p (by assumption) h
  rcases Nat.lt_or_ge p 31189 with h | h0
  · exact step 31013 31189 p (by assumption) h
  rcases Nat.lt_or_ge p 31357 with h | h0
  · exact step 31189 31357 p (by assumption) h
  rcases Nat.lt_or_ge p 31517 with h | h0
  · exact step 31357 31517 p (by assumption) h
  rcases Nat.lt_or_ge p 31657 with h | h0
  · exact step 31517 31657 p (by assumption) h
  rcases Nat.lt_or_ge p 31817 with h | h0
  · exact step 31657 31817 p (by assumption) h
  rcases Nat.lt_or_ge p 31981 with h | h0
  · exact step 31817 31981 p (by assumption) h
  rcases Nat.lt_or_ge p 32141 with h | h0
  · exact step 31981 32141 p (by assumption) h
  rcases Nat.lt_or_ge p 32309 with h | h0
  · exact step 32141 32309 p (by assumption) h
  rcases Nat.lt_or_ge p 32441 with h | h0
  · exact step 32309 32441 p (by assumption) h
  rcases Nat.lt_or_ge p 32621 with h | h0
  · exact step 32441 32621 p (by assumption) h
  rcases Nat.lt_or_ge p 32801 with h | h0
  · exact step 32621 32801 p (by assumption) h
  rcases Nat.lt_or_ge p 32969 with h | h0
  · exact step 32801 32969 p (by assumption) h
  rcases Nat.lt_or_ge p 33149 with h | h0
  · exact step 32969 33149 p (by assumption) h
  rcases Nat.lt_or_ge p 33329 with h | h0
  · exact step 33149 33329 p (by assumption) h
  rcases Nat.lt_or_ge p 33493 with h | h0
  · exact step 33329 33493 p (by assumption) h
  rcases Nat.lt_or_ge p 33641 with h | h0
  · exact step 33493 33641 p (by assumption) h
  rcases Nat.lt_or_ge p 33809 with h | h0
  · exact step 33641 33809 p (by assumption) h
  rcases Nat.lt_or_ge p 33961 with h | h0
  · exact step 33809 33961 p (by assumption) h
  rcases Nat.lt_or_ge p 34141 with h | h0
  · exact step 33961 34141 p (by assumption) h
  rcases Nat.lt_or_ge p 34313 with h | h0
  · exact step 34141 34313 p (by assumption) h
  rcases Nat.lt_or_ge p 34469 with h | h0
  · exact step 34313 34469 p (by assumption) h
  rcases Nat.lt_or_ge p 34649 with h | h0
  · exact step 34469 34649 p (by assumption) h
  rcases Nat.lt_or_ge p 34781 with h | h0
  · exact step 34649 34781 p (by assumption) h
  rcases Nat.lt_or_ge p 34961 with h | h0
  · exact step 34781 34961 p (by assumption) h
  rcases Nat.lt_or_ge p 35141 with h | h0
  · exact step 34961 35141 p (by assumption) h
  rcases Nat.lt_or_ge p 35317 with h | h0
  · exact step 35141 35317 p (by assumption) h
  rcases Nat.lt_or_ge p 35461 with h | h0
  · exact step 35317 35461 p (by assumption) h
  rcases Nat.lt_or_ge p 35617 with h | h0
  · exact step 35461 35617 p (by assumption) h
  rcases Nat.lt_or_ge p 35801 with h | h0
  · exact step 35617 35801 p (by assumption) h
  rcases Nat.lt_or_ge p 35977 with h | h0
  · exact step 35801 35977 p (by assumption) h
  rcases Nat.lt_or_ge p 36161 with h | h0
  · exact step 35977 36161 p (by assumption) h
  rcases Nat.lt_or_ge p 36341 with h | h0
  · exact step 36161 36341 p (by assumption) h
  rcases Nat.lt_or_ge p 36529 with h | h0
  · exact step 36341 36529 p (by assumption) h
  rcases Nat.lt_or_ge p 36713 with h | h0
  · exact step 36529 36713 p (by assumption) h
  rcases Nat.lt_or_ge p 36901 with h | h0
  · exact step 36713 36901 p (by assumption) h
  rcases Nat.lt_or_ge p 37061 with h | h0
  · exact step 36901 37061 p (by assumption) h
  rcases Nat.lt_or_ge p 37253 with h | h0
  · exact step 37061 37253 p (by assumption) h
  rcases Nat.lt_or_ge p 37441 with h | h0
  · exact step 37253 37441 p (by assumption) h
  rcases Nat.lt_or_ge p 37633 with h | h0
  · exact step 37441 37633 p (by assumption) h
  rcases Nat.lt_or_ge p 37813 with h | h0
  · exact step 37633 37813 p (by assumption) h
  rcases Nat.lt_or_ge p 37997 with h | h0
  · exact step 37813 37997 p (by assumption) h
  rcases Nat.lt_or_ge p 38189 with h | h0
  · exact step 37997 38189 p (by assumption) h
  rcases Nat.lt_or_ge p 38377 with h | h0
  · exact step 38189 38377 p (by assumption) h
  rcases Nat.lt_or_ge p 38569 with h | h0
  · exact step 38377 38569 p (by assumption) h
  rcases Nat.lt_or_ge p 38749 with h | h0
  · exact step 38569 38749 p (by assumption) h
  rcases Nat.lt_or_ge p 38933 with h | h0
  · exact step 38749 38933 p (by assumption) h
  rcases Nat.lt_or_ge p 39113 with h | h0
  · exact step 38933 39113 p (by assumption) h
  rcases Nat.lt_or_ge p 39301 with h | h0
  · exact step 39113 39301 p (by assumption) h
  rcases Nat.lt_or_ge p 39461 with h | h0
  · exact step 39301 39461 p (by assumption) h
  rcases Nat.lt_or_ge p 39581 with h | h0
  · exact step 39461 39581 p (by assumption) h
  rcases Nat.lt_or_ge p 39769 with h | h0
  · exact step 39581 39769 p (by assumption) h
  rcases Nat.lt_or_ge p 39953 with h | h0
  · exact step 39769 39953 p (by assumption) h
  rcases Nat.lt_or_ge p 40129 with h | h0
  · exact step 39953 40129 p (by assumption) h
  rcases Nat.lt_or_ge p 40289 with h | h0
  · exact step 40129 40289 p (by assumption) h
  rcases Nat.lt_or_ge p 40433 with h | h0
  · exact step 40289 40433 p (by assumption) h
  rcases Nat.lt_or_ge p 40609 with h | h0
  · exact step 40433 40609 p (by assumption) h
  rcases Nat.lt_or_ge p 40801 with h | h0
  · exact step 40609 40801 p (by assumption) h
  rcases Nat.lt_or_ge p 40993 with h | h0
  · exact step 40801 40993 p (by assumption) h
  rcases Nat.lt_or_ge p 41189 with h | h0
  · exact step 40993 41189 p (by assumption) h
  rcases Nat.lt_or_ge p 41389 with h | h0
  · exact step 41189 41389 p (by assumption) h
  rcases Nat.lt_or_ge p 41549 with h | h0
  · exact step 41389 41549 p (by assumption) h
  rcases Nat.lt_or_ge p 41737 with h | h0
  · exact step 41549 41737 p (by assumption) h
  rcases Nat.lt_or_ge p 41941 with h | h0
  · exact step 41737 41941 p (by assumption) h
  rcases Nat.lt_or_ge p 42101 with h | h0
  · exact step 41941 42101 p (by assumption) h
  rcases Nat.lt_or_ge p 42293 with h | h0
  · exact step 42101 42293 p (by assumption) h
  rcases Nat.lt_or_ge p 42473 with h | h0
  · exact step 42293 42473 p (by assumption) h
  rcases Nat.lt_or_ge p 42677 with h | h0
  · exact step 42473 42677 p (by assumption) h
  rcases Nat.lt_or_ge p 42853 with h | h0
  · exact step 42677 42853 p (by assumption) h
  rcases Nat.lt_or_ge p 43049 with h | h0
  · exact step 42853 43049 p (by assumption) h
  rcases Nat.lt_or_ge p 43237 with h | h0
  · exact step 43049 43237 p (by assumption) h
  rcases Nat.lt_or_ge p 43441 with h | h0
  · exact step 43237 43441 p (by assumption) h
  rcases Nat.lt_or_ge p 43649 with h | h0
  · exact step 43441 43649 p (by assumption) h
  rcases Nat.lt_or_ge p 43853 with h | h0
  · exact step 43649 43853 p (by assumption) h
  rcases Nat.lt_or_ge p 44053 with h | h0
  · exact step 43853 44053 p (by assumption) h
  rcases Nat.lt_or_ge p 44257 with h | h0
  · exact step 44053 44257 p (by assumption) h
  rcases Nat.lt_or_ge p 44453 with h | h0
  · exact step 44257 44453 p (by assumption) h
  rcases Nat.lt_or_ge p 44657 with h | h0
  · exact step 44453 44657 p (by assumption) h
  rcases Nat.lt_or_ge p 44809 with h | h0
  · exact step 44657 44809 p (by assumption) h
  rcases Nat.lt_or_ge p 45013 with h | h0
  · exact step 44809 45013 p (by assumption) h
  rcases Nat.lt_or_ge p 45197 with h | h0
  · exact step 45013 45197 p (by assumption) h
  rcases Nat.lt_or_ge p 45389 with h | h0
  · exact step 45197 45389 p (by assumption) h
  rcases Nat.lt_or_ge p 45589 with h | h0
  · exact step 45389 45589 p (by assumption) h
  rcases Nat.lt_or_ge p 45757 with h | h0
  · exact step 45589 45757 p (by assumption) h
  rcases Nat.lt_or_ge p 45953 with h | h0
  · exact step 45757 45953 p (by assumption) h
  rcases Nat.lt_or_ge p 46153 with h | h0
  · exact step 45953 46153 p (by assumption) h
  rcases Nat.lt_or_ge p 46349 with h | h0
  · exact step 46153 46349 p (by assumption) h
  rcases Nat.lt_or_ge p 46549 with h | h0
  · exact step 46349 46549 p (by assumption) h
  rcases Nat.lt_or_ge p 46757 with h | h0
  · exact step 46549 46757 p (by assumption) h
  rcases Nat.lt_or_ge p 46957 with h | h0
  · exact step 46757 46957 p (by assumption) h
  rcases Nat.lt_or_ge p 47161 with h | h0
  · exact step 46957 47161 p (by assumption) h
  rcases Nat.lt_or_ge p 47353 with h | h0
  · exact step 47161 47353 p (by assumption) h
  rcases Nat.lt_or_ge p 47569 with h | h0
  · exact step 47353 47569 p (by assumption) h
  rcases Nat.lt_or_ge p 47777 with h | h0
  · exact step 47569 47777 p (by assumption) h
  rcases Nat.lt_or_ge p 47981 with h | h0
  · exact step 47777 47981 p (by assumption) h
  rcases Nat.lt_or_ge p 48197 with h | h0
  · exact step 47981 48197 p (by assumption) h
  rcases Nat.lt_or_ge p 48413 with h | h0
  · exact step 48197 48413 p (by assumption) h
  rcases Nat.lt_or_ge p 48593 with h | h0
  · exact step 48413 48593 p (by assumption) h
  rcases Nat.lt_or_ge p 48809 with h | h0
  · exact step 48593 48809 p (by assumption) h
  exact step 48809 49009 p (by assumption) h1

theorem C49009 : ∀ p, 49009 ≤ p → p < 71713 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 49201 with h | h0
  · exact step 49009 49201 p (by assumption) h
  rcases Nat.lt_or_ge p 49417 with h | h0
  · exact step 49201 49417 p (by assumption) h
  rcases Nat.lt_or_ge p 49633 with h | h0
  · exact step 49417 49633 p (by assumption) h
  rcases Nat.lt_or_ge p 49853 with h | h0
  · exact step 49633 49853 p (by assumption) h
  rcases Nat.lt_or_ge p 50069 with h | h0
  · exact step 49853 50069 p (by assumption) h
  rcases Nat.lt_or_ge p 50273 with h | h0
  · exact step 50069 50273 p (by assumption) h
  rcases Nat.lt_or_ge p 50497 with h | h0
  · exact step 50273 50497 p (by assumption) h
  rcases Nat.lt_or_ge p 50593 with h | h0
  · exact step 50497 50593 p (by assumption) h
  rcases Nat.lt_or_ge p 50789 with h | h0
  · exact step 50593 50789 p (by assumption) h
  rcases Nat.lt_or_ge p 51001 with h | h0
  · exact step 50789 51001 p (by assumption) h
  rcases Nat.lt_or_ge p 51217 with h | h0
  · exact step 51001 51217 p (by assumption) h
  rcases Nat.lt_or_ge p 51437 with h | h0
  · exact step 51217 51437 p (by assumption) h
  rcases Nat.lt_or_ge p 51637 with h | h0
  · exact step 51437 51637 p (by assumption) h
  rcases Nat.lt_or_ge p 51853 with h | h0
  · exact step 51637 51853 p (by assumption) h
  rcases Nat.lt_or_ge p 52069 with h | h0
  · exact step 51853 52069 p (by assumption) h
  rcases Nat.lt_or_ge p 52289 with h | h0
  · exact step 52069 52289 p (by assumption) h
  rcases Nat.lt_or_ge p 52517 with h | h0
  · exact step 52289 52517 p (by assumption) h
  rcases Nat.lt_or_ge p 52733 with h | h0
  · exact step 52517 52733 p (by assumption) h
  rcases Nat.lt_or_ge p 52957 with h | h0
  · exact step 52733 52957 p (by assumption) h
  rcases Nat.lt_or_ge p 53173 with h | h0
  · exact step 52957 53173 p (by assumption) h
  rcases Nat.lt_or_ge p 53401 with h | h0
  · exact step 53173 53401 p (by assumption) h
  rcases Nat.lt_or_ge p 53629 with h | h0
  · exact step 53401 53629 p (by assumption) h
  rcases Nat.lt_or_ge p 53857 with h | h0
  · exact step 53629 53857 p (by assumption) h
  rcases Nat.lt_or_ge p 54049 with h | h0
  · exact step 53857 54049 p (by assumption) h
  rcases Nat.lt_or_ge p 54277 with h | h0
  · exact step 54049 54277 p (by assumption) h
  rcases Nat.lt_or_ge p 54497 with h | h0
  · exact step 54277 54497 p (by assumption) h
  rcases Nat.lt_or_ge p 54721 with h | h0
  · exact step 54497 54721 p (by assumption) h
  rcases Nat.lt_or_ge p 54949 with h | h0
  · exact step 54721 54949 p (by assumption) h
  rcases Nat.lt_or_ge p 55117 with h | h0
  · exact step 54949 55117 p (by assumption) h
  rcases Nat.lt_or_ge p 55337 with h | h0
  · exact step 55117 55337 p (by assumption) h
  rcases Nat.lt_or_ge p 55541 with h | h0
  · exact step 55337 55541 p (by assumption) h
  rcases Nat.lt_or_ge p 55733 with h | h0
  · exact step 55541 55733 p (by assumption) h
  rcases Nat.lt_or_ge p 55949 with h | h0
  · exact step 55733 55949 p (by assumption) h
  rcases Nat.lt_or_ge p 56149 with h | h0
  · exact step 55949 56149 p (by assumption) h
  rcases Nat.lt_or_ge p 56377 with h | h0
  · exact step 56149 56377 p (by assumption) h
  rcases Nat.lt_or_ge p 56597 with h | h0
  · exact step 56377 56597 p (by assumption) h
  rcases Nat.lt_or_ge p 56821 with h | h0
  · exact step 56597 56821 p (by assumption) h
  rcases Nat.lt_or_ge p 57041 with h | h0
  · exact step 56821 57041 p (by assumption) h
  rcases Nat.lt_or_ge p 57269 with h | h0
  · exact step 57041 57269 p (by assumption) h
  rcases Nat.lt_or_ge p 57493 with h | h0
  · exact step 57269 57493 p (by assumption) h
  rcases Nat.lt_or_ge p 57713 with h | h0
  · exact step 57493 57713 p (by assumption) h
  rcases Nat.lt_or_ge p 57917 with h | h0
  · exact step 57713 57917 p (by assumption) h
  rcases Nat.lt_or_ge p 58153 with h | h0
  · exact step 57917 58153 p (by assumption) h
  rcases Nat.lt_or_ge p 58393 with h | h0
  · exact step 58153 58393 p (by assumption) h
  rcases Nat.lt_or_ge p 58613 with h | h0
  · exact step 58393 58613 p (by assumption) h
  rcases Nat.lt_or_ge p 58789 with h | h0
  · exact step 58613 58789 p (by assumption) h
  rcases Nat.lt_or_ge p 59029 with h | h0
  · exact step 58789 59029 p (by assumption) h
  rcases Nat.lt_or_ge p 59233 with h | h0
  · exact step 59029 59233 p (by assumption) h
  rcases Nat.lt_or_ge p 59473 with h | h0
  · exact step 59233 59473 p (by assumption) h
  rcases Nat.lt_or_ge p 59693 with h | h0
  · exact step 59473 59693 p (by assumption) h
  rcases Nat.lt_or_ge p 59929 with h | h0
  · exact step 59693 59929 p (by assumption) h
  rcases Nat.lt_or_ge p 60169 with h | h0
  · exact step 59929 60169 p (by assumption) h
  rcases Nat.lt_or_ge p 60413 with h | h0
  · exact step 60169 60413 p (by assumption) h
  rcases Nat.lt_or_ge p 60649 with h | h0
  · exact step 60413 60649 p (by assumption) h
  rcases Nat.lt_or_ge p 60889 with h | h0
  · exact step 60649 60889 p (by assumption) h
  rcases Nat.lt_or_ge p 61129 with h | h0
  · exact step 60889 61129 p (by assumption) h
  rcases Nat.lt_or_ge p 61357 with h | h0
  · exact step 61129 61357 p (by assumption) h
  rcases Nat.lt_or_ge p 61561 with h | h0
  · exact step 61357 61561 p (by assumption) h
  rcases Nat.lt_or_ge p 61781 with h | h0
  · exact step 61561 61781 p (by assumption) h
  rcases Nat.lt_or_ge p 62017 with h | h0
  · exact step 61781 62017 p (by assumption) h
  rcases Nat.lt_or_ge p 62233 with h | h0
  · exact step 62017 62233 p (by assumption) h
  rcases Nat.lt_or_ge p 62477 with h | h0
  · exact step 62233 62477 p (by assumption) h
  rcases Nat.lt_or_ge p 62701 with h | h0
  · exact step 62477 62701 p (by assumption) h
  rcases Nat.lt_or_ge p 62929 with h | h0
  · exact step 62701 62929 p (by assumption) h
  rcases Nat.lt_or_ge p 63149 with h | h0
  · exact step 62929 63149 p (by assumption) h
  rcases Nat.lt_or_ge p 63397 with h | h0
  · exact step 63149 63397 p (by assumption) h
  rcases Nat.lt_or_ge p 63629 with h | h0
  · exact step 63397 63629 p (by assumption) h
  rcases Nat.lt_or_ge p 63857 with h | h0
  · exact step 63629 63857 p (by assumption) h
  rcases Nat.lt_or_ge p 64109 with h | h0
  · exact step 63857 64109 p (by assumption) h
  rcases Nat.lt_or_ge p 64333 with h | h0
  · exact step 64109 64333 p (by assumption) h
  rcases Nat.lt_or_ge p 64577 with h | h0
  · exact step 64333 64577 p (by assumption) h
  rcases Nat.lt_or_ge p 64817 with h | h0
  · exact step 64577 64817 p (by assumption) h
  rcases Nat.lt_or_ge p 65053 with h | h0
  · exact step 64817 65053 p (by assumption) h
  rcases Nat.lt_or_ge p 65293 with h | h0
  · exact step 65053 65293 p (by assumption) h
  rcases Nat.lt_or_ge p 65537 with h | h0
  · exact step 65293 65537 p (by assumption) h
  rcases Nat.lt_or_ge p 65789 with h | h0
  · exact step 65537 65789 p (by assumption) h
  rcases Nat.lt_or_ge p 66041 with h | h0
  · exact step 65789 66041 p (by assumption) h
  rcases Nat.lt_or_ge p 66293 with h | h0
  · exact step 66041 66293 p (by assumption) h
  rcases Nat.lt_or_ge p 66541 with h | h0
  · exact step 66293 66541 p (by assumption) h
  rcases Nat.lt_or_ge p 66797 with h | h0
  · exact step 66541 66797 p (by assumption) h
  rcases Nat.lt_or_ge p 67049 with h | h0
  · exact step 66797 67049 p (by assumption) h
  rcases Nat.lt_or_ge p 67289 with h | h0
  · exact step 67049 67289 p (by assumption) h
  rcases Nat.lt_or_ge p 67537 with h | h0
  · exact step 67289 67537 p (by assumption) h
  rcases Nat.lt_or_ge p 67789 with h | h0
  · exact step 67537 67789 p (by assumption) h
  rcases Nat.lt_or_ge p 68041 with h | h0
  · exact step 67789 68041 p (by assumption) h
  rcases Nat.lt_or_ge p 68281 with h | h0
  · exact step 68041 68281 p (by assumption) h
  rcases Nat.lt_or_ge p 68521 with h | h0
  · exact step 68281 68521 p (by assumption) h
  rcases Nat.lt_or_ge p 68777 with h | h0
  · exact step 68521 68777 p (by assumption) h
  rcases Nat.lt_or_ge p 69029 with h | h0
  · exact step 68777 69029 p (by assumption) h
  rcases Nat.lt_or_ge p 69257 with h | h0
  · exact step 69029 69257 p (by assumption) h
  rcases Nat.lt_or_ge p 69497 with h | h0
  · exact step 69257 69497 p (by assumption) h
  rcases Nat.lt_or_ge p 69737 with h | h0
  · exact step 69497 69737 p (by assumption) h
  rcases Nat.lt_or_ge p 70001 with h | h0
  · exact step 69737 70001 p (by assumption) h
  rcases Nat.lt_or_ge p 70249 with h | h0
  · exact step 70001 70249 p (by assumption) h
  rcases Nat.lt_or_ge p 70501 with h | h0
  · exact step 70249 70501 p (by assumption) h
  rcases Nat.lt_or_ge p 70753 with h | h0
  · exact step 70501 70753 p (by assumption) h
  rcases Nat.lt_or_ge p 70997 with h | h0
  · exact step 70753 70997 p (by assumption) h
  rcases Nat.lt_or_ge p 71261 with h | h0
  · exact step 70997 71261 p (by assumption) h
  rcases Nat.lt_or_ge p 71473 with h | h0
  · exact step 71261 71473 p (by assumption) h
  exact step 71473 71713 p (by assumption) h1

theorem C71713 : ∀ p, 71713 ≤ p → p < 99241 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 71941 with h | h0
  · exact step 71713 71941 p (by assumption) h
  rcases Nat.lt_or_ge p 72173 with h | h0
  · exact step 71941 72173 p (by assumption) h
  rcases Nat.lt_or_ge p 72421 with h | h0
  · exact step 72173 72421 p (by assumption) h
  rcases Nat.lt_or_ge p 72689 with h | h0
  · exact step 72421 72689 p (by assumption) h
  rcases Nat.lt_or_ge p 72953 with h | h0
  · exact step 72689 72953 p (by assumption) h
  rcases Nat.lt_or_ge p 73189 with h | h0
  · exact step 72953 73189 p (by assumption) h
  rcases Nat.lt_or_ge p 73453 with h | h0
  · exact step 73189 73453 p (by assumption) h
  rcases Nat.lt_or_ge p 73721 with h | h0
  · exact step 73453 73721 p (by assumption) h
  rcases Nat.lt_or_ge p 73973 with h | h0
  · exact step 73721 73973 p (by assumption) h
  rcases Nat.lt_or_ge p 74209 with h | h0
  · exact step 73973 74209 p (by assumption) h
  rcases Nat.lt_or_ge p 74453 with h | h0
  · exact step 74209 74453 p (by assumption) h
  rcases Nat.lt_or_ge p 74717 with h | h0
  · exact step 74453 74717 p (by assumption) h
  rcases Nat.lt_or_ge p 74941 with h | h0
  · exact step 74717 74941 p (by assumption) h
  rcases Nat.lt_or_ge p 75209 with h | h0
  · exact step 74941 75209 p (by assumption) h
  rcases Nat.lt_or_ge p 75437 with h | h0
  · exact step 75209 75437 p (by assumption) h
  rcases Nat.lt_or_ge p 75709 with h | h0
  · exact step 75437 75709 p (by assumption) h
  rcases Nat.lt_or_ge p 75941 with h | h0
  · exact step 75709 75941 p (by assumption) h
  rcases Nat.lt_or_ge p 76213 with h | h0
  · exact step 75941 76213 p (by assumption) h
  rcases Nat.lt_or_ge p 76481 with h | h0
  · exact step 76213 76481 p (by assumption) h
  rcases Nat.lt_or_ge p 76757 with h | h0
  · exact step 76481 76757 p (by assumption) h
  rcases Nat.lt_or_ge p 77029 with h | h0
  · exact step 76757 77029 p (by assumption) h
  rcases Nat.lt_or_ge p 77269 with h | h0
  · exact step 77029 77269 p (by assumption) h
  rcases Nat.lt_or_ge p 77521 with h | h0
  · exact step 77269 77521 p (by assumption) h
  rcases Nat.lt_or_ge p 77797 with h | h0
  · exact step 77521 77797 p (by assumption) h
  rcases Nat.lt_or_ge p 78049 with h | h0
  · exact step 77797 78049 p (by assumption) h
  rcases Nat.lt_or_ge p 78317 with h | h0
  · exact step 78049 78317 p (by assumption) h
  rcases Nat.lt_or_ge p 78593 with h | h0
  · exact step 78317 78593 p (by assumption) h
  rcases Nat.lt_or_ge p 78857 with h | h0
  · exact step 78593 78857 p (by assumption) h
  rcases Nat.lt_or_ge p 79133 with h | h0
  · exact step 78857 79133 p (by assumption) h
  rcases Nat.lt_or_ge p 79397 with h | h0
  · exact step 79133 79397 p (by assumption) h
  rcases Nat.lt_or_ge p 79669 with h | h0
  · exact step 79397 79669 p (by assumption) h
  rcases Nat.lt_or_ge p 79901 with h | h0
  · exact step 79669 79901 p (by assumption) h
  rcases Nat.lt_or_ge p 80177 with h | h0
  · exact step 79901 80177 p (by assumption) h
  rcases Nat.lt_or_ge p 80449 with h | h0
  · exact step 80177 80449 p (by assumption) h
  rcases Nat.lt_or_ge p 80713 with h | h0
  · exact step 80449 80713 p (by assumption) h
  rcases Nat.lt_or_ge p 80989 with h | h0
  · exact step 80713 80989 p (by assumption) h
  rcases Nat.lt_or_ge p 81233 with h | h0
  · exact step 80989 81233 p (by assumption) h
  rcases Nat.lt_or_ge p 81517 with h | h0
  · exact step 81233 81517 p (by assumption) h
  rcases Nat.lt_or_ge p 81773 with h | h0
  · exact step 81517 81773 p (by assumption) h
  rcases Nat.lt_or_ge p 82037 with h | h0
  · exact step 81773 82037 p (by assumption) h
  rcases Nat.lt_or_ge p 82301 with h | h0
  · exact step 82037 82301 p (by assumption) h
  rcases Nat.lt_or_ge p 82561 with h | h0
  · exact step 82301 82561 p (by assumption) h
  rcases Nat.lt_or_ge p 82837 with h | h0
  · exact step 82561 82837 p (by assumption) h
  rcases Nat.lt_or_ge p 83117 with h | h0
  · exact step 82837 83117 p (by assumption) h
  rcases Nat.lt_or_ge p 83401 with h | h0
  · exact step 83117 83401 p (by assumption) h
  rcases Nat.lt_or_ge p 83689 with h | h0
  · exact step 83401 83689 p (by assumption) h
  rcases Nat.lt_or_ge p 83969 with h | h0
  · exact step 83689 83969 p (by assumption) h
  rcases Nat.lt_or_ge p 84229 with h | h0
  · exact step 83969 84229 p (by assumption) h
  rcases Nat.lt_or_ge p 84509 with h | h0
  · exact step 84229 84509 p (by assumption) h
  rcases Nat.lt_or_ge p 84793 with h | h0
  · exact step 84509 84793 p (by assumption) h
  rcases Nat.lt_or_ge p 85081 with h | h0
  · exact step 84793 85081 p (by assumption) h
  rcases Nat.lt_or_ge p 85369 with h | h0
  · exact step 85081 85369 p (by assumption) h
  rcases Nat.lt_or_ge p 85661 with h | h0
  · exact step 85369 85661 p (by assumption) h
  rcases Nat.lt_or_ge p 85933 with h | h0
  · exact step 85661 85933 p (by assumption) h
  rcases Nat.lt_or_ge p 86209 with h | h0
  · exact step 85933 86209 p (by assumption) h
  rcases Nat.lt_or_ge p 86501 with h | h0
  · exact step 86209 86501 p (by assumption) h
  rcases Nat.lt_or_ge p 86753 with h | h0
  · exact step 86501 86753 p (by assumption) h
  rcases Nat.lt_or_ge p 87041 with h | h0
  · exact step 86753 87041 p (by assumption) h
  rcases Nat.lt_or_ge p 87317 with h | h0
  · exact step 87041 87317 p (by assumption) h
  rcases Nat.lt_or_ge p 87589 with h | h0
  · exact step 87317 87589 p (by assumption) h
  rcases Nat.lt_or_ge p 87881 with h | h0
  · exact step 87589 87881 p (by assumption) h
  rcases Nat.lt_or_ge p 88177 with h | h0
  · exact step 87881 88177 p (by assumption) h
  rcases Nat.lt_or_ge p 88469 with h | h0
  · exact step 88177 88469 p (by assumption) h
  rcases Nat.lt_or_ge p 88741 with h | h0
  · exact step 88469 88741 p (by assumption) h
  rcases Nat.lt_or_ge p 89021 with h | h0
  · exact step 88741 89021 p (by assumption) h
  rcases Nat.lt_or_ge p 89317 with h | h0
  · exact step 89021 89317 p (by assumption) h
  rcases Nat.lt_or_ge p 89597 with h | h0
  · exact step 89317 89597 p (by assumption) h
  rcases Nat.lt_or_ge p 89849 with h | h0
  · exact step 89597 89849 p (by assumption) h
  rcases Nat.lt_or_ge p 90121 with h | h0
  · exact step 89849 90121 p (by assumption) h
  rcases Nat.lt_or_ge p 90401 with h | h0
  · exact step 90121 90401 p (by assumption) h
  rcases Nat.lt_or_ge p 90697 with h | h0
  · exact step 90401 90697 p (by assumption) h
  rcases Nat.lt_or_ge p 90997 with h | h0
  · exact step 90697 90997 p (by assumption) h
  rcases Nat.lt_or_ge p 91297 with h | h0
  · exact step 90997 91297 p (by assumption) h
  rcases Nat.lt_or_ge p 91577 with h | h0
  · exact step 91297 91577 p (by assumption) h
  rcases Nat.lt_or_ge p 91873 with h | h0
  · exact step 91577 91873 p (by assumption) h
  rcases Nat.lt_or_ge p 92173 with h | h0
  · exact step 91873 92173 p (by assumption) h
  rcases Nat.lt_or_ge p 92461 with h | h0
  · exact step 92173 92461 p (by assumption) h
  rcases Nat.lt_or_ge p 92761 with h | h0
  · exact step 92461 92761 p (by assumption) h
  rcases Nat.lt_or_ge p 93053 with h | h0
  · exact step 92761 93053 p (by assumption) h
  rcases Nat.lt_or_ge p 93337 with h | h0
  · exact step 93053 93337 p (by assumption) h
  rcases Nat.lt_or_ge p 93637 with h | h0
  · exact step 93337 93637 p (by assumption) h
  rcases Nat.lt_or_ge p 93941 with h | h0
  · exact step 93637 93941 p (by assumption) h
  rcases Nat.lt_or_ge p 94229 with h | h0
  · exact step 93941 94229 p (by assumption) h
  rcases Nat.lt_or_ge p 94529 with h | h0
  · exact step 94229 94529 p (by assumption) h
  rcases Nat.lt_or_ge p 94793 with h | h0
  · exact step 94529 94793 p (by assumption) h
  rcases Nat.lt_or_ge p 95093 with h | h0
  · exact step 94793 95093 p (by assumption) h
  rcases Nat.lt_or_ge p 95401 with h | h0
  · exact step 95093 95401 p (by assumption) h
  rcases Nat.lt_or_ge p 95701 with h | h0
  · exact step 95401 95701 p (by assumption) h
  rcases Nat.lt_or_ge p 96001 with h | h0
  · exact step 95701 96001 p (by assumption) h
  rcases Nat.lt_or_ge p 96293 with h | h0
  · exact step 96001 96293 p (by assumption) h
  rcases Nat.lt_or_ge p 96601 with h | h0
  · exact step 96293 96601 p (by assumption) h
  rcases Nat.lt_or_ge p 96893 with h | h0
  · exact step 96601 96893 p (by assumption) h
  rcases Nat.lt_or_ge p 97177 with h | h0
  · exact step 96893 97177 p (by assumption) h
  rcases Nat.lt_or_ge p 97453 with h | h0
  · exact step 97177 97453 p (by assumption) h
  rcases Nat.lt_or_ge p 97729 with h | h0
  · exact step 97453 97729 p (by assumption) h
  rcases Nat.lt_or_ge p 98041 with h | h0
  · exact step 97729 98041 p (by assumption) h
  rcases Nat.lt_or_ge p 98321 with h | h0
  · exact step 98041 98321 p (by assumption) h
  rcases Nat.lt_or_ge p 98621 with h | h0
  · exact step 98321 98621 p (by assumption) h
  rcases Nat.lt_or_ge p 98929 with h | h0
  · exact step 98621 98929 p (by assumption) h
  exact step 98929 99241 p (by assumption) h1

theorem C99241 : ∀ p, 99241 ≤ p → p < 131129 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 99529 with h | h0
  · exact step 99241 99529 p (by assumption) h
  rcases Nat.lt_or_ge p 99833 with h | h0
  · exact step 99529 99833 p (by assumption) h
  rcases Nat.lt_or_ge p 100129 with h | h0
  · exact step 99833 100129 p (by assumption) h
  rcases Nat.lt_or_ge p 100417 with h | h0
  · exact step 100129 100417 p (by assumption) h
  rcases Nat.lt_or_ge p 100733 with h | h0
  · exact step 100417 100733 p (by assumption) h
  rcases Nat.lt_or_ge p 101021 with h | h0
  · exact step 100733 101021 p (by assumption) h
  rcases Nat.lt_or_ge p 101333 with h | h0
  · exact step 101021 101333 p (by assumption) h
  rcases Nat.lt_or_ge p 101641 with h | h0
  · exact step 101333 101641 p (by assumption) h
  rcases Nat.lt_or_ge p 101957 with h | h0
  · exact step 101641 101957 p (by assumption) h
  rcases Nat.lt_or_ge p 102253 with h | h0
  · exact step 101957 102253 p (by assumption) h
  rcases Nat.lt_or_ge p 102533 with h | h0
  · exact step 102253 102533 p (by assumption) h
  rcases Nat.lt_or_ge p 102841 with h | h0
  · exact step 102533 102841 p (by assumption) h
  rcases Nat.lt_or_ge p 103141 with h | h0
  · exact step 102841 103141 p (by assumption) h
  rcases Nat.lt_or_ge p 103457 with h | h0
  · exact step 103141 103457 p (by assumption) h
  rcases Nat.lt_or_ge p 103769 with h | h0
  · exact step 103457 103769 p (by assumption) h
  rcases Nat.lt_or_ge p 104089 with h | h0
  · exact step 103769 104089 p (by assumption) h
  rcases Nat.lt_or_ge p 104393 with h | h0
  · exact step 104089 104393 p (by assumption) h
  rcases Nat.lt_or_ge p 104701 with h | h0
  · exact step 104393 104701 p (by assumption) h
  rcases Nat.lt_or_ge p 104953 with h | h0
  · exact step 104701 104953 p (by assumption) h
  rcases Nat.lt_or_ge p 105269 with h | h0
  · exact step 104953 105269 p (by assumption) h
  rcases Nat.lt_or_ge p 105557 with h | h0
  · exact step 105269 105557 p (by assumption) h
  rcases Nat.lt_or_ge p 105829 with h | h0
  · exact step 105557 105829 p (by assumption) h
  rcases Nat.lt_or_ge p 106129 with h | h0
  · exact step 105829 106129 p (by assumption) h
  rcases Nat.lt_or_ge p 106453 with h | h0
  · exact step 106129 106453 p (by assumption) h
  rcases Nat.lt_or_ge p 106753 with h | h0
  · exact step 106453 106753 p (by assumption) h
  rcases Nat.lt_or_ge p 107077 with h | h0
  · exact step 106753 107077 p (by assumption) h
  rcases Nat.lt_or_ge p 107377 with h | h0
  · exact step 107077 107377 p (by assumption) h
  rcases Nat.lt_or_ge p 107693 with h | h0
  · exact step 107377 107693 p (by assumption) h
  rcases Nat.lt_or_ge p 108013 with h | h0
  · exact step 107693 108013 p (by assumption) h
  rcases Nat.lt_or_ge p 108301 with h | h0
  · exact step 108013 108301 p (by assumption) h
  rcases Nat.lt_or_ge p 108557 with h | h0
  · exact step 108301 108557 p (by assumption) h
  rcases Nat.lt_or_ge p 108881 with h | h0
  · exact step 108557 108881 p (by assumption) h
  rcases Nat.lt_or_ge p 109201 with h | h0
  · exact step 108881 109201 p (by assumption) h
  rcases Nat.lt_or_ge p 109517 with h | h0
  · exact step 109201 109517 p (by assumption) h
  rcases Nat.lt_or_ge p 109841 with h | h0
  · exact step 109517 109841 p (by assumption) h
  rcases Nat.lt_or_ge p 110161 with h | h0
  · exact step 109841 110161 p (by assumption) h
  rcases Nat.lt_or_ge p 110477 with h | h0
  · exact step 110161 110477 p (by assumption) h
  rcases Nat.lt_or_ge p 110777 with h | h0
  · exact step 110477 110777 p (by assumption) h
  rcases Nat.lt_or_ge p 111109 with h | h0
  · exact step 110777 111109 p (by assumption) h
  rcases Nat.lt_or_ge p 111409 with h | h0
  · exact step 111109 111409 p (by assumption) h
  rcases Nat.lt_or_ge p 111733 with h | h0
  · exact step 111409 111733 p (by assumption) h
  rcases Nat.lt_or_ge p 112061 with h | h0
  · exact step 111733 112061 p (by assumption) h
  rcases Nat.lt_or_ge p 112361 with h | h0
  · exact step 112061 112361 p (by assumption) h
  rcases Nat.lt_or_ge p 112657 with h | h0
  · exact step 112361 112657 p (by assumption) h
  rcases Nat.lt_or_ge p 112921 with h | h0
  · exact step 112657 112921 p (by assumption) h
  rcases Nat.lt_or_ge p 113233 with h | h0
  · exact step 112921 113233 p (by assumption) h
  rcases Nat.lt_or_ge p 113557 with h | h0
  · exact step 113233 113557 p (by assumption) h
  rcases Nat.lt_or_ge p 113837 with h | h0
  · exact step 113557 113837 p (by assumption) h
  rcases Nat.lt_or_ge p 114161 with h | h0
  · exact step 113837 114161 p (by assumption) h
  rcases Nat.lt_or_ge p 114493 with h | h0
  · exact step 114161 114493 p (by assumption) h
  rcases Nat.lt_or_ge p 114809 with h | h0
  · exact step 114493 114809 p (by assumption) h
  rcases Nat.lt_or_ge p 115133 with h | h0
  · exact step 114809 115133 p (by assumption) h
  rcases Nat.lt_or_ge p 115469 with h | h0
  · exact step 115133 115469 p (by assumption) h
  rcases Nat.lt_or_ge p 115793 with h | h0
  · exact step 115469 115793 p (by assumption) h
  rcases Nat.lt_or_ge p 116113 with h | h0
  · exact step 115793 116113 p (by assumption) h
  rcases Nat.lt_or_ge p 116437 with h | h0
  · exact step 116113 116437 p (by assumption) h
  rcases Nat.lt_or_ge p 116741 with h | h0
  · exact step 116437 116741 p (by assumption) h
  rcases Nat.lt_or_ge p 117053 with h | h0
  · exact step 116741 117053 p (by assumption) h
  rcases Nat.lt_or_ge p 117389 with h | h0
  · exact step 117053 117389 p (by assumption) h
  rcases Nat.lt_or_ge p 117721 with h | h0
  · exact step 117389 117721 p (by assumption) h
  rcases Nat.lt_or_ge p 118061 with h | h0
  · exact step 117721 118061 p (by assumption) h
  rcases Nat.lt_or_ge p 118373 with h | h0
  · exact step 118061 118373 p (by assumption) h
  rcases Nat.lt_or_ge p 118717 with h | h0
  · exact step 118373 118717 p (by assumption) h
  rcases Nat.lt_or_ge p 119057 with h | h0
  · exact step 118717 119057 p (by assumption) h
  rcases Nat.lt_or_ge p 119389 with h | h0
  · exact step 119057 119389 p (by assumption) h
  rcases Nat.lt_or_ge p 119701 with h | h0
  · exact step 119389 119701 p (by assumption) h
  rcases Nat.lt_or_ge p 120041 with h | h0
  · exact step 119701 120041 p (by assumption) h
  rcases Nat.lt_or_ge p 120349 with h | h0
  · exact step 120041 120349 p (by assumption) h
  rcases Nat.lt_or_ge p 120689 with h | h0
  · exact step 120349 120689 p (by assumption) h
  rcases Nat.lt_or_ge p 121021 with h | h0
  · exact step 120689 121021 p (by assumption) h
  rcases Nat.lt_or_ge p 121357 with h | h0
  · exact step 121021 121357 p (by assumption) h
  rcases Nat.lt_or_ge p 121697 with h | h0
  · exact step 121357 121697 p (by assumption) h
  rcases Nat.lt_or_ge p 122041 with h | h0
  · exact step 121697 122041 p (by assumption) h
  rcases Nat.lt_or_ge p 122389 with h | h0
  · exact step 122041 122389 p (by assumption) h
  rcases Nat.lt_or_ge p 122701 with h | h0
  · exact step 122389 122701 p (by assumption) h
  rcases Nat.lt_or_ge p 123049 with h | h0
  · exact step 122701 123049 p (by assumption) h
  rcases Nat.lt_or_ge p 123397 with h | h0
  · exact step 123049 123397 p (by assumption) h
  rcases Nat.lt_or_ge p 123737 with h | h0
  · exact step 123397 123737 p (by assumption) h
  rcases Nat.lt_or_ge p 124021 with h | h0
  · exact step 123737 124021 p (by assumption) h
  rcases Nat.lt_or_ge p 124349 with h | h0
  · exact step 124021 124349 p (by assumption) h
  rcases Nat.lt_or_ge p 124693 with h | h0
  · exact step 124349 124693 p (by assumption) h
  rcases Nat.lt_or_ge p 125029 with h | h0
  · exact step 124693 125029 p (by assumption) h
  rcases Nat.lt_or_ge p 125353 with h | h0
  · exact step 125029 125353 p (by assumption) h
  rcases Nat.lt_or_ge p 125693 with h | h0
  · exact step 125353 125693 p (by assumption) h
  rcases Nat.lt_or_ge p 126041 with h | h0
  · exact step 125693 126041 p (by assumption) h
  rcases Nat.lt_or_ge p 126349 with h | h0
  · exact step 126041 126349 p (by assumption) h
  rcases Nat.lt_or_ge p 126653 with h | h0
  · exact step 126349 126653 p (by assumption) h
  rcases Nat.lt_or_ge p 126989 with h | h0
  · exact step 126653 126989 p (by assumption) h
  rcases Nat.lt_or_ge p 127321 with h | h0
  · exact step 126989 127321 p (by assumption) h
  rcases Nat.lt_or_ge p 127669 with h | h0
  · exact step 127321 127669 p (by assumption) h
  rcases Nat.lt_or_ge p 128021 with h | h0
  · exact step 127669 128021 p (by assumption) h
  rcases Nat.lt_or_ge p 128377 with h | h0
  · exact step 128021 128377 p (by assumption) h
  rcases Nat.lt_or_ge p 128717 with h | h0
  · exact step 128377 128717 p (by assumption) h
  rcases Nat.lt_or_ge p 129061 with h | h0
  · exact step 128717 129061 p (by assumption) h
  rcases Nat.lt_or_ge p 129401 with h | h0
  · exact step 129061 129401 p (by assumption) h
  rcases Nat.lt_or_ge p 129757 with h | h0
  · exact step 129401 129757 p (by assumption) h
  rcases Nat.lt_or_ge p 130073 with h | h0
  · exact step 129757 130073 p (by assumption) h
  rcases Nat.lt_or_ge p 130409 with h | h0
  · exact step 130073 130409 p (by assumption) h
  rcases Nat.lt_or_ge p 130769 with h | h0
  · exact step 130409 130769 p (by assumption) h
  exact step 130769 131129 p (by assumption) h1

theorem C131129 : ∀ p, 131129 ≤ p → p < 167677 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 131489 with h | h0
  · exact step 131129 131489 p (by assumption) h
  rcases Nat.lt_or_ge p 131849 with h | h0
  · exact step 131489 131849 p (by assumption) h
  rcases Nat.lt_or_ge p 132173 with h | h0
  · exact step 131849 132173 p (by assumption) h
  rcases Nat.lt_or_ge p 132533 with h | h0
  · exact step 132173 132533 p (by assumption) h
  rcases Nat.lt_or_ge p 132893 with h | h0
  · exact step 132533 132893 p (by assumption) h
  rcases Nat.lt_or_ge p 133253 with h | h0
  · exact step 132893 133253 p (by assumption) h
  rcases Nat.lt_or_ge p 133597 with h | h0
  · exact step 133253 133597 p (by assumption) h
  rcases Nat.lt_or_ge p 133949 with h | h0
  · exact step 133597 133949 p (by assumption) h
  rcases Nat.lt_or_ge p 134293 with h | h0
  · exact step 133949 134293 p (by assumption) h
  rcases Nat.lt_or_ge p 134609 with h | h0
  · exact step 134293 134609 p (by assumption) h
  rcases Nat.lt_or_ge p 134921 with h | h0
  · exact step 134609 134921 p (by assumption) h
  rcases Nat.lt_or_ge p 135281 with h | h0
  · exact step 134921 135281 p (by assumption) h
  rcases Nat.lt_or_ge p 135637 with h | h0
  · exact step 135281 135637 p (by assumption) h
  rcases Nat.lt_or_ge p 135977 with h | h0
  · exact step 135637 135977 p (by assumption) h
  rcases Nat.lt_or_ge p 136337 with h | h0
  · exact step 135977 136337 p (by assumption) h
  rcases Nat.lt_or_ge p 136693 with h | h0
  · exact step 136337 136693 p (by assumption) h
  rcases Nat.lt_or_ge p 137029 with h | h0
  · exact step 136693 137029 p (by assumption) h
  rcases Nat.lt_or_ge p 137393 with h | h0
  · exact step 137029 137393 p (by assumption) h
  rcases Nat.lt_or_ge p 137737 with h | h0
  · exact step 137393 137737 p (by assumption) h
  rcases Nat.lt_or_ge p 138101 with h | h0
  · exact step 137737 138101 p (by assumption) h
  rcases Nat.lt_or_ge p 138469 with h | h0
  · exact step 138101 138469 p (by assumption) h
  rcases Nat.lt_or_ge p 138841 with h | h0
  · exact step 138469 138841 p (by assumption) h
  rcases Nat.lt_or_ge p 139201 with h | h0
  · exact step 138841 139201 p (by assumption) h
  rcases Nat.lt_or_ge p 139537 with h | h0
  · exact step 139201 139537 p (by assumption) h
  rcases Nat.lt_or_ge p 139901 with h | h0
  · exact step 139537 139901 p (by assumption) h
  rcases Nat.lt_or_ge p 140269 with h | h0
  · exact step 139901 140269 p (by assumption) h
  rcases Nat.lt_or_ge p 140629 with h | h0
  · exact step 140269 140629 p (by assumption) h
  rcases Nat.lt_or_ge p 140989 with h | h0
  · exact step 140629 140989 p (by assumption) h
  rcases Nat.lt_or_ge p 141353 with h | h0
  · exact step 140989 141353 p (by assumption) h
  rcases Nat.lt_or_ge p 141709 with h | h0
  · exact step 141353 141709 p (by assumption) h
  rcases Nat.lt_or_ge p 142061 with h | h0
  · exact step 141709 142061 p (by assumption) h
  rcases Nat.lt_or_ge p 142433 with h | h0
  · exact step 142061 142433 p (by assumption) h
  rcases Nat.lt_or_ge p 142789 with h | h0
  · exact step 142433 142789 p (by assumption) h
  rcases Nat.lt_or_ge p 143141 with h | h0
  · exact step 142789 143141 p (by assumption) h
  rcases Nat.lt_or_ge p 143513 with h | h0
  · exact step 143141 143513 p (by assumption) h
  rcases Nat.lt_or_ge p 143881 with h | h0
  · exact step 143513 143881 p (by assumption) h
  rcases Nat.lt_or_ge p 144253 with h | h0
  · exact step 143881 144253 p (by assumption) h
  rcases Nat.lt_or_ge p 144629 with h | h0
  · exact step 144253 144629 p (by assumption) h
  rcases Nat.lt_or_ge p 145009 with h | h0
  · exact step 144629 145009 p (by assumption) h
  rcases Nat.lt_or_ge p 145381 with h | h0
  · exact step 145009 145381 p (by assumption) h
  rcases Nat.lt_or_ge p 145757 with h | h0
  · exact step 145381 145757 p (by assumption) h
  rcases Nat.lt_or_ge p 146117 with h | h0
  · exact step 145757 146117 p (by assumption) h
  rcases Nat.lt_or_ge p 146477 with h | h0
  · exact step 146117 146477 p (by assumption) h
  rcases Nat.lt_or_ge p 146857 with h | h0
  · exact step 146477 146857 p (by assumption) h
  rcases Nat.lt_or_ge p 147229 with h | h0
  · exact step 146857 147229 p (by assumption) h
  rcases Nat.lt_or_ge p 147557 with h | h0
  · exact step 147229 147557 p (by assumption) h
  rcases Nat.lt_or_ge p 147937 with h | h0
  · exact step 147557 147937 p (by assumption) h
  rcases Nat.lt_or_ge p 148301 with h | h0
  · exact step 147937 148301 p (by assumption) h
  rcases Nat.lt_or_ge p 148669 with h | h0
  · exact step 148301 148669 p (by assumption) h
  rcases Nat.lt_or_ge p 149053 with h | h0
  · exact step 148669 149053 p (by assumption) h
  rcases Nat.lt_or_ge p 149417 with h | h0
  · exact step 149053 149417 p (by assumption) h
  rcases Nat.lt_or_ge p 149749 with h | h0
  · exact step 149417 149749 p (by assumption) h
  rcases Nat.lt_or_ge p 150097 with h | h0
  · exact step 149749 150097 p (by assumption) h
  rcases Nat.lt_or_ge p 150473 with h | h0
  · exact step 150097 150473 p (by assumption) h
  rcases Nat.lt_or_ge p 150833 with h | h0
  · exact step 150473 150833 p (by assumption) h
  rcases Nat.lt_or_ge p 151213 with h | h0
  · exact step 150833 151213 p (by assumption) h
  rcases Nat.lt_or_ge p 151597 with h | h0
  · exact step 151213 151597 p (by assumption) h
  rcases Nat.lt_or_ge p 151969 with h | h0
  · exact step 151597 151969 p (by assumption) h
  rcases Nat.lt_or_ge p 152297 with h | h0
  · exact step 151969 152297 p (by assumption) h
  rcases Nat.lt_or_ge p 152681 with h | h0
  · exact step 152297 152681 p (by assumption) h
  rcases Nat.lt_or_ge p 153001 with h | h0
  · exact step 152681 153001 p (by assumption) h
  rcases Nat.lt_or_ge p 153353 with h | h0
  · exact step 153001 153353 p (by assumption) h
  rcases Nat.lt_or_ge p 153733 with h | h0
  · exact step 153353 153733 p (by assumption) h
  rcases Nat.lt_or_ge p 154097 with h | h0
  · exact step 153733 154097 p (by assumption) h
  rcases Nat.lt_or_ge p 154417 with h | h0
  · exact step 154097 154417 p (by assumption) h
  rcases Nat.lt_or_ge p 154789 with h | h0
  · exact step 154417 154789 p (by assumption) h
  rcases Nat.lt_or_ge p 155161 with h | h0
  · exact step 154789 155161 p (by assumption) h
  rcases Nat.lt_or_ge p 155537 with h | h0
  · exact step 155161 155537 p (by assumption) h
  rcases Nat.lt_or_ge p 155921 with h | h0
  · exact step 155537 155921 p (by assumption) h
  rcases Nat.lt_or_ge p 156269 with h | h0
  · exact step 155921 156269 p (by assumption) h
  rcases Nat.lt_or_ge p 156641 with h | h0
  · exact step 156269 156641 p (by assumption) h
  rcases Nat.lt_or_ge p 157013 with h | h0
  · exact step 156641 157013 p (by assumption) h
  rcases Nat.lt_or_ge p 157393 with h | h0
  · exact step 157013 157393 p (by assumption) h
  rcases Nat.lt_or_ge p 157769 with h | h0
  · exact step 157393 157769 p (by assumption) h
  rcases Nat.lt_or_ge p 158161 with h | h0
  · exact step 157769 158161 p (by assumption) h
  rcases Nat.lt_or_ge p 158537 with h | h0
  · exact step 158161 158537 p (by assumption) h
  rcases Nat.lt_or_ge p 158909 with h | h0
  · exact step 158537 158909 p (by assumption) h
  rcases Nat.lt_or_ge p 159293 with h | h0
  · exact step 158909 159293 p (by assumption) h
  rcases Nat.lt_or_ge p 159673 with h | h0
  · exact step 159293 159673 p (by assumption) h
  rcases Nat.lt_or_ge p 160049 with h | h0
  · exact step 159673 160049 p (by assumption) h
  rcases Nat.lt_or_ge p 160441 with h | h0
  · exact step 160049 160441 p (by assumption) h
  rcases Nat.lt_or_ge p 160841 with h | h0
  · exact step 160441 160841 p (by assumption) h
  rcases Nat.lt_or_ge p 161237 with h | h0
  · exact step 160841 161237 p (by assumption) h
  rcases Nat.lt_or_ge p 161573 with h | h0
  · exact step 161237 161573 p (by assumption) h
  rcases Nat.lt_or_ge p 161969 with h | h0
  · exact step 161573 161969 p (by assumption) h
  rcases Nat.lt_or_ge p 162293 with h | h0
  · exact step 161969 162293 p (by assumption) h
  rcases Nat.lt_or_ge p 162677 with h | h0
  · exact step 162293 162677 p (by assumption) h
  rcases Nat.lt_or_ge p 163061 with h | h0
  · exact step 162677 163061 p (by assumption) h
  rcases Nat.lt_or_ge p 163433 with h | h0
  · exact step 163061 163433 p (by assumption) h
  rcases Nat.lt_or_ge p 163789 with h | h0
  · exact step 163433 163789 p (by assumption) h
  rcases Nat.lt_or_ge p 164173 with h | h0
  · exact step 163789 164173 p (by assumption) h
  rcases Nat.lt_or_ge p 164569 with h | h0
  · exact step 164173 164569 p (by assumption) h
  rcases Nat.lt_or_ge p 164953 with h | h0
  · exact step 164569 164953 p (by assumption) h
  rcases Nat.lt_or_ge p 165349 with h | h0
  · exact step 164953 165349 p (by assumption) h
  rcases Nat.lt_or_ge p 165749 with h | h0
  · exact step 165349 165749 p (by assumption) h
  rcases Nat.lt_or_ge p 166081 with h | h0
  · exact step 165749 166081 p (by assumption) h
  rcases Nat.lt_or_ge p 166457 with h | h0
  · exact step 166081 166457 p (by assumption) h
  rcases Nat.lt_or_ge p 166861 with h | h0
  · exact step 166457 166861 p (by assumption) h
  rcases Nat.lt_or_ge p 167269 with h | h0
  · exact step 166861 167269 p (by assumption) h
  exact step 167269 167677 p (by assumption) h1

theorem C167677 : ∀ p, 167677 ≤ p → p < 208837 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 168037 with h | h0
  · exact step 167677 168037 p (by assumption) h
  rcases Nat.lt_or_ge p 168433 with h | h0
  · exact step 168037 168433 p (by assumption) h
  rcases Nat.lt_or_ge p 168781 with h | h0
  · exact step 168433 168781 p (by assumption) h
  rcases Nat.lt_or_ge p 169181 with h | h0
  · exact step 168781 169181 p (by assumption) h
  rcases Nat.lt_or_ge p 169553 with h | h0
  · exact step 169181 169553 p (by assumption) h
  rcases Nat.lt_or_ge p 169957 with h | h0
  · exact step 169553 169957 p (by assumption) h
  rcases Nat.lt_or_ge p 170369 with h | h0
  · exact step 169957 170369 p (by assumption) h
  rcases Nat.lt_or_ge p 170777 with h | h0
  · exact step 170369 170777 p (by assumption) h
  rcases Nat.lt_or_ge p 171169 with h | h0
  · exact step 170777 171169 p (by assumption) h
  rcases Nat.lt_or_ge p 171553 with h | h0
  · exact step 171169 171553 p (by assumption) h
  rcases Nat.lt_or_ge p 171937 with h | h0
  · exact step 171553 171937 p (by assumption) h
  rcases Nat.lt_or_ge p 172321 with h | h0
  · exact step 171937 172321 p (by assumption) h
  rcases Nat.lt_or_ge p 172721 with h | h0
  · exact step 172321 172721 p (by assumption) h
  rcases Nat.lt_or_ge p 173081 with h | h0
  · exact step 172721 173081 p (by assumption) h
  rcases Nat.lt_or_ge p 173497 with h | h0
  · exact step 173081 173497 p (by assumption) h
  rcases Nat.lt_or_ge p 173909 with h | h0
  · exact step 173497 173909 p (by assumption) h
  rcases Nat.lt_or_ge p 174289 with h | h0
  · exact step 173909 174289 p (by assumption) h
  rcases Nat.lt_or_ge p 174673 with h | h0
  · exact step 174289 174673 p (by assumption) h
  rcases Nat.lt_or_ge p 175081 with h | h0
  · exact step 174673 175081 p (by assumption) h
  rcases Nat.lt_or_ge p 175493 with h | h0
  · exact step 175081 175493 p (by assumption) h
  rcases Nat.lt_or_ge p 175909 with h | h0
  · exact step 175493 175909 p (by assumption) h
  rcases Nat.lt_or_ge p 176321 with h | h0
  · exact step 175909 176321 p (by assumption) h
  rcases Nat.lt_or_ge p 176713 with h | h0
  · exact step 176321 176713 p (by assumption) h
  rcases Nat.lt_or_ge p 177113 with h | h0
  · exact step 176713 177113 p (by assumption) h
  rcases Nat.lt_or_ge p 177533 with h | h0
  · exact step 177113 177533 p (by assumption) h
  rcases Nat.lt_or_ge p 177953 with h | h0
  · exact step 177533 177953 p (by assumption) h
  rcases Nat.lt_or_ge p 178361 with h | h0
  · exact step 177953 178361 p (by assumption) h
  rcases Nat.lt_or_ge p 178781 with h | h0
  · exact step 178361 178781 p (by assumption) h
  rcases Nat.lt_or_ge p 179173 with h | h0
  · exact step 178781 179173 p (by assumption) h
  rcases Nat.lt_or_ge p 179593 with h | h0
  · exact step 179173 179593 p (by assumption) h
  rcases Nat.lt_or_ge p 180001 with h | h0
  · exact step 179593 180001 p (by assumption) h
  rcases Nat.lt_or_ge p 180413 with h | h0
  · exact step 180001 180413 p (by assumption) h
  rcases Nat.lt_or_ge p 180797 with h | h0
  · exact step 180413 180797 p (by assumption) h
  rcases Nat.lt_or_ge p 181213 with h | h0
  · exact step 180797 181213 p (by assumption) h
  rcases Nat.lt_or_ge p 181609 with h | h0
  · exact step 181213 181609 p (by assumption) h
  rcases Nat.lt_or_ge p 182029 with h | h0
  · exact step 181609 182029 p (by assumption) h
  rcases Nat.lt_or_ge p 182453 with h | h0
  · exact step 182029 182453 p (by assumption) h
  rcases Nat.lt_or_ge p 182857 with h | h0
  · exact step 182453 182857 p (by assumption) h
  rcases Nat.lt_or_ge p 183089 with h | h0
  · exact step 182857 183089 p (by assumption) h
  rcases Nat.lt_or_ge p 183509 with h | h0
  · exact step 183089 183509 p (by assumption) h
  rcases Nat.lt_or_ge p 183917 with h | h0
  · exact step 183509 183917 p (by assumption) h
  rcases Nat.lt_or_ge p 184337 with h | h0
  · exact step 183917 184337 p (by assumption) h
  rcases Nat.lt_or_ge p 184753 with h | h0
  · exact step 184337 184753 p (by assumption) h
  rcases Nat.lt_or_ge p 185177 with h | h0
  · exact step 184753 185177 p (by assumption) h
  rcases Nat.lt_or_ge p 185593 with h | h0
  · exact step 185177 185593 p (by assumption) h
  rcases Nat.lt_or_ge p 186013 with h | h0
  · exact step 185593 186013 p (by assumption) h
  rcases Nat.lt_or_ge p 186437 with h | h0
  · exact step 186013 186437 p (by assumption) h
  rcases Nat.lt_or_ge p 186841 with h | h0
  · exact step 186437 186841 p (by assumption) h
  rcases Nat.lt_or_ge p 187273 with h | h0
  · exact step 186841 187273 p (by assumption) h
  rcases Nat.lt_or_ge p 187669 with h | h0
  · exact step 187273 187669 p (by assumption) h
  rcases Nat.lt_or_ge p 188029 with h | h0
  · exact step 187669 188029 p (by assumption) h
  rcases Nat.lt_or_ge p 188437 with h | h0
  · exact step 188029 188437 p (by assumption) h
  rcases Nat.lt_or_ge p 188869 with h | h0
  · exact step 188437 188869 p (by assumption) h
  rcases Nat.lt_or_ge p 189257 with h | h0
  · exact step 188869 189257 p (by assumption) h
  rcases Nat.lt_or_ge p 189661 with h | h0
  · exact step 189257 189661 p (by assumption) h
  rcases Nat.lt_or_ge p 190093 with h | h0
  · exact step 189661 190093 p (by assumption) h
  rcases Nat.lt_or_ge p 190409 with h | h0
  · exact step 190093 190409 p (by assumption) h
  rcases Nat.lt_or_ge p 190837 with h | h0
  · exact step 190409 190837 p (by assumption) h
  rcases Nat.lt_or_ge p 191249 with h | h0
  · exact step 190837 191249 p (by assumption) h
  rcases Nat.lt_or_ge p 191677 with h | h0
  · exact step 191249 191677 p (by assumption) h
  rcases Nat.lt_or_ge p 192113 with h | h0
  · exact step 191677 192113 p (by assumption) h
  rcases Nat.lt_or_ge p 192529 with h | h0
  · exact step 192113 192529 p (by assumption) h
  rcases Nat.lt_or_ge p 192961 with h | h0
  · exact step 192529 192961 p (by assumption) h
  rcases Nat.lt_or_ge p 193393 with h | h0
  · exact step 192961 193393 p (by assumption) h
  rcases Nat.lt_or_ge p 193813 with h | h0
  · exact step 193393 193813 p (by assumption) h
  rcases Nat.lt_or_ge p 194197 with h | h0
  · exact step 193813 194197 p (by assumption) h
  rcases Nat.lt_or_ge p 194609 with h | h0
  · exact step 194197 194609 p (by assumption) h
  rcases Nat.lt_or_ge p 195049 with h | h0
  · exact step 194609 195049 p (by assumption) h
  rcases Nat.lt_or_ge p 195469 with h | h0
  · exact step 195049 195469 p (by assumption) h
  rcases Nat.lt_or_ge p 195893 with h | h0
  · exact step 195469 195893 p (by assumption) h
  rcases Nat.lt_or_ge p 196277 with h | h0
  · exact step 195893 196277 p (by assumption) h
  rcases Nat.lt_or_ge p 196717 with h | h0
  · exact step 196277 196717 p (by assumption) h
  rcases Nat.lt_or_ge p 197137 with h | h0
  · exact step 196717 197137 p (by assumption) h
  rcases Nat.lt_or_ge p 197573 with h | h0
  · exact step 197137 197573 p (by assumption) h
  rcases Nat.lt_or_ge p 198017 with h | h0
  · exact step 197573 198017 p (by assumption) h
  rcases Nat.lt_or_ge p 198461 with h | h0
  · exact step 198017 198461 p (by assumption) h
  rcases Nat.lt_or_ge p 198901 with h | h0
  · exact step 198461 198901 p (by assumption) h
  rcases Nat.lt_or_ge p 199337 with h | h0
  · exact step 198901 199337 p (by assumption) h
  rcases Nat.lt_or_ge p 199777 with h | h0
  · exact step 199337 199777 p (by assumption) h
  rcases Nat.lt_or_ge p 200201 with h | h0
  · exact step 199777 200201 p (by assumption) h
  rcases Nat.lt_or_ge p 200609 with h | h0
  · exact step 200201 200609 p (by assumption) h
  rcases Nat.lt_or_ge p 201049 with h | h0
  · exact step 200609 201049 p (by assumption) h
  rcases Nat.lt_or_ge p 201497 with h | h0
  · exact step 201049 201497 p (by assumption) h
  rcases Nat.lt_or_ge p 201937 with h | h0
  · exact step 201497 201937 p (by assumption) h
  rcases Nat.lt_or_ge p 202381 with h | h0
  · exact step 201937 202381 p (by assumption) h
  rcases Nat.lt_or_ge p 202817 with h | h0
  · exact step 202381 202817 p (by assumption) h
  rcases Nat.lt_or_ge p 203249 with h | h0
  · exact step 202817 203249 p (by assumption) h
  rcases Nat.lt_or_ge p 203669 with h | h0
  · exact step 203249 203669 p (by assumption) h
  rcases Nat.lt_or_ge p 204101 with h | h0
  · exact step 203669 204101 p (by assumption) h
  rcases Nat.lt_or_ge p 204521 with h | h0
  · exact step 204101 204521 p (by assumption) h
  rcases Nat.lt_or_ge p 204973 with h | h0
  · exact step 204521 204973 p (by assumption) h
  rcases Nat.lt_or_ge p 205421 with h | h0
  · exact step 204973 205421 p (by assumption) h
  rcases Nat.lt_or_ge p 205837 with h | h0
  · exact step 205421 205837 p (by assumption) h
  rcases Nat.lt_or_ge p 206281 with h | h0
  · exact step 205837 206281 p (by assumption) h
  rcases Nat.lt_or_ge p 206641 with h | h0
  · exact step 206281 206641 p (by assumption) h
  rcases Nat.lt_or_ge p 207073 with h | h0
  · exact step 206641 207073 p (by assumption) h
  rcases Nat.lt_or_ge p 207521 with h | h0
  · exact step 207073 207521 p (by assumption) h
  rcases Nat.lt_or_ge p 207973 with h | h0
  · exact step 207521 207973 p (by assumption) h
  rcases Nat.lt_or_ge p 208409 with h | h0
  · exact step 207973 208409 p (by assumption) h
  exact step 208409 208837 p (by assumption) h1

theorem C208837 : ∀ p, 208837 ≤ p → p < 254873 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 209269 with h | h0
  · exact step 208837 209269 p (by assumption) h
  rcases Nat.lt_or_ge p 209717 with h | h0
  · exact step 209269 209717 p (by assumption) h
  rcases Nat.lt_or_ge p 210173 with h | h0
  · exact step 209717 210173 p (by assumption) h
  rcases Nat.lt_or_ge p 210601 with h | h0
  · exact step 210173 210601 p (by assumption) h
  rcases Nat.lt_or_ge p 211049 with h | h0
  · exact step 210601 211049 p (by assumption) h
  rcases Nat.lt_or_ge p 211501 with h | h0
  · exact step 211049 211501 p (by assumption) h
  rcases Nat.lt_or_ge p 211949 with h | h0
  · exact step 211501 211949 p (by assumption) h
  rcases Nat.lt_or_ge p 212369 with h | h0
  · exact step 211949 212369 p (by assumption) h
  rcases Nat.lt_or_ge p 212801 with h | h0
  · exact step 212369 212801 p (by assumption) h
  rcases Nat.lt_or_ge p 213253 with h | h0
  · exact step 212801 213253 p (by assumption) h
  rcases Nat.lt_or_ge p 213713 with h | h0
  · exact step 213253 213713 p (by assumption) h
  rcases Nat.lt_or_ge p 214141 with h | h0
  · exact step 213713 214141 p (by assumption) h
  rcases Nat.lt_or_ge p 214589 with h | h0
  · exact step 214141 214589 p (by assumption) h
  rcases Nat.lt_or_ge p 214993 with h | h0
  · exact step 214589 214993 p (by assumption) h
  rcases Nat.lt_or_ge p 215417 with h | h0
  · exact step 214993 215417 p (by assumption) h
  rcases Nat.lt_or_ge p 215857 with h | h0
  · exact step 215417 215857 p (by assumption) h
  rcases Nat.lt_or_ge p 216317 with h | h0
  · exact step 215857 216317 p (by assumption) h
  rcases Nat.lt_or_ge p 216781 with h | h0
  · exact step 216317 216781 p (by assumption) h
  rcases Nat.lt_or_ge p 217241 with h | h0
  · exact step 216781 217241 p (by assumption) h
  rcases Nat.lt_or_ge p 217697 with h | h0
  · exact step 217241 217697 p (by assumption) h
  rcases Nat.lt_or_ge p 218149 with h | h0
  · exact step 217697 218149 p (by assumption) h
  rcases Nat.lt_or_ge p 218549 with h | h0
  · exact step 218149 218549 p (by assumption) h
  rcases Nat.lt_or_ge p 219001 with h | h0
  · exact step 218549 219001 p (by assumption) h
  rcases Nat.lt_or_ge p 219437 with h | h0
  · exact step 219001 219437 p (by assumption) h
  rcases Nat.lt_or_ge p 219889 with h | h0
  · exact step 219437 219889 p (by assumption) h
  rcases Nat.lt_or_ge p 220357 with h | h0
  · exact step 219889 220357 p (by assumption) h
  rcases Nat.lt_or_ge p 220793 with h | h0
  · exact step 220357 220793 p (by assumption) h
  rcases Nat.lt_or_ge p 221261 with h | h0
  · exact step 220793 221261 p (by assumption) h
  rcases Nat.lt_or_ge p 221729 with h | h0
  · exact step 221261 221729 p (by assumption) h
  rcases Nat.lt_or_ge p 222197 with h | h0
  · exact step 221729 222197 p (by assumption) h
  rcases Nat.lt_or_ge p 222613 with h | h0
  · exact step 222197 222613 p (by assumption) h
  rcases Nat.lt_or_ge p 223061 with h | h0
  · exact step 222613 223061 p (by assumption) h
  rcases Nat.lt_or_ge p 223529 with h | h0
  · exact step 223061 223529 p (by assumption) h
  rcases Nat.lt_or_ge p 223969 with h | h0
  · exact step 223529 223969 p (by assumption) h
  rcases Nat.lt_or_ge p 224429 with h | h0
  · exact step 223969 224429 p (by assumption) h
  rcases Nat.lt_or_ge p 224897 with h | h0
  · exact step 224429 224897 p (by assumption) h
  rcases Nat.lt_or_ge p 225353 with h | h0
  · exact step 224897 225353 p (by assumption) h
  rcases Nat.lt_or_ge p 225821 with h | h0
  · exact step 225353 225821 p (by assumption) h
  rcases Nat.lt_or_ge p 226241 with h | h0
  · exact step 225821 226241 p (by assumption) h
  rcases Nat.lt_or_ge p 226697 with h | h0
  · exact step 226241 226697 p (by assumption) h
  rcases Nat.lt_or_ge p 227153 with h | h0
  · exact step 226697 227153 p (by assumption) h
  rcases Nat.lt_or_ge p 227629 with h | h0
  · exact step 227153 227629 p (by assumption) h
  rcases Nat.lt_or_ge p 228097 with h | h0
  · exact step 227629 228097 p (by assumption) h
  rcases Nat.lt_or_ge p 228521 with h | h0
  · exact step 228097 228521 p (by assumption) h
  rcases Nat.lt_or_ge p 228989 with h | h0
  · exact step 228521 228989 p (by assumption) h
  rcases Nat.lt_or_ge p 229433 with h | h0
  · exact step 228989 229433 p (by assumption) h
  rcases Nat.lt_or_ge p 229897 with h | h0
  · exact step 229433 229897 p (by assumption) h
  rcases Nat.lt_or_ge p 230369 with h | h0
  · exact step 229897 230369 p (by assumption) h
  rcases Nat.lt_or_ge p 230833 with h | h0
  · exact step 230369 230833 p (by assumption) h
  rcases Nat.lt_or_ge p 231293 with h | h0
  · exact step 230833 231293 p (by assumption) h
  rcases Nat.lt_or_ge p 231709 with h | h0
  · exact step 231293 231709 p (by assumption) h
  rcases Nat.lt_or_ge p 232189 with h | h0
  · exact step 231709 232189 p (by assumption) h
  rcases Nat.lt_or_ge p 232669 with h | h0
  · exact step 232189 232669 p (by assumption) h
  rcases Nat.lt_or_ge p 233141 with h | h0
  · exact step 232669 233141 p (by assumption) h
  rcases Nat.lt_or_ge p 233621 with h | h0
  · exact step 233141 233621 p (by assumption) h
  rcases Nat.lt_or_ge p 234089 with h | h0
  · exact step 233621 234089 p (by assumption) h
  rcases Nat.lt_or_ge p 234541 with h | h0
  · exact step 234089 234541 p (by assumption) h
  rcases Nat.lt_or_ge p 235013 with h | h0
  · exact step 234541 235013 p (by assumption) h
  rcases Nat.lt_or_ge p 235493 with h | h0
  · exact step 235013 235493 p (by assumption) h
  rcases Nat.lt_or_ge p 235901 with h | h0
  · exact step 235493 235901 p (by assumption) h
  rcases Nat.lt_or_ge p 236381 with h | h0
  · exact step 235901 236381 p (by assumption) h
  rcases Nat.lt_or_ge p 236813 with h | h0
  · exact step 236381 236813 p (by assumption) h
  rcases Nat.lt_or_ge p 237277 with h | h0
  · exact step 236813 237277 p (by assumption) h
  rcases Nat.lt_or_ge p 237749 with h | h0
  · exact step 237277 237749 p (by assumption) h
  rcases Nat.lt_or_ge p 238229 with h | h0
  · exact step 237749 238229 p (by assumption) h
  rcases Nat.lt_or_ge p 238709 with h | h0
  · exact step 238229 238709 p (by assumption) h
  rcases Nat.lt_or_ge p 239137 with h | h0
  · exact step 238709 239137 p (by assumption) h
  rcases Nat.lt_or_ge p 239597 with h | h0
  · exact step 239137 239597 p (by assumption) h
  rcases Nat.lt_or_ge p 240073 with h | h0
  · exact step 239597 240073 p (by assumption) h
  rcases Nat.lt_or_ge p 240517 with h | h0
  · exact step 240073 240517 p (by assumption) h
  rcases Nat.lt_or_ge p 240997 with h | h0
  · exact step 240517 240997 p (by assumption) h
  rcases Nat.lt_or_ge p 241469 with h | h0
  · exact step 240997 241469 p (by assumption) h
  rcases Nat.lt_or_ge p 241921 with h | h0
  · exact step 241469 241921 p (by assumption) h
  rcases Nat.lt_or_ge p 242393 with h | h0
  · exact step 241921 242393 p (by assumption) h
  rcases Nat.lt_or_ge p 242873 with h | h0
  · exact step 242393 242873 p (by assumption) h
  rcases Nat.lt_or_ge p 243301 with h | h0
  · exact step 242873 243301 p (by assumption) h
  rcases Nat.lt_or_ge p 243781 with h | h0
  · exact step 243301 243781 p (by assumption) h
  rcases Nat.lt_or_ge p 244261 with h | h0
  · exact step 243781 244261 p (by assumption) h
  rcases Nat.lt_or_ge p 244753 with h | h0
  · exact step 244261 244753 p (by assumption) h
  rcases Nat.lt_or_ge p 245209 with h | h0
  · exact step 244753 245209 p (by assumption) h
  rcases Nat.lt_or_ge p 245681 with h | h0
  · exact step 245209 245681 p (by assumption) h
  rcases Nat.lt_or_ge p 246173 with h | h0
  · exact step 245681 246173 p (by assumption) h
  rcases Nat.lt_or_ge p 246661 with h | h0
  · exact step 246173 246661 p (by assumption) h
  rcases Nat.lt_or_ge p 247141 with h | h0
  · exact step 246661 247141 p (by assumption) h
  rcases Nat.lt_or_ge p 247633 with h | h0
  · exact step 247141 247633 p (by assumption) h
  rcases Nat.lt_or_ge p 248117 with h | h0
  · exact step 247633 248117 p (by assumption) h
  rcases Nat.lt_or_ge p 248609 with h | h0
  · exact step 248117 248609 p (by assumption) h
  rcases Nat.lt_or_ge p 249097 with h | h0
  · exact step 248609 249097 p (by assumption) h
  rcases Nat.lt_or_ge p 249593 with h | h0
  · exact step 249097 249593 p (by assumption) h
  rcases Nat.lt_or_ge p 250073 with h | h0
  · exact step 249593 250073 p (by assumption) h
  rcases Nat.lt_or_ge p 250501 with h | h0
  · exact step 250073 250501 p (by assumption) h
  rcases Nat.lt_or_ge p 250993 with h | h0
  · exact step 250501 250993 p (by assumption) h
  rcases Nat.lt_or_ge p 251477 with h | h0
  · exact step 250993 251477 p (by assumption) h
  rcases Nat.lt_or_ge p 251969 with h | h0
  · exact step 251477 251969 p (by assumption) h
  rcases Nat.lt_or_ge p 252457 with h | h0
  · exact step 251969 252457 p (by assumption) h
  rcases Nat.lt_or_ge p 252949 with h | h0
  · exact step 252457 252949 p (by assumption) h
  rcases Nat.lt_or_ge p 253433 with h | h0
  · exact step 252949 253433 p (by assumption) h
  rcases Nat.lt_or_ge p 253909 with h | h0
  · exact step 253433 253909 p (by assumption) h
  rcases Nat.lt_or_ge p 254389 with h | h0
  · exact step 253909 254389 p (by assumption) h
  exact step 254389 254873 p (by assumption) h1

theorem C254873 : ∀ p, 254873 ≤ p → p < 305633 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 255361 with h | h0
  · exact step 254873 255361 p (by assumption) h
  rcases Nat.lt_or_ge p 255841 with h | h0
  · exact step 255361 255841 p (by assumption) h
  rcases Nat.lt_or_ge p 256337 with h | h0
  · exact step 255841 256337 p (by assumption) h
  rcases Nat.lt_or_ge p 256813 with h | h0
  · exact step 256337 256813 p (by assumption) h
  rcases Nat.lt_or_ge p 257297 with h | h0
  · exact step 256813 257297 p (by assumption) h
  rcases Nat.lt_or_ge p 257797 with h | h0
  · exact step 257297 257797 p (by assumption) h
  rcases Nat.lt_or_ge p 258277 with h | h0
  · exact step 257797 258277 p (by assumption) h
  rcases Nat.lt_or_ge p 258737 with h | h0
  · exact step 258277 258737 p (by assumption) h
  rcases Nat.lt_or_ge p 259229 with h | h0
  · exact step 258737 259229 p (by assumption) h
  rcases Nat.lt_or_ge p 259733 with h | h0
  · exact step 259229 259733 p (by assumption) h
  rcases Nat.lt_or_ge p 260213 with h | h0
  · exact step 259733 260213 p (by assumption) h
  rcases Nat.lt_or_ge p 260717 with h | h0
  · exact step 260213 260717 p (by assumption) h
  rcases Nat.lt_or_ge p 261169 with h | h0
  · exact step 260717 261169 p (by assumption) h
  rcases Nat.lt_or_ge p 261673 with h | h0
  · exact step 261169 261673 p (by assumption) h
  rcases Nat.lt_or_ge p 262153 with h | h0
  · exact step 261673 262153 p (by assumption) h
  rcases Nat.lt_or_ge p 262657 with h | h0
  · exact step 262153 262657 p (by assumption) h
  rcases Nat.lt_or_ge p 263129 with h | h0
  · exact step 262657 263129 p (by assumption) h
  rcases Nat.lt_or_ge p 263621 with h | h0
  · exact step 263129 263621 p (by assumption) h
  rcases Nat.lt_or_ge p 264133 with h | h0
  · exact step 263621 264133 p (by assumption) h
  rcases Nat.lt_or_ge p 264637 with h | h0
  · exact step 264133 264637 p (by assumption) h
  rcases Nat.lt_or_ge p 265141 with h | h0
  · exact step 264637 265141 p (by assumption) h
  rcases Nat.lt_or_ge p 265621 with h | h0
  · exact step 265141 265621 p (by assumption) h
  rcases Nat.lt_or_ge p 266129 with h | h0
  · exact step 265621 266129 p (by assumption) h
  rcases Nat.lt_or_ge p 266641 with h | h0
  · exact step 266129 266641 p (by assumption) h
  rcases Nat.lt_or_ge p 267133 with h | h0
  · exact step 266641 267133 p (by assumption) h
  rcases Nat.lt_or_ge p 267649 with h | h0
  · exact step 267133 267649 p (by assumption) h
  rcases Nat.lt_or_ge p 268153 with h | h0
  · exact step 267649 268153 p (by assumption) h
  rcases Nat.lt_or_ge p 268661 with h | h0
  · exact step 268153 268661 p (by assumption) h
  rcases Nat.lt_or_ge p 269177 with h | h0
  · exact step 268661 269177 p (by assumption) h
  rcases Nat.lt_or_ge p 269641 with h | h0
  · exact step 269177 269641 p (by assumption) h
  rcases Nat.lt_or_ge p 270157 with h | h0
  · exact step 269641 270157 p (by assumption) h
  rcases Nat.lt_or_ge p 270653 with h | h0
  · exact step 270157 270653 p (by assumption) h
  rcases Nat.lt_or_ge p 271169 with h | h0
  · exact step 270653 271169 p (by assumption) h
  rcases Nat.lt_or_ge p 271657 with h | h0
  · exact step 271169 271657 p (by assumption) h
  rcases Nat.lt_or_ge p 272141 with h | h0
  · exact step 271657 272141 p (by assumption) h
  rcases Nat.lt_or_ge p 272621 with h | h0
  · exact step 272141 272621 p (by assumption) h
  rcases Nat.lt_or_ge p 273113 with h | h0
  · exact step 272621 273113 p (by assumption) h
  rcases Nat.lt_or_ge p 273629 with h | h0
  · exact step 273113 273629 p (by assumption) h
  rcases Nat.lt_or_ge p 274121 with h | h0
  · exact step 273629 274121 p (by assumption) h
  rcases Nat.lt_or_ge p 274609 with h | h0
  · exact step 274121 274609 p (by assumption) h
  rcases Nat.lt_or_ge p 275129 with h | h0
  · exact step 274609 275129 p (by assumption) h
  rcases Nat.lt_or_ge p 275641 with h | h0
  · exact step 275129 275641 p (by assumption) h
  rcases Nat.lt_or_ge p 276137 with h | h0
  · exact step 275641 276137 p (by assumption) h
  rcases Nat.lt_or_ge p 276637 with h | h0
  · exact step 276137 276637 p (by assumption) h
  rcases Nat.lt_or_ge p 277157 with h | h0
  · exact step 276637 277157 p (by assumption) h
  rcases Nat.lt_or_ge p 277657 with h | h0
  · exact step 277157 277657 p (by assumption) h
  rcases Nat.lt_or_ge p 278177 with h | h0
  · exact step 277657 278177 p (by assumption) h
  rcases Nat.lt_or_ge p 278701 with h | h0
  · exact step 278177 278701 p (by assumption) h
  rcases Nat.lt_or_ge p 279221 with h | h0
  · exact step 278701 279221 p (by assumption) h
  rcases Nat.lt_or_ge p 279709 with h | h0
  · exact step 279221 279709 p (by assumption) h
  rcases Nat.lt_or_ge p 280229 with h | h0
  · exact step 279709 280229 p (by assumption) h
  rcases Nat.lt_or_ge p 280729 with h | h0
  · exact step 280229 280729 p (by assumption) h
  rcases Nat.lt_or_ge p 281249 with h | h0
  · exact step 280729 281249 p (by assumption) h
  rcases Nat.lt_or_ge p 281777 with h | h0
  · exact step 281249 281777 p (by assumption) h
  rcases Nat.lt_or_ge p 282281 with h | h0
  · exact step 281777 282281 p (by assumption) h
  rcases Nat.lt_or_ge p 282809 with h | h0
  · exact step 282281 282809 p (by assumption) h
  rcases Nat.lt_or_ge p 283289 with h | h0
  · exact step 282809 283289 p (by assumption) h
  rcases Nat.lt_or_ge p 283817 with h | h0
  · exact step 283289 283817 p (by assumption) h
  rcases Nat.lt_or_ge p 284341 with h | h0
  · exact step 283817 284341 p (by assumption) h
  rcases Nat.lt_or_ge p 284857 with h | h0
  · exact step 284341 284857 p (by assumption) h
  rcases Nat.lt_or_ge p 285377 with h | h0
  · exact step 284857 285377 p (by assumption) h
  rcases Nat.lt_or_ge p 285841 with h | h0
  · exact step 285377 285841 p (by assumption) h
  rcases Nat.lt_or_ge p 286369 with h | h0
  · exact step 285841 286369 p (by assumption) h
  rcases Nat.lt_or_ge p 286873 with h | h0
  · exact step 286369 286873 p (by assumption) h
  rcases Nat.lt_or_ge p 287393 with h | h0
  · exact step 286873 287393 p (by assumption) h
  rcases Nat.lt_or_ge p 287921 with h | h0
  · exact step 287393 287921 p (by assumption) h
  rcases Nat.lt_or_ge p 288433 with h | h0
  · exact step 287921 288433 p (by assumption) h
  rcases Nat.lt_or_ge p 288929 with h | h0
  · exact step 288433 288929 p (by assumption) h
  rcases Nat.lt_or_ge p 289453 with h | h0
  · exact step 288929 289453 p (by assumption) h
  rcases Nat.lt_or_ge p 289973 with h | h0
  · exact step 289453 289973 p (by assumption) h
  rcases Nat.lt_or_ge p 290509 with h | h0
  · exact step 289973 290509 p (by assumption) h
  rcases Nat.lt_or_ge p 291041 with h | h0
  · exact step 290509 291041 p (by assumption) h
  rcases Nat.lt_or_ge p 291569 with h | h0
  · exact step 291041 291569 p (by assumption) h
  rcases Nat.lt_or_ge p 292093 with h | h0
  · exact step 291569 292093 p (by assumption) h
  rcases Nat.lt_or_ge p 292601 with h | h0
  · exact step 292093 292601 p (by assumption) h
  rcases Nat.lt_or_ge p 293129 with h | h0
  · exact step 292601 293129 p (by assumption) h
  rcases Nat.lt_or_ge p 293633 with h | h0
  · exact step 293129 293633 p (by assumption) h
  rcases Nat.lt_or_ge p 294169 with h | h0
  · exact step 293633 294169 p (by assumption) h
  rcases Nat.lt_or_ge p 294673 with h | h0
  · exact step 294169 294673 p (by assumption) h
  rcases Nat.lt_or_ge p 295201 with h | h0
  · exact step 294673 295201 p (by assumption) h
  rcases Nat.lt_or_ge p 295693 with h | h0
  · exact step 295201 295693 p (by assumption) h
  rcases Nat.lt_or_ge p 296221 with h | h0
  · exact step 295693 296221 p (by assumption) h
  rcases Nat.lt_or_ge p 296753 with h | h0
  · exact step 296221 296753 p (by assumption) h
  rcases Nat.lt_or_ge p 297289 with h | h0
  · exact step 296753 297289 p (by assumption) h
  rcases Nat.lt_or_ge p 297833 with h | h0
  · exact step 297289 297833 p (by assumption) h
  rcases Nat.lt_or_ge p 298373 with h | h0
  · exact step 297833 298373 p (by assumption) h
  rcases Nat.lt_or_ge p 298897 with h | h0
  · exact step 298373 298897 p (by assumption) h
  rcases Nat.lt_or_ge p 299417 with h | h0
  · exact step 298897 299417 p (by assumption) h
  rcases Nat.lt_or_ge p 299941 with h | h0
  · exact step 299417 299941 p (by assumption) h
  rcases Nat.lt_or_ge p 300481 with h | h0
  · exact step 299941 300481 p (by assumption) h
  rcases Nat.lt_or_ge p 301013 with h | h0
  · exact step 300481 301013 p (by assumption) h
  rcases Nat.lt_or_ge p 301501 with h | h0
  · exact step 301013 301501 p (by assumption) h
  rcases Nat.lt_or_ge p 302009 with h | h0
  · exact step 301501 302009 p (by assumption) h
  rcases Nat.lt_or_ge p 302513 with h | h0
  · exact step 302009 302513 p (by assumption) h
  rcases Nat.lt_or_ge p 303053 with h | h0
  · exact step 302513 303053 p (by assumption) h
  rcases Nat.lt_or_ge p 303593 with h | h0
  · exact step 303053 303593 p (by assumption) h
  rcases Nat.lt_or_ge p 304081 with h | h0
  · exact step 303593 304081 p (by assumption) h
  rcases Nat.lt_or_ge p 304609 with h | h0
  · exact step 304081 304609 p (by assumption) h
  rcases Nat.lt_or_ge p 305113 with h | h0
  · exact step 304609 305113 p (by assumption) h
  exact step 305113 305633 p (by assumption) h1

theorem C305633 : ∀ p, 305633 ≤ p → p < 360869 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 306169 with h | h0
  · exact step 305633 306169 p (by assumption) h
  rcases Nat.lt_or_ge p 306701 with h | h0
  · exact step 306169 306701 p (by assumption) h
  rcases Nat.lt_or_ge p 307253 with h | h0
  · exact step 306701 307253 p (by assumption) h
  rcases Nat.lt_or_ge p 307733 with h | h0
  · exact step 307253 307733 p (by assumption) h
  rcases Nat.lt_or_ge p 308249 with h | h0
  · exact step 307733 308249 p (by assumption) h
  rcases Nat.lt_or_ge p 308801 with h | h0
  · exact step 308249 308801 p (by assumption) h
  rcases Nat.lt_or_ge p 309317 with h | h0
  · exact step 308801 309317 p (by assumption) h
  rcases Nat.lt_or_ge p 309857 with h | h0
  · exact step 309317 309857 p (by assumption) h
  rcases Nat.lt_or_ge p 310397 with h | h0
  · exact step 309857 310397 p (by assumption) h
  rcases Nat.lt_or_ge p 310949 with h | h0
  · exact step 310397 310949 p (by assumption) h
  rcases Nat.lt_or_ge p 311473 with h | h0
  · exact step 310949 311473 p (by assumption) h
  rcases Nat.lt_or_ge p 312029 with h | h0
  · exact step 311473 312029 p (by assumption) h
  rcases Nat.lt_or_ge p 312581 with h | h0
  · exact step 312029 312581 p (by assumption) h
  rcases Nat.lt_or_ge p 313133 with h | h0
  · exact step 312581 313133 p (by assumption) h
  rcases Nat.lt_or_ge p 313669 with h | h0
  · exact step 313133 313669 p (by assumption) h
  rcases Nat.lt_or_ge p 314213 with h | h0
  · exact step 313669 314213 p (by assumption) h
  rcases Nat.lt_or_ge p 314761 with h | h0
  · exact step 314213 314761 p (by assumption) h
  rcases Nat.lt_or_ge p 315313 with h | h0
  · exact step 314761 315313 p (by assumption) h
  rcases Nat.lt_or_ge p 315857 with h | h0
  · exact step 315313 315857 p (by assumption) h
  rcases Nat.lt_or_ge p 316373 with h | h0
  · exact step 315857 316373 p (by assumption) h
  rcases Nat.lt_or_ge p 316861 with h | h0
  · exact step 316373 316861 p (by assumption) h
  rcases Nat.lt_or_ge p 317353 with h | h0
  · exact step 316861 317353 p (by assumption) h
  rcases Nat.lt_or_ge p 317857 with h | h0
  · exact step 317353 317857 p (by assumption) h
  rcases Nat.lt_or_ge p 318377 with h | h0
  · exact step 317857 318377 p (by assumption) h
  rcases Nat.lt_or_ge p 318917 with h | h0
  · exact step 318377 318917 p (by assumption) h
  rcases Nat.lt_or_ge p 319477 with h | h0
  · exact step 318917 319477 p (by assumption) h
  rcases Nat.lt_or_ge p 320041 with h | h0
  · exact step 319477 320041 p (by assumption) h
  rcases Nat.lt_or_ge p 320561 with h | h0
  · exact step 320041 320561 p (by assumption) h
  rcases Nat.lt_or_ge p 321109 with h | h0
  · exact step 320561 321109 p (by assumption) h
  rcases Nat.lt_or_ge p 321661 with h | h0
  · exact step 321109 321661 p (by assumption) h
  rcases Nat.lt_or_ge p 322213 with h | h0
  · exact step 321661 322213 p (by assumption) h
  rcases Nat.lt_or_ge p 322769 with h | h0
  · exact step 322213 322769 p (by assumption) h
  rcases Nat.lt_or_ge p 323333 with h | h0
  · exact step 322769 323333 p (by assumption) h
  rcases Nat.lt_or_ge p 323837 with h | h0
  · exact step 323333 323837 p (by assumption) h
  rcases Nat.lt_or_ge p 324397 with h | h0
  · exact step 323837 324397 p (by assumption) h
  rcases Nat.lt_or_ge p 324953 with h | h0
  · exact step 324397 324953 p (by assumption) h
  rcases Nat.lt_or_ge p 325517 with h | h0
  · exact step 324953 325517 p (by assumption) h
  rcases Nat.lt_or_ge p 326057 with h | h0
  · exact step 325517 326057 p (by assumption) h
  rcases Nat.lt_or_ge p 326617 with h | h0
  · exact step 326057 326617 p (by assumption) h
  rcases Nat.lt_or_ge p 327133 with h | h0
  · exact step 326617 327133 p (by assumption) h
  rcases Nat.lt_or_ge p 327689 with h | h0
  · exact step 327133 327689 p (by assumption) h
  rcases Nat.lt_or_ge p 328249 with h | h0
  · exact step 327689 328249 p (by assumption) h
  rcases Nat.lt_or_ge p 328813 with h | h0
  · exact step 328249 328813 p (by assumption) h
  rcases Nat.lt_or_ge p 329333 with h | h0
  · exact step 328813 329333 p (by assumption) h
  rcases Nat.lt_or_ge p 329873 with h | h0
  · exact step 329333 329873 p (by assumption) h
  rcases Nat.lt_or_ge p 330433 with h | h0
  · exact step 329873 330433 p (by assumption) h
  rcases Nat.lt_or_ge p 330997 with h | h0
  · exact step 330433 330997 p (by assumption) h
  rcases Nat.lt_or_ge p 331553 with h | h0
  · exact step 330997 331553 p (by assumption) h
  rcases Nat.lt_or_ge p 332117 with h | h0
  · exact step 331553 332117 p (by assumption) h
  rcases Nat.lt_or_ge p 332641 with h | h0
  · exact step 332117 332641 p (by assumption) h
  rcases Nat.lt_or_ge p 333209 with h | h0
  · exact step 332641 333209 p (by assumption) h
  rcases Nat.lt_or_ge p 333769 with h | h0
  · exact step 333209 333769 p (by assumption) h
  rcases Nat.lt_or_ge p 334333 with h | h0
  · exact step 333769 334333 p (by assumption) h
  rcases Nat.lt_or_ge p 334897 with h | h0
  · exact step 334333 334897 p (by assumption) h
  rcases Nat.lt_or_ge p 335473 with h | h0
  · exact step 334897 335473 p (by assumption) h
  rcases Nat.lt_or_ge p 336041 with h | h0
  · exact step 335473 336041 p (by assumption) h
  rcases Nat.lt_or_ge p 336613 with h | h0
  · exact step 336041 336613 p (by assumption) h
  rcases Nat.lt_or_ge p 337189 with h | h0
  · exact step 336613 337189 p (by assumption) h
  rcases Nat.lt_or_ge p 337741 with h | h0
  · exact step 337189 337741 p (by assumption) h
  rcases Nat.lt_or_ge p 338321 with h | h0
  · exact step 337741 338321 p (by assumption) h
  rcases Nat.lt_or_ge p 338893 with h | h0
  · exact step 338321 338893 p (by assumption) h
  rcases Nat.lt_or_ge p 339433 with h | h0
  · exact step 338893 339433 p (by assumption) h
  rcases Nat.lt_or_ge p 339841 with h | h0
  · exact step 339433 339841 p (by assumption) h
  rcases Nat.lt_or_ge p 340409 with h | h0
  · exact step 339841 340409 p (by assumption) h
  rcases Nat.lt_or_ge p 340957 with h | h0
  · exact step 340409 340957 p (by assumption) h
  rcases Nat.lt_or_ge p 341521 with h | h0
  · exact step 340957 341521 p (by assumption) h
  rcases Nat.lt_or_ge p 342101 with h | h0
  · exact step 341521 342101 p (by assumption) h
  rcases Nat.lt_or_ge p 342673 with h | h0
  · exact step 342101 342673 p (by assumption) h
  rcases Nat.lt_or_ge p 343253 with h | h0
  · exact step 342673 343253 p (by assumption) h
  rcases Nat.lt_or_ge p 343829 with h | h0
  · exact step 343253 343829 p (by assumption) h
  rcases Nat.lt_or_ge p 344353 with h | h0
  · exact step 343829 344353 p (by assumption) h
  rcases Nat.lt_or_ge p 344921 with h | h0
  · exact step 344353 344921 p (by assumption) h
  rcases Nat.lt_or_ge p 345473 with h | h0
  · exact step 344921 345473 p (by assumption) h
  rcases Nat.lt_or_ge p 346013 with h | h0
  · exact step 345473 346013 p (by assumption) h
  rcases Nat.lt_or_ge p 346601 with h | h0
  · exact step 346013 346601 p (by assumption) h
  rcases Nat.lt_or_ge p 347177 with h | h0
  · exact step 346601 347177 p (by assumption) h
  rcases Nat.lt_or_ge p 347729 with h | h0
  · exact step 347177 347729 p (by assumption) h
  rcases Nat.lt_or_ge p 348269 with h | h0
  · exact step 347729 348269 p (by assumption) h
  rcases Nat.lt_or_ge p 348833 with h | h0
  · exact step 348269 348833 p (by assumption) h
  rcases Nat.lt_or_ge p 349409 with h | h0
  · exact step 348833 349409 p (by assumption) h
  rcases Nat.lt_or_ge p 349981 with h | h0
  · exact step 349409 349981 p (by assumption) h
  rcases Nat.lt_or_ge p 350561 with h | h0
  · exact step 349981 350561 p (by assumption) h
  rcases Nat.lt_or_ge p 351133 with h | h0
  · exact step 350561 351133 p (by assumption) h
  rcases Nat.lt_or_ge p 351661 with h | h0
  · exact step 351133 351661 p (by assumption) h
  rcases Nat.lt_or_ge p 352249 with h | h0
  · exact step 351661 352249 p (by assumption) h
  rcases Nat.lt_or_ge p 352841 with h | h0
  · exact step 352249 352841 p (by assumption) h
  rcases Nat.lt_or_ge p 353429 with h | h0
  · exact step 352841 353429 p (by assumption) h
  rcases Nat.lt_or_ge p 354017 with h | h0
  · exact step 353429 354017 p (by assumption) h
  rcases Nat.lt_or_ge p 354581 with h | h0
  · exact step 354017 354581 p (by assumption) h
  rcases Nat.lt_or_ge p 355109 with h | h0
  · exact step 354581 355109 p (by assumption) h
  rcases Nat.lt_or_ge p 355697 with h | h0
  · exact step 355109 355697 p (by assumption) h
  rcases Nat.lt_or_ge p 356261 with h | h0
  · exact step 355697 356261 p (by assumption) h
  rcases Nat.lt_or_ge p 356821 with h | h0
  · exact step 356261 356821 p (by assumption) h
  rcases Nat.lt_or_ge p 357389 with h | h0
  · exact step 356821 357389 p (by assumption) h
  rcases Nat.lt_or_ge p 357977 with h | h0
  · exact step 357389 357977 p (by assumption) h
  rcases Nat.lt_or_ge p 358573 with h | h0
  · exact step 357977 358573 p (by assumption) h
  rcases Nat.lt_or_ge p 359153 with h | h0
  · exact step 358573 359153 p (by assumption) h
  rcases Nat.lt_or_ge p 359713 with h | h0
  · exact step 359153 359713 p (by assumption) h
  rcases Nat.lt_or_ge p 360293 with h | h0
  · exact step 359713 360293 p (by assumption) h
  exact step 360293 360869 p (by assumption) h1

theorem C360869 : ∀ p, 360869 ≤ p → p < 421241 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 361469 with h | h0
  · exact step 360869 361469 p (by assumption) h
  rcases Nat.lt_or_ge p 362069 with h | h0
  · exact step 361469 362069 p (by assumption) h
  rcases Nat.lt_or_ge p 362657 with h | h0
  · exact step 362069 362657 p (by assumption) h
  rcases Nat.lt_or_ge p 363257 with h | h0
  · exact step 362657 363257 p (by assumption) h
  rcases Nat.lt_or_ge p 363841 with h | h0
  · exact step 363257 363841 p (by assumption) h
  rcases Nat.lt_or_ge p 364433 with h | h0
  · exact step 363841 364433 p (by assumption) h
  rcases Nat.lt_or_ge p 365021 with h | h0
  · exact step 364433 365021 p (by assumption) h
  rcases Nat.lt_or_ge p 365569 with h | h0
  · exact step 365021 365569 p (by assumption) h
  rcases Nat.lt_or_ge p 366173 with h | h0
  · exact step 365569 366173 p (by assumption) h
  rcases Nat.lt_or_ge p 366733 with h | h0
  · exact step 366173 366733 p (by assumption) h
  rcases Nat.lt_or_ge p 367321 with h | h0
  · exact step 366733 367321 p (by assumption) h
  rcases Nat.lt_or_ge p 367909 with h | h0
  · exact step 367321 367909 p (by assumption) h
  rcases Nat.lt_or_ge p 368513 with h | h0
  · exact step 367909 368513 p (by assumption) h
  rcases Nat.lt_or_ge p 369097 with h | h0
  · exact step 368513 369097 p (by assumption) h
  rcases Nat.lt_or_ge p 369673 with h | h0
  · exact step 369097 369673 p (by assumption) h
  rcases Nat.lt_or_ge p 370261 with h | h0
  · exact step 369673 370261 p (by assumption) h
  rcases Nat.lt_or_ge p 370837 with h | h0
  · exact step 370261 370837 p (by assumption) h
  rcases Nat.lt_or_ge p 371417 with h | h0
  · exact step 370837 371417 p (by assumption) h
  rcases Nat.lt_or_ge p 372013 with h | h0
  · exact step 371417 372013 p (by assumption) h
  rcases Nat.lt_or_ge p 372613 with h | h0
  · exact step 372013 372613 p (by assumption) h
  rcases Nat.lt_or_ge p 373213 with h | h0
  · exact step 372613 373213 p (by assumption) h
  rcases Nat.lt_or_ge p 373777 with h | h0
  · exact step 373213 373777 p (by assumption) h
  rcases Nat.lt_or_ge p 374333 with h | h0
  · exact step 373777 374333 p (by assumption) h
  rcases Nat.lt_or_ge p 374929 with h | h0
  · exact step 374333 374929 p (by assumption) h
  rcases Nat.lt_or_ge p 375533 with h | h0
  · exact step 374929 375533 p (by assumption) h
  rcases Nat.lt_or_ge p 376133 with h | h0
  · exact step 375533 376133 p (by assumption) h
  rcases Nat.lt_or_ge p 376729 with h | h0
  · exact step 376133 376729 p (by assumption) h
  rcases Nat.lt_or_ge p 377329 with h | h0
  · exact step 376729 377329 p (by assumption) h
  rcases Nat.lt_or_ge p 377873 with h | h0
  · exact step 377329 377873 p (by assumption) h
  rcases Nat.lt_or_ge p 378449 with h | h0
  · exact step 377873 378449 p (by assumption) h
  rcases Nat.lt_or_ge p 379033 with h | h0
  · exact step 378449 379033 p (by assumption) h
  rcases Nat.lt_or_ge p 379633 with h | h0
  · exact step 379033 379633 p (by assumption) h
  rcases Nat.lt_or_ge p 380201 with h | h0
  · exact step 379633 380201 p (by assumption) h
  rcases Nat.lt_or_ge p 380797 with h | h0
  · exact step 380201 380797 p (by assumption) h
  rcases Nat.lt_or_ge p 381413 with h | h0
  · exact step 380797 381413 p (by assumption) h
  rcases Nat.lt_or_ge p 382021 with h | h0
  · exact step 381413 382021 p (by assumption) h
  rcases Nat.lt_or_ge p 382621 with h | h0
  · exact step 382021 382621 p (by assumption) h
  rcases Nat.lt_or_ge p 383221 with h | h0
  · exact step 382621 383221 p (by assumption) h
  rcases Nat.lt_or_ge p 383837 with h | h0
  · exact step 383221 383837 p (by assumption) h
  rcases Nat.lt_or_ge p 384437 with h | h0
  · exact step 383837 384437 p (by assumption) h
  rcases Nat.lt_or_ge p 385057 with h | h0
  · exact step 384437 385057 p (by assumption) h
  rcases Nat.lt_or_ge p 385661 with h | h0
  · exact step 385057 385661 p (by assumption) h
  rcases Nat.lt_or_ge p 386249 with h | h0
  · exact step 385661 386249 p (by assumption) h
  rcases Nat.lt_or_ge p 386809 with h | h0
  · exact step 386249 386809 p (by assumption) h
  rcases Nat.lt_or_ge p 387397 with h | h0
  · exact step 386809 387397 p (by assumption) h
  rcases Nat.lt_or_ge p 388009 with h | h0
  · exact step 387397 388009 p (by assumption) h
  rcases Nat.lt_or_ge p 388621 with h | h0
  · exact step 388009 388621 p (by assumption) h
  rcases Nat.lt_or_ge p 389189 with h | h0
  · exact step 388621 389189 p (by assumption) h
  rcases Nat.lt_or_ge p 389797 with h | h0
  · exact step 389189 389797 p (by assumption) h
  rcases Nat.lt_or_ge p 390421 with h | h0
  · exact step 389797 390421 p (by assumption) h
  rcases Nat.lt_or_ge p 391021 with h | h0
  · exact step 390421 391021 p (by assumption) h
  rcases Nat.lt_or_ge p 391613 with h | h0
  · exact step 391021 391613 p (by assumption) h
  rcases Nat.lt_or_ge p 392233 with h | h0
  · exact step 391613 392233 p (by assumption) h
  rcases Nat.lt_or_ge p 392857 with h | h0
  · exact step 392233 392857 p (by assumption) h
  rcases Nat.lt_or_ge p 393473 with h | h0
  · exact step 392857 393473 p (by assumption) h
  rcases Nat.lt_or_ge p 394073 with h | h0
  · exact step 393473 394073 p (by assumption) h
  rcases Nat.lt_or_ge p 394673 with h | h0
  · exact step 394073 394673 p (by assumption) h
  rcases Nat.lt_or_ge p 395293 with h | h0
  · exact step 394673 395293 p (by assumption) h
  rcases Nat.lt_or_ge p 395921 with h | h0
  · exact step 395293 395921 p (by assumption) h
  rcases Nat.lt_or_ge p 396541 with h | h0
  · exact step 395921 396541 p (by assumption) h
  rcases Nat.lt_or_ge p 397153 with h | h0
  · exact step 396541 397153 p (by assumption) h
  rcases Nat.lt_or_ge p 397757 with h | h0
  · exact step 397153 397757 p (by assumption) h
  rcases Nat.lt_or_ge p 398369 with h | h0
  · exact step 397757 398369 p (by assumption) h
  rcases Nat.lt_or_ge p 398989 with h | h0
  · exact step 398369 398989 p (by assumption) h
  rcases Nat.lt_or_ge p 399617 with h | h0
  · exact step 398989 399617 p (by assumption) h
  rcases Nat.lt_or_ge p 400249 with h | h0
  · exact step 399617 400249 p (by assumption) h
  rcases Nat.lt_or_ge p 400853 with h | h0
  · exact step 400249 400853 p (by assumption) h
  rcases Nat.lt_or_ge p 401477 with h | h0
  · exact step 400853 401477 p (by assumption) h
  rcases Nat.lt_or_ge p 402089 with h | h0
  · exact step 401477 402089 p (by assumption) h
  rcases Nat.lt_or_ge p 402697 with h | h0
  · exact step 402089 402697 p (by assumption) h
  rcases Nat.lt_or_ge p 403309 with h | h0
  · exact step 402697 403309 p (by assumption) h
  rcases Nat.lt_or_ge p 403933 with h | h0
  · exact step 403309 403933 p (by assumption) h
  rcases Nat.lt_or_ge p 404557 with h | h0
  · exact step 403933 404557 p (by assumption) h
  rcases Nat.lt_or_ge p 405157 with h | h0
  · exact step 404557 405157 p (by assumption) h
  rcases Nat.lt_or_ge p 405781 with h | h0
  · exact step 405157 405781 p (by assumption) h
  rcases Nat.lt_or_ge p 406397 with h | h0
  · exact step 405781 406397 p (by assumption) h
  rcases Nat.lt_or_ge p 406993 with h | h0
  · exact step 406397 406993 p (by assumption) h
  rcases Nat.lt_or_ge p 407621 with h | h0
  · exact step 406993 407621 p (by assumption) h
  rcases Nat.lt_or_ge p 408241 with h | h0
  · exact step 407621 408241 p (by assumption) h
  rcases Nat.lt_or_ge p 408869 with h | h0
  · exact step 408241 408869 p (by assumption) h
  rcases Nat.lt_or_ge p 409477 with h | h0
  · exact step 408869 409477 p (by assumption) h
  rcases Nat.lt_or_ge p 410093 with h | h0
  · exact step 409477 410093 p (by assumption) h
  rcases Nat.lt_or_ge p 410717 with h | h0
  · exact step 410093 410717 p (by assumption) h
  rcases Nat.lt_or_ge p 411337 with h | h0
  · exact step 410717 411337 p (by assumption) h
  rcases Nat.lt_or_ge p 411941 with h | h0
  · exact step 411337 411941 p (by assumption) h
  rcases Nat.lt_or_ge p 412561 with h | h0
  · exact step 411941 412561 p (by assumption) h
  rcases Nat.lt_or_ge p 413201 with h | h0
  · exact step 412561 413201 p (by assumption) h
  rcases Nat.lt_or_ge p 413753 with h | h0
  · exact step 413201 413753 p (by assumption) h
  rcases Nat.lt_or_ge p 414389 with h | h0
  · exact step 413753 414389 p (by assumption) h
  rcases Nat.lt_or_ge p 415013 with h | h0
  · exact step 414389 415013 p (by assumption) h
  rcases Nat.lt_or_ge p 415609 with h | h0
  · exact step 415013 415609 p (by assumption) h
  rcases Nat.lt_or_ge p 416249 with h | h0
  · exact step 415609 416249 p (by assumption) h
  rcases Nat.lt_or_ge p 416881 with h | h0
  · exact step 416249 416881 p (by assumption) h
  rcases Nat.lt_or_ge p 417509 with h | h0
  · exact step 416881 417509 p (by assumption) h
  rcases Nat.lt_or_ge p 418129 with h | h0
  · exact step 417509 418129 p (by assumption) h
  rcases Nat.lt_or_ge p 418721 with h | h0
  · exact step 418129 418721 p (by assumption) h
  rcases Nat.lt_or_ge p 419329 with h | h0
  · exact step 418721 419329 p (by assumption) h
  rcases Nat.lt_or_ge p 419953 with h | h0
  · exact step 419329 419953 p (by assumption) h
  rcases Nat.lt_or_ge p 420593 with h | h0
  · exact step 419953 420593 p (by assumption) h
  exact step 420593 421241 p (by assumption) h1

theorem C421241 : ∀ p, 421241 ≤ p → p < 486193 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 421801 with h | h0
  · exact step 421241 421801 p (by assumption) h
  rcases Nat.lt_or_ge p 422393 with h | h0
  · exact step 421801 422393 p (by assumption) h
  rcases Nat.lt_or_ge p 423013 with h | h0
  · exact step 422393 423013 p (by assumption) h
  rcases Nat.lt_or_ge p 423649 with h | h0
  · exact step 423013 423649 p (by assumption) h
  rcases Nat.lt_or_ge p 424273 with h | h0
  · exact step 423649 424273 p (by assumption) h
  rcases Nat.lt_or_ge p 424913 with h | h0
  · exact step 424273 424913 p (by assumption) h
  rcases Nat.lt_or_ge p 425549 with h | h0
  · exact step 424913 425549 p (by assumption) h
  rcases Nat.lt_or_ge p 426197 with h | h0
  · exact step 425549 426197 p (by assumption) h
  rcases Nat.lt_or_ge p 426841 with h | h0
  · exact step 426197 426841 p (by assumption) h
  rcases Nat.lt_or_ge p 427477 with h | h0
  · exact step 426841 427477 p (by assumption) h
  rcases Nat.lt_or_ge p 428093 with h | h0
  · exact step 427477 428093 p (by assumption) h
  rcases Nat.lt_or_ge p 428741 with h | h0
  · exact step 428093 428741 p (by assumption) h
  rcases Nat.lt_or_ge p 429389 with h | h0
  · exact step 428741 429389 p (by assumption) h
  rcases Nat.lt_or_ge p 430013 with h | h0
  · exact step 429389 430013 p (by assumption) h
  rcases Nat.lt_or_ge p 430649 with h | h0
  · exact step 430013 430649 p (by assumption) h
  rcases Nat.lt_or_ge p 431297 with h | h0
  · exact step 430649 431297 p (by assumption) h
  rcases Nat.lt_or_ge p 431933 with h | h0
  · exact step 431297 431933 p (by assumption) h
  rcases Nat.lt_or_ge p 432589 with h | h0
  · exact step 431933 432589 p (by assumption) h
  rcases Nat.lt_or_ge p 433241 with h | h0
  · exact step 432589 433241 p (by assumption) h
  rcases Nat.lt_or_ge p 433889 with h | h0
  · exact step 433241 433889 p (by assumption) h
  rcases Nat.lt_or_ge p 434521 with h | h0
  · exact step 433889 434521 p (by assumption) h
  rcases Nat.lt_or_ge p 435161 with h | h0
  · exact step 434521 435161 p (by assumption) h
  rcases Nat.lt_or_ge p 435817 with h | h0
  · exact step 435161 435817 p (by assumption) h
  rcases Nat.lt_or_ge p 436477 with h | h0
  · exact step 435817 436477 p (by assumption) h
  rcases Nat.lt_or_ge p 437137 with h | h0
  · exact step 436477 437137 p (by assumption) h
  rcases Nat.lt_or_ge p 437753 with h | h0
  · exact step 437137 437753 p (by assumption) h
  rcases Nat.lt_or_ge p 438409 with h | h0
  · exact step 437753 438409 p (by assumption) h
  rcases Nat.lt_or_ge p 439009 with h | h0
  · exact step 438409 439009 p (by assumption) h
  rcases Nat.lt_or_ge p 439661 with h | h0
  · exact step 439009 439661 p (by assumption) h
  rcases Nat.lt_or_ge p 440281 with h | h0
  · exact step 439661 440281 p (by assumption) h
  rcases Nat.lt_or_ge p 440941 with h | h0
  · exact step 440281 440941 p (by assumption) h
  rcases Nat.lt_or_ge p 441569 with h | h0
  · exact step 440941 441569 p (by assumption) h
  rcases Nat.lt_or_ge p 442229 with h | h0
  · exact step 441569 442229 p (by assumption) h
  rcases Nat.lt_or_ge p 442861 with h | h0
  · exact step 442229 442861 p (by assumption) h
  rcases Nat.lt_or_ge p 443501 with h | h0
  · exact step 442861 443501 p (by assumption) h
  rcases Nat.lt_or_ge p 444121 with h | h0
  · exact step 443501 444121 p (by assumption) h
  rcases Nat.lt_or_ge p 444713 with h | h0
  · exact step 444121 444713 p (by assumption) h
  rcases Nat.lt_or_ge p 445321 with h | h0
  · exact step 444713 445321 p (by assumption) h
  rcases Nat.lt_or_ge p 445969 with h | h0
  · exact step 445321 445969 p (by assumption) h
  rcases Nat.lt_or_ge p 446609 with h | h0
  · exact step 445969 446609 p (by assumption) h
  rcases Nat.lt_or_ge p 447257 with h | h0
  · exact step 446609 447257 p (by assumption) h
  rcases Nat.lt_or_ge p 447901 with h | h0
  · exact step 447257 447901 p (by assumption) h
  rcases Nat.lt_or_ge p 448561 with h | h0
  · exact step 447901 448561 p (by assumption) h
  rcases Nat.lt_or_ge p 449209 with h | h0
  · exact step 448561 449209 p (by assumption) h
  rcases Nat.lt_or_ge p 449833 with h | h0
  · exact step 449209 449833 p (by assumption) h
  rcases Nat.lt_or_ge p 450493 with h | h0
  · exact step 449833 450493 p (by assumption) h
  rcases Nat.lt_or_ge p 451109 with h | h0
  · exact step 450493 451109 p (by assumption) h
  rcases Nat.lt_or_ge p 451753 with h | h0
  · exact step 451109 451753 p (by assumption) h
  rcases Nat.lt_or_ge p 452401 with h | h0
  · exact step 451753 452401 p (by assumption) h
  rcases Nat.lt_or_ge p 453073 with h | h0
  · exact step 452401 453073 p (by assumption) h
  rcases Nat.lt_or_ge p 453737 with h | h0
  · exact step 453073 453737 p (by assumption) h
  rcases Nat.lt_or_ge p 454409 with h | h0
  · exact step 453737 454409 p (by assumption) h
  rcases Nat.lt_or_ge p 455053 with h | h0
  · exact step 454409 455053 p (by assumption) h
  rcases Nat.lt_or_ge p 455717 with h | h0
  · exact step 455053 455717 p (by assumption) h
  rcases Nat.lt_or_ge p 456377 with h | h0
  · exact step 455717 456377 p (by assumption) h
  rcases Nat.lt_or_ge p 457049 with h | h0
  · exact step 456377 457049 p (by assumption) h
  rcases Nat.lt_or_ge p 457697 with h | h0
  · exact step 457049 457697 p (by assumption) h
  rcases Nat.lt_or_ge p 458357 with h | h0
  · exact step 457697 458357 p (by assumption) h
  rcases Nat.lt_or_ge p 459029 with h | h0
  · exact step 458357 459029 p (by assumption) h
  rcases Nat.lt_or_ge p 459677 with h | h0
  · exact step 459029 459677 p (by assumption) h
  rcases Nat.lt_or_ge p 460349 with h | h0
  · exact step 459677 460349 p (by assumption) h
  rcases Nat.lt_or_ge p 461017 with h | h0
  · exact step 460349 461017 p (by assumption) h
  rcases Nat.lt_or_ge p 461693 with h | h0
  · exact step 461017 461693 p (by assumption) h
  rcases Nat.lt_or_ge p 462361 with h | h0
  · exact step 461693 462361 p (by assumption) h
  rcases Nat.lt_or_ge p 463033 with h | h0
  · exact step 462361 463033 p (by assumption) h
  rcases Nat.lt_or_ge p 463693 with h | h0
  · exact step 463033 463693 p (by assumption) h
  rcases Nat.lt_or_ge p 464309 with h | h0
  · exact step 463693 464309 p (by assumption) h
  rcases Nat.lt_or_ge p 464953 with h | h0
  · exact step 464309 464953 p (by assumption) h
  rcases Nat.lt_or_ge p 465581 with h | h0
  · exact step 464953 465581 p (by assumption) h
  rcases Nat.lt_or_ge p 466261 with h | h0
  · exact step 465581 466261 p (by assumption) h
  rcases Nat.lt_or_ge p 466913 with h | h0
  · exact step 466261 466913 p (by assumption) h
  rcases Nat.lt_or_ge p 467557 with h | h0
  · exact step 466913 467557 p (by assumption) h
  rcases Nat.lt_or_ge p 468173 with h | h0
  · exact step 467557 468173 p (by assumption) h
  rcases Nat.lt_or_ge p 468841 with h | h0
  · exact step 468173 468841 p (by assumption) h
  rcases Nat.lt_or_ge p 469501 with h | h0
  · exact step 468841 469501 p (by assumption) h
  rcases Nat.lt_or_ge p 470161 with h | h0
  · exact step 469501 470161 p (by assumption) h
  rcases Nat.lt_or_ge p 470837 with h | h0
  · exact step 470161 470837 p (by assumption) h
  rcases Nat.lt_or_ge p 471521 with h | h0
  · exact step 470837 471521 p (by assumption) h
  rcases Nat.lt_or_ge p 472193 with h | h0
  · exact step 471521 472193 p (by assumption) h
  rcases Nat.lt_or_ge p 472837 with h | h0
  · exact step 472193 472837 p (by assumption) h
  rcases Nat.lt_or_ge p 473513 with h | h0
  · exact step 472837 473513 p (by assumption) h
  rcases Nat.lt_or_ge p 474197 with h | h0
  · exact step 473513 474197 p (by assumption) h
  rcases Nat.lt_or_ge p 474857 with h | h0
  · exact step 474197 474857 p (by assumption) h
  rcases Nat.lt_or_ge p 475529 with h | h0
  · exact step 474857 475529 p (by assumption) h
  rcases Nat.lt_or_ge p 476137 with h | h0
  · exact step 475529 476137 p (by assumption) h
  rcases Nat.lt_or_ge p 476753 with h | h0
  · exact step 476137 476753 p (by assumption) h
  rcases Nat.lt_or_ge p 477409 with h | h0
  · exact step 476753 477409 p (by assumption) h
  rcases Nat.lt_or_ge p 478069 with h | h0
  · exact step 477409 478069 p (by assumption) h
  rcases Nat.lt_or_ge p 478741 with h | h0
  · exact step 478069 478741 p (by assumption) h
  rcases Nat.lt_or_ge p 479429 with h | h0
  · exact step 478741 479429 p (by assumption) h
  rcases Nat.lt_or_ge p 480113 with h | h0
  · exact step 479429 480113 p (by assumption) h
  rcases Nat.lt_or_ge p 480773 with h | h0
  · exact step 480113 480773 p (by assumption) h
  rcases Nat.lt_or_ge p 481433 with h | h0
  · exact step 480773 481433 p (by assumption) h
  rcases Nat.lt_or_ge p 482117 with h | h0
  · exact step 481433 482117 p (by assumption) h
  rcases Nat.lt_or_ge p 482789 with h | h0
  · exact step 482117 482789 p (by assumption) h
  rcases Nat.lt_or_ge p 483481 with h | h0
  · exact step 482789 483481 p (by assumption) h
  rcases Nat.lt_or_ge p 484153 with h | h0
  · exact step 483481 484153 p (by assumption) h
  rcases Nat.lt_or_ge p 484829 with h | h0
  · exact step 484153 484829 p (by assumption) h
  rcases Nat.lt_or_ge p 485509 with h | h0
  · exact step 484829 485509 p (by assumption) h
  exact step 485509 486193 p (by assumption) h1

theorem C486193 : ∀ p, 486193 ≤ p → p < 556289 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 486869 with h | h0
  · exact step 486193 486869 p (by assumption) h
  rcases Nat.lt_or_ge p 487561 with h | h0
  · exact step 486869 487561 p (by assumption) h
  rcases Nat.lt_or_ge p 488249 with h | h0
  · exact step 487561 488249 p (by assumption) h
  rcases Nat.lt_or_ge p 488921 with h | h0
  · exact step 488249 488921 p (by assumption) h
  rcases Nat.lt_or_ge p 489613 with h | h0
  · exact step 488921 489613 p (by assumption) h
  rcases Nat.lt_or_ge p 490309 with h | h0
  · exact step 489613 490309 p (by assumption) h
  rcases Nat.lt_or_ge p 490993 with h | h0
  · exact step 490309 490993 p (by assumption) h
  rcases Nat.lt_or_ge p 491677 with h | h0
  · exact step 490993 491677 p (by assumption) h
  rcases Nat.lt_or_ge p 492377 with h | h0
  · exact step 491677 492377 p (by assumption) h
  rcases Nat.lt_or_ge p 493049 with h | h0
  · exact step 492377 493049 p (by assumption) h
  rcases Nat.lt_or_ge p 493733 with h | h0
  · exact step 493049 493733 p (by assumption) h
  rcases Nat.lt_or_ge p 494413 with h | h0
  · exact step 493733 494413 p (by assumption) h
  rcases Nat.lt_or_ge p 495113 with h | h0
  · exact step 494413 495113 p (by assumption) h
  rcases Nat.lt_or_ge p 495797 with h | h0
  · exact step 495113 495797 p (by assumption) h
  rcases Nat.lt_or_ge p 496493 with h | h0
  · exact step 495797 496493 p (by assumption) h
  rcases Nat.lt_or_ge p 497197 with h | h0
  · exact step 496493 497197 p (by assumption) h
  rcases Nat.lt_or_ge p 497873 with h | h0
  · exact step 497197 497873 p (by assumption) h
  rcases Nat.lt_or_ge p 498577 with h | h0
  · exact step 497873 498577 p (by assumption) h
  rcases Nat.lt_or_ge p 499277 with h | h0
  · exact step 498577 499277 p (by assumption) h
  rcases Nat.lt_or_ge p 499973 with h | h0
  · exact step 499277 499973 p (by assumption) h
  rcases Nat.lt_or_ge p 500677 with h | h0
  · exact step 499973 500677 p (by assumption) h
  rcases Nat.lt_or_ge p 501341 with h | h0
  · exact step 500677 501341 p (by assumption) h
  rcases Nat.lt_or_ge p 502013 with h | h0
  · exact step 501341 502013 p (by assumption) h
  rcases Nat.lt_or_ge p 502717 with h | h0
  · exact step 502013 502717 p (by assumption) h
  rcases Nat.lt_or_ge p 503413 with h | h0
  · exact step 502717 503413 p (by assumption) h
  rcases Nat.lt_or_ge p 504121 with h | h0
  · exact step 503413 504121 p (by assumption) h
  rcases Nat.lt_or_ge p 504821 with h | h0
  · exact step 504121 504821 p (by assumption) h
  rcases Nat.lt_or_ge p 505513 with h | h0
  · exact step 504821 505513 p (by assumption) h
  rcases Nat.lt_or_ge p 506213 with h | h0
  · exact step 505513 506213 p (by assumption) h
  rcases Nat.lt_or_ge p 506893 with h | h0
  · exact step 506213 506893 p (by assumption) h
  rcases Nat.lt_or_ge p 507593 with h | h0
  · exact step 506893 507593 p (by assumption) h
  rcases Nat.lt_or_ge p 508301 with h | h0
  · exact step 507593 508301 p (by assumption) h
  rcases Nat.lt_or_ge p 508973 with h | h0
  · exact step 508301 508973 p (by assumption) h
  rcases Nat.lt_or_ge p 509681 with h | h0
  · exact step 508973 509681 p (by assumption) h
  rcases Nat.lt_or_ge p 510361 with h | h0
  · exact step 509681 510361 p (by assumption) h
  rcases Nat.lt_or_ge p 511061 with h | h0
  · exact step 510361 511061 p (by assumption) h
  rcases Nat.lt_or_ge p 511757 with h | h0
  · exact step 511061 511757 p (by assumption) h
  rcases Nat.lt_or_ge p 512429 with h | h0
  · exact step 511757 512429 p (by assumption) h
  rcases Nat.lt_or_ge p 513137 with h | h0
  · exact step 512429 513137 p (by assumption) h
  rcases Nat.lt_or_ge p 513841 with h | h0
  · exact step 513137 513841 p (by assumption) h
  rcases Nat.lt_or_ge p 514529 with h | h0
  · exact step 513841 514529 p (by assumption) h
  rcases Nat.lt_or_ge p 515237 with h | h0
  · exact step 514529 515237 p (by assumption) h
  rcases Nat.lt_or_ge p 515941 with h | h0
  · exact step 515237 515941 p (by assumption) h
  rcases Nat.lt_or_ge p 516653 with h | h0
  · exact step 515941 516653 p (by assumption) h
  rcases Nat.lt_or_ge p 517337 with h | h0
  · exact step 516653 517337 p (by assumption) h
  rcases Nat.lt_or_ge p 518017 with h | h0
  · exact step 517337 518017 p (by assumption) h
  rcases Nat.lt_or_ge p 518729 with h | h0
  · exact step 518017 518729 p (by assumption) h
  rcases Nat.lt_or_ge p 519433 with h | h0
  · exact step 518729 519433 p (by assumption) h
  rcases Nat.lt_or_ge p 520129 with h | h0
  · exact step 519433 520129 p (by assumption) h
  rcases Nat.lt_or_ge p 520841 with h | h0
  · exact step 520129 520841 p (by assumption) h
  rcases Nat.lt_or_ge p 521557 with h | h0
  · exact step 520841 521557 p (by assumption) h
  rcases Nat.lt_or_ge p 522233 with h | h0
  · exact step 521557 522233 p (by assumption) h
  rcases Nat.lt_or_ge p 522881 with h | h0
  · exact step 522233 522881 p (by assumption) h
  rcases Nat.lt_or_ge p 523597 with h | h0
  · exact step 522881 523597 p (by assumption) h
  rcases Nat.lt_or_ge p 524309 with h | h0
  · exact step 523597 524309 p (by assumption) h
  rcases Nat.lt_or_ge p 525029 with h | h0
  · exact step 524309 525029 p (by assumption) h
  rcases Nat.lt_or_ge p 525713 with h | h0
  · exact step 525029 525713 p (by assumption) h
  rcases Nat.lt_or_ge p 526429 with h | h0
  · exact step 525713 526429 p (by assumption) h
  rcases Nat.lt_or_ge p 527129 with h | h0
  · exact step 526429 527129 p (by assumption) h
  rcases Nat.lt_or_ge p 527809 with h | h0
  · exact step 527129 527809 p (by assumption) h
  rcases Nat.lt_or_ge p 528509 with h | h0
  · exact step 527809 528509 p (by assumption) h
  rcases Nat.lt_or_ge p 529229 with h | h0
  · exact step 528509 529229 p (by assumption) h
  rcases Nat.lt_or_ge p 529933 with h | h0
  · exact step 529229 529933 p (by assumption) h
  rcases Nat.lt_or_ge p 530653 with h | h0
  · exact step 529933 530653 p (by assumption) h
  rcases Nat.lt_or_ge p 531353 with h | h0
  · exact step 530653 531353 p (by assumption) h
  rcases Nat.lt_or_ge p 532069 with h | h0
  · exact step 531353 532069 p (by assumption) h
  rcases Nat.lt_or_ge p 532789 with h | h0
  · exact step 532069 532789 p (by assumption) h
  rcases Nat.lt_or_ge p 533509 with h | h0
  · exact step 532789 533509 p (by assumption) h
  rcases Nat.lt_or_ge p 534229 with h | h0
  · exact step 533509 534229 p (by assumption) h
  rcases Nat.lt_or_ge p 534949 with h | h0
  · exact step 534229 534949 p (by assumption) h
  rcases Nat.lt_or_ge p 535673 with h | h0
  · exact step 534949 535673 p (by assumption) h
  rcases Nat.lt_or_ge p 536377 with h | h0
  · exact step 535673 536377 p (by assumption) h
  rcases Nat.lt_or_ge p 537041 with h | h0
  · exact step 536377 537041 p (by assumption) h
  rcases Nat.lt_or_ge p 537773 with h | h0
  · exact step 537041 537773 p (by assumption) h
  rcases Nat.lt_or_ge p 538481 with h | h0
  · exact step 537773 538481 p (by assumption) h
  rcases Nat.lt_or_ge p 539153 with h | h0
  · exact step 538481 539153 p (by assumption) h
  rcases Nat.lt_or_ge p 539881 with h | h0
  · exact step 539153 539881 p (by assumption) h
  rcases Nat.lt_or_ge p 540613 with h | h0
  · exact step 539881 540613 p (by assumption) h
  rcases Nat.lt_or_ge p 541309 with h | h0
  · exact step 540613 541309 p (by assumption) h
  rcases Nat.lt_or_ge p 542021 with h | h0
  · exact step 541309 542021 p (by assumption) h
  rcases Nat.lt_or_ge p 542713 with h | h0
  · exact step 542021 542713 p (by assumption) h
  rcases Nat.lt_or_ge p 543353 with h | h0
  · exact step 542713 543353 p (by assumption) h
  rcases Nat.lt_or_ge p 544021 with h | h0
  · exact step 543353 544021 p (by assumption) h
  rcases Nat.lt_or_ge p 544757 with h | h0
  · exact step 544021 544757 p (by assumption) h
  rcases Nat.lt_or_ge p 545477 with h | h0
  · exact step 544757 545477 p (by assumption) h
  rcases Nat.lt_or_ge p 546197 with h | h0
  · exact step 545477 546197 p (by assumption) h
  rcases Nat.lt_or_ge p 546893 with h | h0
  · exact step 546197 546893 p (by assumption) h
  rcases Nat.lt_or_ge p 547609 with h | h0
  · exact step 546893 547609 p (by assumption) h
  rcases Nat.lt_or_ge p 548309 with h | h0
  · exact step 547609 548309 p (by assumption) h
  rcases Nat.lt_or_ge p 549037 with h | h0
  · exact step 548309 549037 p (by assumption) h
  rcases Nat.lt_or_ge p 549749 with h | h0
  · exact step 549037 549749 p (by assumption) h
  rcases Nat.lt_or_ge p 550489 with h | h0
  · exact step 549749 550489 p (by assumption) h
  rcases Nat.lt_or_ge p 551197 with h | h0
  · exact step 550489 551197 p (by assumption) h
  rcases Nat.lt_or_ge p 551933 with h | h0
  · exact step 551197 551933 p (by assumption) h
  rcases Nat.lt_or_ge p 552649 with h | h0
  · exact step 551933 552649 p (by assumption) h
  rcases Nat.lt_or_ge p 553369 with h | h0
  · exact step 552649 553369 p (by assumption) h
  rcases Nat.lt_or_ge p 554089 with h | h0
  · exact step 553369 554089 p (by assumption) h
  rcases Nat.lt_or_ge p 554833 with h | h0
  · exact step 554089 554833 p (by assumption) h
  rcases Nat.lt_or_ge p 555557 with h | h0
  · exact step 554833 555557 p (by assumption) h
  exact step 555557 556289 p (by assumption) h1

theorem C556289 : ∀ p, 556289 ≤ p → p < 631061 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 557033 with h | h0
  · exact step 556289 557033 p (by assumption) h
  rcases Nat.lt_or_ge p 557761 with h | h0
  · exact step 557033 557761 p (by assumption) h
  rcases Nat.lt_or_ge p 558497 with h | h0
  · exact step 557761 558497 p (by assumption) h
  rcases Nat.lt_or_ge p 559217 with h | h0
  · exact step 558497 559217 p (by assumption) h
  rcases Nat.lt_or_ge p 559913 with h | h0
  · exact step 559217 559913 p (by assumption) h
  rcases Nat.lt_or_ge p 560653 with h | h0
  · exact step 559913 560653 p (by assumption) h
  rcases Nat.lt_or_ge p 561389 with h | h0
  · exact step 560653 561389 p (by assumption) h
  rcases Nat.lt_or_ge p 562129 with h | h0
  · exact step 561389 562129 p (by assumption) h
  rcases Nat.lt_or_ge p 562841 with h | h0
  · exact step 562129 562841 p (by assumption) h
  rcases Nat.lt_or_ge p 563561 with h | h0
  · exact step 562841 563561 p (by assumption) h
  rcases Nat.lt_or_ge p 564301 with h | h0
  · exact step 563561 564301 p (by assumption) h
  rcases Nat.lt_or_ge p 565049 with h | h0
  · exact step 564301 565049 p (by assumption) h
  rcases Nat.lt_or_ge p 565793 with h | h0
  · exact step 565049 565793 p (by assumption) h
  rcases Nat.lt_or_ge p 566537 with h | h0
  · exact step 565793 566537 p (by assumption) h
  rcases Nat.lt_or_ge p 567277 with h | h0
  · exact step 566537 567277 p (by assumption) h
  rcases Nat.lt_or_ge p 567997 with h | h0
  · exact step 567277 567997 p (by assumption) h
  rcases Nat.lt_or_ge p 568709 with h | h0
  · exact step 567997 568709 p (by assumption) h
  rcases Nat.lt_or_ge p 569461 with h | h0
  · exact step 568709 569461 p (by assumption) h
  rcases Nat.lt_or_ge p 570181 with h | h0
  · exact step 569461 570181 p (by assumption) h
  rcases Nat.lt_or_ge p 570901 with h | h0
  · exact step 570181 570901 p (by assumption) h
  rcases Nat.lt_or_ge p 571633 with h | h0
  · exact step 570901 571633 p (by assumption) h
  rcases Nat.lt_or_ge p 572357 with h | h0
  · exact step 571633 572357 p (by assumption) h
  rcases Nat.lt_or_ge p 573109 with h | h0
  · exact step 572357 573109 p (by assumption) h
  rcases Nat.lt_or_ge p 573829 with h | h0
  · exact step 573109 573829 p (by assumption) h
  rcases Nat.lt_or_ge p 574529 with h | h0
  · exact step 573829 574529 p (by assumption) h
  rcases Nat.lt_or_ge p 575261 with h | h0
  · exact step 574529 575261 p (by assumption) h
  rcases Nat.lt_or_ge p 576013 with h | h0
  · exact step 575261 576013 p (by assumption) h
  rcases Nat.lt_or_ge p 576769 with h | h0
  · exact step 576013 576769 p (by assumption) h
  rcases Nat.lt_or_ge p 577517 with h | h0
  · exact step 576769 577517 p (by assumption) h
  rcases Nat.lt_or_ge p 578213 with h | h0
  · exact step 577517 578213 p (by assumption) h
  rcases Nat.lt_or_ge p 578957 with h | h0
  · exact step 578213 578957 p (by assumption) h
  rcases Nat.lt_or_ge p 579713 with h | h0
  · exact step 578957 579713 p (by assumption) h
  rcases Nat.lt_or_ge p 580417 with h | h0
  · exact step 579713 580417 p (by assumption) h
  rcases Nat.lt_or_ge p 581177 with h | h0
  · exact step 580417 581177 p (by assumption) h
  rcases Nat.lt_or_ge p 581921 with h | h0
  · exact step 581177 581921 p (by assumption) h
  rcases Nat.lt_or_ge p 582677 with h | h0
  · exact step 581921 582677 p (by assumption) h
  rcases Nat.lt_or_ge p 583421 with h | h0
  · exact step 582677 583421 p (by assumption) h
  rcases Nat.lt_or_ge p 584153 with h | h0
  · exact step 583421 584153 p (by assumption) h
  rcases Nat.lt_or_ge p 584917 with h | h0
  · exact step 584153 584917 p (by assumption) h
  rcases Nat.lt_or_ge p 585677 with h | h0
  · exact step 584917 585677 p (by assumption) h
  rcases Nat.lt_or_ge p 586433 with h | h0
  · exact step 585677 586433 p (by assumption) h
  rcases Nat.lt_or_ge p 587189 with h | h0
  · exact step 586433 587189 p (by assumption) h
  rcases Nat.lt_or_ge p 587933 with h | h0
  · exact step 587189 587933 p (by assumption) h
  rcases Nat.lt_or_ge p 588673 with h | h0
  · exact step 587933 588673 p (by assumption) h
  rcases Nat.lt_or_ge p 589409 with h | h0
  · exact step 588673 589409 p (by assumption) h
  rcases Nat.lt_or_ge p 590153 with h | h0
  · exact step 589409 590153 p (by assumption) h
  rcases Nat.lt_or_ge p 590921 with h | h0
  · exact step 590153 590921 p (by assumption) h
  rcases Nat.lt_or_ge p 591673 with h | h0
  · exact step 590921 591673 p (by assumption) h
  rcases Nat.lt_or_ge p 592429 with h | h0
  · exact step 591673 592429 p (by assumption) h
  rcases Nat.lt_or_ge p 593149 with h | h0
  · exact step 592429 593149 p (by assumption) h
  rcases Nat.lt_or_ge p 593869 with h | h0
  · exact step 593149 593869 p (by assumption) h
  rcases Nat.lt_or_ge p 594637 with h | h0
  · exact step 593869 594637 p (by assumption) h
  rcases Nat.lt_or_ge p 595381 with h | h0
  · exact step 594637 595381 p (by assumption) h
  rcases Nat.lt_or_ge p 596117 with h | h0
  · exact step 595381 596117 p (by assumption) h
  rcases Nat.lt_or_ge p 596861 with h | h0
  · exact step 596117 596861 p (by assumption) h
  rcases Nat.lt_or_ge p 597613 with h | h0
  · exact step 596861 597613 p (by assumption) h
  rcases Nat.lt_or_ge p 598369 with h | h0
  · exact step 597613 598369 p (by assumption) h
  rcases Nat.lt_or_ge p 599117 with h | h0
  · exact step 598369 599117 p (by assumption) h
  rcases Nat.lt_or_ge p 599869 with h | h0
  · exact step 599117 599869 p (by assumption) h
  rcases Nat.lt_or_ge p 600641 with h | h0
  · exact step 599869 600641 p (by assumption) h
  rcases Nat.lt_or_ge p 601397 with h | h0
  · exact step 600641 601397 p (by assumption) h
  rcases Nat.lt_or_ge p 602153 with h | h0
  · exact step 601397 602153 p (by assumption) h
  rcases Nat.lt_or_ge p 602909 with h | h0
  · exact step 602153 602909 p (by assumption) h
  rcases Nat.lt_or_ge p 603641 with h | h0
  · exact step 602909 603641 p (by assumption) h
  rcases Nat.lt_or_ge p 604397 with h | h0
  · exact step 603641 604397 p (by assumption) h
  rcases Nat.lt_or_ge p 605173 with h | h0
  · exact step 604397 605173 p (by assumption) h
  rcases Nat.lt_or_ge p 605933 with h | h0
  · exact step 605173 605933 p (by assumption) h
  rcases Nat.lt_or_ge p 606673 with h | h0
  · exact step 605933 606673 p (by assumption) h
  rcases Nat.lt_or_ge p 607421 with h | h0
  · exact step 606673 607421 p (by assumption) h
  rcases Nat.lt_or_ge p 608177 with h | h0
  · exact step 607421 608177 p (by assumption) h
  rcases Nat.lt_or_ge p 608953 with h | h0
  · exact step 608177 608953 p (by assumption) h
  rcases Nat.lt_or_ge p 609709 with h | h0
  · exact step 608953 609709 p (by assumption) h
  rcases Nat.lt_or_ge p 610469 with h | h0
  · exact step 609709 610469 p (by assumption) h
  rcases Nat.lt_or_ge p 611213 with h | h0
  · exact step 610469 611213 p (by assumption) h
  rcases Nat.lt_or_ge p 611993 with h | h0
  · exact step 611213 611993 p (by assumption) h
  rcases Nat.lt_or_ge p 612737 with h | h0
  · exact step 611993 612737 p (by assumption) h
  rcases Nat.lt_or_ge p 613493 with h | h0
  · exact step 612737 613493 p (by assumption) h
  rcases Nat.lt_or_ge p 614177 with h | h0
  · exact step 613493 614177 p (by assumption) h
  rcases Nat.lt_or_ge p 614917 with h | h0
  · exact step 614177 614917 p (by assumption) h
  rcases Nat.lt_or_ge p 615677 with h | h0
  · exact step 614917 615677 p (by assumption) h
  rcases Nat.lt_or_ge p 616433 with h | h0
  · exact step 615677 616433 p (by assumption) h
  rcases Nat.lt_or_ge p 617189 with h | h0
  · exact step 616433 617189 p (by assumption) h
  rcases Nat.lt_or_ge p 617917 with h | h0
  · exact step 617189 617917 p (by assumption) h
  rcases Nat.lt_or_ge p 618637 with h | h0
  · exact step 617917 618637 p (by assumption) h
  rcases Nat.lt_or_ge p 619397 with h | h0
  · exact step 618637 619397 p (by assumption) h
  rcases Nat.lt_or_ge p 620161 with h | h0
  · exact step 619397 620161 p (by assumption) h
  rcases Nat.lt_or_ge p 620933 with h | h0
  · exact step 620161 620933 p (by assumption) h
  rcases Nat.lt_or_ge p 621701 with h | h0
  · exact step 620933 621701 p (by assumption) h
  rcases Nat.lt_or_ge p 622481 with h | h0
  · exact step 621701 622481 p (by assumption) h
  rcases Nat.lt_or_ge p 623269 with h | h0
  · exact step 622481 623269 p (by assumption) h
  rcases Nat.lt_or_ge p 624049 with h | h0
  · exact step 623269 624049 p (by assumption) h
  rcases Nat.lt_or_ge p 624829 with h | h0
  · exact step 624049 624829 p (by assumption) h
  rcases Nat.lt_or_ge p 625609 with h | h0
  · exact step 624829 625609 p (by assumption) h
  rcases Nat.lt_or_ge p 626393 with h | h0
  · exact step 625609 626393 p (by assumption) h
  rcases Nat.lt_or_ge p 627169 with h | h0
  · exact step 626393 627169 p (by assumption) h
  rcases Nat.lt_or_ge p 627953 with h | h0
  · exact step 627169 627953 p (by assumption) h
  rcases Nat.lt_or_ge p 628721 with h | h0
  · exact step 627953 628721 p (by assumption) h
  rcases Nat.lt_or_ge p 629513 with h | h0
  · exact step 628721 629513 p (by assumption) h
  rcases Nat.lt_or_ge p 630281 with h | h0
  · exact step 629513 630281 p (by assumption) h
  exact step 630281 631061 p (by assumption) h1

theorem C631061 : ∀ p, 631061 ≤ p → p < 710813 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 631853 with h | h0
  · exact step 631061 631853 p (by assumption) h
  rcases Nat.lt_or_ge p 632629 with h | h0
  · exact step 631853 632629 p (by assumption) h
  rcases Nat.lt_or_ge p 633401 with h | h0
  · exact step 632629 633401 p (by assumption) h
  rcases Nat.lt_or_ge p 634181 with h | h0
  · exact step 633401 634181 p (by assumption) h
  rcases Nat.lt_or_ge p 634969 with h | h0
  · exact step 634181 634969 p (by assumption) h
  rcases Nat.lt_or_ge p 635737 with h | h0
  · exact step 634969 635737 p (by assumption) h
  rcases Nat.lt_or_ge p 636533 with h | h0
  · exact step 635737 636533 p (by assumption) h
  rcases Nat.lt_or_ge p 637321 with h | h0
  · exact step 636533 637321 p (by assumption) h
  rcases Nat.lt_or_ge p 638117 with h | h0
  · exact step 637321 638117 p (by assumption) h
  rcases Nat.lt_or_ge p 638893 with h | h0
  · exact step 638117 638893 p (by assumption) h
  rcases Nat.lt_or_ge p 639689 with h | h0
  · exact step 638893 639689 p (by assumption) h
  rcases Nat.lt_or_ge p 640477 with h | h0
  · exact step 639689 640477 p (by assumption) h
  rcases Nat.lt_or_ge p 641261 with h | h0
  · exact step 640477 641261 p (by assumption) h
  rcases Nat.lt_or_ge p 642049 with h | h0
  · exact step 641261 642049 p (by assumption) h
  rcases Nat.lt_or_ge p 642833 with h | h0
  · exact step 642049 642833 p (by assumption) h
  rcases Nat.lt_or_ge p 643633 with h | h0
  · exact step 642833 643633 p (by assumption) h
  rcases Nat.lt_or_ge p 644401 with h | h0
  · exact step 643633 644401 p (by assumption) h
  rcases Nat.lt_or_ge p 645149 with h | h0
  · exact step 644401 645149 p (by assumption) h
  rcases Nat.lt_or_ge p 645941 with h | h0
  · exact step 645149 645941 p (by assumption) h
  rcases Nat.lt_or_ge p 646721 with h | h0
  · exact step 645941 646721 p (by assumption) h
  rcases Nat.lt_or_ge p 647509 with h | h0
  · exact step 646721 647509 p (by assumption) h
  rcases Nat.lt_or_ge p 648293 with h | h0
  · exact step 647509 648293 p (by assumption) h
  rcases Nat.lt_or_ge p 649093 with h | h0
  · exact step 648293 649093 p (by assumption) h
  rcases Nat.lt_or_ge p 649897 with h | h0
  · exact step 649093 649897 p (by assumption) h
  rcases Nat.lt_or_ge p 650701 with h | h0
  · exact step 649897 650701 p (by assumption) h
  rcases Nat.lt_or_ge p 651481 with h | h0
  · exact step 650701 651481 p (by assumption) h
  rcases Nat.lt_or_ge p 652261 with h | h0
  · exact step 651481 652261 p (by assumption) h
  rcases Nat.lt_or_ge p 653057 with h | h0
  · exact step 652261 653057 p (by assumption) h
  rcases Nat.lt_or_ge p 653801 with h | h0
  · exact step 653057 653801 p (by assumption) h
  rcases Nat.lt_or_ge p 654601 with h | h0
  · exact step 653801 654601 p (by assumption) h
  rcases Nat.lt_or_ge p 655373 with h | h0
  · exact step 654601 655373 p (by assumption) h
  rcases Nat.lt_or_ge p 656153 with h | h0
  · exact step 655373 656153 p (by assumption) h
  rcases Nat.lt_or_ge p 656917 with h | h0
  · exact step 656153 656917 p (by assumption) h
  rcases Nat.lt_or_ge p 657661 with h | h0
  · exact step 656917 657661 p (by assumption) h
  rcases Nat.lt_or_ge p 658453 with h | h0
  · exact step 657661 658453 p (by assumption) h
  rcases Nat.lt_or_ge p 659237 with h | h0
  · exact step 658453 659237 p (by assumption) h
  rcases Nat.lt_or_ge p 660029 with h | h0
  · exact step 659237 660029 p (by assumption) h
  rcases Nat.lt_or_ge p 660833 with h | h0
  · exact step 660029 660833 p (by assumption) h
  rcases Nat.lt_or_ge p 661621 with h | h0
  · exact step 660833 661621 p (by assumption) h
  rcases Nat.lt_or_ge p 662401 with h | h0
  · exact step 661621 662401 p (by assumption) h
  rcases Nat.lt_or_ge p 663209 with h | h0
  · exact step 662401 663209 p (by assumption) h
  rcases Nat.lt_or_ge p 664009 with h | h0
  · exact step 663209 664009 p (by assumption) h
  rcases Nat.lt_or_ge p 664793 with h | h0
  · exact step 664009 664793 p (by assumption) h
  rcases Nat.lt_or_ge p 665573 with h | h0
  · exact step 664793 665573 p (by assumption) h
  rcases Nat.lt_or_ge p 666353 with h | h0
  · exact step 665573 666353 p (by assumption) h
  rcases Nat.lt_or_ge p 667141 with h | h0
  · exact step 666353 667141 p (by assumption) h
  rcases Nat.lt_or_ge p 667949 with h | h0
  · exact step 667141 667949 p (by assumption) h
  rcases Nat.lt_or_ge p 668761 with h | h0
  · exact step 667949 668761 p (by assumption) h
  rcases Nat.lt_or_ge p 669577 with h | h0
  · exact step 668761 669577 p (by assumption) h
  rcases Nat.lt_or_ge p 670349 with h | h0
  · exact step 669577 670349 p (by assumption) h
  rcases Nat.lt_or_ge p 671161 with h | h0
  · exact step 670349 671161 p (by assumption) h
  rcases Nat.lt_or_ge p 671969 with h | h0
  · exact step 671161 671969 p (by assumption) h
  rcases Nat.lt_or_ge p 672781 with h | h0
  · exact step 671969 672781 p (by assumption) h
  rcases Nat.lt_or_ge p 673573 with h | h0
  · exact step 672781 673573 p (by assumption) h
  rcases Nat.lt_or_ge p 674393 with h | h0
  · exact step 673573 674393 p (by assumption) h
  rcases Nat.lt_or_ge p 675197 with h | h0
  · exact step 674393 675197 p (by assumption) h
  rcases Nat.lt_or_ge p 676009 with h | h0
  · exact step 675197 676009 p (by assumption) h
  rcases Nat.lt_or_ge p 676829 with h | h0
  · exact step 676009 676829 p (by assumption) h
  rcases Nat.lt_or_ge p 677561 with h | h0
  · exact step 676829 677561 p (by assumption) h
  rcases Nat.lt_or_ge p 678341 with h | h0
  · exact step 677561 678341 p (by assumption) h
  rcases Nat.lt_or_ge p 679157 with h | h0
  · exact step 678341 679157 p (by assumption) h
  rcases Nat.lt_or_ge p 679981 with h | h0
  · exact step 679157 679981 p (by assumption) h
  rcases Nat.lt_or_ge p 680749 with h | h0
  · exact step 679981 680749 p (by assumption) h
  rcases Nat.lt_or_ge p 681557 with h | h0
  · exact step 680749 681557 p (by assumption) h
  rcases Nat.lt_or_ge p 682373 with h | h0
  · exact step 681557 682373 p (by assumption) h
  rcases Nat.lt_or_ge p 683149 with h | h0
  · exact step 682373 683149 p (by assumption) h
  rcases Nat.lt_or_ge p 683957 with h | h0
  · exact step 683149 683957 p (by assumption) h
  rcases Nat.lt_or_ge p 684773 with h | h0
  · exact step 683957 684773 p (by assumption) h
  rcases Nat.lt_or_ge p 685541 with h | h0
  · exact step 684773 685541 p (by assumption) h
  rcases Nat.lt_or_ge p 686353 with h | h0
  · exact step 685541 686353 p (by assumption) h
  rcases Nat.lt_or_ge p 687161 with h | h0
  · exact step 686353 687161 p (by assumption) h
  rcases Nat.lt_or_ge p 687977 with h | h0
  · exact step 687161 687977 p (by assumption) h
  rcases Nat.lt_or_ge p 688777 with h | h0
  · exact step 687977 688777 p (by assumption) h
  rcases Nat.lt_or_ge p 689597 with h | h0
  · exact step 688777 689597 p (by assumption) h
  rcases Nat.lt_or_ge p 690397 with h | h0
  · exact step 689597 690397 p (by assumption) h
  rcases Nat.lt_or_ge p 691193 with h | h0
  · exact step 690397 691193 p (by assumption) h
  rcases Nat.lt_or_ge p 692017 with h | h0
  · exact step 691193 692017 p (by assumption) h
  rcases Nat.lt_or_ge p 692821 with h | h0
  · exact step 692017 692821 p (by assumption) h
  rcases Nat.lt_or_ge p 693629 with h | h0
  · exact step 692821 693629 p (by assumption) h
  rcases Nat.lt_or_ge p 694457 with h | h0
  · exact step 693629 694457 p (by assumption) h
  rcases Nat.lt_or_ge p 695281 with h | h0
  · exact step 694457 695281 p (by assumption) h
  rcases Nat.lt_or_ge p 696109 with h | h0
  · exact step 695281 696109 p (by assumption) h
  rcases Nat.lt_or_ge p 696937 with h | h0
  · exact step 696109 696937 p (by assumption) h
  rcases Nat.lt_or_ge p 697757 with h | h0
  · exact step 696937 697757 p (by assumption) h
  rcases Nat.lt_or_ge p 698557 with h | h0
  · exact step 697757 698557 p (by assumption) h
  rcases Nat.lt_or_ge p 699373 with h | h0
  · exact step 698557 699373 p (by assumption) h
  rcases Nat.lt_or_ge p 700201 with h | h0
  · exact step 699373 700201 p (by assumption) h
  rcases Nat.lt_or_ge p 701033 with h | h0
  · exact step 700201 701033 p (by assumption) h
  rcases Nat.lt_or_ge p 701837 with h | h0
  · exact step 701033 701837 p (by assumption) h
  rcases Nat.lt_or_ge p 702613 with h | h0
  · exact step 701837 702613 p (by assumption) h
  rcases Nat.lt_or_ge p 703441 with h | h0
  · exact step 702613 703441 p (by assumption) h
  rcases Nat.lt_or_ge p 704269 with h | h0
  · exact step 703441 704269 p (by assumption) h
  rcases Nat.lt_or_ge p 705097 with h | h0
  · exact step 704269 705097 p (by assumption) h
  rcases Nat.lt_or_ge p 705841 with h | h0
  · exact step 705097 705841 p (by assumption) h
  rcases Nat.lt_or_ge p 706669 with h | h0
  · exact step 705841 706669 p (by assumption) h
  rcases Nat.lt_or_ge p 707501 with h | h0
  · exact step 706669 707501 p (by assumption) h
  rcases Nat.lt_or_ge p 708329 with h | h0
  · exact step 707501 708329 p (by assumption) h
  rcases Nat.lt_or_ge p 709157 with h | h0
  · exact step 708329 709157 p (by assumption) h
  rcases Nat.lt_or_ge p 709981 with h | h0
  · exact step 709157 709981 p (by assumption) h
  exact step 709981 710813 p (by assumption) h1

theorem C710813 : ∀ p, 710813 ≤ p → p < 795601 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 711653 with h | h0
  · exact step 710813 711653 p (by assumption) h
  rcases Nat.lt_or_ge p 712493 with h | h0
  · exact step 711653 712493 p (by assumption) h
  rcases Nat.lt_or_ge p 713329 with h | h0
  · exact step 712493 713329 p (by assumption) h
  rcases Nat.lt_or_ge p 714169 with h | h0
  · exact step 713329 714169 p (by assumption) h
  rcases Nat.lt_or_ge p 714949 with h | h0
  · exact step 714169 714949 p (by assumption) h
  rcases Nat.lt_or_ge p 715789 with h | h0
  · exact step 714949 715789 p (by assumption) h
  rcases Nat.lt_or_ge p 716633 with h | h0
  · exact step 715789 716633 p (by assumption) h
  rcases Nat.lt_or_ge p 717449 with h | h0
  · exact step 716633 717449 p (by assumption) h
  rcases Nat.lt_or_ge p 718241 with h | h0
  · exact step 717449 718241 p (by assumption) h
  rcases Nat.lt_or_ge p 719057 with h | h0
  · exact step 718241 719057 p (by assumption) h
  rcases Nat.lt_or_ge p 719893 with h | h0
  · exact step 719057 719893 p (by assumption) h
  rcases Nat.lt_or_ge p 720697 with h | h0
  · exact step 719893 720697 p (by assumption) h
  rcases Nat.lt_or_ge p 721529 with h | h0
  · exact step 720697 721529 p (by assumption) h
  rcases Nat.lt_or_ge p 722377 with h | h0
  · exact step 721529 722377 p (by assumption) h
  rcases Nat.lt_or_ge p 723221 with h | h0
  · exact step 722377 723221 p (by assumption) h
  rcases Nat.lt_or_ge p 724021 with h | h0
  · exact step 723221 724021 p (by assumption) h
  rcases Nat.lt_or_ge p 724853 with h | h0
  · exact step 724021 724853 p (by assumption) h
  rcases Nat.lt_or_ge p 725653 with h | h0
  · exact step 724853 725653 p (by assumption) h
  rcases Nat.lt_or_ge p 726497 with h | h0
  · exact step 725653 726497 p (by assumption) h
  rcases Nat.lt_or_ge p 727313 with h | h0
  · exact step 726497 727313 p (by assumption) h
  rcases Nat.lt_or_ge p 728129 with h | h0
  · exact step 727313 728129 p (by assumption) h
  rcases Nat.lt_or_ge p 728969 with h | h0
  · exact step 728129 728969 p (by assumption) h
  rcases Nat.lt_or_ge p 729821 with h | h0
  · exact step 728969 729821 p (by assumption) h
  rcases Nat.lt_or_ge p 730669 with h | h0
  · exact step 729821 730669 p (by assumption) h
  rcases Nat.lt_or_ge p 731509 with h | h0
  · exact step 730669 731509 p (by assumption) h
  rcases Nat.lt_or_ge p 732293 with h | h0
  · exact step 731509 732293 p (by assumption) h
  rcases Nat.lt_or_ge p 733141 with h | h0
  · exact step 732293 733141 p (by assumption) h
  rcases Nat.lt_or_ge p 733981 with h | h0
  · exact step 733141 733981 p (by assumption) h
  rcases Nat.lt_or_ge p 734837 with h | h0
  · exact step 733981 734837 p (by assumption) h
  rcases Nat.lt_or_ge p 735689 with h | h0
  · exact step 734837 735689 p (by assumption) h
  rcases Nat.lt_or_ge p 736469 with h | h0
  · exact step 735689 736469 p (by assumption) h
  rcases Nat.lt_or_ge p 737309 with h | h0
  · exact step 736469 737309 p (by assumption) h
  rcases Nat.lt_or_ge p 738121 with h | h0
  · exact step 737309 738121 p (by assumption) h
  rcases Nat.lt_or_ge p 738977 with h | h0
  · exact step 738121 738977 p (by assumption) h
  rcases Nat.lt_or_ge p 739829 with h | h0
  · exact step 738977 739829 p (by assumption) h
  rcases Nat.lt_or_ge p 740681 with h | h0
  · exact step 739829 740681 p (by assumption) h
  rcases Nat.lt_or_ge p 741541 with h | h0
  · exact step 740681 741541 p (by assumption) h
  rcases Nat.lt_or_ge p 742393 with h | h0
  · exact step 741541 742393 p (by assumption) h
  rcases Nat.lt_or_ge p 743221 with h | h0
  · exact step 742393 743221 p (by assumption) h
  rcases Nat.lt_or_ge p 744077 with h | h0
  · exact step 743221 744077 p (by assumption) h
  rcases Nat.lt_or_ge p 744917 with h | h0
  · exact step 744077 744917 p (by assumption) h
  rcases Nat.lt_or_ge p 745757 with h | h0
  · exact step 744917 745757 p (by assumption) h
  rcases Nat.lt_or_ge p 746597 with h | h0
  · exact step 745757 746597 p (by assumption) h
  rcases Nat.lt_or_ge p 747457 with h | h0
  · exact step 746597 747457 p (by assumption) h
  rcases Nat.lt_or_ge p 748301 with h | h0
  · exact step 747457 748301 p (by assumption) h
  rcases Nat.lt_or_ge p 749153 with h | h0
  · exact step 748301 749153 p (by assumption) h
  rcases Nat.lt_or_ge p 749993 with h | h0
  · exact step 749153 749993 p (by assumption) h
  rcases Nat.lt_or_ge p 750857 with h | h0
  · exact step 749993 750857 p (by assumption) h
  rcases Nat.lt_or_ge p 751717 with h | h0
  · exact step 750857 751717 p (by assumption) h
  rcases Nat.lt_or_ge p 752581 with h | h0
  · exact step 751717 752581 p (by assumption) h
  rcases Nat.lt_or_ge p 753437 with h | h0
  · exact step 752581 753437 p (by assumption) h
  rcases Nat.lt_or_ge p 754301 with h | h0
  · exact step 753437 754301 p (by assumption) h
  rcases Nat.lt_or_ge p 755137 with h | h0
  · exact step 754301 755137 p (by assumption) h
  rcases Nat.lt_or_ge p 755977 with h | h0
  · exact step 755137 755977 p (by assumption) h
  rcases Nat.lt_or_ge p 756829 with h | h0
  · exact step 755977 756829 p (by assumption) h
  rcases Nat.lt_or_ge p 757693 with h | h0
  · exact step 756829 757693 p (by assumption) h
  rcases Nat.lt_or_ge p 758561 with h | h0
  · exact step 757693 758561 p (by assumption) h
  rcases Nat.lt_or_ge p 759401 with h | h0
  · exact step 758561 759401 p (by assumption) h
  rcases Nat.lt_or_ge p 760261 with h | h0
  · exact step 759401 760261 p (by assumption) h
  rcases Nat.lt_or_ge p 761129 with h | h0
  · exact step 760261 761129 p (by assumption) h
  rcases Nat.lt_or_ge p 762001 with h | h0
  · exact step 761129 762001 p (by assumption) h
  rcases Nat.lt_or_ge p 762821 with h | h0
  · exact step 762001 762821 p (by assumption) h
  rcases Nat.lt_or_ge p 763673 with h | h0
  · exact step 762821 763673 p (by assumption) h
  rcases Nat.lt_or_ge p 764521 with h | h0
  · exact step 763673 764521 p (by assumption) h
  rcases Nat.lt_or_ge p 765389 with h | h0
  · exact step 764521 765389 p (by assumption) h
  rcases Nat.lt_or_ge p 766261 with h | h0
  · exact step 765389 766261 p (by assumption) h
  rcases Nat.lt_or_ge p 767101 with h | h0
  · exact step 766261 767101 p (by assumption) h
  rcases Nat.lt_or_ge p 767957 with h | h0
  · exact step 767101 767957 p (by assumption) h
  rcases Nat.lt_or_ge p 768793 with h | h0
  · exact step 767957 768793 p (by assumption) h
  rcases Nat.lt_or_ge p 769661 with h | h0
  · exact step 768793 769661 p (by assumption) h
  rcases Nat.lt_or_ge p 770537 with h | h0
  · exact step 769661 770537 p (by assumption) h
  rcases Nat.lt_or_ge p 771401 with h | h0
  · exact step 770537 771401 p (by assumption) h
  rcases Nat.lt_or_ge p 772273 with h | h0
  · exact step 771401 772273 p (by assumption) h
  rcases Nat.lt_or_ge p 773117 with h | h0
  · exact step 772273 773117 p (by assumption) h
  rcases Nat.lt_or_ge p 773989 with h | h0
  · exact step 773117 773989 p (by assumption) h
  rcases Nat.lt_or_ge p 774857 with h | h0
  · exact step 773989 774857 p (by assumption) h
  rcases Nat.lt_or_ge p 775729 with h | h0
  · exact step 774857 775729 p (by assumption) h
  rcases Nat.lt_or_ge p 776569 with h | h0
  · exact step 775729 776569 p (by assumption) h
  rcases Nat.lt_or_ge p 777437 with h | h0
  · exact step 776569 777437 p (by assumption) h
  rcases Nat.lt_or_ge p 778313 with h | h0
  · exact step 777437 778313 p (by assumption) h
  rcases Nat.lt_or_ge p 779189 with h | h0
  · exact step 778313 779189 p (by assumption) h
  rcases Nat.lt_or_ge p 780061 with h | h0
  · exact step 779189 780061 p (by assumption) h
  rcases Nat.lt_or_ge p 780917 with h | h0
  · exact step 780061 780917 p (by assumption) h
  rcases Nat.lt_or_ge p 781741 with h | h0
  · exact step 780917 781741 p (by assumption) h
  rcases Nat.lt_or_ge p 782581 with h | h0
  · exact step 781741 782581 p (by assumption) h
  rcases Nat.lt_or_ge p 783421 with h | h0
  · exact step 782581 783421 p (by assumption) h
  rcases Nat.lt_or_ge p 784249 with h | h0
  · exact step 783421 784249 p (by assumption) h
  rcases Nat.lt_or_ge p 785129 with h | h0
  · exact step 784249 785129 p (by assumption) h
  rcases Nat.lt_or_ge p 786013 with h | h0
  · exact step 785129 786013 p (by assumption) h
  rcases Nat.lt_or_ge p 786889 with h | h0
  · exact step 786013 786889 p (by assumption) h
  rcases Nat.lt_or_ge p 787769 with h | h0
  · exact step 786889 787769 p (by assumption) h
  rcases Nat.lt_or_ge p 788621 with h | h0
  · exact step 787769 788621 p (by assumption) h
  rcases Nat.lt_or_ge p 789493 with h | h0
  · exact step 788621 789493 p (by assumption) h
  rcases Nat.lt_or_ge p 790369 with h | h0
  · exact step 789493 790369 p (by assumption) h
  rcases Nat.lt_or_ge p 791257 with h | h0
  · exact step 790369 791257 p (by assumption) h
  rcases Nat.lt_or_ge p 792109 with h | h0
  · exact step 791257 792109 p (by assumption) h
  rcases Nat.lt_or_ge p 792989 with h | h0
  · exact step 792109 792989 p (by assumption) h
  rcases Nat.lt_or_ge p 793853 with h | h0
  · exact step 792989 793853 p (by assumption) h
  rcases Nat.lt_or_ge p 794741 with h | h0
  · exact step 793853 794741 p (by assumption) h
  exact step 794741 795601 p (by assumption) h1

theorem C795601 : ∀ p, 795601 ≤ p → p < 884617 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 796409 with h | h0
  · exact step 795601 796409 p (by assumption) h
  rcases Nat.lt_or_ge p 797281 with h | h0
  · exact step 796409 797281 p (by assumption) h
  rcases Nat.lt_or_ge p 798173 with h | h0
  · exact step 797281 798173 p (by assumption) h
  rcases Nat.lt_or_ge p 799061 with h | h0
  · exact step 798173 799061 p (by assumption) h
  rcases Nat.lt_or_ge p 799949 with h | h0
  · exact step 799061 799949 p (by assumption) h
  rcases Nat.lt_or_ge p 800801 with h | h0
  · exact step 799949 800801 p (by assumption) h
  rcases Nat.lt_or_ge p 801677 with h | h0
  · exact step 800801 801677 p (by assumption) h
  rcases Nat.lt_or_ge p 802453 with h | h0
  · exact step 801677 802453 p (by assumption) h
  rcases Nat.lt_or_ge p 803333 with h | h0
  · exact step 802453 803333 p (by assumption) h
  rcases Nat.lt_or_ge p 804197 with h | h0
  · exact step 803333 804197 p (by assumption) h
  rcases Nat.lt_or_ge p 805081 with h | h0
  · exact step 804197 805081 p (by assumption) h
  rcases Nat.lt_or_ge p 805933 with h | h0
  · exact step 805081 805933 p (by assumption) h
  rcases Nat.lt_or_ge p 806821 with h | h0
  · exact step 805933 806821 p (by assumption) h
  rcases Nat.lt_or_ge p 807689 with h | h0
  · exact step 806821 807689 p (by assumption) h
  rcases Nat.lt_or_ge p 808553 with h | h0
  · exact step 807689 808553 p (by assumption) h
  rcases Nat.lt_or_ge p 809437 with h | h0
  · exact step 808553 809437 p (by assumption) h
  rcases Nat.lt_or_ge p 810281 with h | h0
  · exact step 809437 810281 p (by assumption) h
  rcases Nat.lt_or_ge p 811157 with h | h0
  · exact step 810281 811157 p (by assumption) h
  rcases Nat.lt_or_ge p 812057 with h | h0
  · exact step 811157 812057 p (by assumption) h
  rcases Nat.lt_or_ge p 812921 with h | h0
  · exact step 812057 812921 p (by assumption) h
  rcases Nat.lt_or_ge p 813817 with h | h0
  · exact step 812921 813817 p (by assumption) h
  rcases Nat.lt_or_ge p 814717 with h | h0
  · exact step 813817 814717 p (by assumption) h
  rcases Nat.lt_or_ge p 815569 with h | h0
  · exact step 814717 815569 p (by assumption) h
  rcases Nat.lt_or_ge p 816469 with h | h0
  · exact step 815569 816469 p (by assumption) h
  rcases Nat.lt_or_ge p 817357 with h | h0
  · exact step 816469 817357 p (by assumption) h
  rcases Nat.lt_or_ge p 818249 with h | h0
  · exact step 817357 818249 p (by assumption) h
  rcases Nat.lt_or_ge p 819149 with h | h0
  · exact step 818249 819149 p (by assumption) h
  rcases Nat.lt_or_ge p 820037 with h | h0
  · exact step 819149 820037 p (by assumption) h
  rcases Nat.lt_or_ge p 820921 with h | h0
  · exact step 820037 820921 p (by assumption) h
  rcases Nat.lt_or_ge p 821809 with h | h0
  · exact step 820921 821809 p (by assumption) h
  rcases Nat.lt_or_ge p 822713 with h | h0
  · exact step 821809 822713 p (by assumption) h
  rcases Nat.lt_or_ge p 823601 with h | h0
  · exact step 822713 823601 p (by assumption) h
  rcases Nat.lt_or_ge p 824501 with h | h0
  · exact step 823601 824501 p (by assumption) h
  rcases Nat.lt_or_ge p 825397 with h | h0
  · exact step 824501 825397 p (by assumption) h
  rcases Nat.lt_or_ge p 826289 with h | h0
  · exact step 825397 826289 p (by assumption) h
  rcases Nat.lt_or_ge p 827161 with h | h0
  · exact step 826289 827161 p (by assumption) h
  rcases Nat.lt_or_ge p 828029 with h | h0
  · exact step 827161 828029 p (by assumption) h
  rcases Nat.lt_or_ge p 828917 with h | h0
  · exact step 828029 828917 p (by assumption) h
  rcases Nat.lt_or_ge p 829813 with h | h0
  · exact step 828917 829813 p (by assumption) h
  rcases Nat.lt_or_ge p 830693 with h | h0
  · exact step 829813 830693 p (by assumption) h
  rcases Nat.lt_or_ge p 831553 with h | h0
  · exact step 830693 831553 p (by assumption) h
  rcases Nat.lt_or_ge p 832457 with h | h0
  · exact step 831553 832457 p (by assumption) h
  rcases Nat.lt_or_ge p 833353 with h | h0
  · exact step 832457 833353 p (by assumption) h
  rcases Nat.lt_or_ge p 834257 with h | h0
  · exact step 833353 834257 p (by assumption) h
  rcases Nat.lt_or_ge p 835141 with h | h0
  · exact step 834257 835141 p (by assumption) h
  rcases Nat.lt_or_ge p 835997 with h | h0
  · exact step 835141 835997 p (by assumption) h
  rcases Nat.lt_or_ge p 836881 with h | h0
  · exact step 835997 836881 p (by assumption) h
  rcases Nat.lt_or_ge p 837773 with h | h0
  · exact step 836881 837773 p (by assumption) h
  rcases Nat.lt_or_ge p 838657 with h | h0
  · exact step 837773 838657 p (by assumption) h
  rcases Nat.lt_or_ge p 839497 with h | h0
  · exact step 838657 839497 p (by assumption) h
  rcases Nat.lt_or_ge p 840353 with h | h0
  · exact step 839497 840353 p (by assumption) h
  rcases Nat.lt_or_ge p 841241 with h | h0
  · exact step 840353 841241 p (by assumption) h
  rcases Nat.lt_or_ge p 842141 with h | h0
  · exact step 841241 842141 p (by assumption) h
  rcases Nat.lt_or_ge p 842993 with h | h0
  · exact step 842141 842993 p (by assumption) h
  rcases Nat.lt_or_ge p 843901 with h | h0
  · exact step 842993 843901 p (by assumption) h
  rcases Nat.lt_or_ge p 844777 with h | h0
  · exact step 843901 844777 p (by assumption) h
  rcases Nat.lt_or_ge p 845657 with h | h0
  · exact step 844777 845657 p (by assumption) h
  rcases Nat.lt_or_ge p 846529 with h | h0
  · exact step 845657 846529 p (by assumption) h
  rcases Nat.lt_or_ge p 847393 with h | h0
  · exact step 846529 847393 p (by assumption) h
  rcases Nat.lt_or_ge p 848297 with h | h0
  · exact step 847393 848297 p (by assumption) h
  rcases Nat.lt_or_ge p 849217 with h | h0
  · exact step 848297 849217 p (by assumption) h
  rcases Nat.lt_or_ge p 850133 with h | h0
  · exact step 849217 850133 p (by assumption) h
  rcases Nat.lt_or_ge p 851041 with h | h0
  · exact step 850133 851041 p (by assumption) h
  rcases Nat.lt_or_ge p 851957 with h | h0
  · exact step 851041 851957 p (by assumption) h
  rcases Nat.lt_or_ge p 852857 with h | h0
  · exact step 851957 852857 p (by assumption) h
  rcases Nat.lt_or_ge p 853733 with h | h0
  · exact step 852857 853733 p (by assumption) h
  rcases Nat.lt_or_ge p 854629 with h | h0
  · exact step 853733 854629 p (by assumption) h
  rcases Nat.lt_or_ge p 855521 with h | h0
  · exact step 854629 855521 p (by assumption) h
  rcases Nat.lt_or_ge p 856441 with h | h0
  · exact step 855521 856441 p (by assumption) h
  rcases Nat.lt_or_ge p 857357 with h | h0
  · exact step 856441 857357 p (by assumption) h
  rcases Nat.lt_or_ge p 858281 with h | h0
  · exact step 857357 858281 p (by assumption) h
  rcases Nat.lt_or_ge p 859189 with h | h0
  · exact step 858281 859189 p (by assumption) h
  rcases Nat.lt_or_ge p 860113 with h | h0
  · exact step 859189 860113 p (by assumption) h
  rcases Nat.lt_or_ge p 861037 with h | h0
  · exact step 860113 861037 p (by assumption) h
  rcases Nat.lt_or_ge p 861941 with h | h0
  · exact step 861037 861941 p (by assumption) h
  rcases Nat.lt_or_ge p 862861 with h | h0
  · exact step 861941 862861 p (by assumption) h
  rcases Nat.lt_or_ge p 863749 with h | h0
  · exact step 862861 863749 p (by assumption) h
  rcases Nat.lt_or_ge p 864673 with h | h0
  · exact step 863749 864673 p (by assumption) h
  rcases Nat.lt_or_ge p 865597 with h | h0
  · exact step 864673 865597 p (by assumption) h
  rcases Nat.lt_or_ge p 866513 with h | h0
  · exact step 865597 866513 p (by assumption) h
  rcases Nat.lt_or_ge p 867413 with h | h0
  · exact step 866513 867413 p (by assumption) h
  rcases Nat.lt_or_ge p 868337 with h | h0
  · exact step 867413 868337 p (by assumption) h
  rcases Nat.lt_or_ge p 869257 with h | h0
  · exact step 868337 869257 p (by assumption) h
  rcases Nat.lt_or_ge p 870173 with h | h0
  · exact step 869257 870173 p (by assumption) h
  rcases Nat.lt_or_ge p 871061 with h | h0
  · exact step 870173 871061 p (by assumption) h
  rcases Nat.lt_or_ge p 871993 with h | h0
  · exact step 871061 871993 p (by assumption) h
  rcases Nat.lt_or_ge p 872789 with h | h0
  · exact step 871993 872789 p (by assumption) h
  rcases Nat.lt_or_ge p 873721 with h | h0
  · exact step 872789 873721 p (by assumption) h
  rcases Nat.lt_or_ge p 874637 with h | h0
  · exact step 873721 874637 p (by assumption) h
  rcases Nat.lt_or_ge p 875521 with h | h0
  · exact step 874637 875521 p (by assumption) h
  rcases Nat.lt_or_ge p 876433 with h | h0
  · exact step 875521 876433 p (by assumption) h
  rcases Nat.lt_or_ge p 877361 with h | h0
  · exact step 876433 877361 p (by assumption) h
  rcases Nat.lt_or_ge p 878221 with h | h0
  · exact step 877361 878221 p (by assumption) h
  rcases Nat.lt_or_ge p 879133 with h | h0
  · exact step 878221 879133 p (by assumption) h
  rcases Nat.lt_or_ge p 880069 with h | h0
  · exact step 879133 880069 p (by assumption) h
  rcases Nat.lt_or_ge p 880993 with h | h0
  · exact step 880069 880993 p (by assumption) h
  rcases Nat.lt_or_ge p 881917 with h | h0
  · exact step 880993 881917 p (by assumption) h
  rcases Nat.lt_or_ge p 882773 with h | h0
  · exact step 881917 882773 p (by assumption) h
  rcases Nat.lt_or_ge p 883697 with h | h0
  · exact step 882773 883697 p (by assumption) h
  exact step 883697 884617 p (by assumption) h1

theorem C884617 : ∀ p, 884617 ≤ p → p < 978749 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 885553 with h | h0
  · exact step 884617 885553 p (by assumption) h
  rcases Nat.lt_or_ge p 886493 with h | h0
  · exact step 885553 886493 p (by assumption) h
  rcases Nat.lt_or_ge p 887401 with h | h0
  · exact step 886493 887401 p (by assumption) h
  rcases Nat.lt_or_ge p 888313 with h | h0
  · exact step 887401 888313 p (by assumption) h
  rcases Nat.lt_or_ge p 889237 with h | h0
  · exact step 888313 889237 p (by assumption) h
  rcases Nat.lt_or_ge p 890177 with h | h0
  · exact step 889237 890177 p (by assumption) h
  rcases Nat.lt_or_ge p 891101 with h | h0
  · exact step 890177 891101 p (by assumption) h
  rcases Nat.lt_or_ge p 891997 with h | h0
  · exact step 891101 891997 p (by assumption) h
  rcases Nat.lt_or_ge p 892933 with h | h0
  · exact step 891997 892933 p (by assumption) h
  rcases Nat.lt_or_ge p 893873 with h | h0
  · exact step 892933 893873 p (by assumption) h
  rcases Nat.lt_or_ge p 894793 with h | h0
  · exact step 893873 894793 p (by assumption) h
  rcases Nat.lt_or_ge p 895729 with h | h0
  · exact step 894793 895729 p (by assumption) h
  rcases Nat.lt_or_ge p 896669 with h | h0
  · exact step 895729 896669 p (by assumption) h
  rcases Nat.lt_or_ge p 897601 with h | h0
  · exact step 896669 897601 p (by assumption) h
  rcases Nat.lt_or_ge p 898493 with h | h0
  · exact step 897601 898493 p (by assumption) h
  rcases Nat.lt_or_ge p 899429 with h | h0
  · exact step 898493 899429 p (by assumption) h
  rcases Nat.lt_or_ge p 900349 with h | h0
  · exact step 899429 900349 p (by assumption) h
  rcases Nat.lt_or_ge p 901273 with h | h0
  · exact step 900349 901273 p (by assumption) h
  rcases Nat.lt_or_ge p 902201 with h | h0
  · exact step 901273 902201 p (by assumption) h
  rcases Nat.lt_or_ge p 903109 with h | h0
  · exact step 902201 903109 p (by assumption) h
  rcases Nat.lt_or_ge p 904049 with h | h0
  · exact step 903109 904049 p (by assumption) h
  rcases Nat.lt_or_ge p 904997 with h | h0
  · exact step 904049 904997 p (by assumption) h
  rcases Nat.lt_or_ge p 905917 with h | h0
  · exact step 904997 905917 p (by assumption) h
  rcases Nat.lt_or_ge p 906817 with h | h0
  · exact step 905917 906817 p (by assumption) h
  rcases Nat.lt_or_ge p 907757 with h | h0
  · exact step 906817 907757 p (by assumption) h
  rcases Nat.lt_or_ge p 908669 with h | h0
  · exact step 907757 908669 p (by assumption) h
  rcases Nat.lt_or_ge p 909613 with h | h0
  · exact step 908669 909613 p (by assumption) h
  rcases Nat.lt_or_ge p 910561 with h | h0
  · exact step 909613 910561 p (by assumption) h
  rcases Nat.lt_or_ge p 911453 with h | h0
  · exact step 910561 911453 p (by assumption) h
  rcases Nat.lt_or_ge p 912397 with h | h0
  · exact step 911453 912397 p (by assumption) h
  rcases Nat.lt_or_ge p 913337 with h | h0
  · exact step 912397 913337 p (by assumption) h
  rcases Nat.lt_or_ge p 914269 with h | h0
  · exact step 913337 914269 p (by assumption) h
  rcases Nat.lt_or_ge p 915221 with h | h0
  · exact step 914269 915221 p (by assumption) h
  rcases Nat.lt_or_ge p 916177 with h | h0
  · exact step 915221 916177 p (by assumption) h
  rcases Nat.lt_or_ge p 917117 with h | h0
  · exact step 916177 917117 p (by assumption) h
  rcases Nat.lt_or_ge p 918041 with h | h0
  · exact step 917117 918041 p (by assumption) h
  rcases Nat.lt_or_ge p 918989 with h | h0
  · exact step 918041 918989 p (by assumption) h
  rcases Nat.lt_or_ge p 919937 with h | h0
  · exact step 918989 919937 p (by assumption) h
  rcases Nat.lt_or_ge p 920869 with h | h0
  · exact step 919937 920869 p (by assumption) h
  rcases Nat.lt_or_ge p 921821 with h | h0
  · exact step 920869 921821 p (by assumption) h
  rcases Nat.lt_or_ge p 922781 with h | h0
  · exact step 921821 922781 p (by assumption) h
  rcases Nat.lt_or_ge p 923701 with h | h0
  · exact step 922781 923701 p (by assumption) h
  rcases Nat.lt_or_ge p 924661 with h | h0
  · exact step 923701 924661 p (by assumption) h
  rcases Nat.lt_or_ge p 925621 with h | h0
  · exact step 924661 925621 p (by assumption) h
  rcases Nat.lt_or_ge p 926581 with h | h0
  · exact step 925621 926581 p (by assumption) h
  rcases Nat.lt_or_ge p 927541 with h | h0
  · exact step 926581 927541 p (by assumption) h
  rcases Nat.lt_or_ge p 928469 with h | h0
  · exact step 927541 928469 p (by assumption) h
  rcases Nat.lt_or_ge p 929417 with h | h0
  · exact step 928469 929417 p (by assumption) h
  rcases Nat.lt_or_ge p 930337 with h | h0
  · exact step 929417 930337 p (by assumption) h
  rcases Nat.lt_or_ge p 931289 with h | h0
  · exact step 930337 931289 p (by assumption) h
  rcases Nat.lt_or_ge p 932221 with h | h0
  · exact step 931289 932221 p (by assumption) h
  rcases Nat.lt_or_ge p 933173 with h | h0
  · exact step 932221 933173 p (by assumption) h
  rcases Nat.lt_or_ge p 934121 with h | h0
  · exact step 933173 934121 p (by assumption) h
  rcases Nat.lt_or_ge p 935021 with h | h0
  · exact step 934121 935021 p (by assumption) h
  rcases Nat.lt_or_ge p 935861 with h | h0
  · exact step 935021 935861 p (by assumption) h
  rcases Nat.lt_or_ge p 936797 with h | h0
  · exact step 935861 936797 p (by assumption) h
  rcases Nat.lt_or_ge p 937721 with h | h0
  · exact step 936797 937721 p (by assumption) h
  rcases Nat.lt_or_ge p 938681 with h | h0
  · exact step 937721 938681 p (by assumption) h
  rcases Nat.lt_or_ge p 939649 with h | h0
  · exact step 938681 939649 p (by assumption) h
  rcases Nat.lt_or_ge p 940573 with h | h0
  · exact step 939649 940573 p (by assumption) h
  rcases Nat.lt_or_ge p 941537 with h | h0
  · exact step 940573 941537 p (by assumption) h
  rcases Nat.lt_or_ge p 942449 with h | h0
  · exact step 941537 942449 p (by assumption) h
  rcases Nat.lt_or_ge p 943409 with h | h0
  · exact step 942449 943409 p (by assumption) h
  rcases Nat.lt_or_ge p 944369 with h | h0
  · exact step 943409 944369 p (by assumption) h
  rcases Nat.lt_or_ge p 945293 with h | h0
  · exact step 944369 945293 p (by assumption) h
  rcases Nat.lt_or_ge p 946249 with h | h0
  · exact step 945293 946249 p (by assumption) h
  rcases Nat.lt_or_ge p 947197 with h | h0
  · exact step 946249 947197 p (by assumption) h
  rcases Nat.lt_or_ge p 948169 with h | h0
  · exact step 947197 948169 p (by assumption) h
  rcases Nat.lt_or_ge p 949129 with h | h0
  · exact step 948169 949129 p (by assumption) h
  rcases Nat.lt_or_ge p 950041 with h | h0
  · exact step 949129 950041 p (by assumption) h
  rcases Nat.lt_or_ge p 951001 with h | h0
  · exact step 950041 951001 p (by assumption) h
  rcases Nat.lt_or_ge p 951941 with h | h0
  · exact step 951001 951941 p (by assumption) h
  rcases Nat.lt_or_ge p 952877 with h | h0
  · exact step 951941 952877 p (by assumption) h
  rcases Nat.lt_or_ge p 953789 with h | h0
  · exact step 952877 953789 p (by assumption) h
  rcases Nat.lt_or_ge p 954757 with h | h0
  · exact step 953789 954757 p (by assumption) h
  rcases Nat.lt_or_ge p 955729 with h | h0
  · exact step 954757 955729 p (by assumption) h
  rcases Nat.lt_or_ge p 956689 with h | h0
  · exact step 955729 956689 p (by assumption) h
  rcases Nat.lt_or_ge p 957641 with h | h0
  · exact step 956689 957641 p (by assumption) h
  rcases Nat.lt_or_ge p 958609 with h | h0
  · exact step 957641 958609 p (by assumption) h
  rcases Nat.lt_or_ge p 959561 with h | h0
  · exact step 958609 959561 p (by assumption) h
  rcases Nat.lt_or_ge p 960521 with h | h0
  · exact step 959561 960521 p (by assumption) h
  rcases Nat.lt_or_ge p 961453 with h | h0
  · exact step 960521 961453 p (by assumption) h
  rcases Nat.lt_or_ge p 962417 with h | h0
  · exact step 961453 962417 p (by assumption) h
  rcases Nat.lt_or_ge p 963397 with h | h0
  · exact step 962417 963397 p (by assumption) h
  rcases Nat.lt_or_ge p 964373 with h | h0
  · exact step 963397 964373 p (by assumption) h
  rcases Nat.lt_or_ge p 965329 with h | h0
  · exact step 964373 965329 p (by assumption) h
  rcases Nat.lt_or_ge p 966293 with h | h0
  · exact step 965329 966293 p (by assumption) h
  rcases Nat.lt_or_ge p 967261 with h | h0
  · exact step 966293 967261 p (by assumption) h
  rcases Nat.lt_or_ge p 968237 with h | h0
  · exact step 967261 968237 p (by assumption) h
  rcases Nat.lt_or_ge p 969181 with h | h0
  · exact step 968237 969181 p (by assumption) h
  rcases Nat.lt_or_ge p 970133 with h | h0
  · exact step 969181 970133 p (by assumption) h
  rcases Nat.lt_or_ge p 971093 with h | h0
  · exact step 970133 971093 p (by assumption) h
  rcases Nat.lt_or_ge p 972029 with h | h0
  · exact step 971093 972029 p (by assumption) h
  rcases Nat.lt_or_ge p 973001 with h | h0
  · exact step 972029 973001 p (by assumption) h
  rcases Nat.lt_or_ge p 973957 with h | h0
  · exact step 973001 973957 p (by assumption) h
  rcases Nat.lt_or_ge p 974873 with h | h0
  · exact step 973957 974873 p (by assumption) h
  rcases Nat.lt_or_ge p 975857 with h | h0
  · exact step 974873 975857 p (by assumption) h
  rcases Nat.lt_or_ge p 976817 with h | h0
  · exact step 975857 976817 p (by assumption) h
  rcases Nat.lt_or_ge p 977761 with h | h0
  · exact step 976817 977761 p (by assumption) h
  exact step 977761 978749 p (by assumption) h1

theorem C978749 : ∀ p, 978749 ≤ p → p < 1000213 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 979717 with h | h0
  · exact step 978749 979717 p (by assumption) h
  rcases Nat.lt_or_ge p 980689 with h | h0
  · exact step 979717 980689 p (by assumption) h
  rcases Nat.lt_or_ge p 981653 with h | h0
  · exact step 980689 981653 p (by assumption) h
  rcases Nat.lt_or_ge p 982633 with h | h0
  · exact step 981653 982633 p (by assumption) h
  rcases Nat.lt_or_ge p 983617 with h | h0
  · exact step 982633 983617 p (by assumption) h
  rcases Nat.lt_or_ge p 984593 with h | h0
  · exact step 983617 984593 p (by assumption) h
  rcases Nat.lt_or_ge p 985529 with h | h0
  · exact step 984593 985529 p (by assumption) h
  rcases Nat.lt_or_ge p 986509 with h | h0
  · exact step 985529 986509 p (by assumption) h
  rcases Nat.lt_or_ge p 987473 with h | h0
  · exact step 986509 987473 p (by assumption) h
  rcases Nat.lt_or_ge p 988453 with h | h0
  · exact step 987473 988453 p (by assumption) h
  rcases Nat.lt_or_ge p 989441 with h | h0
  · exact step 988453 989441 p (by assumption) h
  rcases Nat.lt_or_ge p 990397 with h | h0
  · exact step 989441 990397 p (by assumption) h
  rcases Nat.lt_or_ge p 991381 with h | h0
  · exact step 990397 991381 p (by assumption) h
  rcases Nat.lt_or_ge p 992357 with h | h0
  · exact step 991381 992357 p (by assumption) h
  rcases Nat.lt_or_ge p 993341 with h | h0
  · exact step 992357 993341 p (by assumption) h
  rcases Nat.lt_or_ge p 994337 with h | h0
  · exact step 993341 994337 p (by assumption) h
  rcases Nat.lt_or_ge p 995329 with h | h0
  · exact step 994337 995329 p (by assumption) h
  rcases Nat.lt_or_ge p 996301 with h | h0
  · exact step 995329 996301 p (by assumption) h
  rcases Nat.lt_or_ge p 997273 with h | h0
  · exact step 996301 997273 p (by assumption) h
  rcases Nat.lt_or_ge p 998237 with h | h0
  · exact step 997273 998237 p (by assumption) h
  rcases Nat.lt_or_ge p 999233 with h | h0
  · exact step 998237 999233 p (by assumption) h
  exact step 999233 1000213 p (by assumption) h1

theorem all : ∀ p, 2213 ≤ p → p < 1000213 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 7841 with h | h0
  · exact C2213 p (by assumption) h
  rcases Nat.lt_or_ge p 17257 with h | h0
  · exact C7841 p (by assumption) h
  rcases Nat.lt_or_ge p 30841 with h | h0
  · exact C17257 p (by assumption) h
  rcases Nat.lt_or_ge p 49009 with h | h0
  · exact C30841 p (by assumption) h
  rcases Nat.lt_or_ge p 71713 with h | h0
  · exact C49009 p (by assumption) h
  rcases Nat.lt_or_ge p 99241 with h | h0
  · exact C71713 p (by assumption) h
  rcases Nat.lt_or_ge p 131129 with h | h0
  · exact C99241 p (by assumption) h
  rcases Nat.lt_or_ge p 167677 with h | h0
  · exact C131129 p (by assumption) h
  rcases Nat.lt_or_ge p 208837 with h | h0
  · exact C167677 p (by assumption) h
  rcases Nat.lt_or_ge p 254873 with h | h0
  · exact C208837 p (by assumption) h
  rcases Nat.lt_or_ge p 305633 with h | h0
  · exact C254873 p (by assumption) h
  rcases Nat.lt_or_ge p 360869 with h | h0
  · exact C305633 p (by assumption) h
  rcases Nat.lt_or_ge p 421241 with h | h0
  · exact C360869 p (by assumption) h
  rcases Nat.lt_or_ge p 486193 with h | h0
  · exact C421241 p (by assumption) h
  rcases Nat.lt_or_ge p 556289 with h | h0
  · exact C486193 p (by assumption) h
  rcases Nat.lt_or_ge p 631061 with h | h0
  · exact C556289 p (by assumption) h
  rcases Nat.lt_or_ge p 710813 with h | h0
  · exact C631061 p (by assumption) h
  rcases Nat.lt_or_ge p 795601 with h | h0
  · exact C710813 p (by assumption) h
  rcases Nat.lt_or_ge p 884617 with h | h0
  · exact C795601 p (by assumption) h
  rcases Nat.lt_or_ge p 978749 with h | h0
  · exact C884617 p (by assumption) h
  exact C978749 p (by assumption) h1

end OMA.Sol_oeis_a212279_R1_H2

open OMA.Sol_oeis_a212279_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a212279_R1.H2 := by
  intro p p' hp hp4 hp' hp'4 hlt hnext h1 h2
  obtain ⟨r, hr, hr4, hpr, hsq⟩ := all p h1 (by omega)
  have hle : p' ≤ r := hnext r hr hr4 hpr
  have : (p' - p) ^ 2 ≤ (r - p) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega
