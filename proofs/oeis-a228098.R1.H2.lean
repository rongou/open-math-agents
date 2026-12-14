import OMAReductions.R_oeis_a228098_R1
import Mathlib

namespace OMA.Sol_oeis_a228098_R1_H2

def Good (p : ℕ) : Prop := ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p) ^ 2 < 2 * p

theorem step (a b p : ℕ) (hp : a ≤ p) (hpb : p < b) (hb : b.Prime := by norm_num)
    (hg : (b - a) ^ 2 < 2 * a := by norm_num) : Good p := by
  refine ⟨b, hb, hpb, ?_⟩
  have : (b - p) ^ 2 ≤ (b - a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

theorem C11 : ∀ p, 11 ≤ p → p < 3947 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 13 with h | h0
  · exact step 11 13 p (by assumption) h
  rcases Nat.lt_or_ge p 17 with h | h0
  · exact step 13 17 p (by assumption) h
  rcases Nat.lt_or_ge p 19 with h | h0
  · exact step 17 19 p (by assumption) h
  rcases Nat.lt_or_ge p 23 with h | h0
  · exact step 19 23 p (by assumption) h
  rcases Nat.lt_or_ge p 29 with h | h0
  · exact step 23 29 p (by assumption) h
  rcases Nat.lt_or_ge p 31 with h | h0
  · exact step 29 31 p (by assumption) h
  rcases Nat.lt_or_ge p 37 with h | h0
  · exact step 31 37 p (by assumption) h
  rcases Nat.lt_or_ge p 43 with h | h0
  · exact step 37 43 p (by assumption) h
  rcases Nat.lt_or_ge p 47 with h | h0
  · exact step 43 47 p (by assumption) h
  rcases Nat.lt_or_ge p 53 with h | h0
  · exact step 47 53 p (by assumption) h
  rcases Nat.lt_or_ge p 61 with h | h0
  · exact step 53 61 p (by assumption) h
  rcases Nat.lt_or_ge p 71 with h | h0
  · exact step 61 71 p (by assumption) h
  rcases Nat.lt_or_ge p 79 with h | h0
  · exact step 71 79 p (by assumption) h
  rcases Nat.lt_or_ge p 89 with h | h0
  · exact step 79 89 p (by assumption) h
  rcases Nat.lt_or_ge p 101 with h | h0
  · exact step 89 101 p (by assumption) h
  rcases Nat.lt_or_ge p 113 with h | h0
  · exact step 101 113 p (by assumption) h
  rcases Nat.lt_or_ge p 127 with h | h0
  · exact step 113 127 p (by assumption) h
  rcases Nat.lt_or_ge p 139 with h | h0
  · exact step 127 139 p (by assumption) h
  rcases Nat.lt_or_ge p 151 with h | h0
  · exact step 139 151 p (by assumption) h
  rcases Nat.lt_or_ge p 167 with h | h0
  · exact step 151 167 p (by assumption) h
  rcases Nat.lt_or_ge p 181 with h | h0
  · exact step 167 181 p (by assumption) h
  rcases Nat.lt_or_ge p 199 with h | h0
  · exact step 181 199 p (by assumption) h
  rcases Nat.lt_or_ge p 211 with h | h0
  · exact step 199 211 p (by assumption) h
  rcases Nat.lt_or_ge p 229 with h | h0
  · exact step 211 229 p (by assumption) h
  rcases Nat.lt_or_ge p 241 with h | h0
  · exact step 229 241 p (by assumption) h
  rcases Nat.lt_or_ge p 257 with h | h0
  · exact step 241 257 p (by assumption) h
  rcases Nat.lt_or_ge p 277 with h | h0
  · exact step 257 277 p (by assumption) h
  rcases Nat.lt_or_ge p 293 with h | h0
  · exact step 277 293 p (by assumption) h
  rcases Nat.lt_or_ge p 317 with h | h0
  · exact step 293 317 p (by assumption) h
  rcases Nat.lt_or_ge p 337 with h | h0
  · exact step 317 337 p (by assumption) h
  rcases Nat.lt_or_ge p 359 with h | h0
  · exact step 337 359 p (by assumption) h
  rcases Nat.lt_or_ge p 383 with h | h0
  · exact step 359 383 p (by assumption) h
  rcases Nat.lt_or_ge p 409 with h | h0
  · exact step 383 409 p (by assumption) h
  rcases Nat.lt_or_ge p 433 with h | h0
  · exact step 409 433 p (by assumption) h
  rcases Nat.lt_or_ge p 461 with h | h0
  · exact step 433 461 p (by assumption) h
  rcases Nat.lt_or_ge p 491 with h | h0
  · exact step 461 491 p (by assumption) h
  rcases Nat.lt_or_ge p 521 with h | h0
  · exact step 491 521 p (by assumption) h
  rcases Nat.lt_or_ge p 547 with h | h0
  · exact step 521 547 p (by assumption) h
  rcases Nat.lt_or_ge p 577 with h | h0
  · exact step 547 577 p (by assumption) h
  rcases Nat.lt_or_ge p 607 with h | h0
  · exact step 577 607 p (by assumption) h
  rcases Nat.lt_or_ge p 641 with h | h0
  · exact step 607 641 p (by assumption) h
  rcases Nat.lt_or_ge p 673 with h | h0
  · exact step 641 673 p (by assumption) h
  rcases Nat.lt_or_ge p 709 with h | h0
  · exact step 673 709 p (by assumption) h
  rcases Nat.lt_or_ge p 743 with h | h0
  · exact step 709 743 p (by assumption) h
  rcases Nat.lt_or_ge p 773 with h | h0
  · exact step 743 773 p (by assumption) h
  rcases Nat.lt_or_ge p 811 with h | h0
  · exact step 773 811 p (by assumption) h
  rcases Nat.lt_or_ge p 839 with h | h0
  · exact step 811 839 p (by assumption) h
  rcases Nat.lt_or_ge p 877 with h | h0
  · exact step 839 877 p (by assumption) h
  rcases Nat.lt_or_ge p 911 with h | h0
  · exact step 877 911 p (by assumption) h
  rcases Nat.lt_or_ge p 953 with h | h0
  · exact step 911 953 p (by assumption) h
  rcases Nat.lt_or_ge p 991 with h | h0
  · exact step 953 991 p (by assumption) h
  rcases Nat.lt_or_ge p 1033 with h | h0
  · exact step 991 1033 p (by assumption) h
  rcases Nat.lt_or_ge p 1069 with h | h0
  · exact step 1033 1069 p (by assumption) h
  rcases Nat.lt_or_ge p 1109 with h | h0
  · exact step 1069 1109 p (by assumption) h
  rcases Nat.lt_or_ge p 1153 with h | h0
  · exact step 1109 1153 p (by assumption) h
  rcases Nat.lt_or_ge p 1201 with h | h0
  · exact step 1153 1201 p (by assumption) h
  rcases Nat.lt_or_ge p 1249 with h | h0
  · exact step 1201 1249 p (by assumption) h
  rcases Nat.lt_or_ge p 1297 with h | h0
  · exact step 1249 1297 p (by assumption) h
  rcases Nat.lt_or_ge p 1327 with h | h0
  · exact step 1297 1327 p (by assumption) h
  rcases Nat.lt_or_ge p 1373 with h | h0
  · exact step 1327 1373 p (by assumption) h
  rcases Nat.lt_or_ge p 1423 with h | h0
  · exact step 1373 1423 p (by assumption) h
  rcases Nat.lt_or_ge p 1471 with h | h0
  · exact step 1423 1471 p (by assumption) h
  rcases Nat.lt_or_ge p 1523 with h | h0
  · exact step 1471 1523 p (by assumption) h
  rcases Nat.lt_or_ge p 1571 with h | h0
  · exact step 1523 1571 p (by assumption) h
  rcases Nat.lt_or_ge p 1627 with h | h0
  · exact step 1571 1627 p (by assumption) h
  rcases Nat.lt_or_ge p 1669 with h | h0
  · exact step 1627 1669 p (by assumption) h
  rcases Nat.lt_or_ge p 1723 with h | h0
  · exact step 1669 1723 p (by assumption) h
  rcases Nat.lt_or_ge p 1777 with h | h0
  · exact step 1723 1777 p (by assumption) h
  rcases Nat.lt_or_ge p 1831 with h | h0
  · exact step 1777 1831 p (by assumption) h
  rcases Nat.lt_or_ge p 1889 with h | h0
  · exact step 1831 1889 p (by assumption) h
  rcases Nat.lt_or_ge p 1949 with h | h0
  · exact step 1889 1949 p (by assumption) h
  rcases Nat.lt_or_ge p 2011 with h | h0
  · exact step 1949 2011 p (by assumption) h
  rcases Nat.lt_or_ge p 2069 with h | h0
  · exact step 2011 2069 p (by assumption) h
  rcases Nat.lt_or_ge p 2131 with h | h0
  · exact step 2069 2131 p (by assumption) h
  rcases Nat.lt_or_ge p 2179 with h | h0
  · exact step 2131 2179 p (by assumption) h
  rcases Nat.lt_or_ge p 2243 with h | h0
  · exact step 2179 2243 p (by assumption) h
  rcases Nat.lt_or_ge p 2309 with h | h0
  · exact step 2243 2309 p (by assumption) h
  rcases Nat.lt_or_ge p 2371 with h | h0
  · exact step 2309 2371 p (by assumption) h
  rcases Nat.lt_or_ge p 2437 with h | h0
  · exact step 2371 2437 p (by assumption) h
  rcases Nat.lt_or_ge p 2503 with h | h0
  · exact step 2437 2503 p (by assumption) h
  rcases Nat.lt_or_ge p 2557 with h | h0
  · exact step 2503 2557 p (by assumption) h
  rcases Nat.lt_or_ge p 2621 with h | h0
  · exact step 2557 2621 p (by assumption) h
  rcases Nat.lt_or_ge p 2693 with h | h0
  · exact step 2621 2693 p (by assumption) h
  rcases Nat.lt_or_ge p 2753 with h | h0
  · exact step 2693 2753 p (by assumption) h
  rcases Nat.lt_or_ge p 2819 with h | h0
  · exact step 2753 2819 p (by assumption) h
  rcases Nat.lt_or_ge p 2887 with h | h0
  · exact step 2819 2887 p (by assumption) h
  rcases Nat.lt_or_ge p 2957 with h | h0
  · exact step 2887 2957 p (by assumption) h
  rcases Nat.lt_or_ge p 3023 with h | h0
  · exact step 2957 3023 p (by assumption) h
  rcases Nat.lt_or_ge p 3089 with h | h0
  · exact step 3023 3089 p (by assumption) h
  rcases Nat.lt_or_ge p 3167 with h | h0
  · exact step 3089 3167 p (by assumption) h
  rcases Nat.lt_or_ge p 3229 with h | h0
  · exact step 3167 3229 p (by assumption) h
  rcases Nat.lt_or_ge p 3307 with h | h0
  · exact step 3229 3307 p (by assumption) h
  rcases Nat.lt_or_ge p 3373 with h | h0
  · exact step 3307 3373 p (by assumption) h
  rcases Nat.lt_or_ge p 3449 with h | h0
  · exact step 3373 3449 p (by assumption) h
  rcases Nat.lt_or_ge p 3529 with h | h0
  · exact step 3449 3529 p (by assumption) h
  rcases Nat.lt_or_ge p 3613 with h | h0
  · exact step 3529 3613 p (by assumption) h
  rcases Nat.lt_or_ge p 3697 with h | h0
  · exact step 3613 3697 p (by assumption) h
  rcases Nat.lt_or_ge p 3779 with h | h0
  · exact step 3697 3779 p (by assumption) h
  rcases Nat.lt_or_ge p 3863 with h | h0
  · exact step 3779 3863 p (by assumption) h
  exact step 3863 3947 p (by assumption) h1

theorem C3947 : ∀ p, 3947 ≤ p → p < 16673 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 4027 with h | h0
  · exact step 3947 4027 p (by assumption) h
  rcases Nat.lt_or_ge p 4111 with h | h0
  · exact step 4027 4111 p (by assumption) h
  rcases Nat.lt_or_ge p 4201 with h | h0
  · exact step 4111 4201 p (by assumption) h
  rcases Nat.lt_or_ge p 4289 with h | h0
  · exact step 4201 4289 p (by assumption) h
  rcases Nat.lt_or_ge p 4373 with h | h0
  · exact step 4289 4373 p (by assumption) h
  rcases Nat.lt_or_ge p 4463 with h | h0
  · exact step 4373 4463 p (by assumption) h
  rcases Nat.lt_or_ge p 4549 with h | h0
  · exact step 4463 4549 p (by assumption) h
  rcases Nat.lt_or_ge p 4643 with h | h0
  · exact step 4549 4643 p (by assumption) h
  rcases Nat.lt_or_ge p 4733 with h | h0
  · exact step 4643 4733 p (by assumption) h
  rcases Nat.lt_or_ge p 4817 with h | h0
  · exact step 4733 4817 p (by assumption) h
  rcases Nat.lt_or_ge p 4909 with h | h0
  · exact step 4817 4909 p (by assumption) h
  rcases Nat.lt_or_ge p 5003 with h | h0
  · exact step 4909 5003 p (by assumption) h
  rcases Nat.lt_or_ge p 5101 with h | h0
  · exact step 5003 5101 p (by assumption) h
  rcases Nat.lt_or_ge p 5197 with h | h0
  · exact step 5101 5197 p (by assumption) h
  rcases Nat.lt_or_ge p 5297 with h | h0
  · exact step 5197 5297 p (by assumption) h
  rcases Nat.lt_or_ge p 5399 with h | h0
  · exact step 5297 5399 p (by assumption) h
  rcases Nat.lt_or_ge p 5501 with h | h0
  · exact step 5399 5501 p (by assumption) h
  rcases Nat.lt_or_ge p 5591 with h | h0
  · exact step 5501 5591 p (by assumption) h
  rcases Nat.lt_or_ge p 5693 with h | h0
  · exact step 5591 5693 p (by assumption) h
  rcases Nat.lt_or_ge p 5791 with h | h0
  · exact step 5693 5791 p (by assumption) h
  rcases Nat.lt_or_ge p 5897 with h | h0
  · exact step 5791 5897 p (by assumption) h
  rcases Nat.lt_or_ge p 5987 with h | h0
  · exact step 5897 5987 p (by assumption) h
  rcases Nat.lt_or_ge p 6091 with h | h0
  · exact step 5987 6091 p (by assumption) h
  rcases Nat.lt_or_ge p 6199 with h | h0
  · exact step 6091 6199 p (by assumption) h
  rcases Nat.lt_or_ge p 6301 with h | h0
  · exact step 6199 6301 p (by assumption) h
  rcases Nat.lt_or_ge p 6397 with h | h0
  · exact step 6301 6397 p (by assumption) h
  rcases Nat.lt_or_ge p 6491 with h | h0
  · exact step 6397 6491 p (by assumption) h
  rcases Nat.lt_or_ge p 6599 with h | h0
  · exact step 6491 6599 p (by assumption) h
  rcases Nat.lt_or_ge p 6709 with h | h0
  · exact step 6599 6709 p (by assumption) h
  rcases Nat.lt_or_ge p 6823 with h | h0
  · exact step 6709 6823 p (by assumption) h
  rcases Nat.lt_or_ge p 6917 with h | h0
  · exact step 6823 6917 p (by assumption) h
  rcases Nat.lt_or_ge p 7027 with h | h0
  · exact step 6917 7027 p (by assumption) h
  rcases Nat.lt_or_ge p 7129 with h | h0
  · exact step 7027 7129 p (by assumption) h
  rcases Nat.lt_or_ge p 7247 with h | h0
  · exact step 7129 7247 p (by assumption) h
  rcases Nat.lt_or_ge p 7351 with h | h0
  · exact step 7247 7351 p (by assumption) h
  rcases Nat.lt_or_ge p 7459 with h | h0
  · exact step 7351 7459 p (by assumption) h
  rcases Nat.lt_or_ge p 7577 with h | h0
  · exact step 7459 7577 p (by assumption) h
  rcases Nat.lt_or_ge p 7699 with h | h0
  · exact step 7577 7699 p (by assumption) h
  rcases Nat.lt_or_ge p 7823 with h | h0
  · exact step 7699 7823 p (by assumption) h
  rcases Nat.lt_or_ge p 7937 with h | h0
  · exact step 7823 7937 p (by assumption) h
  rcases Nat.lt_or_ge p 8059 with h | h0
  · exact step 7937 8059 p (by assumption) h
  rcases Nat.lt_or_ge p 8179 with h | h0
  · exact step 8059 8179 p (by assumption) h
  rcases Nat.lt_or_ge p 8297 with h | h0
  · exact step 8179 8297 p (by assumption) h
  rcases Nat.lt_or_ge p 8423 with h | h0
  · exact step 8297 8423 p (by assumption) h
  rcases Nat.lt_or_ge p 8543 with h | h0
  · exact step 8423 8543 p (by assumption) h
  rcases Nat.lt_or_ge p 8669 with h | h0
  · exact step 8543 8669 p (by assumption) h
  rcases Nat.lt_or_ge p 8783 with h | h0
  · exact step 8669 8783 p (by assumption) h
  rcases Nat.lt_or_ge p 8893 with h | h0
  · exact step 8783 8893 p (by assumption) h
  rcases Nat.lt_or_ge p 9013 with h | h0
  · exact step 8893 9013 p (by assumption) h
  rcases Nat.lt_or_ge p 9137 with h | h0
  · exact step 9013 9137 p (by assumption) h
  rcases Nat.lt_or_ge p 9257 with h | h0
  · exact step 9137 9257 p (by assumption) h
  rcases Nat.lt_or_ge p 9391 with h | h0
  · exact step 9257 9391 p (by assumption) h
  rcases Nat.lt_or_ge p 9521 with h | h0
  · exact step 9391 9521 p (by assumption) h
  rcases Nat.lt_or_ge p 9649 with h | h0
  · exact step 9521 9649 p (by assumption) h
  rcases Nat.lt_or_ge p 9787 with h | h0
  · exact step 9649 9787 p (by assumption) h
  rcases Nat.lt_or_ge p 9923 with h | h0
  · exact step 9787 9923 p (by assumption) h
  rcases Nat.lt_or_ge p 10061 with h | h0
  · exact step 9923 10061 p (by assumption) h
  rcases Nat.lt_or_ge p 10193 with h | h0
  · exact step 10061 10193 p (by assumption) h
  rcases Nat.lt_or_ge p 10333 with h | h0
  · exact step 10193 10333 p (by assumption) h
  rcases Nat.lt_or_ge p 10463 with h | h0
  · exact step 10333 10463 p (by assumption) h
  rcases Nat.lt_or_ge p 10607 with h | h0
  · exact step 10463 10607 p (by assumption) h
  rcases Nat.lt_or_ge p 10739 with h | h0
  · exact step 10607 10739 p (by assumption) h
  rcases Nat.lt_or_ge p 10883 with h | h0
  · exact step 10739 10883 p (by assumption) h
  rcases Nat.lt_or_ge p 11027 with h | h0
  · exact step 10883 11027 p (by assumption) h
  rcases Nat.lt_or_ge p 11173 with h | h0
  · exact step 11027 11173 p (by assumption) h
  rcases Nat.lt_or_ge p 11321 with h | h0
  · exact step 11173 11321 p (by assumption) h
  rcases Nat.lt_or_ge p 11471 with h | h0
  · exact step 11321 11471 p (by assumption) h
  rcases Nat.lt_or_ge p 11621 with h | h0
  · exact step 11471 11621 p (by assumption) h
  rcases Nat.lt_or_ge p 11743 with h | h0
  · exact step 11621 11743 p (by assumption) h
  rcases Nat.lt_or_ge p 11887 with h | h0
  · exact step 11743 11887 p (by assumption) h
  rcases Nat.lt_or_ge p 12041 with h | h0
  · exact step 11887 12041 p (by assumption) h
  rcases Nat.lt_or_ge p 12163 with h | h0
  · exact step 12041 12163 p (by assumption) h
  rcases Nat.lt_or_ge p 12301 with h | h0
  · exact step 12163 12301 p (by assumption) h
  rcases Nat.lt_or_ge p 12457 with h | h0
  · exact step 12301 12457 p (by assumption) h
  rcases Nat.lt_or_ge p 12613 with h | h0
  · exact step 12457 12613 p (by assumption) h
  rcases Nat.lt_or_ge p 12763 with h | h0
  · exact step 12613 12763 p (by assumption) h
  rcases Nat.lt_or_ge p 12919 with h | h0
  · exact step 12763 12919 p (by assumption) h
  rcases Nat.lt_or_ge p 13063 with h | h0
  · exact step 12919 13063 p (by assumption) h
  rcases Nat.lt_or_ge p 13219 with h | h0
  · exact step 13063 13219 p (by assumption) h
  rcases Nat.lt_or_ge p 13381 with h | h0
  · exact step 13219 13381 p (by assumption) h
  rcases Nat.lt_or_ge p 13537 with h | h0
  · exact step 13381 13537 p (by assumption) h
  rcases Nat.lt_or_ge p 13697 with h | h0
  · exact step 13537 13697 p (by assumption) h
  rcases Nat.lt_or_ge p 13859 with h | h0
  · exact step 13697 13859 p (by assumption) h
  rcases Nat.lt_or_ge p 14011 with h | h0
  · exact step 13859 14011 p (by assumption) h
  rcases Nat.lt_or_ge p 14177 with h | h0
  · exact step 14011 14177 p (by assumption) h
  rcases Nat.lt_or_ge p 14341 with h | h0
  · exact step 14177 14341 p (by assumption) h
  rcases Nat.lt_or_ge p 14503 with h | h0
  · exact step 14341 14503 p (by assumption) h
  rcases Nat.lt_or_ge p 14669 with h | h0
  · exact step 14503 14669 p (by assumption) h
  rcases Nat.lt_or_ge p 14831 with h | h0
  · exact step 14669 14831 p (by assumption) h
  rcases Nat.lt_or_ge p 14983 with h | h0
  · exact step 14831 14983 p (by assumption) h
  rcases Nat.lt_or_ge p 15149 with h | h0
  · exact step 14983 15149 p (by assumption) h
  rcases Nat.lt_or_ge p 15319 with h | h0
  · exact step 15149 15319 p (by assumption) h
  rcases Nat.lt_or_ge p 15493 with h | h0
  · exact step 15319 15493 p (by assumption) h
  rcases Nat.lt_or_ge p 15667 with h | h0
  · exact step 15493 15667 p (by assumption) h
  rcases Nat.lt_or_ge p 15823 with h | h0
  · exact step 15667 15823 p (by assumption) h
  rcases Nat.lt_or_ge p 15991 with h | h0
  · exact step 15823 15991 p (by assumption) h
  rcases Nat.lt_or_ge p 16141 with h | h0
  · exact step 15991 16141 p (by assumption) h
  rcases Nat.lt_or_ge p 16319 with h | h0
  · exact step 16141 16319 p (by assumption) h
  rcases Nat.lt_or_ge p 16493 with h | h0
  · exact step 16319 16493 p (by assumption) h
  exact step 16493 16673 p (by assumption) h1

theorem C16673 : ∀ p, 16673 ≤ p → p < 38767 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 16843 with h | h0
  · exact step 16673 16843 p (by assumption) h
  rcases Nat.lt_or_ge p 17021 with h | h0
  · exact step 16843 17021 p (by assumption) h
  rcases Nat.lt_or_ge p 17203 with h | h0
  · exact step 17021 17203 p (by assumption) h
  rcases Nat.lt_or_ge p 17387 with h | h0
  · exact step 17203 17387 p (by assumption) h
  rcases Nat.lt_or_ge p 17573 with h | h0
  · exact step 17387 17573 p (by assumption) h
  rcases Nat.lt_or_ge p 17749 with h | h0
  · exact step 17573 17749 p (by assumption) h
  rcases Nat.lt_or_ge p 17929 with h | h0
  · exact step 17749 17929 p (by assumption) h
  rcases Nat.lt_or_ge p 18097 with h | h0
  · exact step 17929 18097 p (by assumption) h
  rcases Nat.lt_or_ge p 18287 with h | h0
  · exact step 18097 18287 p (by assumption) h
  rcases Nat.lt_or_ge p 18461 with h | h0
  · exact step 18287 18461 p (by assumption) h
  rcases Nat.lt_or_ge p 18637 with h | h0
  · exact step 18461 18637 p (by assumption) h
  rcases Nat.lt_or_ge p 18803 with h | h0
  · exact step 18637 18803 p (by assumption) h
  rcases Nat.lt_or_ge p 18979 with h | h0
  · exact step 18803 18979 p (by assumption) h
  rcases Nat.lt_or_ge p 19163 with h | h0
  · exact step 18979 19163 p (by assumption) h
  rcases Nat.lt_or_ge p 19333 with h | h0
  · exact step 19163 19333 p (by assumption) h
  rcases Nat.lt_or_ge p 19507 with h | h0
  · exact step 19333 19507 p (by assumption) h
  rcases Nat.lt_or_ge p 19699 with h | h0
  · exact step 19507 19699 p (by assumption) h
  rcases Nat.lt_or_ge p 19891 with h | h0
  · exact step 19699 19891 p (by assumption) h
  rcases Nat.lt_or_ge p 20089 with h | h0
  · exact step 19891 20089 p (by assumption) h
  rcases Nat.lt_or_ge p 20287 with h | h0
  · exact step 20089 20287 p (by assumption) h
  rcases Nat.lt_or_ge p 20483 with h | h0
  · exact step 20287 20483 p (by assumption) h
  rcases Nat.lt_or_ge p 20681 with h | h0
  · exact step 20483 20681 p (by assumption) h
  rcases Nat.lt_or_ge p 20879 with h | h0
  · exact step 20681 20879 p (by assumption) h
  rcases Nat.lt_or_ge p 21067 with h | h0
  · exact step 20879 21067 p (by assumption) h
  rcases Nat.lt_or_ge p 21269 with h | h0
  · exact step 21067 21269 p (by assumption) h
  rcases Nat.lt_or_ge p 21467 with h | h0
  · exact step 21269 21467 p (by assumption) h
  rcases Nat.lt_or_ge p 21673 with h | h0
  · exact step 21467 21673 p (by assumption) h
  rcases Nat.lt_or_ge p 21881 with h | h0
  · exact step 21673 21881 p (by assumption) h
  rcases Nat.lt_or_ge p 22079 with h | h0
  · exact step 21881 22079 p (by assumption) h
  rcases Nat.lt_or_ge p 22283 with h | h0
  · exact step 22079 22283 p (by assumption) h
  rcases Nat.lt_or_ge p 22483 with h | h0
  · exact step 22283 22483 p (by assumption) h
  rcases Nat.lt_or_ge p 22691 with h | h0
  · exact step 22483 22691 p (by assumption) h
  rcases Nat.lt_or_ge p 22901 with h | h0
  · exact step 22691 22901 p (by assumption) h
  rcases Nat.lt_or_ge p 23099 with h | h0
  · exact step 22901 23099 p (by assumption) h
  rcases Nat.lt_or_ge p 23311 with h | h0
  · exact step 23099 23311 p (by assumption) h
  rcases Nat.lt_or_ge p 23509 with h | h0
  · exact step 23311 23509 p (by assumption) h
  rcases Nat.lt_or_ge p 23719 with h | h0
  · exact step 23509 23719 p (by assumption) h
  rcases Nat.lt_or_ge p 23929 with h | h0
  · exact step 23719 23929 p (by assumption) h
  rcases Nat.lt_or_ge p 24137 with h | h0
  · exact step 23929 24137 p (by assumption) h
  rcases Nat.lt_or_ge p 24337 with h | h0
  · exact step 24137 24337 p (by assumption) h
  rcases Nat.lt_or_ge p 24551 with h | h0
  · exact step 24337 24551 p (by assumption) h
  rcases Nat.lt_or_ge p 24767 with h | h0
  · exact step 24551 24767 p (by assumption) h
  rcases Nat.lt_or_ge p 24989 with h | h0
  · exact step 24767 24989 p (by assumption) h
  rcases Nat.lt_or_ge p 25189 with h | h0
  · exact step 24989 25189 p (by assumption) h
  rcases Nat.lt_or_ge p 25411 with h | h0
  · exact step 25189 25411 p (by assumption) h
  rcases Nat.lt_or_ge p 25633 with h | h0
  · exact step 25411 25633 p (by assumption) h
  rcases Nat.lt_or_ge p 25849 with h | h0
  · exact step 25633 25849 p (by assumption) h
  rcases Nat.lt_or_ge p 26053 with h | h0
  · exact step 25849 26053 p (by assumption) h
  rcases Nat.lt_or_ge p 26267 with h | h0
  · exact step 26053 26267 p (by assumption) h
  rcases Nat.lt_or_ge p 26489 with h | h0
  · exact step 26267 26489 p (by assumption) h
  rcases Nat.lt_or_ge p 26717 with h | h0
  · exact step 26489 26717 p (by assumption) h
  rcases Nat.lt_or_ge p 26947 with h | h0
  · exact step 26717 26947 p (by assumption) h
  rcases Nat.lt_or_ge p 27179 with h | h0
  · exact step 26947 27179 p (by assumption) h
  rcases Nat.lt_or_ge p 27409 with h | h0
  · exact step 27179 27409 p (by assumption) h
  rcases Nat.lt_or_ge p 27631 with h | h0
  · exact step 27409 27631 p (by assumption) h
  rcases Nat.lt_or_ge p 27851 with h | h0
  · exact step 27631 27851 p (by assumption) h
  rcases Nat.lt_or_ge p 28087 with h | h0
  · exact step 27851 28087 p (by assumption) h
  rcases Nat.lt_or_ge p 28319 with h | h0
  · exact step 28087 28319 p (by assumption) h
  rcases Nat.lt_or_ge p 28549 with h | h0
  · exact step 28319 28549 p (by assumption) h
  rcases Nat.lt_or_ge p 28771 with h | h0
  · exact step 28549 28771 p (by assumption) h
  rcases Nat.lt_or_ge p 29009 with h | h0
  · exact step 28771 29009 p (by assumption) h
  rcases Nat.lt_or_ge p 29243 with h | h0
  · exact step 29009 29243 p (by assumption) h
  rcases Nat.lt_or_ge p 29483 with h | h0
  · exact step 29243 29483 p (by assumption) h
  rcases Nat.lt_or_ge p 29723 with h | h0
  · exact step 29483 29723 p (by assumption) h
  rcases Nat.lt_or_ge p 29959 with h | h0
  · exact step 29723 29959 p (by assumption) h
  rcases Nat.lt_or_ge p 30203 with h | h0
  · exact step 29959 30203 p (by assumption) h
  rcases Nat.lt_or_ge p 30431 with h | h0
  · exact step 30203 30431 p (by assumption) h
  rcases Nat.lt_or_ge p 30677 with h | h0
  · exact step 30431 30677 p (by assumption) h
  rcases Nat.lt_or_ge p 30911 with h | h0
  · exact step 30677 30911 p (by assumption) h
  rcases Nat.lt_or_ge p 31159 with h | h0
  · exact step 30911 31159 p (by assumption) h
  rcases Nat.lt_or_ge p 31397 with h | h0
  · exact step 31159 31397 p (by assumption) h
  rcases Nat.lt_or_ge p 31643 with h | h0
  · exact step 31397 31643 p (by assumption) h
  rcases Nat.lt_or_ge p 31891 with h | h0
  · exact step 31643 31891 p (by assumption) h
  rcases Nat.lt_or_ge p 32143 with h | h0
  · exact step 31891 32143 p (by assumption) h
  rcases Nat.lt_or_ge p 32381 with h | h0
  · exact step 32143 32381 p (by assumption) h
  rcases Nat.lt_or_ge p 32633 with h | h0
  · exact step 32381 32633 p (by assumption) h
  rcases Nat.lt_or_ge p 32887 with h | h0
  · exact step 32633 32887 p (by assumption) h
  rcases Nat.lt_or_ge p 33119 with h | h0
  · exact step 32887 33119 p (by assumption) h
  rcases Nat.lt_or_ge p 33359 with h | h0
  · exact step 33119 33359 p (by assumption) h
  rcases Nat.lt_or_ge p 33617 with h | h0
  · exact step 33359 33617 p (by assumption) h
  rcases Nat.lt_or_ge p 33871 with h | h0
  · exact step 33617 33871 p (by assumption) h
  rcases Nat.lt_or_ge p 34129 with h | h0
  · exact step 33871 34129 p (by assumption) h
  rcases Nat.lt_or_ge p 34381 with h | h0
  · exact step 34129 34381 p (by assumption) h
  rcases Nat.lt_or_ge p 34631 with h | h0
  · exact step 34381 34631 p (by assumption) h
  rcases Nat.lt_or_ge p 34883 with h | h0
  · exact step 34631 34883 p (by assumption) h
  rcases Nat.lt_or_ge p 35141 with h | h0
  · exact step 34883 35141 p (by assumption) h
  rcases Nat.lt_or_ge p 35401 with h | h0
  · exact step 35141 35401 p (by assumption) h
  rcases Nat.lt_or_ge p 35617 with h | h0
  · exact step 35401 35617 p (by assumption) h
  rcases Nat.lt_or_ge p 35879 with h | h0
  · exact step 35617 35879 p (by assumption) h
  rcases Nat.lt_or_ge p 36137 with h | h0
  · exact step 35879 36137 p (by assumption) h
  rcases Nat.lt_or_ge p 36389 with h | h0
  · exact step 36137 36389 p (by assumption) h
  rcases Nat.lt_or_ge p 36653 with h | h0
  · exact step 36389 36653 p (by assumption) h
  rcases Nat.lt_or_ge p 36923 with h | h0
  · exact step 36653 36923 p (by assumption) h
  rcases Nat.lt_or_ge p 37189 with h | h0
  · exact step 36923 37189 p (by assumption) h
  rcases Nat.lt_or_ge p 37447 with h | h0
  · exact step 37189 37447 p (by assumption) h
  rcases Nat.lt_or_ge p 37717 with h | h0
  · exact step 37447 37717 p (by assumption) h
  rcases Nat.lt_or_ge p 37991 with h | h0
  · exact step 37717 37991 p (by assumption) h
  rcases Nat.lt_or_ge p 38261 with h | h0
  · exact step 37991 38261 p (by assumption) h
  rcases Nat.lt_or_ge p 38501 with h | h0
  · exact step 38261 38501 p (by assumption) h
  exact step 38501 38767 p (by assumption) h1

theorem C38767 : ∀ p, 38767 ≤ p → p < 70393 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 39043 with h | h0
  · exact step 38767 39043 p (by assumption) h
  rcases Nat.lt_or_ge p 39317 with h | h0
  · exact step 39043 39317 p (by assumption) h
  rcases Nat.lt_or_ge p 39581 with h | h0
  · exact step 39317 39581 p (by assumption) h
  rcases Nat.lt_or_ge p 39857 with h | h0
  · exact step 39581 39857 p (by assumption) h
  rcases Nat.lt_or_ge p 40129 with h | h0
  · exact step 39857 40129 p (by assumption) h
  rcases Nat.lt_or_ge p 40387 with h | h0
  · exact step 40129 40387 p (by assumption) h
  rcases Nat.lt_or_ge p 40639 with h | h0
  · exact step 40387 40639 p (by assumption) h
  rcases Nat.lt_or_ge p 40903 with h | h0
  · exact step 40639 40903 p (by assumption) h
  rcases Nat.lt_or_ge p 41189 with h | h0
  · exact step 40903 41189 p (by assumption) h
  rcases Nat.lt_or_ge p 41467 with h | h0
  · exact step 41189 41467 p (by assumption) h
  rcases Nat.lt_or_ge p 41737 with h | h0
  · exact step 41467 41737 p (by assumption) h
  rcases Nat.lt_or_ge p 42023 with h | h0
  · exact step 41737 42023 p (by assumption) h
  rcases Nat.lt_or_ge p 42307 with h | h0
  · exact step 42023 42307 p (by assumption) h
  rcases Nat.lt_or_ge p 42589 with h | h0
  · exact step 42307 42589 p (by assumption) h
  rcases Nat.lt_or_ge p 42863 with h | h0
  · exact step 42589 42863 p (by assumption) h
  rcases Nat.lt_or_ge p 43151 with h | h0
  · exact step 42863 43151 p (by assumption) h
  rcases Nat.lt_or_ge p 43441 with h | h0
  · exact step 43151 43441 p (by assumption) h
  rcases Nat.lt_or_ge p 43721 with h | h0
  · exact step 43441 43721 p (by assumption) h
  rcases Nat.lt_or_ge p 43997 with h | h0
  · exact step 43721 43997 p (by assumption) h
  rcases Nat.lt_or_ge p 44293 with h | h0
  · exact step 43997 44293 p (by assumption) h
  rcases Nat.lt_or_ge p 44587 with h | h0
  · exact step 44293 44587 p (by assumption) h
  rcases Nat.lt_or_ge p 44879 with h | h0
  · exact step 44587 44879 p (by assumption) h
  rcases Nat.lt_or_ge p 45161 with h | h0
  · exact step 44879 45161 p (by assumption) h
  rcases Nat.lt_or_ge p 45439 with h | h0
  · exact step 45161 45439 p (by assumption) h
  rcases Nat.lt_or_ge p 45737 with h | h0
  · exact step 45439 45737 p (by assumption) h
  rcases Nat.lt_or_ge p 46027 with h | h0
  · exact step 45737 46027 p (by assumption) h
  rcases Nat.lt_or_ge p 46327 with h | h0
  · exact step 46027 46327 p (by assumption) h
  rcases Nat.lt_or_ge p 46619 with h | h0
  · exact step 46327 46619 p (by assumption) h
  rcases Nat.lt_or_ge p 46919 with h | h0
  · exact step 46619 46919 p (by assumption) h
  rcases Nat.lt_or_ge p 47221 with h | h0
  · exact step 46919 47221 p (by assumption) h
  rcases Nat.lt_or_ge p 47527 with h | h0
  · exact step 47221 47527 p (by assumption) h
  rcases Nat.lt_or_ge p 47819 with h | h0
  · exact step 47527 47819 p (by assumption) h
  rcases Nat.lt_or_ge p 48121 with h | h0
  · exact step 47819 48121 p (by assumption) h
  rcases Nat.lt_or_ge p 48413 with h | h0
  · exact step 48121 48413 p (by assumption) h
  rcases Nat.lt_or_ge p 48679 with h | h0
  · exact step 48413 48679 p (by assumption) h
  rcases Nat.lt_or_ge p 48991 with h | h0
  · exact step 48679 48991 p (by assumption) h
  rcases Nat.lt_or_ge p 49297 with h | h0
  · exact step 48991 49297 p (by assumption) h
  rcases Nat.lt_or_ge p 49603 with h | h0
  · exact step 49297 49603 p (by assumption) h
  rcases Nat.lt_or_ge p 49891 with h | h0
  · exact step 49603 49891 p (by assumption) h
  rcases Nat.lt_or_ge p 50177 with h | h0
  · exact step 49891 50177 p (by assumption) h
  rcases Nat.lt_or_ge p 50461 with h | h0
  · exact step 50177 50461 p (by assumption) h
  rcases Nat.lt_or_ge p 50777 with h | h0
  · exact step 50461 50777 p (by assumption) h
  rcases Nat.lt_or_ge p 51071 with h | h0
  · exact step 50777 51071 p (by assumption) h
  rcases Nat.lt_or_ge p 51383 with h | h0
  · exact step 51071 51383 p (by assumption) h
  rcases Nat.lt_or_ge p 51691 with h | h0
  · exact step 51383 51691 p (by assumption) h
  rcases Nat.lt_or_ge p 52009 with h | h0
  · exact step 51691 52009 p (by assumption) h
  rcases Nat.lt_or_ge p 52321 with h | h0
  · exact step 52009 52321 p (by assumption) h
  rcases Nat.lt_or_ge p 52639 with h | h0
  · exact step 52321 52639 p (by assumption) h
  rcases Nat.lt_or_ge p 52963 with h | h0
  · exact step 52639 52963 p (by assumption) h
  rcases Nat.lt_or_ge p 53281 with h | h0
  · exact step 52963 53281 p (by assumption) h
  rcases Nat.lt_or_ge p 53597 with h | h0
  · exact step 53281 53597 p (by assumption) h
  rcases Nat.lt_or_ge p 53923 with h | h0
  · exact step 53597 53923 p (by assumption) h
  rcases Nat.lt_or_ge p 54251 with h | h0
  · exact step 53923 54251 p (by assumption) h
  rcases Nat.lt_or_ge p 54577 with h | h0
  · exact step 54251 54577 p (by assumption) h
  rcases Nat.lt_or_ge p 54907 with h | h0
  · exact step 54577 54907 p (by assumption) h
  rcases Nat.lt_or_ge p 55229 with h | h0
  · exact step 54907 55229 p (by assumption) h
  rcases Nat.lt_or_ge p 55547 with h | h0
  · exact step 55229 55547 p (by assumption) h
  rcases Nat.lt_or_ge p 55871 with h | h0
  · exact step 55547 55871 p (by assumption) h
  rcases Nat.lt_or_ge p 56197 with h | h0
  · exact step 55871 56197 p (by assumption) h
  rcases Nat.lt_or_ge p 56531 with h | h0
  · exact step 56197 56531 p (by assumption) h
  rcases Nat.lt_or_ge p 56857 with h | h0
  · exact step 56531 56857 p (by assumption) h
  rcases Nat.lt_or_ge p 57193 with h | h0
  · exact step 56857 57193 p (by assumption) h
  rcases Nat.lt_or_ge p 57529 with h | h0
  · exact step 57193 57529 p (by assumption) h
  rcases Nat.lt_or_ge p 57859 with h | h0
  · exact step 57529 57859 p (by assumption) h
  rcases Nat.lt_or_ge p 58199 with h | h0
  · exact step 57859 58199 p (by assumption) h
  rcases Nat.lt_or_ge p 58537 with h | h0
  · exact step 58199 58537 p (by assumption) h
  rcases Nat.lt_or_ge p 58831 with h | h0
  · exact step 58537 58831 p (by assumption) h
  rcases Nat.lt_or_ge p 59167 with h | h0
  · exact step 58831 59167 p (by assumption) h
  rcases Nat.lt_or_ge p 59509 with h | h0
  · exact step 59167 59509 p (by assumption) h
  rcases Nat.lt_or_ge p 59833 with h | h0
  · exact step 59509 59833 p (by assumption) h
  rcases Nat.lt_or_ge p 60169 with h | h0
  · exact step 59833 60169 p (by assumption) h
  rcases Nat.lt_or_ge p 60509 with h | h0
  · exact step 60169 60509 p (by assumption) h
  rcases Nat.lt_or_ge p 60821 with h | h0
  · exact step 60509 60821 p (by assumption) h
  rcases Nat.lt_or_ge p 61169 with h | h0
  · exact step 60821 61169 p (by assumption) h
  rcases Nat.lt_or_ge p 61511 with h | h0
  · exact step 61169 61511 p (by assumption) h
  rcases Nat.lt_or_ge p 61861 with h | h0
  · exact step 61511 61861 p (by assumption) h
  rcases Nat.lt_or_ge p 62207 with h | h0
  · exact step 61861 62207 p (by assumption) h
  rcases Nat.lt_or_ge p 62549 with h | h0
  · exact step 62207 62549 p (by assumption) h
  rcases Nat.lt_or_ge p 62897 with h | h0
  · exact step 62549 62897 p (by assumption) h
  rcases Nat.lt_or_ge p 63247 with h | h0
  · exact step 62897 63247 p (by assumption) h
  rcases Nat.lt_or_ge p 63601 with h | h0
  · exact step 63247 63601 p (by assumption) h
  rcases Nat.lt_or_ge p 63949 with h | h0
  · exact step 63601 63949 p (by assumption) h
  rcases Nat.lt_or_ge p 64303 with h | h0
  · exact step 63949 64303 p (by assumption) h
  rcases Nat.lt_or_ge p 64661 with h | h0
  · exact step 64303 64661 p (by assumption) h
  rcases Nat.lt_or_ge p 65011 with h | h0
  · exact step 64661 65011 p (by assumption) h
  rcases Nat.lt_or_ge p 65371 with h | h0
  · exact step 65011 65371 p (by assumption) h
  rcases Nat.lt_or_ge p 65731 with h | h0
  · exact step 65371 65731 p (by assumption) h
  rcases Nat.lt_or_ge p 66089 with h | h0
  · exact step 65731 66089 p (by assumption) h
  rcases Nat.lt_or_ge p 66449 with h | h0
  · exact step 66089 66449 p (by assumption) h
  rcases Nat.lt_or_ge p 66809 with h | h0
  · exact step 66449 66809 p (by assumption) h
  rcases Nat.lt_or_ge p 67169 with h | h0
  · exact step 66809 67169 p (by assumption) h
  rcases Nat.lt_or_ge p 67531 with h | h0
  · exact step 67169 67531 p (by assumption) h
  rcases Nat.lt_or_ge p 67891 with h | h0
  · exact step 67531 67891 p (by assumption) h
  rcases Nat.lt_or_ge p 68239 with h | h0
  · exact step 67891 68239 p (by assumption) h
  rcases Nat.lt_or_ge p 68597 with h | h0
  · exact step 68239 68597 p (by assumption) h
  rcases Nat.lt_or_ge p 68963 with h | h0
  · exact step 68597 68963 p (by assumption) h
  rcases Nat.lt_or_ge p 69317 with h | h0
  · exact step 68963 69317 p (by assumption) h
  rcases Nat.lt_or_ge p 69677 with h | h0
  · exact step 69317 69677 p (by assumption) h
  rcases Nat.lt_or_ge p 70039 with h | h0
  · exact step 69677 70039 p (by assumption) h
  exact step 70039 70393 p (by assumption) h1

theorem C70393 : ∀ p, 70393 ≤ p → p < 111871 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 70753 with h | h0
  · exact step 70393 70753 p (by assumption) h
  rcases Nat.lt_or_ge p 71129 with h | h0
  · exact step 70753 71129 p (by assumption) h
  rcases Nat.lt_or_ge p 71503 with h | h0
  · exact step 71129 71503 p (by assumption) h
  rcases Nat.lt_or_ge p 71881 with h | h0
  · exact step 71503 71881 p (by assumption) h
  rcases Nat.lt_or_ge p 72253 with h | h0
  · exact step 71881 72253 p (by assumption) h
  rcases Nat.lt_or_ge p 72623 with h | h0
  · exact step 72253 72623 p (by assumption) h
  rcases Nat.lt_or_ge p 72997 with h | h0
  · exact step 72623 72997 p (by assumption) h
  rcases Nat.lt_or_ge p 73379 with h | h0
  · exact step 72997 73379 p (by assumption) h
  rcases Nat.lt_or_ge p 73757 with h | h0
  · exact step 73379 73757 p (by assumption) h
  rcases Nat.lt_or_ge p 74131 with h | h0
  · exact step 73757 74131 p (by assumption) h
  rcases Nat.lt_or_ge p 74509 with h | h0
  · exact step 74131 74509 p (by assumption) h
  rcases Nat.lt_or_ge p 74891 with h | h0
  · exact step 74509 74891 p (by assumption) h
  rcases Nat.lt_or_ge p 75277 with h | h0
  · exact step 74891 75277 p (by assumption) h
  rcases Nat.lt_or_ge p 75659 with h | h0
  · exact step 75277 75659 p (by assumption) h
  rcases Nat.lt_or_ge p 76039 with h | h0
  · exact step 75659 76039 p (by assumption) h
  rcases Nat.lt_or_ge p 76423 with h | h0
  · exact step 76039 76423 p (by assumption) h
  rcases Nat.lt_or_ge p 76801 with h | h0
  · exact step 76423 76801 p (by assumption) h
  rcases Nat.lt_or_ge p 77191 with h | h0
  · exact step 76801 77191 p (by assumption) h
  rcases Nat.lt_or_ge p 77573 with h | h0
  · exact step 77191 77573 p (by assumption) h
  rcases Nat.lt_or_ge p 77951 with h | h0
  · exact step 77573 77951 p (by assumption) h
  rcases Nat.lt_or_ge p 78341 with h | h0
  · exact step 77951 78341 p (by assumption) h
  rcases Nat.lt_or_ge p 78721 with h | h0
  · exact step 78341 78721 p (by assumption) h
  rcases Nat.lt_or_ge p 79111 with h | h0
  · exact step 78721 79111 p (by assumption) h
  rcases Nat.lt_or_ge p 79493 with h | h0
  · exact step 79111 79493 p (by assumption) h
  rcases Nat.lt_or_ge p 79889 with h | h0
  · exact step 79493 79889 p (by assumption) h
  rcases Nat.lt_or_ge p 80287 with h | h0
  · exact step 79889 80287 p (by assumption) h
  rcases Nat.lt_or_ge p 80687 with h | h0
  · exact step 80287 80687 p (by assumption) h
  rcases Nat.lt_or_ge p 81083 with h | h0
  · exact step 80687 81083 p (by assumption) h
  rcases Nat.lt_or_ge p 81463 with h | h0
  · exact step 81083 81463 p (by assumption) h
  rcases Nat.lt_or_ge p 81853 with h | h0
  · exact step 81463 81853 p (by assumption) h
  rcases Nat.lt_or_ge p 82241 with h | h0
  · exact step 81853 82241 p (by assumption) h
  rcases Nat.lt_or_ge p 82633 with h | h0
  · exact step 82241 82633 p (by assumption) h
  rcases Nat.lt_or_ge p 83023 with h | h0
  · exact step 82633 83023 p (by assumption) h
  rcases Nat.lt_or_ge p 83423 with h | h0
  · exact step 83023 83423 p (by assumption) h
  rcases Nat.lt_or_ge p 83813 with h | h0
  · exact step 83423 83813 p (by assumption) h
  rcases Nat.lt_or_ge p 84221 with h | h0
  · exact step 83813 84221 p (by assumption) h
  rcases Nat.lt_or_ge p 84631 with h | h0
  · exact step 84221 84631 p (by assumption) h
  rcases Nat.lt_or_ge p 85037 with h | h0
  · exact step 84631 85037 p (by assumption) h
  rcases Nat.lt_or_ge p 85447 with h | h0
  · exact step 85037 85447 p (by assumption) h
  rcases Nat.lt_or_ge p 85853 with h | h0
  · exact step 85447 85853 p (by assumption) h
  rcases Nat.lt_or_ge p 86263 with h | h0
  · exact step 85853 86263 p (by assumption) h
  rcases Nat.lt_or_ge p 86677 with h | h0
  · exact step 86263 86677 p (by assumption) h
  rcases Nat.lt_or_ge p 87083 with h | h0
  · exact step 86677 87083 p (by assumption) h
  rcases Nat.lt_or_ge p 87491 with h | h0
  · exact step 87083 87491 p (by assumption) h
  rcases Nat.lt_or_ge p 87887 with h | h0
  · exact step 87491 87887 p (by assumption) h
  rcases Nat.lt_or_ge p 88301 with h | h0
  · exact step 87887 88301 p (by assumption) h
  rcases Nat.lt_or_ge p 88721 with h | h0
  · exact step 88301 88721 p (by assumption) h
  rcases Nat.lt_or_ge p 89137 with h | h0
  · exact step 88721 89137 p (by assumption) h
  rcases Nat.lt_or_ge p 89533 with h | h0
  · exact step 89137 89533 p (by assumption) h
  rcases Nat.lt_or_ge p 89939 with h | h0
  · exact step 89533 89939 p (by assumption) h
  rcases Nat.lt_or_ge p 90359 with h | h0
  · exact step 89939 90359 p (by assumption) h
  rcases Nat.lt_or_ge p 90749 with h | h0
  · exact step 90359 90749 p (by assumption) h
  rcases Nat.lt_or_ge p 91163 with h | h0
  · exact step 90749 91163 p (by assumption) h
  rcases Nat.lt_or_ge p 91583 with h | h0
  · exact step 91163 91583 p (by assumption) h
  rcases Nat.lt_or_ge p 92009 with h | h0
  · exact step 91583 92009 p (by assumption) h
  rcases Nat.lt_or_ge p 92431 with h | h0
  · exact step 92009 92431 p (by assumption) h
  rcases Nat.lt_or_ge p 92857 with h | h0
  · exact step 92431 92857 p (by assumption) h
  rcases Nat.lt_or_ge p 93287 with h | h0
  · exact step 92857 93287 p (by assumption) h
  rcases Nat.lt_or_ge p 93703 with h | h0
  · exact step 93287 93703 p (by assumption) h
  rcases Nat.lt_or_ge p 94121 with h | h0
  · exact step 93703 94121 p (by assumption) h
  rcases Nat.lt_or_ge p 94547 with h | h0
  · exact step 94121 94547 p (by assumption) h
  rcases Nat.lt_or_ge p 94961 with h | h0
  · exact step 94547 94961 p (by assumption) h
  rcases Nat.lt_or_ge p 95393 with h | h0
  · exact step 94961 95393 p (by assumption) h
  rcases Nat.lt_or_ge p 95819 with h | h0
  · exact step 95393 95819 p (by assumption) h
  rcases Nat.lt_or_ge p 96233 with h | h0
  · exact step 95819 96233 p (by assumption) h
  rcases Nat.lt_or_ge p 96671 with h | h0
  · exact step 96233 96671 p (by assumption) h
  rcases Nat.lt_or_ge p 97103 with h | h0
  · exact step 96671 97103 p (by assumption) h
  rcases Nat.lt_or_ge p 97523 with h | h0
  · exact step 97103 97523 p (by assumption) h
  rcases Nat.lt_or_ge p 97961 with h | h0
  · exact step 97523 97961 p (by assumption) h
  rcases Nat.lt_or_ge p 98389 with h | h0
  · exact step 97961 98389 p (by assumption) h
  rcases Nat.lt_or_ge p 98809 with h | h0
  · exact step 98389 98809 p (by assumption) h
  rcases Nat.lt_or_ge p 99251 with h | h0
  · exact step 98809 99251 p (by assumption) h
  rcases Nat.lt_or_ge p 99689 with h | h0
  · exact step 99251 99689 p (by assumption) h
  rcases Nat.lt_or_ge p 100129 with h | h0
  · exact step 99689 100129 p (by assumption) h
  rcases Nat.lt_or_ge p 100559 with h | h0
  · exact step 100129 100559 p (by assumption) h
  rcases Nat.lt_or_ge p 100999 with h | h0
  · exact step 100559 100999 p (by assumption) h
  rcases Nat.lt_or_ge p 101429 with h | h0
  · exact step 100999 101429 p (by assumption) h
  rcases Nat.lt_or_ge p 101879 with h | h0
  · exact step 101429 101879 p (by assumption) h
  rcases Nat.lt_or_ge p 102329 with h | h0
  · exact step 101879 102329 p (by assumption) h
  rcases Nat.lt_or_ge p 102769 with h | h0
  · exact step 102329 102769 p (by assumption) h
  rcases Nat.lt_or_ge p 103217 with h | h0
  · exact step 102769 103217 p (by assumption) h
  rcases Nat.lt_or_ge p 103669 with h | h0
  · exact step 103217 103669 p (by assumption) h
  rcases Nat.lt_or_ge p 104123 with h | h0
  · exact step 103669 104123 p (by assumption) h
  rcases Nat.lt_or_ge p 104579 with h | h0
  · exact step 104123 104579 p (by assumption) h
  rcases Nat.lt_or_ge p 105031 with h | h0
  · exact step 104579 105031 p (by assumption) h
  rcases Nat.lt_or_ge p 105467 with h | h0
  · exact step 105031 105467 p (by assumption) h
  rcases Nat.lt_or_ge p 105913 with h | h0
  · exact step 105467 105913 p (by assumption) h
  rcases Nat.lt_or_ge p 106373 with h | h0
  · exact step 105913 106373 p (by assumption) h
  rcases Nat.lt_or_ge p 106823 with h | h0
  · exact step 106373 106823 p (by assumption) h
  rcases Nat.lt_or_ge p 107279 with h | h0
  · exact step 106823 107279 p (by assumption) h
  rcases Nat.lt_or_ge p 107741 with h | h0
  · exact step 107279 107741 p (by assumption) h
  rcases Nat.lt_or_ge p 108203 with h | h0
  · exact step 107741 108203 p (by assumption) h
  rcases Nat.lt_or_ge p 108649 with h | h0
  · exact step 108203 108649 p (by assumption) h
  rcases Nat.lt_or_ge p 109111 with h | h0
  · exact step 108649 109111 p (by assumption) h
  rcases Nat.lt_or_ge p 109567 with h | h0
  · exact step 109111 109567 p (by assumption) h
  rcases Nat.lt_or_ge p 110023 with h | h0
  · exact step 109567 110023 p (by assumption) h
  rcases Nat.lt_or_ge p 110491 with h | h0
  · exact step 110023 110491 p (by assumption) h
  rcases Nat.lt_or_ge p 110951 with h | h0
  · exact step 110491 110951 p (by assumption) h
  rcases Nat.lt_or_ge p 111409 with h | h0
  · exact step 110951 111409 p (by assumption) h
  exact step 111409 111871 p (by assumption) h1

theorem C111871 : ∀ p, 111871 ≤ p → p < 163027 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 112339 with h | h0
  · exact step 111871 112339 p (by assumption) h
  rcases Nat.lt_or_ge p 112807 with h | h0
  · exact step 112339 112807 p (by assumption) h
  rcases Nat.lt_or_ge p 113279 with h | h0
  · exact step 112807 113279 p (by assumption) h
  rcases Nat.lt_or_ge p 113749 with h | h0
  · exact step 113279 113749 p (by assumption) h
  rcases Nat.lt_or_ge p 114221 with h | h0
  · exact step 113749 114221 p (by assumption) h
  rcases Nat.lt_or_ge p 114691 with h | h0
  · exact step 114221 114691 p (by assumption) h
  rcases Nat.lt_or_ge p 115163 with h | h0
  · exact step 114691 115163 p (by assumption) h
  rcases Nat.lt_or_ge p 115637 with h | h0
  · exact step 115163 115637 p (by assumption) h
  rcases Nat.lt_or_ge p 116113 with h | h0
  · exact step 115637 116113 p (by assumption) h
  rcases Nat.lt_or_ge p 116593 with h | h0
  · exact step 116113 116593 p (by assumption) h
  rcases Nat.lt_or_ge p 117071 with h | h0
  · exact step 116593 117071 p (by assumption) h
  rcases Nat.lt_or_ge p 117541 with h | h0
  · exact step 117071 117541 p (by assumption) h
  rcases Nat.lt_or_ge p 117991 with h | h0
  · exact step 117541 117991 p (by assumption) h
  rcases Nat.lt_or_ge p 118471 with h | h0
  · exact step 117991 118471 p (by assumption) h
  rcases Nat.lt_or_ge p 118931 with h | h0
  · exact step 118471 118931 p (by assumption) h
  rcases Nat.lt_or_ge p 119417 with h | h0
  · exact step 118931 119417 p (by assumption) h
  rcases Nat.lt_or_ge p 119891 with h | h0
  · exact step 119417 119891 p (by assumption) h
  rcases Nat.lt_or_ge p 120371 with h | h0
  · exact step 119891 120371 p (by assumption) h
  rcases Nat.lt_or_ge p 120851 with h | h0
  · exact step 120371 120851 p (by assumption) h
  rcases Nat.lt_or_ge p 121333 with h | h0
  · exact step 120851 121333 p (by assumption) h
  rcases Nat.lt_or_ge p 121789 with h | h0
  · exact step 121333 121789 p (by assumption) h
  rcases Nat.lt_or_ge p 122279 with h | h0
  · exact step 121789 122279 p (by assumption) h
  rcases Nat.lt_or_ge p 122761 with h | h0
  · exact step 122279 122761 p (by assumption) h
  rcases Nat.lt_or_ge p 123239 with h | h0
  · exact step 122761 123239 p (by assumption) h
  rcases Nat.lt_or_ge p 123733 with h | h0
  · exact step 123239 123733 p (by assumption) h
  rcases Nat.lt_or_ge p 124213 with h | h0
  · exact step 123733 124213 p (by assumption) h
  rcases Nat.lt_or_ge p 124703 with h | h0
  · exact step 124213 124703 p (by assumption) h
  rcases Nat.lt_or_ge p 125201 with h | h0
  · exact step 124703 125201 p (by assumption) h
  rcases Nat.lt_or_ge p 125693 with h | h0
  · exact step 125201 125693 p (by assumption) h
  rcases Nat.lt_or_ge p 126173 with h | h0
  · exact step 125693 126173 p (by assumption) h
  rcases Nat.lt_or_ge p 126653 with h | h0
  · exact step 126173 126653 p (by assumption) h
  rcases Nat.lt_or_ge p 127139 with h | h0
  · exact step 126653 127139 p (by assumption) h
  rcases Nat.lt_or_ge p 127643 with h | h0
  · exact step 127139 127643 p (by assumption) h
  rcases Nat.lt_or_ge p 128147 with h | h0
  · exact step 127643 128147 p (by assumption) h
  rcases Nat.lt_or_ge p 128629 with h | h0
  · exact step 128147 128629 p (by assumption) h
  rcases Nat.lt_or_ge p 129127 with h | h0
  · exact step 128629 129127 p (by assumption) h
  rcases Nat.lt_or_ge p 129631 with h | h0
  · exact step 129127 129631 p (by assumption) h
  rcases Nat.lt_or_ge p 130127 with h | h0
  · exact step 129631 130127 p (by assumption) h
  rcases Nat.lt_or_ge p 130633 with h | h0
  · exact step 130127 130633 p (by assumption) h
  rcases Nat.lt_or_ge p 131143 with h | h0
  · exact step 130633 131143 p (by assumption) h
  rcases Nat.lt_or_ge p 131641 with h | h0
  · exact step 131143 131641 p (by assumption) h
  rcases Nat.lt_or_ge p 132151 with h | h0
  · exact step 131641 132151 p (by assumption) h
  rcases Nat.lt_or_ge p 132661 with h | h0
  · exact step 132151 132661 p (by assumption) h
  rcases Nat.lt_or_ge p 133169 with h | h0
  · exact step 132661 133169 p (by assumption) h
  rcases Nat.lt_or_ge p 133673 with h | h0
  · exact step 133169 133673 p (by assumption) h
  rcases Nat.lt_or_ge p 134177 with h | h0
  · exact step 133673 134177 p (by assumption) h
  rcases Nat.lt_or_ge p 134683 with h | h0
  · exact step 134177 134683 p (by assumption) h
  rcases Nat.lt_or_ge p 135197 with h | h0
  · exact step 134683 135197 p (by assumption) h
  rcases Nat.lt_or_ge p 135701 with h | h0
  · exact step 135197 135701 p (by assumption) h
  rcases Nat.lt_or_ge p 136217 with h | h0
  · exact step 135701 136217 p (by assumption) h
  rcases Nat.lt_or_ge p 136733 with h | h0
  · exact step 136217 136733 p (by assumption) h
  rcases Nat.lt_or_ge p 137251 with h | h0
  · exact step 136733 137251 p (by assumption) h
  rcases Nat.lt_or_ge p 137771 with h | h0
  · exact step 137251 137771 p (by assumption) h
  rcases Nat.lt_or_ge p 138289 with h | h0
  · exact step 137771 138289 p (by assumption) h
  rcases Nat.lt_or_ge p 138799 with h | h0
  · exact step 138289 138799 p (by assumption) h
  rcases Nat.lt_or_ge p 139313 with h | h0
  · exact step 138799 139313 p (by assumption) h
  rcases Nat.lt_or_ge p 139837 with h | h0
  · exact step 139313 139837 p (by assumption) h
  rcases Nat.lt_or_ge p 140363 with h | h0
  · exact step 139837 140363 p (by assumption) h
  rcases Nat.lt_or_ge p 140891 with h | h0
  · exact step 140363 140891 p (by assumption) h
  rcases Nat.lt_or_ge p 141413 with h | h0
  · exact step 140891 141413 p (by assumption) h
  rcases Nat.lt_or_ge p 141941 with h | h0
  · exact step 141413 141941 p (by assumption) h
  rcases Nat.lt_or_ge p 142469 with h | h0
  · exact step 141941 142469 p (by assumption) h
  rcases Nat.lt_or_ge p 142993 with h | h0
  · exact step 142469 142993 p (by assumption) h
  rcases Nat.lt_or_ge p 143527 with h | h0
  · exact step 142993 143527 p (by assumption) h
  rcases Nat.lt_or_ge p 144061 with h | h0
  · exact step 143527 144061 p (by assumption) h
  rcases Nat.lt_or_ge p 144593 with h | h0
  · exact step 144061 144593 p (by assumption) h
  rcases Nat.lt_or_ge p 145121 with h | h0
  · exact step 144593 145121 p (by assumption) h
  rcases Nat.lt_or_ge p 145643 with h | h0
  · exact step 145121 145643 p (by assumption) h
  rcases Nat.lt_or_ge p 146173 with h | h0
  · exact step 145643 146173 p (by assumption) h
  rcases Nat.lt_or_ge p 146701 with h | h0
  · exact step 146173 146701 p (by assumption) h
  rcases Nat.lt_or_ge p 147229 with h | h0
  · exact step 146701 147229 p (by assumption) h
  rcases Nat.lt_or_ge p 147769 with h | h0
  · exact step 147229 147769 p (by assumption) h
  rcases Nat.lt_or_ge p 148303 with h | h0
  · exact step 147769 148303 p (by assumption) h
  rcases Nat.lt_or_ge p 148829 with h | h0
  · exact step 148303 148829 p (by assumption) h
  rcases Nat.lt_or_ge p 149371 with h | h0
  · exact step 148829 149371 p (by assumption) h
  rcases Nat.lt_or_ge p 149911 with h | h0
  · exact step 149371 149911 p (by assumption) h
  rcases Nat.lt_or_ge p 150439 with h | h0
  · exact step 149911 150439 p (by assumption) h
  rcases Nat.lt_or_ge p 150979 with h | h0
  · exact step 150439 150979 p (by assumption) h
  rcases Nat.lt_or_ge p 151523 with h | h0
  · exact step 150979 151523 p (by assumption) h
  rcases Nat.lt_or_ge p 152063 with h | h0
  · exact step 151523 152063 p (by assumption) h
  rcases Nat.lt_or_ge p 152599 with h | h0
  · exact step 152063 152599 p (by assumption) h
  rcases Nat.lt_or_ge p 153151 with h | h0
  · exact step 152599 153151 p (by assumption) h
  rcases Nat.lt_or_ge p 153701 with h | h0
  · exact step 153151 153701 p (by assumption) h
  rcases Nat.lt_or_ge p 154247 with h | h0
  · exact step 153701 154247 p (by assumption) h
  rcases Nat.lt_or_ge p 154799 with h | h0
  · exact step 154247 154799 p (by assumption) h
  rcases Nat.lt_or_ge p 155333 with h | h0
  · exact step 154799 155333 p (by assumption) h
  rcases Nat.lt_or_ge p 155887 with h | h0
  · exact step 155333 155887 p (by assumption) h
  rcases Nat.lt_or_ge p 156437 with h | h0
  · exact step 155887 156437 p (by assumption) h
  rcases Nat.lt_or_ge p 156979 with h | h0
  · exact step 156437 156979 p (by assumption) h
  rcases Nat.lt_or_ge p 157523 with h | h0
  · exact step 156979 157523 p (by assumption) h
  rcases Nat.lt_or_ge p 158077 with h | h0
  · exact step 157523 158077 p (by assumption) h
  rcases Nat.lt_or_ge p 158633 with h | h0
  · exact step 158077 158633 p (by assumption) h
  rcases Nat.lt_or_ge p 159193 with h | h0
  · exact step 158633 159193 p (by assumption) h
  rcases Nat.lt_or_ge p 159739 with h | h0
  · exact step 159193 159739 p (by assumption) h
  rcases Nat.lt_or_ge p 160253 with h | h0
  · exact step 159739 160253 p (by assumption) h
  rcases Nat.lt_or_ge p 160817 with h | h0
  · exact step 160253 160817 p (by assumption) h
  rcases Nat.lt_or_ge p 161377 with h | h0
  · exact step 160817 161377 p (by assumption) h
  rcases Nat.lt_or_ge p 161923 with h | h0
  · exact step 161377 161923 p (by assumption) h
  rcases Nat.lt_or_ge p 162473 with h | h0
  · exact step 161923 162473 p (by assumption) h
  exact step 162473 163027 p (by assumption) h1

theorem C163027 : ∀ p, 163027 ≤ p → p < 223969 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 163573 with h | h0
  · exact step 163027 163573 p (by assumption) h
  rcases Nat.lt_or_ge p 164117 with h | h0
  · exact step 163573 164117 p (by assumption) h
  rcases Nat.lt_or_ge p 164683 with h | h0
  · exact step 164117 164683 p (by assumption) h
  rcases Nat.lt_or_ge p 165247 with h | h0
  · exact step 164683 165247 p (by assumption) h
  rcases Nat.lt_or_ge p 165817 with h | h0
  · exact step 165247 165817 p (by assumption) h
  rcases Nat.lt_or_ge p 166363 with h | h0
  · exact step 165817 166363 p (by assumption) h
  rcases Nat.lt_or_ge p 166931 with h | h0
  · exact step 166363 166931 p (by assumption) h
  rcases Nat.lt_or_ge p 167491 with h | h0
  · exact step 166931 167491 p (by assumption) h
  rcases Nat.lt_or_ge p 168067 with h | h0
  · exact step 167491 168067 p (by assumption) h
  rcases Nat.lt_or_ge p 168643 with h | h0
  · exact step 168067 168643 p (by assumption) h
  rcases Nat.lt_or_ge p 169219 with h | h0
  · exact step 168643 169219 p (by assumption) h
  rcases Nat.lt_or_ge p 169789 with h | h0
  · exact step 169219 169789 p (by assumption) h
  rcases Nat.lt_or_ge p 170371 with h | h0
  · exact step 169789 170371 p (by assumption) h
  rcases Nat.lt_or_ge p 170953 with h | h0
  · exact step 170371 170953 p (by assumption) h
  rcases Nat.lt_or_ge p 171529 with h | h0
  · exact step 170953 171529 p (by assumption) h
  rcases Nat.lt_or_ge p 172097 with h | h0
  · exact step 171529 172097 p (by assumption) h
  rcases Nat.lt_or_ge p 172681 with h | h0
  · exact step 172097 172681 p (by assumption) h
  rcases Nat.lt_or_ge p 173267 with h | h0
  · exact step 172681 173267 p (by assumption) h
  rcases Nat.lt_or_ge p 173851 with h | h0
  · exact step 173267 173851 p (by assumption) h
  rcases Nat.lt_or_ge p 174431 with h | h0
  · exact step 173851 174431 p (by assumption) h
  rcases Nat.lt_or_ge p 175013 with h | h0
  · exact step 174431 175013 p (by assumption) h
  rcases Nat.lt_or_ge p 175601 with h | h0
  · exact step 175013 175601 p (by assumption) h
  rcases Nat.lt_or_ge p 176191 with h | h0
  · exact step 175601 176191 p (by assumption) h
  rcases Nat.lt_or_ge p 176779 with h | h0
  · exact step 176191 176779 p (by assumption) h
  rcases Nat.lt_or_ge p 177347 with h | h0
  · exact step 176779 177347 p (by assumption) h
  rcases Nat.lt_or_ge p 177929 with h | h0
  · exact step 177347 177929 p (by assumption) h
  rcases Nat.lt_or_ge p 178513 with h | h0
  · exact step 177929 178513 p (by assumption) h
  rcases Nat.lt_or_ge p 179107 with h | h0
  · exact step 178513 179107 p (by assumption) h
  rcases Nat.lt_or_ge p 179693 with h | h0
  · exact step 179107 179693 p (by assumption) h
  rcases Nat.lt_or_ge p 180289 with h | h0
  · exact step 179693 180289 p (by assumption) h
  rcases Nat.lt_or_ge p 180883 with h | h0
  · exact step 180289 180883 p (by assumption) h
  rcases Nat.lt_or_ge p 181459 with h | h0
  · exact step 180883 181459 p (by assumption) h
  rcases Nat.lt_or_ge p 182059 with h | h0
  · exact step 181459 182059 p (by assumption) h
  rcases Nat.lt_or_ge p 182659 with h | h0
  · exact step 182059 182659 p (by assumption) h
  rcases Nat.lt_or_ge p 183263 with h | h0
  · exact step 182659 183263 p (by assumption) h
  rcases Nat.lt_or_ge p 183829 with h | h0
  · exact step 183263 183829 p (by assumption) h
  rcases Nat.lt_or_ge p 184417 with h | h0
  · exact step 183829 184417 p (by assumption) h
  rcases Nat.lt_or_ge p 185021 with h | h0
  · exact step 184417 185021 p (by assumption) h
  rcases Nat.lt_or_ge p 185621 with h | h0
  · exact step 185021 185621 p (by assumption) h
  rcases Nat.lt_or_ge p 186229 with h | h0
  · exact step 185621 186229 p (by assumption) h
  rcases Nat.lt_or_ge p 186799 with h | h0
  · exact step 186229 186799 p (by assumption) h
  rcases Nat.lt_or_ge p 187409 with h | h0
  · exact step 186799 187409 p (by assumption) h
  rcases Nat.lt_or_ge p 188021 with h | h0
  · exact step 187409 188021 p (by assumption) h
  rcases Nat.lt_or_ge p 188633 with h | h0
  · exact step 188021 188633 p (by assumption) h
  rcases Nat.lt_or_ge p 189239 with h | h0
  · exact step 188633 189239 p (by assumption) h
  rcases Nat.lt_or_ge p 189853 with h | h0
  · exact step 189239 189853 p (by assumption) h
  rcases Nat.lt_or_ge p 190409 with h | h0
  · exact step 189853 190409 p (by assumption) h
  rcases Nat.lt_or_ge p 191021 with h | h0
  · exact step 190409 191021 p (by assumption) h
  rcases Nat.lt_or_ge p 191627 with h | h0
  · exact step 191021 191627 p (by assumption) h
  rcases Nat.lt_or_ge p 192239 with h | h0
  · exact step 191627 192239 p (by assumption) h
  rcases Nat.lt_or_ge p 192859 with h | h0
  · exact step 192239 192859 p (by assumption) h
  rcases Nat.lt_or_ge p 193469 with h | h0
  · exact step 192859 193469 p (by assumption) h
  rcases Nat.lt_or_ge p 194087 with h | h0
  · exact step 193469 194087 p (by assumption) h
  rcases Nat.lt_or_ge p 194707 with h | h0
  · exact step 194087 194707 p (by assumption) h
  rcases Nat.lt_or_ge p 195329 with h | h0
  · exact step 194707 195329 p (by assumption) h
  rcases Nat.lt_or_ge p 195931 with h | h0
  · exact step 195329 195931 p (by assumption) h
  rcases Nat.lt_or_ge p 196549 with h | h0
  · exact step 195931 196549 p (by assumption) h
  rcases Nat.lt_or_ge p 197161 with h | h0
  · exact step 196549 197161 p (by assumption) h
  rcases Nat.lt_or_ge p 197779 with h | h0
  · exact step 197161 197779 p (by assumption) h
  rcases Nat.lt_or_ge p 198397 with h | h0
  · exact step 197779 198397 p (by assumption) h
  rcases Nat.lt_or_ge p 199021 with h | h0
  · exact step 198397 199021 p (by assumption) h
  rcases Nat.lt_or_ge p 199637 with h | h0
  · exact step 199021 199637 p (by assumption) h
  rcases Nat.lt_or_ge p 200257 with h | h0
  · exact step 199637 200257 p (by assumption) h
  rcases Nat.lt_or_ge p 200881 with h | h0
  · exact step 200257 200881 p (by assumption) h
  rcases Nat.lt_or_ge p 201511 with h | h0
  · exact step 200881 201511 p (by assumption) h
  rcases Nat.lt_or_ge p 202129 with h | h0
  · exact step 201511 202129 p (by assumption) h
  rcases Nat.lt_or_ge p 202757 with h | h0
  · exact step 202129 202757 p (by assumption) h
  rcases Nat.lt_or_ge p 203393 with h | h0
  · exact step 202757 203393 p (by assumption) h
  rcases Nat.lt_or_ge p 204023 with h | h0
  · exact step 203393 204023 p (by assumption) h
  rcases Nat.lt_or_ge p 204641 with h | h0
  · exact step 204023 204641 p (by assumption) h
  rcases Nat.lt_or_ge p 205267 with h | h0
  · exact step 204641 205267 p (by assumption) h
  rcases Nat.lt_or_ge p 205883 with h | h0
  · exact step 205267 205883 p (by assumption) h
  rcases Nat.lt_or_ge p 206519 with h | h0
  · exact step 205883 206519 p (by assumption) h
  rcases Nat.lt_or_ge p 207139 with h | h0
  · exact step 206519 207139 p (by assumption) h
  rcases Nat.lt_or_ge p 207769 with h | h0
  · exact step 207139 207769 p (by assumption) h
  rcases Nat.lt_or_ge p 208409 with h | h0
  · exact step 207769 208409 p (by assumption) h
  rcases Nat.lt_or_ge p 209039 with h | h0
  · exact step 208409 209039 p (by assumption) h
  rcases Nat.lt_or_ge p 209669 with h | h0
  · exact step 209039 209669 p (by assumption) h
  rcases Nat.lt_or_ge p 210299 with h | h0
  · exact step 209669 210299 p (by assumption) h
  rcases Nat.lt_or_ge p 210943 with h | h0
  · exact step 210299 210943 p (by assumption) h
  rcases Nat.lt_or_ge p 211583 with h | h0
  · exact step 210943 211583 p (by assumption) h
  rcases Nat.lt_or_ge p 212227 with h | h0
  · exact step 211583 212227 p (by assumption) h
  rcases Nat.lt_or_ge p 212873 with h | h0
  · exact step 212227 212873 p (by assumption) h
  rcases Nat.lt_or_ge p 213523 with h | h0
  · exact step 212873 213523 p (by assumption) h
  rcases Nat.lt_or_ge p 214163 with h | h0
  · exact step 213523 214163 p (by assumption) h
  rcases Nat.lt_or_ge p 214817 with h | h0
  · exact step 214163 214817 p (by assumption) h
  rcases Nat.lt_or_ge p 215471 with h | h0
  · exact step 214817 215471 p (by assumption) h
  rcases Nat.lt_or_ge p 216127 with h | h0
  · exact step 215471 216127 p (by assumption) h
  rcases Nat.lt_or_ge p 216781 with h | h0
  · exact step 216127 216781 p (by assumption) h
  rcases Nat.lt_or_ge p 217439 with h | h0
  · exact step 216781 217439 p (by assumption) h
  rcases Nat.lt_or_ge p 218087 with h | h0
  · exact step 217439 218087 p (by assumption) h
  rcases Nat.lt_or_ge p 218737 with h | h0
  · exact step 218087 218737 p (by assumption) h
  rcases Nat.lt_or_ge p 219389 with h | h0
  · exact step 218737 219389 p (by assumption) h
  rcases Nat.lt_or_ge p 220021 with h | h0
  · exact step 219389 220021 p (by assumption) h
  rcases Nat.lt_or_ge p 220681 with h | h0
  · exact step 220021 220681 p (by assumption) h
  rcases Nat.lt_or_ge p 221327 with h | h0
  · exact step 220681 221327 p (by assumption) h
  rcases Nat.lt_or_ge p 221989 with h | h0
  · exact step 221327 221989 p (by assumption) h
  rcases Nat.lt_or_ge p 222647 with h | h0
  · exact step 221989 222647 p (by assumption) h
  rcases Nat.lt_or_ge p 223313 with h | h0
  · exact step 222647 223313 p (by assumption) h
  exact step 223313 223969 p (by assumption) h1

theorem C223969 : ∀ p, 223969 ≤ p → p < 294869 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 224633 with h | h0
  · exact step 223969 224633 p (by assumption) h
  rcases Nat.lt_or_ge p 225299 with h | h0
  · exact step 224633 225299 p (by assumption) h
  rcases Nat.lt_or_ge p 225961 with h | h0
  · exact step 225299 225961 p (by assumption) h
  rcases Nat.lt_or_ge p 226631 with h | h0
  · exact step 225961 226631 p (by assumption) h
  rcases Nat.lt_or_ge p 227303 with h | h0
  · exact step 226631 227303 p (by assumption) h
  rcases Nat.lt_or_ge p 227977 with h | h0
  · exact step 227303 227977 p (by assumption) h
  rcases Nat.lt_or_ge p 228647 with h | h0
  · exact step 227977 228647 p (by assumption) h
  rcases Nat.lt_or_ge p 229321 with h | h0
  · exact step 228647 229321 p (by assumption) h
  rcases Nat.lt_or_ge p 229981 with h | h0
  · exact step 229321 229981 p (by assumption) h
  rcases Nat.lt_or_ge p 230653 with h | h0
  · exact step 229981 230653 p (by assumption) h
  rcases Nat.lt_or_ge p 231331 with h | h0
  · exact step 230653 231331 p (by assumption) h
  rcases Nat.lt_or_ge p 232007 with h | h0
  · exact step 231331 232007 p (by assumption) h
  rcases Nat.lt_or_ge p 232681 with h | h0
  · exact step 232007 232681 p (by assumption) h
  rcases Nat.lt_or_ge p 233357 with h | h0
  · exact step 232681 233357 p (by assumption) h
  rcases Nat.lt_or_ge p 234029 with h | h0
  · exact step 233357 234029 p (by assumption) h
  rcases Nat.lt_or_ge p 234713 with h | h0
  · exact step 234029 234713 p (by assumption) h
  rcases Nat.lt_or_ge p 235397 with h | h0
  · exact step 234713 235397 p (by assumption) h
  rcases Nat.lt_or_ge p 236077 with h | h0
  · exact step 235397 236077 p (by assumption) h
  rcases Nat.lt_or_ge p 236749 with h | h0
  · exact step 236077 236749 p (by assumption) h
  rcases Nat.lt_or_ge p 237409 with h | h0
  · exact step 236749 237409 p (by assumption) h
  rcases Nat.lt_or_ge p 238093 with h | h0
  · exact step 237409 238093 p (by assumption) h
  rcases Nat.lt_or_ge p 238781 with h | h0
  · exact step 238093 238781 p (by assumption) h
  rcases Nat.lt_or_ge p 239461 with h | h0
  · exact step 238781 239461 p (by assumption) h
  rcases Nat.lt_or_ge p 240151 with h | h0
  · exact step 239461 240151 p (by assumption) h
  rcases Nat.lt_or_ge p 240841 with h | h0
  · exact step 240151 240841 p (by assumption) h
  rcases Nat.lt_or_ge p 241517 with h | h0
  · exact step 240841 241517 p (by assumption) h
  rcases Nat.lt_or_ge p 242201 with h | h0
  · exact step 241517 242201 p (by assumption) h
  rcases Nat.lt_or_ge p 242887 with h | h0
  · exact step 242201 242887 p (by assumption) h
  rcases Nat.lt_or_ge p 243583 with h | h0
  · exact step 242887 243583 p (by assumption) h
  rcases Nat.lt_or_ge p 244261 with h | h0
  · exact step 243583 244261 p (by assumption) h
  rcases Nat.lt_or_ge p 244957 with h | h0
  · exact step 244261 244957 p (by assumption) h
  rcases Nat.lt_or_ge p 245653 with h | h0
  · exact step 244957 245653 p (by assumption) h
  rcases Nat.lt_or_ge p 246349 with h | h0
  · exact step 245653 246349 p (by assumption) h
  rcases Nat.lt_or_ge p 247031 with h | h0
  · exact step 246349 247031 p (by assumption) h
  rcases Nat.lt_or_ge p 247729 with h | h0
  · exact step 247031 247729 p (by assumption) h
  rcases Nat.lt_or_ge p 248431 with h | h0
  · exact step 247729 248431 p (by assumption) h
  rcases Nat.lt_or_ge p 249133 with h | h0
  · exact step 248431 249133 p (by assumption) h
  rcases Nat.lt_or_ge p 249833 with h | h0
  · exact step 249133 249833 p (by assumption) h
  rcases Nat.lt_or_ge p 250501 with h | h0
  · exact step 249833 250501 p (by assumption) h
  rcases Nat.lt_or_ge p 251203 with h | h0
  · exact step 250501 251203 p (by assumption) h
  rcases Nat.lt_or_ge p 251903 with h | h0
  · exact step 251203 251903 p (by assumption) h
  rcases Nat.lt_or_ge p 252611 with h | h0
  · exact step 251903 252611 p (by assumption) h
  rcases Nat.lt_or_ge p 253321 with h | h0
  · exact step 252611 253321 p (by assumption) h
  rcases Nat.lt_or_ge p 254027 with h | h0
  · exact step 253321 254027 p (by assumption) h
  rcases Nat.lt_or_ge p 254731 with h | h0
  · exact step 254027 254731 p (by assumption) h
  rcases Nat.lt_or_ge p 255443 with h | h0
  · exact step 254731 255443 p (by assumption) h
  rcases Nat.lt_or_ge p 256147 with h | h0
  · exact step 255443 256147 p (by assumption) h
  rcases Nat.lt_or_ge p 256831 with h | h0
  · exact step 256147 256831 p (by assumption) h
  rcases Nat.lt_or_ge p 257539 with h | h0
  · exact step 256831 257539 p (by assumption) h
  rcases Nat.lt_or_ge p 258253 with h | h0
  · exact step 257539 258253 p (by assumption) h
  rcases Nat.lt_or_ge p 258971 with h | h0
  · exact step 258253 258971 p (by assumption) h
  rcases Nat.lt_or_ge p 259681 with h | h0
  · exact step 258971 259681 p (by assumption) h
  rcases Nat.lt_or_ge p 260399 with h | h0
  · exact step 259681 260399 p (by assumption) h
  rcases Nat.lt_or_ge p 261101 with h | h0
  · exact step 260399 261101 p (by assumption) h
  rcases Nat.lt_or_ge p 261823 with h | h0
  · exact step 261101 261823 p (by assumption) h
  rcases Nat.lt_or_ge p 262543 with h | h0
  · exact step 261823 262543 p (by assumption) h
  rcases Nat.lt_or_ge p 263267 with h | h0
  · exact step 262543 263267 p (by assumption) h
  rcases Nat.lt_or_ge p 263983 with h | h0
  · exact step 263267 263983 p (by assumption) h
  rcases Nat.lt_or_ge p 264697 with h | h0
  · exact step 263983 264697 p (by assumption) h
  rcases Nat.lt_or_ge p 265423 with h | h0
  · exact step 264697 265423 p (by assumption) h
  rcases Nat.lt_or_ge p 266137 with h | h0
  · exact step 265423 266137 p (by assumption) h
  rcases Nat.lt_or_ge p 266863 with h | h0
  · exact step 266137 266863 p (by assumption) h
  rcases Nat.lt_or_ge p 267593 with h | h0
  · exact step 266863 267593 p (by assumption) h
  rcases Nat.lt_or_ge p 268297 with h | h0
  · exact step 267593 268297 p (by assumption) h
  rcases Nat.lt_or_ge p 269029 with h | h0
  · exact step 268297 269029 p (by assumption) h
  rcases Nat.lt_or_ge p 269761 with h | h0
  · exact step 269029 269761 p (by assumption) h
  rcases Nat.lt_or_ge p 270493 with h | h0
  · exact step 269761 270493 p (by assumption) h
  rcases Nat.lt_or_ge p 271217 with h | h0
  · exact step 270493 271217 p (by assumption) h
  rcases Nat.lt_or_ge p 271939 with h | h0
  · exact step 271217 271939 p (by assumption) h
  rcases Nat.lt_or_ge p 272659 with h | h0
  · exact step 271939 272659 p (by assumption) h
  rcases Nat.lt_or_ge p 273367 with h | h0
  · exact step 272659 273367 p (by assumption) h
  rcases Nat.lt_or_ge p 274103 with h | h0
  · exact step 273367 274103 p (by assumption) h
  rcases Nat.lt_or_ge p 274843 with h | h0
  · exact step 274103 274843 p (by assumption) h
  rcases Nat.lt_or_ge p 275581 with h | h0
  · exact step 274843 275581 p (by assumption) h
  rcases Nat.lt_or_ge p 276323 with h | h0
  · exact step 275581 276323 p (by assumption) h
  rcases Nat.lt_or_ge p 277063 with h | h0
  · exact step 276323 277063 p (by assumption) h
  rcases Nat.lt_or_ge p 277793 with h | h0
  · exact step 277063 277793 p (by assumption) h
  rcases Nat.lt_or_ge p 278503 with h | h0
  · exact step 277793 278503 p (by assumption) h
  rcases Nat.lt_or_ge p 279221 with h | h0
  · exact step 278503 279221 p (by assumption) h
  rcases Nat.lt_or_ge p 279967 with h | h0
  · exact step 279221 279967 p (by assumption) h
  rcases Nat.lt_or_ge p 280711 with h | h0
  · exact step 279967 280711 p (by assumption) h
  rcases Nat.lt_or_ge p 281431 with h | h0
  · exact step 280711 281431 p (by assumption) h
  rcases Nat.lt_or_ge p 282167 with h | h0
  · exact step 281431 282167 p (by assumption) h
  rcases Nat.lt_or_ge p 282917 with h | h0
  · exact step 282167 282917 p (by assumption) h
  rcases Nat.lt_or_ge p 283669 with h | h0
  · exact step 282917 283669 p (by assumption) h
  rcases Nat.lt_or_ge p 284413 with h | h0
  · exact step 283669 284413 p (by assumption) h
  rcases Nat.lt_or_ge p 285161 with h | h0
  · exact step 284413 285161 p (by assumption) h
  rcases Nat.lt_or_ge p 285871 with h | h0
  · exact step 285161 285871 p (by assumption) h
  rcases Nat.lt_or_ge p 286619 with h | h0
  · exact step 285871 286619 p (by assumption) h
  rcases Nat.lt_or_ge p 287347 with h | h0
  · exact step 286619 287347 p (by assumption) h
  rcases Nat.lt_or_ge p 288089 with h | h0
  · exact step 287347 288089 p (by assumption) h
  rcases Nat.lt_or_ge p 288839 with h | h0
  · exact step 288089 288839 p (by assumption) h
  rcases Nat.lt_or_ge p 289589 with h | h0
  · exact step 288839 289589 p (by assumption) h
  rcases Nat.lt_or_ge p 290347 with h | h0
  · exact step 289589 290347 p (by assumption) h
  rcases Nat.lt_or_ge p 291107 with h | h0
  · exact step 290347 291107 p (by assumption) h
  rcases Nat.lt_or_ge p 291869 with h | h0
  · exact step 291107 291869 p (by assumption) h
  rcases Nat.lt_or_ge p 292631 with h | h0
  · exact step 291869 292631 p (by assumption) h
  rcases Nat.lt_or_ge p 293357 with h | h0
  · exact step 292631 293357 p (by assumption) h
  rcases Nat.lt_or_ge p 294103 with h | h0
  · exact step 293357 294103 p (by assumption) h
  exact step 294103 294869 p (by assumption) h1

theorem C294869 : ∀ p, 294869 ≤ p → p < 375391 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 295601 with h | h0
  · exact step 294869 295601 p (by assumption) h
  rcases Nat.lt_or_ge p 296369 with h | h0
  · exact step 295601 296369 p (by assumption) h
  rcases Nat.lt_or_ge p 297133 with h | h0
  · exact step 296369 297133 p (by assumption) h
  rcases Nat.lt_or_ge p 297893 with h | h0
  · exact step 297133 297893 p (by assumption) h
  rcases Nat.lt_or_ge p 298651 with h | h0
  · exact step 297893 298651 p (by assumption) h
  rcases Nat.lt_or_ge p 299419 with h | h0
  · exact step 298651 299419 p (by assumption) h
  rcases Nat.lt_or_ge p 300191 with h | h0
  · exact step 299419 300191 p (by assumption) h
  rcases Nat.lt_or_ge p 300961 with h | h0
  · exact step 300191 300961 p (by assumption) h
  rcases Nat.lt_or_ge p 301711 with h | h0
  · exact step 300961 301711 p (by assumption) h
  rcases Nat.lt_or_ge p 302483 with h | h0
  · exact step 301711 302483 p (by assumption) h
  rcases Nat.lt_or_ge p 303257 with h | h0
  · exact step 302483 303257 p (by assumption) h
  rcases Nat.lt_or_ge p 304033 with h | h0
  · exact step 303257 304033 p (by assumption) h
  rcases Nat.lt_or_ge p 304807 with h | h0
  · exact step 304033 304807 p (by assumption) h
  rcases Nat.lt_or_ge p 305581 with h | h0
  · exact step 304807 305581 p (by assumption) h
  rcases Nat.lt_or_ge p 306359 with h | h0
  · exact step 305581 306359 p (by assumption) h
  rcases Nat.lt_or_ge p 307129 with h | h0
  · exact step 306359 307129 p (by assumption) h
  rcases Nat.lt_or_ge p 307903 with h | h0
  · exact step 307129 307903 p (by assumption) h
  rcases Nat.lt_or_ge p 308681 with h | h0
  · exact step 307903 308681 p (by assumption) h
  rcases Nat.lt_or_ge p 309461 with h | h0
  · exact step 308681 309461 p (by assumption) h
  rcases Nat.lt_or_ge p 310243 with h | h0
  · exact step 309461 310243 p (by assumption) h
  rcases Nat.lt_or_ge p 311027 with h | h0
  · exact step 310243 311027 p (by assumption) h
  rcases Nat.lt_or_ge p 311807 with h | h0
  · exact step 311027 311807 p (by assumption) h
  rcases Nat.lt_or_ge p 312589 with h | h0
  · exact step 311807 312589 p (by assumption) h
  rcases Nat.lt_or_ge p 313373 with h | h0
  · exact step 312589 313373 p (by assumption) h
  rcases Nat.lt_or_ge p 314161 with h | h0
  · exact step 313373 314161 p (by assumption) h
  rcases Nat.lt_or_ge p 314953 with h | h0
  · exact step 314161 314953 p (by assumption) h
  rcases Nat.lt_or_ge p 315743 with h | h0
  · exact step 314953 315743 p (by assumption) h
  rcases Nat.lt_or_ge p 316531 with h | h0
  · exact step 315743 316531 p (by assumption) h
  rcases Nat.lt_or_ge p 317323 with h | h0
  · exact step 316531 317323 p (by assumption) h
  rcases Nat.lt_or_ge p 318107 with h | h0
  · exact step 317323 318107 p (by assumption) h
  rcases Nat.lt_or_ge p 318889 with h | h0
  · exact step 318107 318889 p (by assumption) h
  rcases Nat.lt_or_ge p 319687 with h | h0
  · exact step 318889 319687 p (by assumption) h
  rcases Nat.lt_or_ge p 320483 with h | h0
  · exact step 319687 320483 p (by assumption) h
  rcases Nat.lt_or_ge p 321247 with h | h0
  · exact step 320483 321247 p (by assumption) h
  rcases Nat.lt_or_ge p 322039 with h | h0
  · exact step 321247 322039 p (by assumption) h
  rcases Nat.lt_or_ge p 322807 with h | h0
  · exact step 322039 322807 p (by assumption) h
  rcases Nat.lt_or_ge p 323599 with h | h0
  · exact step 322807 323599 p (by assumption) h
  rcases Nat.lt_or_ge p 324403 with h | h0
  · exact step 323599 324403 p (by assumption) h
  rcases Nat.lt_or_ge p 325201 with h | h0
  · exact step 324403 325201 p (by assumption) h
  rcases Nat.lt_or_ge p 325999 with h | h0
  · exact step 325201 325999 p (by assumption) h
  rcases Nat.lt_or_ge p 326779 with h | h0
  · exact step 325999 326779 p (by assumption) h
  rcases Nat.lt_or_ge p 327583 with h | h0
  · exact step 326779 327583 p (by assumption) h
  rcases Nat.lt_or_ge p 328381 with h | h0
  · exact step 327583 328381 p (by assumption) h
  rcases Nat.lt_or_ge p 329191 with h | h0
  · exact step 328381 329191 p (by assumption) h
  rcases Nat.lt_or_ge p 329999 with h | h0
  · exact step 329191 329999 p (by assumption) h
  rcases Nat.lt_or_ge p 330793 with h | h0
  · exact step 329999 330793 p (by assumption) h
  rcases Nat.lt_or_ge p 331603 with h | h0
  · exact step 330793 331603 p (by assumption) h
  rcases Nat.lt_or_ge p 332417 with h | h0
  · exact step 331603 332417 p (by assumption) h
  rcases Nat.lt_or_ge p 333227 with h | h0
  · exact step 332417 333227 p (by assumption) h
  rcases Nat.lt_or_ge p 334043 with h | h0
  · exact step 333227 334043 p (by assumption) h
  rcases Nat.lt_or_ge p 334843 with h | h0
  · exact step 334043 334843 p (by assumption) h
  rcases Nat.lt_or_ge p 335653 with h | h0
  · exact step 334843 335653 p (by assumption) h
  rcases Nat.lt_or_ge p 336463 with h | h0
  · exact step 335653 336463 p (by assumption) h
  rcases Nat.lt_or_ge p 337283 with h | h0
  · exact step 336463 337283 p (by assumption) h
  rcases Nat.lt_or_ge p 338033 with h | h0
  · exact step 337283 338033 p (by assumption) h
  rcases Nat.lt_or_ge p 338851 with h | h0
  · exact step 338033 338851 p (by assumption) h
  rcases Nat.lt_or_ge p 339673 with h | h0
  · exact step 338851 339673 p (by assumption) h
  rcases Nat.lt_or_ge p 340481 with h | h0
  · exact step 339673 340481 p (by assumption) h
  rcases Nat.lt_or_ge p 341303 with h | h0
  · exact step 340481 341303 p (by assumption) h
  rcases Nat.lt_or_ge p 342107 with h | h0
  · exact step 341303 342107 p (by assumption) h
  rcases Nat.lt_or_ge p 342929 with h | h0
  · exact step 342107 342929 p (by assumption) h
  rcases Nat.lt_or_ge p 343727 with h | h0
  · exact step 342929 343727 p (by assumption) h
  rcases Nat.lt_or_ge p 344543 with h | h0
  · exact step 343727 344543 p (by assumption) h
  rcases Nat.lt_or_ge p 345329 with h | h0
  · exact step 344543 345329 p (by assumption) h
  rcases Nat.lt_or_ge p 346147 with h | h0
  · exact step 345329 346147 p (by assumption) h
  rcases Nat.lt_or_ge p 346963 with h | h0
  · exact step 346147 346963 p (by assumption) h
  rcases Nat.lt_or_ge p 347779 with h | h0
  · exact step 346963 347779 p (by assumption) h
  rcases Nat.lt_or_ge p 348587 with h | h0
  · exact step 347779 348587 p (by assumption) h
  rcases Nat.lt_or_ge p 349411 with h | h0
  · exact step 348587 349411 p (by assumption) h
  rcases Nat.lt_or_ge p 350237 with h | h0
  · exact step 349411 350237 p (by assumption) h
  rcases Nat.lt_or_ge p 351061 with h | h0
  · exact step 350237 351061 p (by assumption) h
  rcases Nat.lt_or_ge p 351887 with h | h0
  · exact step 351061 351887 p (by assumption) h
  rcases Nat.lt_or_ge p 352711 with h | h0
  · exact step 351887 352711 p (by assumption) h
  rcases Nat.lt_or_ge p 353531 with h | h0
  · exact step 352711 353531 p (by assumption) h
  rcases Nat.lt_or_ge p 354371 with h | h0
  · exact step 353531 354371 p (by assumption) h
  rcases Nat.lt_or_ge p 355211 with h | h0
  · exact step 354371 355211 p (by assumption) h
  rcases Nat.lt_or_ge p 356039 with h | h0
  · exact step 355211 356039 p (by assumption) h
  rcases Nat.lt_or_ge p 356869 with h | h0
  · exact step 356039 356869 p (by assumption) h
  rcases Nat.lt_or_ge p 357703 with h | h0
  · exact step 356869 357703 p (by assumption) h
  rcases Nat.lt_or_ge p 358541 with h | h0
  · exact step 357703 358541 p (by assumption) h
  rcases Nat.lt_or_ge p 359377 with h | h0
  · exact step 358541 359377 p (by assumption) h
  rcases Nat.lt_or_ge p 360223 with h | h0
  · exact step 359377 360223 p (by assumption) h
  rcases Nat.lt_or_ge p 361069 with h | h0
  · exact step 360223 361069 p (by assumption) h
  rcases Nat.lt_or_ge p 361909 with h | h0
  · exact step 361069 361909 p (by assumption) h
  rcases Nat.lt_or_ge p 362759 with h | h0
  · exact step 361909 362759 p (by assumption) h
  rcases Nat.lt_or_ge p 363589 with h | h0
  · exact step 362759 363589 p (by assumption) h
  rcases Nat.lt_or_ge p 364433 with h | h0
  · exact step 363589 364433 p (by assumption) h
  rcases Nat.lt_or_ge p 365257 with h | h0
  · exact step 364433 365257 p (by assumption) h
  rcases Nat.lt_or_ge p 366103 with h | h0
  · exact step 365257 366103 p (by assumption) h
  rcases Nat.lt_or_ge p 366953 with h | h0
  · exact step 366103 366953 p (by assumption) h
  rcases Nat.lt_or_ge p 367789 with h | h0
  · exact step 366953 367789 p (by assumption) h
  rcases Nat.lt_or_ge p 368633 with h | h0
  · exact step 367789 368633 p (by assumption) h
  rcases Nat.lt_or_ge p 369491 with h | h0
  · exact step 368633 369491 p (by assumption) h
  rcases Nat.lt_or_ge p 370261 with h | h0
  · exact step 369491 370261 p (by assumption) h
  rcases Nat.lt_or_ge p 371099 with h | h0
  · exact step 370261 371099 p (by assumption) h
  rcases Nat.lt_or_ge p 371957 with h | h0
  · exact step 371099 371957 p (by assumption) h
  rcases Nat.lt_or_ge p 372817 with h | h0
  · exact step 371957 372817 p (by assumption) h
  rcases Nat.lt_or_ge p 373669 with h | h0
  · exact step 372817 373669 p (by assumption) h
  rcases Nat.lt_or_ge p 374531 with h | h0
  · exact step 373669 374531 p (by assumption) h
  exact step 374531 375391 p (by assumption) h1

theorem C375391 : ∀ p, 375391 ≤ p → p < 465611 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 376241 with h | h0
  · exact step 375391 376241 p (by assumption) h
  rcases Nat.lt_or_ge p 377099 with h | h0
  · exact step 376241 377099 p (by assumption) h
  rcases Nat.lt_or_ge p 377963 with h | h0
  · exact step 377099 377963 p (by assumption) h
  rcases Nat.lt_or_ge p 378823 with h | h0
  · exact step 377963 378823 p (by assumption) h
  rcases Nat.lt_or_ge p 379693 with h | h0
  · exact step 378823 379693 p (by assumption) h
  rcases Nat.lt_or_ge p 380563 with h | h0
  · exact step 379693 380563 p (by assumption) h
  rcases Nat.lt_or_ge p 381419 with h | h0
  · exact step 380563 381419 p (by assumption) h
  rcases Nat.lt_or_ge p 382271 with h | h0
  · exact step 381419 382271 p (by assumption) h
  rcases Nat.lt_or_ge p 383143 with h | h0
  · exact step 382271 383143 p (by assumption) h
  rcases Nat.lt_or_ge p 384017 with h | h0
  · exact step 383143 384017 p (by assumption) h
  rcases Nat.lt_or_ge p 384889 with h | h0
  · exact step 384017 384889 p (by assumption) h
  rcases Nat.lt_or_ge p 385741 with h | h0
  · exact step 384889 385741 p (by assumption) h
  rcases Nat.lt_or_ge p 386611 with h | h0
  · exact step 385741 386611 p (by assumption) h
  rcases Nat.lt_or_ge p 387463 with h | h0
  · exact step 386611 387463 p (by assumption) h
  rcases Nat.lt_or_ge p 388319 with h | h0
  · exact step 387463 388319 p (by assumption) h
  rcases Nat.lt_or_ge p 389189 with h | h0
  · exact step 388319 389189 p (by assumption) h
  rcases Nat.lt_or_ge p 390067 with h | h0
  · exact step 389189 390067 p (by assumption) h
  rcases Nat.lt_or_ge p 390893 with h | h0
  · exact step 390067 390893 p (by assumption) h
  rcases Nat.lt_or_ge p 391757 with h | h0
  · exact step 390893 391757 p (by assumption) h
  rcases Nat.lt_or_ge p 392629 with h | h0
  · exact step 391757 392629 p (by assumption) h
  rcases Nat.lt_or_ge p 393487 with h | h0
  · exact step 392629 393487 p (by assumption) h
  rcases Nat.lt_or_ge p 394369 with h | h0
  · exact step 393487 394369 p (by assumption) h
  rcases Nat.lt_or_ge p 395251 with h | h0
  · exact step 394369 395251 p (by assumption) h
  rcases Nat.lt_or_ge p 396119 with h | h0
  · exact step 395251 396119 p (by assumption) h
  rcases Nat.lt_or_ge p 396997 with h | h0
  · exact step 396119 396997 p (by assumption) h
  rcases Nat.lt_or_ge p 397867 with h | h0
  · exact step 396997 397867 p (by assumption) h
  rcases Nat.lt_or_ge p 398759 with h | h0
  · exact step 397867 398759 p (by assumption) h
  rcases Nat.lt_or_ge p 399647 with h | h0
  · exact step 398759 399647 p (by assumption) h
  rcases Nat.lt_or_ge p 400523 with h | h0
  · exact step 399647 400523 p (by assumption) h
  rcases Nat.lt_or_ge p 401417 with h | h0
  · exact step 400523 401417 p (by assumption) h
  rcases Nat.lt_or_ge p 402313 with h | h0
  · exact step 401417 402313 p (by assumption) h
  rcases Nat.lt_or_ge p 403181 with h | h0
  · exact step 402313 403181 p (by assumption) h
  rcases Nat.lt_or_ge p 404051 with h | h0
  · exact step 403181 404051 p (by assumption) h
  rcases Nat.lt_or_ge p 404941 with h | h0
  · exact step 404051 404941 p (by assumption) h
  rcases Nat.lt_or_ge p 405829 with h | h0
  · exact step 404941 405829 p (by assumption) h
  rcases Nat.lt_or_ge p 406729 with h | h0
  · exact step 405829 406729 p (by assumption) h
  rcases Nat.lt_or_ge p 407621 with h | h0
  · exact step 406729 407621 p (by assumption) h
  rcases Nat.lt_or_ge p 408497 with h | h0
  · exact step 407621 408497 p (by assumption) h
  rcases Nat.lt_or_ge p 409397 with h | h0
  · exact step 408497 409397 p (by assumption) h
  rcases Nat.lt_or_ge p 410299 with h | h0
  · exact step 409397 410299 p (by assumption) h
  rcases Nat.lt_or_ge p 411197 with h | h0
  · exact step 410299 411197 p (by assumption) h
  rcases Nat.lt_or_ge p 412099 with h | h0
  · exact step 411197 412099 p (by assumption) h
  rcases Nat.lt_or_ge p 412987 with h | h0
  · exact step 412099 412987 p (by assumption) h
  rcases Nat.lt_or_ge p 413887 with h | h0
  · exact step 412987 413887 p (by assumption) h
  rcases Nat.lt_or_ge p 414793 with h | h0
  · exact step 413887 414793 p (by assumption) h
  rcases Nat.lt_or_ge p 415697 with h | h0
  · exact step 414793 415697 p (by assumption) h
  rcases Nat.lt_or_ge p 416593 with h | h0
  · exact step 415697 416593 p (by assumption) h
  rcases Nat.lt_or_ge p 417493 with h | h0
  · exact step 416593 417493 p (by assumption) h
  rcases Nat.lt_or_ge p 418391 with h | h0
  · exact step 417493 418391 p (by assumption) h
  rcases Nat.lt_or_ge p 419303 with h | h0
  · exact step 418391 419303 p (by assumption) h
  rcases Nat.lt_or_ge p 420193 with h | h0
  · exact step 419303 420193 p (by assumption) h
  rcases Nat.lt_or_ge p 421103 with h | h0
  · exact step 420193 421103 p (by assumption) h
  rcases Nat.lt_or_ge p 421997 with h | h0
  · exact step 421103 421997 p (by assumption) h
  rcases Nat.lt_or_ge p 422911 with h | h0
  · exact step 421997 422911 p (by assumption) h
  rcases Nat.lt_or_ge p 423823 with h | h0
  · exact step 422911 423823 p (by assumption) h
  rcases Nat.lt_or_ge p 424729 with h | h0
  · exact step 423823 424729 p (by assumption) h
  rcases Nat.lt_or_ge p 425641 with h | h0
  · exact step 424729 425641 p (by assumption) h
  rcases Nat.lt_or_ge p 426563 with h | h0
  · exact step 425641 426563 p (by assumption) h
  rcases Nat.lt_or_ge p 427477 with h | h0
  · exact step 426563 427477 p (by assumption) h
  rcases Nat.lt_or_ge p 428401 with h | h0
  · exact step 427477 428401 p (by assumption) h
  rcases Nat.lt_or_ge p 429283 with h | h0
  · exact step 428401 429283 p (by assumption) h
  rcases Nat.lt_or_ge p 430193 with h | h0
  · exact step 429283 430193 p (by assumption) h
  rcases Nat.lt_or_ge p 431107 with h | h0
  · exact step 430193 431107 p (by assumption) h
  rcases Nat.lt_or_ge p 432031 with h | h0
  · exact step 431107 432031 p (by assumption) h
  rcases Nat.lt_or_ge p 432959 with h | h0
  · exact step 432031 432959 p (by assumption) h
  rcases Nat.lt_or_ge p 433889 with h | h0
  · exact step 432959 433889 p (by assumption) h
  rcases Nat.lt_or_ge p 434813 with h | h0
  · exact step 433889 434813 p (by assumption) h
  rcases Nat.lt_or_ge p 435739 with h | h0
  · exact step 434813 435739 p (by assumption) h
  rcases Nat.lt_or_ge p 436651 with h | h0
  · exact step 435739 436651 p (by assumption) h
  rcases Nat.lt_or_ge p 437557 with h | h0
  · exact step 436651 437557 p (by assumption) h
  rcases Nat.lt_or_ge p 438479 with h | h0
  · exact step 437557 438479 p (by assumption) h
  rcases Nat.lt_or_ge p 439409 with h | h0
  · exact step 438479 439409 p (by assumption) h
  rcases Nat.lt_or_ge p 440339 with h | h0
  · exact step 439409 440339 p (by assumption) h
  rcases Nat.lt_or_ge p 441263 with h | h0
  · exact step 440339 441263 p (by assumption) h
  rcases Nat.lt_or_ge p 442201 with h | h0
  · exact step 441263 442201 p (by assumption) h
  rcases Nat.lt_or_ge p 443129 with h | h0
  · exact step 442201 443129 p (by assumption) h
  rcases Nat.lt_or_ge p 444047 with h | h0
  · exact step 443129 444047 p (by assumption) h
  rcases Nat.lt_or_ge p 444979 with h | h0
  · exact step 444047 444979 p (by assumption) h
  rcases Nat.lt_or_ge p 445891 with h | h0
  · exact step 444979 445891 p (by assumption) h
  rcases Nat.lt_or_ge p 446827 with h | h0
  · exact step 445891 446827 p (by assumption) h
  rcases Nat.lt_or_ge p 447757 with h | h0
  · exact step 446827 447757 p (by assumption) h
  rcases Nat.lt_or_ge p 448703 with h | h0
  · exact step 447757 448703 p (by assumption) h
  rcases Nat.lt_or_ge p 449629 with h | h0
  · exact step 448703 449629 p (by assumption) h
  rcases Nat.lt_or_ge p 450563 with h | h0
  · exact step 449629 450563 p (by assumption) h
  rcases Nat.lt_or_ge p 451499 with h | h0
  · exact step 450563 451499 p (by assumption) h
  rcases Nat.lt_or_ge p 452443 with h | h0
  · exact step 451499 452443 p (by assumption) h
  rcases Nat.lt_or_ge p 453379 with h | h0
  · exact step 452443 453379 p (by assumption) h
  rcases Nat.lt_or_ge p 454331 with h | h0
  · exact step 453379 454331 p (by assumption) h
  rcases Nat.lt_or_ge p 455269 with h | h0
  · exact step 454331 455269 p (by assumption) h
  rcases Nat.lt_or_ge p 456223 with h | h0
  · exact step 455269 456223 p (by assumption) h
  rcases Nat.lt_or_ge p 457153 with h | h0
  · exact step 456223 457153 p (by assumption) h
  rcases Nat.lt_or_ge p 458069 with h | h0
  · exact step 457153 458069 p (by assumption) h
  rcases Nat.lt_or_ge p 459023 with h | h0
  · exact step 458069 459023 p (by assumption) h
  rcases Nat.lt_or_ge p 459961 with h | h0
  · exact step 459023 459961 p (by assumption) h
  rcases Nat.lt_or_ge p 460919 with h | h0
  · exact step 459961 460919 p (by assumption) h
  rcases Nat.lt_or_ge p 461861 with h | h0
  · exact step 460919 461861 p (by assumption) h
  rcases Nat.lt_or_ge p 462773 with h | h0
  · exact step 461861 462773 p (by assumption) h
  rcases Nat.lt_or_ge p 463717 with h | h0
  · exact step 462773 463717 p (by assumption) h
  rcases Nat.lt_or_ge p 464663 with h | h0
  · exact step 463717 464663 p (by assumption) h
  exact step 464663 465611 p (by assumption) h1

theorem C465611 : ∀ p, 465611 ≤ p → p < 566173 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 466573 with h | h0
  · exact step 465611 466573 p (by assumption) h
  rcases Nat.lt_or_ge p 467531 with h | h0
  · exact step 466573 467531 p (by assumption) h
  rcases Nat.lt_or_ge p 468493 with h | h0
  · exact step 467531 468493 p (by assumption) h
  rcases Nat.lt_or_ge p 469457 with h | h0
  · exact step 468493 469457 p (by assumption) h
  rcases Nat.lt_or_ge p 470417 with h | h0
  · exact step 469457 470417 p (by assumption) h
  rcases Nat.lt_or_ge p 471353 with h | h0
  · exact step 470417 471353 p (by assumption) h
  rcases Nat.lt_or_ge p 472319 with h | h0
  · exact step 471353 472319 p (by assumption) h
  rcases Nat.lt_or_ge p 473287 with h | h0
  · exact step 472319 473287 p (by assumption) h
  rcases Nat.lt_or_ge p 474241 with h | h0
  · exact step 473287 474241 p (by assumption) h
  rcases Nat.lt_or_ge p 475207 with h | h0
  · exact step 474241 475207 p (by assumption) h
  rcases Nat.lt_or_ge p 476167 with h | h0
  · exact step 475207 476167 p (by assumption) h
  rcases Nat.lt_or_ge p 477131 with h | h0
  · exact step 476167 477131 p (by assumption) h
  rcases Nat.lt_or_ge p 478099 with h | h0
  · exact step 477131 478099 p (by assumption) h
  rcases Nat.lt_or_ge p 479041 with h | h0
  · exact step 478099 479041 p (by assumption) h
  rcases Nat.lt_or_ge p 480019 with h | h0
  · exact step 479041 480019 p (by assumption) h
  rcases Nat.lt_or_ge p 480989 with h | h0
  · exact step 480019 480989 p (by assumption) h
  rcases Nat.lt_or_ge p 481963 with h | h0
  · exact step 480989 481963 p (by assumption) h
  rcases Nat.lt_or_ge p 482941 with h | h0
  · exact step 481963 482941 p (by assumption) h
  rcases Nat.lt_or_ge p 483907 with h | h0
  · exact step 482941 483907 p (by assumption) h
  rcases Nat.lt_or_ge p 484867 with h | h0
  · exact step 483907 484867 p (by assumption) h
  rcases Nat.lt_or_ge p 485833 with h | h0
  · exact step 484867 485833 p (by assumption) h
  rcases Nat.lt_or_ge p 486817 with h | h0
  · exact step 485833 486817 p (by assumption) h
  rcases Nat.lt_or_ge p 487793 with h | h0
  · exact step 486817 487793 p (by assumption) h
  rcases Nat.lt_or_ge p 488779 with h | h0
  · exact step 487793 488779 p (by assumption) h
  rcases Nat.lt_or_ge p 489761 with h | h0
  · exact step 488779 489761 p (by assumption) h
  rcases Nat.lt_or_ge p 490741 with h | h0
  · exact step 489761 490741 p (by assumption) h
  rcases Nat.lt_or_ge p 491731 with h | h0
  · exact step 490741 491731 p (by assumption) h
  rcases Nat.lt_or_ge p 492721 with h | h0
  · exact step 491731 492721 p (by assumption) h
  rcases Nat.lt_or_ge p 493711 with h | h0
  · exact step 492721 493711 p (by assumption) h
  rcases Nat.lt_or_ge p 494699 with h | h0
  · exact step 493711 494699 p (by assumption) h
  rcases Nat.lt_or_ge p 495679 with h | h0
  · exact step 494699 495679 p (by assumption) h
  rcases Nat.lt_or_ge p 496669 with h | h0
  · exact step 495679 496669 p (by assumption) h
  rcases Nat.lt_or_ge p 497663 with h | h0
  · exact step 496669 497663 p (by assumption) h
  rcases Nat.lt_or_ge p 498653 with h | h0
  · exact step 497663 498653 p (by assumption) h
  rcases Nat.lt_or_ge p 499649 with h | h0
  · exact step 498653 499649 p (by assumption) h
  rcases Nat.lt_or_ge p 500629 with h | h0
  · exact step 499649 500629 p (by assumption) h
  rcases Nat.lt_or_ge p 501623 with h | h0
  · exact step 500629 501623 p (by assumption) h
  rcases Nat.lt_or_ge p 502613 with h | h0
  · exact step 501623 502613 p (by assumption) h
  rcases Nat.lt_or_ge p 503611 with h | h0
  · exact step 502613 503611 p (by assumption) h
  rcases Nat.lt_or_ge p 504607 with h | h0
  · exact step 503611 504607 p (by assumption) h
  rcases Nat.lt_or_ge p 505607 with h | h0
  · exact step 504607 505607 p (by assumption) h
  rcases Nat.lt_or_ge p 506609 with h | h0
  · exact step 505607 506609 p (by assumption) h
  rcases Nat.lt_or_ge p 507607 with h | h0
  · exact step 506609 507607 p (by assumption) h
  rcases Nat.lt_or_ge p 508583 with h | h0
  · exact step 507607 508583 p (by assumption) h
  rcases Nat.lt_or_ge p 509591 with h | h0
  · exact step 508583 509591 p (by assumption) h
  rcases Nat.lt_or_ge p 510589 with h | h0
  · exact step 509591 510589 p (by assumption) h
  rcases Nat.lt_or_ge p 511591 with h | h0
  · exact step 510589 511591 p (by assumption) h
  rcases Nat.lt_or_ge p 512597 with h | h0
  · exact step 511591 512597 p (by assumption) h
  rcases Nat.lt_or_ge p 513593 with h | h0
  · exact step 512597 513593 p (by assumption) h
  rcases Nat.lt_or_ge p 514571 with h | h0
  · exact step 513593 514571 p (by assumption) h
  rcases Nat.lt_or_ge p 515579 with h | h0
  · exact step 514571 515579 p (by assumption) h
  rcases Nat.lt_or_ge p 516589 with h | h0
  · exact step 515579 516589 p (by assumption) h
  rcases Nat.lt_or_ge p 517603 with h | h0
  · exact step 516589 517603 p (by assumption) h
  rcases Nat.lt_or_ge p 518611 with h | h0
  · exact step 517603 518611 p (by assumption) h
  rcases Nat.lt_or_ge p 519619 with h | h0
  · exact step 518611 519619 p (by assumption) h
  rcases Nat.lt_or_ge p 520633 with h | h0
  · exact step 519619 520633 p (by assumption) h
  rcases Nat.lt_or_ge p 521641 with h | h0
  · exact step 520633 521641 p (by assumption) h
  rcases Nat.lt_or_ge p 522661 with h | h0
  · exact step 521641 522661 p (by assumption) h
  rcases Nat.lt_or_ge p 523681 with h | h0
  · exact step 522661 523681 p (by assumption) h
  rcases Nat.lt_or_ge p 524701 with h | h0
  · exact step 523681 524701 p (by assumption) h
  rcases Nat.lt_or_ge p 525719 with h | h0
  · exact step 524701 525719 p (by assumption) h
  rcases Nat.lt_or_ge p 526741 with h | h0
  · exact step 525719 526741 p (by assumption) h
  rcases Nat.lt_or_ge p 527753 with h | h0
  · exact step 526741 527753 p (by assumption) h
  rcases Nat.lt_or_ge p 528779 with h | h0
  · exact step 527753 528779 p (by assumption) h
  rcases Nat.lt_or_ge p 529807 with h | h0
  · exact step 528779 529807 p (by assumption) h
  rcases Nat.lt_or_ge p 530833 with h | h0
  · exact step 529807 530833 p (by assumption) h
  rcases Nat.lt_or_ge p 531863 with h | h0
  · exact step 530833 531863 p (by assumption) h
  rcases Nat.lt_or_ge p 532867 with h | h0
  · exact step 531863 532867 p (by assumption) h
  rcases Nat.lt_or_ge p 533893 with h | h0
  · exact step 532867 533893 p (by assumption) h
  rcases Nat.lt_or_ge p 534923 with h | h0
  · exact step 533893 534923 p (by assumption) h
  rcases Nat.lt_or_ge p 535957 with h | h0
  · exact step 534923 535957 p (by assumption) h
  rcases Nat.lt_or_ge p 536989 with h | h0
  · exact step 535957 536989 p (by assumption) h
  rcases Nat.lt_or_ge p 538019 with h | h0
  · exact step 536989 538019 p (by assumption) h
  rcases Nat.lt_or_ge p 539047 with h | h0
  · exact step 538019 539047 p (by assumption) h
  rcases Nat.lt_or_ge p 540079 with h | h0
  · exact step 539047 540079 p (by assumption) h
  rcases Nat.lt_or_ge p 541097 with h | h0
  · exact step 540079 541097 p (by assumption) h
  rcases Nat.lt_or_ge p 542131 with h | h0
  · exact step 541097 542131 p (by assumption) h
  rcases Nat.lt_or_ge p 543163 with h | h0
  · exact step 542131 543163 p (by assumption) h
  rcases Nat.lt_or_ge p 544199 with h | h0
  · exact step 543163 544199 p (by assumption) h
  rcases Nat.lt_or_ge p 545239 with h | h0
  · exact step 544199 545239 p (by assumption) h
  rcases Nat.lt_or_ge p 546283 with h | h0
  · exact step 545239 546283 p (by assumption) h
  rcases Nat.lt_or_ge p 547321 with h | h0
  · exact step 546283 547321 p (by assumption) h
  rcases Nat.lt_or_ge p 548363 with h | h0
  · exact step 547321 548363 p (by assumption) h
  rcases Nat.lt_or_ge p 549403 with h | h0
  · exact step 548363 549403 p (by assumption) h
  rcases Nat.lt_or_ge p 550447 with h | h0
  · exact step 549403 550447 p (by assumption) h
  rcases Nat.lt_or_ge p 551489 with h | h0
  · exact step 550447 551489 p (by assumption) h
  rcases Nat.lt_or_ge p 552527 with h | h0
  · exact step 551489 552527 p (by assumption) h
  rcases Nat.lt_or_ge p 553573 with h | h0
  · exact step 552527 553573 p (by assumption) h
  rcases Nat.lt_or_ge p 554611 with h | h0
  · exact step 553573 554611 p (by assumption) h
  rcases Nat.lt_or_ge p 555661 with h | h0
  · exact step 554611 555661 p (by assumption) h
  rcases Nat.lt_or_ge p 556709 with h | h0
  · exact step 555661 556709 p (by assumption) h
  rcases Nat.lt_or_ge p 557761 with h | h0
  · exact step 556709 557761 p (by assumption) h
  rcases Nat.lt_or_ge p 558793 with h | h0
  · exact step 557761 558793 p (by assumption) h
  rcases Nat.lt_or_ge p 559849 with h | h0
  · exact step 558793 559849 p (by assumption) h
  rcases Nat.lt_or_ge p 560897 with h | h0
  · exact step 559849 560897 p (by assumption) h
  rcases Nat.lt_or_ge p 561947 with h | h0
  · exact step 560897 561947 p (by assumption) h
  rcases Nat.lt_or_ge p 562997 with h | h0
  · exact step 561947 562997 p (by assumption) h
  rcases Nat.lt_or_ge p 564049 with h | h0
  · exact step 562997 564049 p (by assumption) h
  rcases Nat.lt_or_ge p 565111 with h | h0
  · exact step 564049 565111 p (by assumption) h
  exact step 565111 566173 p (by assumption) h1

theorem C566173 : ∀ p, 566173 ≤ p → p < 676219 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 567209 with h | h0
  · exact step 566173 567209 p (by assumption) h
  rcases Nat.lt_or_ge p 568273 with h | h0
  · exact step 567209 568273 p (by assumption) h
  rcases Nat.lt_or_ge p 569323 with h | h0
  · exact step 568273 569323 p (by assumption) h
  rcases Nat.lt_or_ge p 570389 with h | h0
  · exact step 569323 570389 p (by assumption) h
  rcases Nat.lt_or_ge p 571453 with h | h0
  · exact step 570389 571453 p (by assumption) h
  rcases Nat.lt_or_ge p 572521 with h | h0
  · exact step 571453 572521 p (by assumption) h
  rcases Nat.lt_or_ge p 573571 with h | h0
  · exact step 572521 573571 p (by assumption) h
  rcases Nat.lt_or_ge p 574631 with h | h0
  · exact step 573571 574631 p (by assumption) h
  rcases Nat.lt_or_ge p 575699 with h | h0
  · exact step 574631 575699 p (by assumption) h
  rcases Nat.lt_or_ge p 576769 with h | h0
  · exact step 575699 576769 p (by assumption) h
  rcases Nat.lt_or_ge p 577831 with h | h0
  · exact step 576769 577831 p (by assumption) h
  rcases Nat.lt_or_ge p 578881 with h | h0
  · exact step 577831 578881 p (by assumption) h
  rcases Nat.lt_or_ge p 579949 with h | h0
  · exact step 578881 579949 p (by assumption) h
  rcases Nat.lt_or_ge p 580997 with h | h0
  · exact step 579949 580997 p (by assumption) h
  rcases Nat.lt_or_ge p 582067 with h | h0
  · exact step 580997 582067 p (by assumption) h
  rcases Nat.lt_or_ge p 583139 with h | h0
  · exact step 582067 583139 p (by assumption) h
  rcases Nat.lt_or_ge p 584203 with h | h0
  · exact step 583139 584203 p (by assumption) h
  rcases Nat.lt_or_ge p 585283 with h | h0
  · exact step 584203 585283 p (by assumption) h
  rcases Nat.lt_or_ge p 586363 with h | h0
  · exact step 585283 586363 p (by assumption) h
  rcases Nat.lt_or_ge p 587441 with h | h0
  · exact step 586363 587441 p (by assumption) h
  rcases Nat.lt_or_ge p 588521 with h | h0
  · exact step 587441 588521 p (by assumption) h
  rcases Nat.lt_or_ge p 589601 with h | h0
  · exact step 588521 589601 p (by assumption) h
  rcases Nat.lt_or_ge p 590669 with h | h0
  · exact step 589601 590669 p (by assumption) h
  rcases Nat.lt_or_ge p 591751 with h | h0
  · exact step 590669 591751 p (by assumption) h
  rcases Nat.lt_or_ge p 592793 with h | h0
  · exact step 591751 592793 p (by assumption) h
  rcases Nat.lt_or_ge p 593869 with h | h0
  · exact step 592793 593869 p (by assumption) h
  rcases Nat.lt_or_ge p 594953 with h | h0
  · exact step 593869 594953 p (by assumption) h
  rcases Nat.lt_or_ge p 596027 with h | h0
  · exact step 594953 596027 p (by assumption) h
  rcases Nat.lt_or_ge p 597073 with h | h0
  · exact step 596027 597073 p (by assumption) h
  rcases Nat.lt_or_ge p 598163 with h | h0
  · exact step 597073 598163 p (by assumption) h
  rcases Nat.lt_or_ge p 599251 with h | h0
  · exact step 598163 599251 p (by assumption) h
  rcases Nat.lt_or_ge p 600337 with h | h0
  · exact step 599251 600337 p (by assumption) h
  rcases Nat.lt_or_ge p 601423 with h | h0
  · exact step 600337 601423 p (by assumption) h
  rcases Nat.lt_or_ge p 602513 with h | h0
  · exact step 601423 602513 p (by assumption) h
  rcases Nat.lt_or_ge p 603607 with h | h0
  · exact step 602513 603607 p (by assumption) h
  rcases Nat.lt_or_ge p 604699 with h | h0
  · exact step 603607 604699 p (by assumption) h
  rcases Nat.lt_or_ge p 605789 with h | h0
  · exact step 604699 605789 p (by assumption) h
  rcases Nat.lt_or_ge p 606863 with h | h0
  · exact step 605789 606863 p (by assumption) h
  rcases Nat.lt_or_ge p 607961 with h | h0
  · exact step 606863 607961 p (by assumption) h
  rcases Nat.lt_or_ge p 609047 with h | h0
  · exact step 607961 609047 p (by assumption) h
  rcases Nat.lt_or_ge p 610123 with h | h0
  · exact step 609047 610123 p (by assumption) h
  rcases Nat.lt_or_ge p 611213 with h | h0
  · exact step 610123 611213 p (by assumption) h
  rcases Nat.lt_or_ge p 612317 with h | h0
  · exact step 611213 612317 p (by assumption) h
  rcases Nat.lt_or_ge p 613421 with h | h0
  · exact step 612317 613421 p (by assumption) h
  rcases Nat.lt_or_ge p 614527 with h | h0
  · exact step 613421 614527 p (by assumption) h
  rcases Nat.lt_or_ge p 615623 with h | h0
  · exact step 614527 615623 p (by assumption) h
  rcases Nat.lt_or_ge p 616729 with h | h0
  · exact step 615623 616729 p (by assumption) h
  rcases Nat.lt_or_ge p 617819 with h | h0
  · exact step 616729 617819 p (by assumption) h
  rcases Nat.lt_or_ge p 618929 with h | h0
  · exact step 617819 618929 p (by assumption) h
  rcases Nat.lt_or_ge p 620033 with h | h0
  · exact step 618929 620033 p (by assumption) h
  rcases Nat.lt_or_ge p 621143 with h | h0
  · exact step 620033 621143 p (by assumption) h
  rcases Nat.lt_or_ge p 622249 with h | h0
  · exact step 621143 622249 p (by assumption) h
  rcases Nat.lt_or_ge p 623353 with h | h0
  · exact step 622249 623353 p (by assumption) h
  rcases Nat.lt_or_ge p 624469 with h | h0
  · exact step 623353 624469 p (by assumption) h
  rcases Nat.lt_or_ge p 625543 with h | h0
  · exact step 624469 625543 p (by assumption) h
  rcases Nat.lt_or_ge p 626629 with h | h0
  · exact step 625543 626629 p (by assumption) h
  rcases Nat.lt_or_ge p 627733 with h | h0
  · exact step 626629 627733 p (by assumption) h
  rcases Nat.lt_or_ge p 628841 with h | h0
  · exact step 627733 628841 p (by assumption) h
  rcases Nat.lt_or_ge p 629939 with h | h0
  · exact step 628841 629939 p (by assumption) h
  rcases Nat.lt_or_ge p 631061 with h | h0
  · exact step 629939 631061 p (by assumption) h
  rcases Nat.lt_or_ge p 632153 with h | h0
  · exact step 631061 632153 p (by assumption) h
  rcases Nat.lt_or_ge p 633271 with h | h0
  · exact step 632153 633271 p (by assumption) h
  rcases Nat.lt_or_ge p 634373 with h | h0
  · exact step 633271 634373 p (by assumption) h
  rcases Nat.lt_or_ge p 635483 with h | h0
  · exact step 634373 635483 p (by assumption) h
  rcases Nat.lt_or_ge p 636569 with h | h0
  · exact step 635483 636569 p (by assumption) h
  rcases Nat.lt_or_ge p 637691 with h | h0
  · exact step 636569 637691 p (by assumption) h
  rcases Nat.lt_or_ge p 638819 with h | h0
  · exact step 637691 638819 p (by assumption) h
  rcases Nat.lt_or_ge p 639949 with h | h0
  · exact step 638819 639949 p (by assumption) h
  rcases Nat.lt_or_ge p 641077 with h | h0
  · exact step 639949 641077 p (by assumption) h
  rcases Nat.lt_or_ge p 642199 with h | h0
  · exact step 641077 642199 p (by assumption) h
  rcases Nat.lt_or_ge p 643303 with h | h0
  · exact step 642199 643303 p (by assumption) h
  rcases Nat.lt_or_ge p 644431 with h | h0
  · exact step 643303 644431 p (by assumption) h
  rcases Nat.lt_or_ge p 645529 with h | h0
  · exact step 644431 645529 p (by assumption) h
  rcases Nat.lt_or_ge p 646643 with h | h0
  · exact step 645529 646643 p (by assumption) h
  rcases Nat.lt_or_ge p 647771 with h | h0
  · exact step 646643 647771 p (by assumption) h
  rcases Nat.lt_or_ge p 648889 with h | h0
  · exact step 647771 648889 p (by assumption) h
  rcases Nat.lt_or_ge p 650017 with h | h0
  · exact step 648889 650017 p (by assumption) h
  rcases Nat.lt_or_ge p 651143 with h | h0
  · exact step 650017 651143 p (by assumption) h
  rcases Nat.lt_or_ge p 652283 with h | h0
  · exact step 651143 652283 p (by assumption) h
  rcases Nat.lt_or_ge p 653363 with h | h0
  · exact step 652283 653363 p (by assumption) h
  rcases Nat.lt_or_ge p 654499 with h | h0
  · exact step 653363 654499 p (by assumption) h
  rcases Nat.lt_or_ge p 655643 with h | h0
  · exact step 654499 655643 p (by assumption) h
  rcases Nat.lt_or_ge p 656783 with h | h0
  · exact step 655643 656783 p (by assumption) h
  rcases Nat.lt_or_ge p 657929 with h | h0
  · exact step 656783 657929 p (by assumption) h
  rcases Nat.lt_or_ge p 659069 with h | h0
  · exact step 657929 659069 p (by assumption) h
  rcases Nat.lt_or_ge p 660217 with h | h0
  · exact step 659069 660217 p (by assumption) h
  rcases Nat.lt_or_ge p 661361 with h | h0
  · exact step 660217 661361 p (by assumption) h
  rcases Nat.lt_or_ge p 662491 with h | h0
  · exact step 661361 662491 p (by assumption) h
  rcases Nat.lt_or_ge p 663631 with h | h0
  · exact step 662491 663631 p (by assumption) h
  rcases Nat.lt_or_ge p 664777 with h | h0
  · exact step 663631 664777 p (by assumption) h
  rcases Nat.lt_or_ge p 665923 with h | h0
  · exact step 664777 665923 p (by assumption) h
  rcases Nat.lt_or_ge p 667021 with h | h0
  · exact step 665923 667021 p (by assumption) h
  rcases Nat.lt_or_ge p 668159 with h | h0
  · exact step 667021 668159 p (by assumption) h
  rcases Nat.lt_or_ge p 669311 with h | h0
  · exact step 668159 669311 p (by assumption) h
  rcases Nat.lt_or_ge p 670457 with h | h0
  · exact step 669311 670457 p (by assumption) h
  rcases Nat.lt_or_ge p 671609 with h | h0
  · exact step 670457 671609 p (by assumption) h
  rcases Nat.lt_or_ge p 672767 with h | h0
  · exact step 671609 672767 p (by assumption) h
  rcases Nat.lt_or_ge p 673921 with h | h0
  · exact step 672767 673921 p (by assumption) h
  rcases Nat.lt_or_ge p 675079 with h | h0
  · exact step 673921 675079 p (by assumption) h
  exact step 675079 676219 p (by assumption) h1

theorem C676219 : ∀ p, 676219 ≤ p → p < 796217 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 677371 with h | h0
  · exact step 676219 677371 p (by assumption) h
  rcases Nat.lt_or_ge p 678533 with h | h0
  · exact step 677371 678533 p (by assumption) h
  rcases Nat.lt_or_ge p 679691 with h | h0
  · exact step 678533 679691 p (by assumption) h
  rcases Nat.lt_or_ge p 680831 with h | h0
  · exact step 679691 680831 p (by assumption) h
  rcases Nat.lt_or_ge p 681997 with h | h0
  · exact step 680831 681997 p (by assumption) h
  rcases Nat.lt_or_ge p 683159 with h | h0
  · exact step 681997 683159 p (by assumption) h
  rcases Nat.lt_or_ge p 684311 with h | h0
  · exact step 683159 684311 p (by assumption) h
  rcases Nat.lt_or_ge p 685471 with h | h0
  · exact step 684311 685471 p (by assumption) h
  rcases Nat.lt_or_ge p 686639 with h | h0
  · exact step 685471 686639 p (by assumption) h
  rcases Nat.lt_or_ge p 687809 with h | h0
  · exact step 686639 687809 p (by assumption) h
  rcases Nat.lt_or_ge p 688979 with h | h0
  · exact step 687809 688979 p (by assumption) h
  rcases Nat.lt_or_ge p 690143 with h | h0
  · exact step 688979 690143 p (by assumption) h
  rcases Nat.lt_or_ge p 691309 with h | h0
  · exact step 690143 691309 p (by assumption) h
  rcases Nat.lt_or_ge p 692467 with h | h0
  · exact step 691309 692467 p (by assumption) h
  rcases Nat.lt_or_ge p 693629 with h | h0
  · exact step 692467 693629 p (by assumption) h
  rcases Nat.lt_or_ge p 694789 with h | h0
  · exact step 693629 694789 p (by assumption) h
  rcases Nat.lt_or_ge p 695939 with h | h0
  · exact step 694789 695939 p (by assumption) h
  rcases Nat.lt_or_ge p 697111 with h | h0
  · exact step 695939 697111 p (by assumption) h
  rcases Nat.lt_or_ge p 698287 with h | h0
  · exact step 697111 698287 p (by assumption) h
  rcases Nat.lt_or_ge p 699463 with h | h0
  · exact step 698287 699463 p (by assumption) h
  rcases Nat.lt_or_ge p 700643 with h | h0
  · exact step 699463 700643 p (by assumption) h
  rcases Nat.lt_or_ge p 701819 with h | h0
  · exact step 700643 701819 p (by assumption) h
  rcases Nat.lt_or_ge p 702991 with h | h0
  · exact step 701819 702991 p (by assumption) h
  rcases Nat.lt_or_ge p 704161 with h | h0
  · exact step 702991 704161 p (by assumption) h
  rcases Nat.lt_or_ge p 705317 with h | h0
  · exact step 704161 705317 p (by assumption) h
  rcases Nat.lt_or_ge p 706499 with h | h0
  · exact step 705317 706499 p (by assumption) h
  rcases Nat.lt_or_ge p 707683 with h | h0
  · exact step 706499 707683 p (by assumption) h
  rcases Nat.lt_or_ge p 708859 with h | h0
  · exact step 707683 708859 p (by assumption) h
  rcases Nat.lt_or_ge p 710027 with h | h0
  · exact step 708859 710027 p (by assumption) h
  rcases Nat.lt_or_ge p 711209 with h | h0
  · exact step 710027 711209 p (by assumption) h
  rcases Nat.lt_or_ge p 712357 with h | h0
  · exact step 711209 712357 p (by assumption) h
  rcases Nat.lt_or_ge p 713533 with h | h0
  · exact step 712357 713533 p (by assumption) h
  rcases Nat.lt_or_ge p 714719 with h | h0
  · exact step 713533 714719 p (by assumption) h
  rcases Nat.lt_or_ge p 715909 with h | h0
  · exact step 714719 715909 p (by assumption) h
  rcases Nat.lt_or_ge p 717103 with h | h0
  · exact step 715909 717103 p (by assumption) h
  rcases Nat.lt_or_ge p 718271 with h | h0
  · exact step 717103 718271 p (by assumption) h
  rcases Nat.lt_or_ge p 719447 with h | h0
  · exact step 718271 719447 p (by assumption) h
  rcases Nat.lt_or_ge p 720619 with h | h0
  · exact step 719447 720619 p (by assumption) h
  rcases Nat.lt_or_ge p 721793 with h | h0
  · exact step 720619 721793 p (by assumption) h
  rcases Nat.lt_or_ge p 722983 with h | h0
  · exact step 721793 722983 p (by assumption) h
  rcases Nat.lt_or_ge p 724153 with h | h0
  · exact step 722983 724153 p (by assumption) h
  rcases Nat.lt_or_ge p 725341 with h | h0
  · exact step 724153 725341 p (by assumption) h
  rcases Nat.lt_or_ge p 726533 with h | h0
  · exact step 725341 726533 p (by assumption) h
  rcases Nat.lt_or_ge p 727733 with h | h0
  · exact step 726533 727733 p (by assumption) h
  rcases Nat.lt_or_ge p 728929 with h | h0
  · exact step 727733 728929 p (by assumption) h
  rcases Nat.lt_or_ge p 730111 with h | h0
  · exact step 728929 730111 p (by assumption) h
  rcases Nat.lt_or_ge p 731299 with h | h0
  · exact step 730111 731299 p (by assumption) h
  rcases Nat.lt_or_ge p 732497 with h | h0
  · exact step 731299 732497 p (by assumption) h
  rcases Nat.lt_or_ge p 733697 with h | h0
  · exact step 732497 733697 p (by assumption) h
  rcases Nat.lt_or_ge p 734897 with h | h0
  · exact step 733697 734897 p (by assumption) h
  rcases Nat.lt_or_ge p 736097 with h | h0
  · exact step 734897 736097 p (by assumption) h
  rcases Nat.lt_or_ge p 737309 with h | h0
  · exact step 736097 737309 p (by assumption) h
  rcases Nat.lt_or_ge p 738523 with h | h0
  · exact step 737309 738523 p (by assumption) h
  rcases Nat.lt_or_ge p 739723 with h | h0
  · exact step 738523 739723 p (by assumption) h
  rcases Nat.lt_or_ge p 740939 with h | h0
  · exact step 739723 740939 p (by assumption) h
  rcases Nat.lt_or_ge p 742153 with h | h0
  · exact step 740939 742153 p (by assumption) h
  rcases Nat.lt_or_ge p 743363 with h | h0
  · exact step 742153 743363 p (by assumption) h
  rcases Nat.lt_or_ge p 744559 with h | h0
  · exact step 743363 744559 p (by assumption) h
  rcases Nat.lt_or_ge p 745757 with h | h0
  · exact step 744559 745757 p (by assumption) h
  rcases Nat.lt_or_ge p 746969 with h | h0
  · exact step 745757 746969 p (by assumption) h
  rcases Nat.lt_or_ge p 748183 with h | h0
  · exact step 746969 748183 p (by assumption) h
  rcases Nat.lt_or_ge p 749401 with h | h0
  · exact step 748183 749401 p (by assumption) h
  rcases Nat.lt_or_ge p 750613 with h | h0
  · exact step 749401 750613 p (by assumption) h
  rcases Nat.lt_or_ge p 751823 with h | h0
  · exact step 750613 751823 p (by assumption) h
  rcases Nat.lt_or_ge p 753031 with h | h0
  · exact step 751823 753031 p (by assumption) h
  rcases Nat.lt_or_ge p 754249 with h | h0
  · exact step 753031 754249 p (by assumption) h
  rcases Nat.lt_or_ge p 755473 with h | h0
  · exact step 754249 755473 p (by assumption) h
  rcases Nat.lt_or_ge p 756689 with h | h0
  · exact step 755473 756689 p (by assumption) h
  rcases Nat.lt_or_ge p 757909 with h | h0
  · exact step 756689 757909 p (by assumption) h
  rcases Nat.lt_or_ge p 759131 with h | h0
  · exact step 757909 759131 p (by assumption) h
  rcases Nat.lt_or_ge p 760343 with h | h0
  · exact step 759131 760343 p (by assumption) h
  rcases Nat.lt_or_ge p 761567 with h | h0
  · exact step 760343 761567 p (by assumption) h
  rcases Nat.lt_or_ge p 762791 with h | h0
  · exact step 761567 762791 p (by assumption) h
  rcases Nat.lt_or_ge p 764021 with h | h0
  · exact step 762791 764021 p (by assumption) h
  rcases Nat.lt_or_ge p 765257 with h | h0
  · exact step 764021 765257 p (by assumption) h
  rcases Nat.lt_or_ge p 766487 with h | h0
  · exact step 765257 766487 p (by assumption) h
  rcases Nat.lt_or_ge p 767707 with h | h0
  · exact step 766487 767707 p (by assumption) h
  rcases Nat.lt_or_ge p 768941 with h | h0
  · exact step 767707 768941 p (by assumption) h
  rcases Nat.lt_or_ge p 770179 with h | h0
  · exact step 768941 770179 p (by assumption) h
  rcases Nat.lt_or_ge p 771403 with h | h0
  · exact step 770179 771403 p (by assumption) h
  rcases Nat.lt_or_ge p 772631 with h | h0
  · exact step 771403 772631 p (by assumption) h
  rcases Nat.lt_or_ge p 773869 with h | h0
  · exact step 772631 773869 p (by assumption) h
  rcases Nat.lt_or_ge p 775097 with h | h0
  · exact step 773869 775097 p (by assumption) h
  rcases Nat.lt_or_ge p 776327 with h | h0
  · exact step 775097 776327 p (by assumption) h
  rcases Nat.lt_or_ge p 777571 with h | h0
  · exact step 776327 777571 p (by assumption) h
  rcases Nat.lt_or_ge p 778793 with h | h0
  · exact step 777571 778793 p (by assumption) h
  rcases Nat.lt_or_ge p 780041 with h | h0
  · exact step 778793 780041 p (by assumption) h
  rcases Nat.lt_or_ge p 781283 with h | h0
  · exact step 780041 781283 p (by assumption) h
  rcases Nat.lt_or_ge p 782519 with h | h0
  · exact step 781283 782519 p (by assumption) h
  rcases Nat.lt_or_ge p 783767 with h | h0
  · exact step 782519 783767 p (by assumption) h
  rcases Nat.lt_or_ge p 785017 with h | h0
  · exact step 783767 785017 p (by assumption) h
  rcases Nat.lt_or_ge p 786251 with h | h0
  · exact step 785017 786251 p (by assumption) h
  rcases Nat.lt_or_ge p 787489 with h | h0
  · exact step 786251 787489 p (by assumption) h
  rcases Nat.lt_or_ge p 788719 with h | h0
  · exact step 787489 788719 p (by assumption) h
  rcases Nat.lt_or_ge p 789967 with h | h0
  · exact step 788719 789967 p (by assumption) h
  rcases Nat.lt_or_ge p 791209 with h | h0
  · exact step 789967 791209 p (by assumption) h
  rcases Nat.lt_or_ge p 792461 with h | h0
  · exact step 791209 792461 p (by assumption) h
  rcases Nat.lt_or_ge p 793717 with h | h0
  · exact step 792461 793717 p (by assumption) h
  rcases Nat.lt_or_ge p 794957 with h | h0
  · exact step 793717 794957 p (by assumption) h
  exact step 794957 796217 p (by assumption) h1

theorem C796217 : ∀ p, 796217 ≤ p → p < 926113 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 797473 with h | h0
  · exact step 796217 797473 p (by assumption) h
  rcases Nat.lt_or_ge p 798727 with h | h0
  · exact step 797473 798727 p (by assumption) h
  rcases Nat.lt_or_ge p 799979 with h | h0
  · exact step 798727 799979 p (by assumption) h
  rcases Nat.lt_or_ge p 801217 with h | h0
  · exact step 799979 801217 p (by assumption) h
  rcases Nat.lt_or_ge p 802471 with h | h0
  · exact step 801217 802471 p (by assumption) h
  rcases Nat.lt_or_ge p 803731 with h | h0
  · exact step 802471 803731 p (by assumption) h
  rcases Nat.lt_or_ge p 804997 with h | h0
  · exact step 803731 804997 p (by assumption) h
  rcases Nat.lt_or_ge p 806263 with h | h0
  · exact step 804997 806263 p (by assumption) h
  rcases Nat.lt_or_ge p 807523 with h | h0
  · exact step 806263 807523 p (by assumption) h
  rcases Nat.lt_or_ge p 808793 with h | h0
  · exact step 807523 808793 p (by assumption) h
  rcases Nat.lt_or_ge p 810059 with h | h0
  · exact step 808793 810059 p (by assumption) h
  rcases Nat.lt_or_ge p 811297 with h | h0
  · exact step 810059 811297 p (by assumption) h
  rcases Nat.lt_or_ge p 812527 with h | h0
  · exact step 811297 812527 p (by assumption) h
  rcases Nat.lt_or_ge p 813797 with h | h0
  · exact step 812527 813797 p (by assumption) h
  rcases Nat.lt_or_ge p 815063 with h | h0
  · exact step 813797 815063 p (by assumption) h
  rcases Nat.lt_or_ge p 816329 with h | h0
  · exact step 815063 816329 p (by assumption) h
  rcases Nat.lt_or_ge p 817603 with h | h0
  · exact step 816329 817603 p (by assumption) h
  rcases Nat.lt_or_ge p 818837 with h | h0
  · exact step 817603 818837 p (by assumption) h
  rcases Nat.lt_or_ge p 820109 with h | h0
  · exact step 818837 820109 p (by assumption) h
  rcases Nat.lt_or_ge p 821383 with h | h0
  · exact step 820109 821383 p (by assumption) h
  rcases Nat.lt_or_ge p 822631 with h | h0
  · exact step 821383 822631 p (by assumption) h
  rcases Nat.lt_or_ge p 823913 with h | h0
  · exact step 822631 823913 p (by assumption) h
  rcases Nat.lt_or_ge p 825193 with h | h0
  · exact step 823913 825193 p (by assumption) h
  rcases Nat.lt_or_ge p 826477 with h | h0
  · exact step 825193 826477 p (by assumption) h
  rcases Nat.lt_or_ge p 827741 with h | h0
  · exact step 826477 827741 p (by assumption) h
  rcases Nat.lt_or_ge p 829013 with h | h0
  · exact step 827741 829013 p (by assumption) h
  rcases Nat.lt_or_ge p 830293 with h | h0
  · exact step 829013 830293 p (by assumption) h
  rcases Nat.lt_or_ge p 831559 with h | h0
  · exact step 830293 831559 p (by assumption) h
  rcases Nat.lt_or_ge p 832841 with h | h0
  · exact step 831559 832841 p (by assumption) h
  rcases Nat.lt_or_ge p 834131 with h | h0
  · exact step 832841 834131 p (by assumption) h
  rcases Nat.lt_or_ge p 835421 with h | h0
  · exact step 834131 835421 p (by assumption) h
  rcases Nat.lt_or_ge p 836713 with h | h0
  · exact step 835421 836713 p (by assumption) h
  rcases Nat.lt_or_ge p 838003 with h | h0
  · exact step 836713 838003 p (by assumption) h
  rcases Nat.lt_or_ge p 839269 with h | h0
  · exact step 838003 839269 p (by assumption) h
  rcases Nat.lt_or_ge p 840557 with h | h0
  · exact step 839269 840557 p (by assumption) h
  rcases Nat.lt_or_ge p 841849 with h | h0
  · exact step 840557 841849 p (by assumption) h
  rcases Nat.lt_or_ge p 843137 with h | h0
  · exact step 841849 843137 p (by assumption) h
  rcases Nat.lt_or_ge p 844433 with h | h0
  · exact step 843137 844433 p (by assumption) h
  rcases Nat.lt_or_ge p 845729 with h | h0
  · exact step 844433 845729 p (by assumption) h
  rcases Nat.lt_or_ge p 847009 with h | h0
  · exact step 845729 847009 p (by assumption) h
  rcases Nat.lt_or_ge p 848297 with h | h0
  · exact step 847009 848297 p (by assumption) h
  rcases Nat.lt_or_ge p 849599 with h | h0
  · exact step 848297 849599 p (by assumption) h
  rcases Nat.lt_or_ge p 850897 with h | h0
  · exact step 849599 850897 p (by assumption) h
  rcases Nat.lt_or_ge p 852199 with h | h0
  · exact step 850897 852199 p (by assumption) h
  rcases Nat.lt_or_ge p 853493 with h | h0
  · exact step 852199 853493 p (by assumption) h
  rcases Nat.lt_or_ge p 854771 with h | h0
  · exact step 853493 854771 p (by assumption) h
  rcases Nat.lt_or_ge p 856073 with h | h0
  · exact step 854771 856073 p (by assumption) h
  rcases Nat.lt_or_ge p 857369 with h | h0
  · exact step 856073 857369 p (by assumption) h
  rcases Nat.lt_or_ge p 858673 with h | h0
  · exact step 857369 858673 p (by assumption) h
  rcases Nat.lt_or_ge p 859981 with h | h0
  · exact step 858673 859981 p (by assumption) h
  rcases Nat.lt_or_ge p 861239 with h | h0
  · exact step 859981 861239 p (by assumption) h
  rcases Nat.lt_or_ge p 862541 with h | h0
  · exact step 861239 862541 p (by assumption) h
  rcases Nat.lt_or_ge p 863851 with h | h0
  · exact step 862541 863851 p (by assumption) h
  rcases Nat.lt_or_ge p 865159 with h | h0
  · exact step 863851 865159 p (by assumption) h
  rcases Nat.lt_or_ge p 866471 with h | h0
  · exact step 865159 866471 p (by assumption) h
  rcases Nat.lt_or_ge p 867781 with h | h0
  · exact step 866471 867781 p (by assumption) h
  rcases Nat.lt_or_ge p 869081 with h | h0
  · exact step 867781 869081 p (by assumption) h
  rcases Nat.lt_or_ge p 870391 with h | h0
  · exact step 869081 870391 p (by assumption) h
  rcases Nat.lt_or_ge p 871687 with h | h0
  · exact step 870391 871687 p (by assumption) h
  rcases Nat.lt_or_ge p 872999 with h | h0
  · exact step 871687 872999 p (by assumption) h
  rcases Nat.lt_or_ge p 874303 with h | h0
  · exact step 872999 874303 p (by assumption) h
  rcases Nat.lt_or_ge p 875621 with h | h0
  · exact step 874303 875621 p (by assumption) h
  rcases Nat.lt_or_ge p 876929 with h | h0
  · exact step 875621 876929 p (by assumption) h
  rcases Nat.lt_or_ge p 878239 with h | h0
  · exact step 876929 878239 p (by assumption) h
  rcases Nat.lt_or_ge p 879553 with h | h0
  · exact step 878239 879553 p (by assumption) h
  rcases Nat.lt_or_ge p 880871 with h | h0
  · exact step 879553 880871 p (by assumption) h
  rcases Nat.lt_or_ge p 882187 with h | h0
  · exact step 880871 882187 p (by assumption) h
  rcases Nat.lt_or_ge p 883489 with h | h0
  · exact step 882187 883489 p (by assumption) h
  rcases Nat.lt_or_ge p 884813 with h | h0
  · exact step 883489 884813 p (by assumption) h
  rcases Nat.lt_or_ge p 886129 with h | h0
  · exact step 884813 886129 p (by assumption) h
  rcases Nat.lt_or_ge p 887459 with h | h0
  · exact step 886129 887459 p (by assumption) h
  rcases Nat.lt_or_ge p 888781 with h | h0
  · exact step 887459 888781 p (by assumption) h
  rcases Nat.lt_or_ge p 890111 with h | h0
  · exact step 888781 890111 p (by assumption) h
  rcases Nat.lt_or_ge p 891439 with h | h0
  · exact step 890111 891439 p (by assumption) h
  rcases Nat.lt_or_ge p 892763 with h | h0
  · exact step 891439 892763 p (by assumption) h
  rcases Nat.lt_or_ge p 894097 with h | h0
  · exact step 892763 894097 p (by assumption) h
  rcases Nat.lt_or_ge p 895423 with h | h0
  · exact step 894097 895423 p (by assumption) h
  rcases Nat.lt_or_ge p 896723 with h | h0
  · exact step 895423 896723 p (by assumption) h
  rcases Nat.lt_or_ge p 898033 with h | h0
  · exact step 896723 898033 p (by assumption) h
  rcases Nat.lt_or_ge p 899321 with h | h0
  · exact step 898033 899321 p (by assumption) h
  rcases Nat.lt_or_ge p 900659 with h | h0
  · exact step 899321 900659 p (by assumption) h
  rcases Nat.lt_or_ge p 901997 with h | h0
  · exact step 900659 901997 p (by assumption) h
  rcases Nat.lt_or_ge p 903337 with h | h0
  · exact step 901997 903337 p (by assumption) h
  rcases Nat.lt_or_ge p 904681 with h | h0
  · exact step 903337 904681 p (by assumption) h
  rcases Nat.lt_or_ge p 906023 with h | h0
  · exact step 904681 906023 p (by assumption) h
  rcases Nat.lt_or_ge p 907369 with h | h0
  · exact step 906023 907369 p (by assumption) h
  rcases Nat.lt_or_ge p 908711 with h | h0
  · exact step 907369 908711 p (by assumption) h
  rcases Nat.lt_or_ge p 910051 with h | h0
  · exact step 908711 910051 p (by assumption) h
  rcases Nat.lt_or_ge p 911371 with h | h0
  · exact step 910051 911371 p (by assumption) h
  rcases Nat.lt_or_ge p 912649 with h | h0
  · exact step 911371 912649 p (by assumption) h
  rcases Nat.lt_or_ge p 913999 with h | h0
  · exact step 912649 913999 p (by assumption) h
  rcases Nat.lt_or_ge p 915311 with h | h0
  · exact step 913999 915311 p (by assumption) h
  rcases Nat.lt_or_ge p 916651 with h | h0
  · exact step 915311 916651 p (by assumption) h
  rcases Nat.lt_or_ge p 917993 with h | h0
  · exact step 916651 917993 p (by assumption) h
  rcases Nat.lt_or_ge p 919337 with h | h0
  · exact step 917993 919337 p (by assumption) h
  rcases Nat.lt_or_ge p 920687 with h | h0
  · exact step 919337 920687 p (by assumption) h
  rcases Nat.lt_or_ge p 922043 with h | h0
  · exact step 920687 922043 p (by assumption) h
  rcases Nat.lt_or_ge p 923399 with h | h0
  · exact step 922043 923399 p (by assumption) h
  rcases Nat.lt_or_ge p 924757 with h | h0
  · exact step 923399 924757 p (by assumption) h
  exact step 924757 926113 p (by assumption) h1

theorem C926113 : ∀ p, 926113 ≤ p → p < 1000397 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 927439 with h | h0
  · exact step 926113 927439 p (by assumption) h
  rcases Nat.lt_or_ge p 928799 with h | h0
  · exact step 927439 928799 p (by assumption) h
  rcases Nat.lt_or_ge p 930157 with h | h0
  · exact step 928799 930157 p (by assumption) h
  rcases Nat.lt_or_ge p 931517 with h | h0
  · exact step 930157 931517 p (by assumption) h
  rcases Nat.lt_or_ge p 932879 with h | h0
  · exact step 931517 932879 p (by assumption) h
  rcases Nat.lt_or_ge p 934243 with h | h0
  · exact step 932879 934243 p (by assumption) h
  rcases Nat.lt_or_ge p 935603 with h | h0
  · exact step 934243 935603 p (by assumption) h
  rcases Nat.lt_or_ge p 936967 with h | h0
  · exact step 935603 936967 p (by assumption) h
  rcases Nat.lt_or_ge p 938323 with h | h0
  · exact step 936967 938323 p (by assumption) h
  rcases Nat.lt_or_ge p 939677 with h | h0
  · exact step 938323 939677 p (by assumption) h
  rcases Nat.lt_or_ge p 941041 with h | h0
  · exact step 939677 941041 p (by assumption) h
  rcases Nat.lt_or_ge p 942401 with h | h0
  · exact step 941041 942401 p (by assumption) h
  rcases Nat.lt_or_ge p 943769 with h | h0
  · exact step 942401 943769 p (by assumption) h
  rcases Nat.lt_or_ge p 945103 with h | h0
  · exact step 943769 945103 p (by assumption) h
  rcases Nat.lt_or_ge p 946469 with h | h0
  · exact step 945103 946469 p (by assumption) h
  rcases Nat.lt_or_ge p 947833 with h | h0
  · exact step 946469 947833 p (by assumption) h
  rcases Nat.lt_or_ge p 949171 with h | h0
  · exact step 947833 949171 p (by assumption) h
  rcases Nat.lt_or_ge p 950531 with h | h0
  · exact step 949171 950531 p (by assumption) h
  rcases Nat.lt_or_ge p 951893 with h | h0
  · exact step 950531 951893 p (by assumption) h
  rcases Nat.lt_or_ge p 953261 with h | h0
  · exact step 951893 953261 p (by assumption) h
  rcases Nat.lt_or_ge p 954641 with h | h0
  · exact step 953261 954641 p (by assumption) h
  rcases Nat.lt_or_ge p 956003 with h | h0
  · exact step 954641 956003 p (by assumption) h
  rcases Nat.lt_or_ge p 957361 with h | h0
  · exact step 956003 957361 p (by assumption) h
  rcases Nat.lt_or_ge p 958739 with h | h0
  · exact step 957361 958739 p (by assumption) h
  rcases Nat.lt_or_ge p 960121 with h | h0
  · exact step 958739 960121 p (by assumption) h
  rcases Nat.lt_or_ge p 961487 with h | h0
  · exact step 960121 961487 p (by assumption) h
  rcases Nat.lt_or_ge p 962869 with h | h0
  · exact step 961487 962869 p (by assumption) h
  rcases Nat.lt_or_ge p 964253 with h | h0
  · exact step 962869 964253 p (by assumption) h
  rcases Nat.lt_or_ge p 965639 with h | h0
  · exact step 964253 965639 p (by assumption) h
  rcases Nat.lt_or_ge p 967019 with h | h0
  · exact step 965639 967019 p (by assumption) h
  rcases Nat.lt_or_ge p 968389 with h | h0
  · exact step 967019 968389 p (by assumption) h
  rcases Nat.lt_or_ge p 969767 with h | h0
  · exact step 968389 969767 p (by assumption) h
  rcases Nat.lt_or_ge p 971153 with h | h0
  · exact step 969767 971153 p (by assumption) h
  rcases Nat.lt_or_ge p 972533 with h | h0
  · exact step 971153 972533 p (by assumption) h
  rcases Nat.lt_or_ge p 973919 with h | h0
  · exact step 972533 973919 p (by assumption) h
  rcases Nat.lt_or_ge p 975313 with h | h0
  · exact step 973919 975313 p (by assumption) h
  rcases Nat.lt_or_ge p 976709 with h | h0
  · exact step 975313 976709 p (by assumption) h
  rcases Nat.lt_or_ge p 978091 with h | h0
  · exact step 976709 978091 p (by assumption) h
  rcases Nat.lt_or_ge p 979481 with h | h0
  · exact step 978091 979481 p (by assumption) h
  rcases Nat.lt_or_ge p 980851 with h | h0
  · exact step 979481 980851 p (by assumption) h
  rcases Nat.lt_or_ge p 982231 with h | h0
  · exact step 980851 982231 p (by assumption) h
  rcases Nat.lt_or_ge p 983617 with h | h0
  · exact step 982231 983617 p (by assumption) h
  rcases Nat.lt_or_ge p 985013 with h | h0
  · exact step 983617 985013 p (by assumption) h
  rcases Nat.lt_or_ge p 986411 with h | h0
  · exact step 985013 986411 p (by assumption) h
  rcases Nat.lt_or_ge p 987809 with h | h0
  · exact step 986411 987809 p (by assumption) h
  rcases Nat.lt_or_ge p 989173 with h | h0
  · exact step 987809 989173 p (by assumption) h
  rcases Nat.lt_or_ge p 990559 with h | h0
  · exact step 989173 990559 p (by assumption) h
  rcases Nat.lt_or_ge p 991961 with h | h0
  · exact step 990559 991961 p (by assumption) h
  rcases Nat.lt_or_ge p 993367 with h | h0
  · exact step 991961 993367 p (by assumption) h
  rcases Nat.lt_or_ge p 994769 with h | h0
  · exact step 993367 994769 p (by assumption) h
  rcases Nat.lt_or_ge p 996173 with h | h0
  · exact step 994769 996173 p (by assumption) h
  rcases Nat.lt_or_ge p 997583 with h | h0
  · exact step 996173 997583 p (by assumption) h
  rcases Nat.lt_or_ge p 998989 with h | h0
  · exact step 997583 998989 p (by assumption) h
  exact step 998989 1000397 p (by assumption) h1

theorem all : ∀ p, 11 ≤ p → p < 1000397 → Good p := by
  intro p h0 h1
  rcases Nat.lt_or_ge p 3947 with h | h0
  · exact C11 p (by assumption) h
  rcases Nat.lt_or_ge p 16673 with h | h0
  · exact C3947 p (by assumption) h
  rcases Nat.lt_or_ge p 38767 with h | h0
  · exact C16673 p (by assumption) h
  rcases Nat.lt_or_ge p 70393 with h | h0
  · exact C38767 p (by assumption) h
  rcases Nat.lt_or_ge p 111871 with h | h0
  · exact C70393 p (by assumption) h
  rcases Nat.lt_or_ge p 163027 with h | h0
  · exact C111871 p (by assumption) h
  rcases Nat.lt_or_ge p 223969 with h | h0
  · exact C163027 p (by assumption) h
  rcases Nat.lt_or_ge p 294869 with h | h0
  · exact C223969 p (by assumption) h
  rcases Nat.lt_or_ge p 375391 with h | h0
  · exact C294869 p (by assumption) h
  rcases Nat.lt_or_ge p 465611 with h | h0
  · exact C375391 p (by assumption) h
  rcases Nat.lt_or_ge p 566173 with h | h0
  · exact C465611 p (by assumption) h
  rcases Nat.lt_or_ge p 676219 with h | h0
  · exact C566173 p (by assumption) h
  rcases Nat.lt_or_ge p 796217 with h | h0
  · exact C676219 p (by assumption) h
  rcases Nat.lt_or_ge p 926113 with h | h0
  · exact C796217 p (by assumption) h
  exact C926113 p (by assumption) h1

end OMA.Sol_oeis_a228098_R1_H2

open OMA.Sol_oeis_a228098_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a228098_R1.H2 := by
  intro k h1 h2
  obtain ⟨r, hr, hpr, hsq⟩ := all (Nat.nth Nat.Prime k) h1 (lt_trans h2 (by norm_num))
  have hmono : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self k)
  have hle : Nat.nth Nat.Prime (k + 1) ≤ r := by
    by_contra hc
    have := Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) (lt_of_not_ge hc) hr
    omega
  have : (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 ≤ (r - Nat.nth Nat.Prime k) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega
