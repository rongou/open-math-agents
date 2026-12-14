import OMAReductions.R_oeis_a230252_R1
import Mathlib

/-
  Every n with 890 < n ≤ 1040 is x + y with 2x + 1, x^2 + x + 1 and y^2 + y + 1 prime.
  The leftover is every n > 1040.
-/

namespace OMA.R_oeis_a230252_R1_H2_R1

private theorem exists_891 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 891 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 890, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 892 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 890, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 893 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 890, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 894 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨69, 825, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 895 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 894, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 896 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 894, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 897 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 894, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 898 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 899 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 900 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 901 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 902 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 903 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 904 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 905 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 906 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨105, 801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 907 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 908 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 894, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 909 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨15, 894, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 910 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨20, 890, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 911 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 912 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 913 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 914 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 915 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨21, 894, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 916 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 915, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 917 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 915, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 918 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 915, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 919 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 918, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 920 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 918, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 921 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 920, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 922 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 920, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 923 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 920, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 924 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 918, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 925 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 920, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 926 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 920, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 927 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨33, 894, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 928 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 929 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 930 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 931 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨20, 911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 932 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 933 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 934 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 920, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 935 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 936 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨21, 915, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 937 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨119, 818, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 938 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨20, 918, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 939 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨21, 918, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 940 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨20, 920, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 941 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 942 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨15, 927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 943 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨131, 812, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 944 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨33, 911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 945 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨90, 855, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 946 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨89, 857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 947 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨20, 927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 948 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨21, 927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 949 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨50, 899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 950 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨75, 875, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 951 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 952 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 953 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 954 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨90, 864, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 955 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 956 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 957 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨111, 846, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 958 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 959 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨41, 918, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 960 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 961 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 960, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 962 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 960, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 963 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 960, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 964 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 965 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 960, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 966 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 960, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 967 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 968 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 960, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 969 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨54, 915, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 970 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 971 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 972 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 973 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 974 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 975 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 974, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 976 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 974, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 977 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 974, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 978 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨153, 825, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 979 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 974, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 980 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 974, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 981 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨21, 960, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 982 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 983 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 984 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 985 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨173, 812, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 986 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 987 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 988 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 989 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 990 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 991 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 990, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 992 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 990, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 993 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 992, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 994 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 995 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 996 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 997 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 992, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 998 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 999 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1000 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 992, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1001 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1002 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1003 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1002, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1004 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1002, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1005 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1002, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1006 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1007 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1002, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1008 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1009 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1010 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1011 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨21, 990, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1012 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1013 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1014 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1015 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 1007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1016 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1017 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1016, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1018 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1016, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1019 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1016, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1020 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨33, 987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1021 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1022 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1023 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1024 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1025 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1026 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1027 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1028 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1029 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨69, 960, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1030 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨1, 1029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1031 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨2, 1029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1032 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨3, 1029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1033 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨41, 992, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1034 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨5, 1029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1035 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨6, 1029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1036 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨14, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1037 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨8, 1029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1038 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨69, 969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1039 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨89, 950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1040 ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime :=
  ⟨20, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_891_910 (n : ℕ) (hlo : 891 ≤ n) (hhi : n ≤ 910) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
  interval_cases n
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900
  · exact exists_901
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906
  · exact exists_907
  · exact exists_908
  · exact exists_909
  · exact exists_910
private theorem exists_block_911_930 (n : ℕ) (hlo : 911 ≤ n) (hhi : n ≤ 930) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
  interval_cases n
  · exact exists_911
  · exact exists_912
  · exact exists_913
  · exact exists_914
  · exact exists_915
  · exact exists_916
  · exact exists_917
  · exact exists_918
  · exact exists_919
  · exact exists_920
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
  · exact exists_926
  · exact exists_927
  · exact exists_928
  · exact exists_929
  · exact exists_930
private theorem exists_block_931_950 (n : ℕ) (hlo : 931 ≤ n) (hhi : n ≤ 950) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
  interval_cases n
  · exact exists_931
  · exact exists_932
  · exact exists_933
  · exact exists_934
  · exact exists_935
  · exact exists_936
  · exact exists_937
  · exact exists_938
  · exact exists_939
  · exact exists_940
  · exact exists_941
  · exact exists_942
  · exact exists_943
  · exact exists_944
  · exact exists_945
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
private theorem exists_block_951_970 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 970) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
  interval_cases n
  · exact exists_951
  · exact exists_952
  · exact exists_953
  · exact exists_954
  · exact exists_955
  · exact exists_956
  · exact exists_957
  · exact exists_958
  · exact exists_959
  · exact exists_960
  · exact exists_961
  · exact exists_962
  · exact exists_963
  · exact exists_964
  · exact exists_965
  · exact exists_966
  · exact exists_967
  · exact exists_968
  · exact exists_969
  · exact exists_970
private theorem exists_block_971_990 (n : ℕ) (hlo : 971 ≤ n) (hhi : n ≤ 990) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
  interval_cases n
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
  · exact exists_976
  · exact exists_977
  · exact exists_978
  · exact exists_979
  · exact exists_980
  · exact exists_981
  · exact exists_982
  · exact exists_983
  · exact exists_984
  · exact exists_985
  · exact exists_986
  · exact exists_987
  · exact exists_988
  · exact exists_989
  · exact exists_990
private theorem exists_block_991_1010 (n : ℕ) (hlo : 991 ≤ n) (hhi : n ≤ 1010) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
  interval_cases n
  · exact exists_991
  · exact exists_992
  · exact exists_993
  · exact exists_994
  · exact exists_995
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000
  · exact exists_1001
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
private theorem exists_block_1011_1030 (n : ℕ) (hlo : 1011 ≤ n) (hhi : n ≤ 1030) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
  interval_cases n
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
private theorem exists_block_1031_1040 (n : ℕ) (hlo : 1031 ≤ n) (hhi : n ≤ 1040) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
  interval_cases n
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040

private theorem exists_of_range (n : ℕ) (hn : 890 < n) (hN : n ≤ 1040) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime := by
  rcases Nat.lt_or_ge n 911 with h911 | h911
  · exact exists_block_891_910 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h911)
  rcases Nat.lt_or_ge n 931 with h931 | h931
  · exact exists_block_911_930 n h911 (Nat.lt_succ_iff.mp h931)
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact exists_block_931_950 n h931 (Nat.lt_succ_iff.mp h951)
  rcases Nat.lt_or_ge n 971 with h971 | h971
  · exact exists_block_951_970 n h951 (Nat.lt_succ_iff.mp h971)
  rcases Nat.lt_or_ge n 991 with h991 | h991
  · exact exists_block_971_990 n h971 (Nat.lt_succ_iff.mp h991)
  rcases Nat.lt_or_ge n 1011 with h1011 | h1011
  · exact exists_block_991_1010 n h991 (Nat.lt_succ_iff.mp h1011)
  rcases Nat.lt_or_ge n 1031 with h1031 | h1031
  · exact exists_block_1011_1030 n h1011 (Nat.lt_succ_iff.mp h1031)
  exact exists_block_1031_1040 n h1031 hN

def H1 : Prop :=
  ∀ n : ℕ, 890 < n → n ≤ 1040 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1040 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a230252_R1.H2 := by
  intro h1 h2 n h1n hl
  rcases Nat.lt_or_ge 1040 n with h | h
  · exact h2 n h h1n
  · exact h1 n hl h

end OMA.R_oeis_a230252_R1_H2_R1
