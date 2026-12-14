import OMAReductions.R_oeis_a240233_R1_H2_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 3150 has a prime p with p + 6n and p + 12n prime.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a240233_R1_H2_R1_H2_R1

private theorem exists_3001 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3001) ∧ Nat.Prime (p + 12 * 3001) :=
  ⟨71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3002 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3002) ∧ Nat.Prime (p + 12 * 3002) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3003 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3003) ∧ Nat.Prime (p + 12 * 3003) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3004 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3004) ∧ Nat.Prime (p + 12 * 3004) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3005 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3005) ∧ Nat.Prime (p + 12 * 3005) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3006 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3006) ∧ Nat.Prime (p + 12 * 3006) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3007 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3007) ∧ Nat.Prime (p + 12 * 3007) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3008 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3008) ∧ Nat.Prime (p + 12 * 3008) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3009 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3009) ∧ Nat.Prime (p + 12 * 3009) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3010 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3010) ∧ Nat.Prime (p + 12 * 3010) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3011 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3011) ∧ Nat.Prime (p + 12 * 3011) :=
  ⟨167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3012 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3012) ∧ Nat.Prime (p + 12 * 3012) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3013 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3013) ∧ Nat.Prime (p + 12 * 3013) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3014 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3014) ∧ Nat.Prime (p + 12 * 3014) :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3015 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3015) ∧ Nat.Prime (p + 12 * 3015) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3016 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3016) ∧ Nat.Prime (p + 12 * 3016) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3017 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3017) ∧ Nat.Prime (p + 12 * 3017) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3018 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3018) ∧ Nat.Prime (p + 12 * 3018) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3019 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3019) ∧ Nat.Prime (p + 12 * 3019) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3020 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3020) ∧ Nat.Prime (p + 12 * 3020) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3021 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3021) ∧ Nat.Prime (p + 12 * 3021) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3022 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3022) ∧ Nat.Prime (p + 12 * 3022) :=
  ⟨79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3023 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3023) ∧ Nat.Prime (p + 12 * 3023) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3024 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3024) ∧ Nat.Prime (p + 12 * 3024) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3025 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3025) ∧ Nat.Prime (p + 12 * 3025) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3026 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3026) ∧ Nat.Prime (p + 12 * 3026) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3027 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3027) ∧ Nat.Prime (p + 12 * 3027) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3028 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3028) ∧ Nat.Prime (p + 12 * 3028) :=
  ⟨271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3029 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3029) ∧ Nat.Prime (p + 12 * 3029) :=
  ⟨179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3030 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3030) ∧ Nat.Prime (p + 12 * 3030) :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3031 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3031) ∧ Nat.Prime (p + 12 * 3031) :=
  ⟨101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3032 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3032) ∧ Nat.Prime (p + 12 * 3032) :=
  ⟨109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3033 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3033) ∧ Nat.Prime (p + 12 * 3033) :=
  ⟨71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3034 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3034) ∧ Nat.Prime (p + 12 * 3034) :=
  ⟨163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3035 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3035) ∧ Nat.Prime (p + 12 * 3035) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3036 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3036) ∧ Nat.Prime (p + 12 * 3036) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3037 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3037) ∧ Nat.Prime (p + 12 * 3037) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3038 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3038) ∧ Nat.Prime (p + 12 * 3038) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3039 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3039) ∧ Nat.Prime (p + 12 * 3039) :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3040 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3040) ∧ Nat.Prime (p + 12 * 3040) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3041 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3041) ∧ Nat.Prime (p + 12 * 3041) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3042 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3042) ∧ Nat.Prime (p + 12 * 3042) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3043 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3043) ∧ Nat.Prime (p + 12 * 3043) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3044 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3044) ∧ Nat.Prime (p + 12 * 3044) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3045 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3045) ∧ Nat.Prime (p + 12 * 3045) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3046 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3046) ∧ Nat.Prime (p + 12 * 3046) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3047 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3047) ∧ Nat.Prime (p + 12 * 3047) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3048 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3048) ∧ Nat.Prime (p + 12 * 3048) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3049 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3049) ∧ Nat.Prime (p + 12 * 3049) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3050 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3050) ∧ Nat.Prime (p + 12 * 3050) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3051 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3051) ∧ Nat.Prime (p + 12 * 3051) :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3052 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3052) ∧ Nat.Prime (p + 12 * 3052) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3053 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3053) ∧ Nat.Prime (p + 12 * 3053) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3054 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3054) ∧ Nat.Prime (p + 12 * 3054) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3055 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3055) ∧ Nat.Prime (p + 12 * 3055) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3056 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3056) ∧ Nat.Prime (p + 12 * 3056) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3057 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3057) ∧ Nat.Prime (p + 12 * 3057) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3058 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3058) ∧ Nat.Prime (p + 12 * 3058) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3059 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3059) ∧ Nat.Prime (p + 12 * 3059) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3060 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3060) ∧ Nat.Prime (p + 12 * 3060) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3061 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3061) ∧ Nat.Prime (p + 12 * 3061) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3062 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3062) ∧ Nat.Prime (p + 12 * 3062) :=
  ⟨89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3063 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3063) ∧ Nat.Prime (p + 12 * 3063) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3064 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3064) ∧ Nat.Prime (p + 12 * 3064) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3065 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3065) ∧ Nat.Prime (p + 12 * 3065) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3066 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3066) ∧ Nat.Prime (p + 12 * 3066) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3067 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3067) ∧ Nat.Prime (p + 12 * 3067) :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3068 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3068) ∧ Nat.Prime (p + 12 * 3068) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3069 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3069) ∧ Nat.Prime (p + 12 * 3069) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3070 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3070) ∧ Nat.Prime (p + 12 * 3070) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3071 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3071) ∧ Nat.Prime (p + 12 * 3071) :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3072 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3072) ∧ Nat.Prime (p + 12 * 3072) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3073 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3073) ∧ Nat.Prime (p + 12 * 3073) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3074 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3074) ∧ Nat.Prime (p + 12 * 3074) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3075 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3075) ∧ Nat.Prime (p + 12 * 3075) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3076 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3076) ∧ Nat.Prime (p + 12 * 3076) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3077 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3077) ∧ Nat.Prime (p + 12 * 3077) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3078 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3078) ∧ Nat.Prime (p + 12 * 3078) :=
  ⟨223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3079 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3079) ∧ Nat.Prime (p + 12 * 3079) :=
  ⟨109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3080 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3080) ∧ Nat.Prime (p + 12 * 3080) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3081 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3081) ∧ Nat.Prime (p + 12 * 3081) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3082 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3082) ∧ Nat.Prime (p + 12 * 3082) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3083 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3083) ∧ Nat.Prime (p + 12 * 3083) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3084 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3084) ∧ Nat.Prime (p + 12 * 3084) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3085 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3085) ∧ Nat.Prime (p + 12 * 3085) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3086 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3086) ∧ Nat.Prime (p + 12 * 3086) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3087 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3087) ∧ Nat.Prime (p + 12 * 3087) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3088 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3088) ∧ Nat.Prime (p + 12 * 3088) :=
  ⟨523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3089 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3089) ∧ Nat.Prime (p + 12 * 3089) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3090 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3090) ∧ Nat.Prime (p + 12 * 3090) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3091 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3091) ∧ Nat.Prime (p + 12 * 3091) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3092 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3092) ∧ Nat.Prime (p + 12 * 3092) :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3093 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3093) ∧ Nat.Prime (p + 12 * 3093) :=
  ⟨191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3094 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3094) ∧ Nat.Prime (p + 12 * 3094) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3095 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3095) ∧ Nat.Prime (p + 12 * 3095) :=
  ⟨173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3096 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3096) ∧ Nat.Prime (p + 12 * 3096) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3097 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3097) ∧ Nat.Prime (p + 12 * 3097) :=
  ⟨79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3098 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3098) ∧ Nat.Prime (p + 12 * 3098) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3099 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3099) ∧ Nat.Prime (p + 12 * 3099) :=
  ⟨149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3100 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3100) ∧ Nat.Prime (p + 12 * 3100) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3101 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3101) ∧ Nat.Prime (p + 12 * 3101) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3102 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3102) ∧ Nat.Prime (p + 12 * 3102) :=
  ⟨89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3103 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3103) ∧ Nat.Prime (p + 12 * 3103) :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3104 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3104) ∧ Nat.Prime (p + 12 * 3104) :=
  ⟨89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3105 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3105) ∧ Nat.Prime (p + 12 * 3105) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3106 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3106) ∧ Nat.Prime (p + 12 * 3106) :=
  ⟨107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3107 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3107) ∧ Nat.Prime (p + 12 * 3107) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3108 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3108) ∧ Nat.Prime (p + 12 * 3108) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3109 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3109) ∧ Nat.Prime (p + 12 * 3109) :=
  ⟨89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3110 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3110) ∧ Nat.Prime (p + 12 * 3110) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3111 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3111) ∧ Nat.Prime (p + 12 * 3111) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3112 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3112) ∧ Nat.Prime (p + 12 * 3112) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3113 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3113) ∧ Nat.Prime (p + 12 * 3113) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3114 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3114) ∧ Nat.Prime (p + 12 * 3114) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3115 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3115) ∧ Nat.Prime (p + 12 * 3115) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3116 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3116) ∧ Nat.Prime (p + 12 * 3116) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3117 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3117) ∧ Nat.Prime (p + 12 * 3117) :=
  ⟨157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3118 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3118) ∧ Nat.Prime (p + 12 * 3118) :=
  ⟨131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3119 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3119) ∧ Nat.Prime (p + 12 * 3119) :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3120 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3120) ∧ Nat.Prime (p + 12 * 3120) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3121 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3121) ∧ Nat.Prime (p + 12 * 3121) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3122 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3122) ∧ Nat.Prime (p + 12 * 3122) :=
  ⟨107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3123 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3123) ∧ Nat.Prime (p + 12 * 3123) :=
  ⟨131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3124 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3124) ∧ Nat.Prime (p + 12 * 3124) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3125 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3125) ∧ Nat.Prime (p + 12 * 3125) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3126 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3126) ∧ Nat.Prime (p + 12 * 3126) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3127 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3127) ∧ Nat.Prime (p + 12 * 3127) :=
  ⟨307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3128 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3128) ∧ Nat.Prime (p + 12 * 3128) :=
  ⟨71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3129 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3129) ∧ Nat.Prime (p + 12 * 3129) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3130 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3130) ∧ Nat.Prime (p + 12 * 3130) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3131 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3131) ∧ Nat.Prime (p + 12 * 3131) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3132 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3132) ∧ Nat.Prime (p + 12 * 3132) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3133 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3133) ∧ Nat.Prime (p + 12 * 3133) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3134 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3134) ∧ Nat.Prime (p + 12 * 3134) :=
  ⟨109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3135 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3135) ∧ Nat.Prime (p + 12 * 3135) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3136 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3136) ∧ Nat.Prime (p + 12 * 3136) :=
  ⟨257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3137 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3137) ∧ Nat.Prime (p + 12 * 3137) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3138 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3138) ∧ Nat.Prime (p + 12 * 3138) :=
  ⟨223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3139 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3139) ∧ Nat.Prime (p + 12 * 3139) :=
  ⟨79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3140 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3140) ∧ Nat.Prime (p + 12 * 3140) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3141 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3141) ∧ Nat.Prime (p + 12 * 3141) :=
  ⟨421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3142 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3142) ∧ Nat.Prime (p + 12 * 3142) :=
  ⟨107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3143 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3143) ∧ Nat.Prime (p + 12 * 3143) :=
  ⟨173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3144 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3144) ∧ Nat.Prime (p + 12 * 3144) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3145 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3145) ∧ Nat.Prime (p + 12 * 3145) :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3146 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3146) ∧ Nat.Prime (p + 12 * 3146) :=
  ⟨137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3147 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3147) ∧ Nat.Prime (p + 12 * 3147) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3148 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3148) ∧ Nat.Prime (p + 12 * 3148) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3149 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3149) ∧ Nat.Prime (p + 12 * 3149) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3150 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3150) ∧ Nat.Prime (p + 12 * 3150) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3001
  · exact exists_3002
  · exact exists_3003
  · exact exists_3004
  · exact exists_3005
  · exact exists_3006
  · exact exists_3007
  · exact exists_3008
  · exact exists_3009
  · exact exists_3010
  · exact exists_3011
  · exact exists_3012
  · exact exists_3013
  · exact exists_3014
  · exact exists_3015
  · exact exists_3016
  · exact exists_3017
  · exact exists_3018
  · exact exists_3019
  · exact exists_3020
private theorem exists_block_3021_3040 (n : ℕ) (hlo : 3021 ≤ n) (hhi : n ≤ 3040) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3021
  · exact exists_3022
  · exact exists_3023
  · exact exists_3024
  · exact exists_3025
  · exact exists_3026
  · exact exists_3027
  · exact exists_3028
  · exact exists_3029
  · exact exists_3030
  · exact exists_3031
  · exact exists_3032
  · exact exists_3033
  · exact exists_3034
  · exact exists_3035
  · exact exists_3036
  · exact exists_3037
  · exact exists_3038
  · exact exists_3039
  · exact exists_3040
private theorem exists_block_3041_3060 (n : ℕ) (hlo : 3041 ≤ n) (hhi : n ≤ 3060) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3041
  · exact exists_3042
  · exact exists_3043
  · exact exists_3044
  · exact exists_3045
  · exact exists_3046
  · exact exists_3047
  · exact exists_3048
  · exact exists_3049
  · exact exists_3050
  · exact exists_3051
  · exact exists_3052
  · exact exists_3053
  · exact exists_3054
  · exact exists_3055
  · exact exists_3056
  · exact exists_3057
  · exact exists_3058
  · exact exists_3059
  · exact exists_3060
private theorem exists_block_3061_3080 (n : ℕ) (hlo : 3061 ≤ n) (hhi : n ≤ 3080) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3061
  · exact exists_3062
  · exact exists_3063
  · exact exists_3064
  · exact exists_3065
  · exact exists_3066
  · exact exists_3067
  · exact exists_3068
  · exact exists_3069
  · exact exists_3070
  · exact exists_3071
  · exact exists_3072
  · exact exists_3073
  · exact exists_3074
  · exact exists_3075
  · exact exists_3076
  · exact exists_3077
  · exact exists_3078
  · exact exists_3079
  · exact exists_3080
private theorem exists_block_3081_3100 (n : ℕ) (hlo : 3081 ≤ n) (hhi : n ≤ 3100) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3081
  · exact exists_3082
  · exact exists_3083
  · exact exists_3084
  · exact exists_3085
  · exact exists_3086
  · exact exists_3087
  · exact exists_3088
  · exact exists_3089
  · exact exists_3090
  · exact exists_3091
  · exact exists_3092
  · exact exists_3093
  · exact exists_3094
  · exact exists_3095
  · exact exists_3096
  · exact exists_3097
  · exact exists_3098
  · exact exists_3099
  · exact exists_3100
private theorem exists_block_3101_3120 (n : ℕ) (hlo : 3101 ≤ n) (hhi : n ≤ 3120) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3101
  · exact exists_3102
  · exact exists_3103
  · exact exists_3104
  · exact exists_3105
  · exact exists_3106
  · exact exists_3107
  · exact exists_3108
  · exact exists_3109
  · exact exists_3110
  · exact exists_3111
  · exact exists_3112
  · exact exists_3113
  · exact exists_3114
  · exact exists_3115
  · exact exists_3116
  · exact exists_3117
  · exact exists_3118
  · exact exists_3119
  · exact exists_3120
private theorem exists_block_3121_3140 (n : ℕ) (hlo : 3121 ≤ n) (hhi : n ≤ 3140) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3121
  · exact exists_3122
  · exact exists_3123
  · exact exists_3124
  · exact exists_3125
  · exact exists_3126
  · exact exists_3127
  · exact exists_3128
  · exact exists_3129
  · exact exists_3130
  · exact exists_3131
  · exact exists_3132
  · exact exists_3133
  · exact exists_3134
  · exact exists_3135
  · exact exists_3136
  · exact exists_3137
  · exact exists_3138
  · exact exists_3139
  · exact exists_3140
private theorem exists_block_3141_3150 (n : ℕ) (hlo : 3141 ≤ n) (hhi : n ≤ 3150) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3141
  · exact exists_3142
  · exact exists_3143
  · exact exists_3144
  · exact exists_3145
  · exact exists_3146
  · exact exists_3147
  · exact exists_3148
  · exact exists_3149
  · exact exists_3150

private theorem exists_of_range (n : ℕ) (hn : 3000 < n) (hN : n ≤ 3150) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  rcases Nat.lt_or_ge n 3021 with h3021 | h3021
  · exact exists_block_3001_3020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h3021)
  rcases Nat.lt_or_ge n 3041 with h3041 | h3041
  · exact exists_block_3021_3040 n h3021 (Nat.lt_succ_iff.mp h3041)
  rcases Nat.lt_or_ge n 3061 with h3061 | h3061
  · exact exists_block_3041_3060 n h3041 (Nat.lt_succ_iff.mp h3061)
  rcases Nat.lt_or_ge n 3081 with h3081 | h3081
  · exact exists_block_3061_3080 n h3061 (Nat.lt_succ_iff.mp h3081)
  rcases Nat.lt_or_ge n 3101 with h3101 | h3101
  · exact exists_block_3081_3100 n h3081 (Nat.lt_succ_iff.mp h3101)
  rcases Nat.lt_or_ge n 3121 with h3121 | h3121
  · exact exists_block_3101_3120 n h3101 (Nat.lt_succ_iff.mp h3121)
  rcases Nat.lt_or_ge n 3141 with h3141 | h3141
  · exact exists_block_3121_3140 n h3121 (Nat.lt_succ_iff.mp h3141)
  exact exists_block_3141_3150 n h3141 hN

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → 0 < n → 1000 < n → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a240233_R1_H2_R1.H2 := by
  intro h1 h2 n h0 h1k hl
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h h0 h1k
  · exact h1 n hl h

end OMA.R_oeis_a240233_R1_H2_R1_H2_R1
