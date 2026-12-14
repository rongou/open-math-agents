import OMAReductions.R_oeis_a354846_R1

open Finset OMA.S_oeis_a354846

private def HasPrimeRemainder (k : ℕ) : Prop :=
  ∃ t ∈ (Ico 1 k).filter (fun t => Nat.Coprime t k), (totativeSum k - t).Prime

private theorem verifiedWitness (k t total : ℕ)
    (ht : t ∈ (Ico 1 k).filter (fun t => Nat.Coprime t k))
    (hsum : totativeSum k = total) (hprime : (total - t).Prime) : HasPrimeRemainder k := by
  exact ⟨t, ht, by rwa [hsum]⟩

private def CoversComposites (lo hi : ℕ) : Prop :=
  ∀ k : ℕ, lo ≤ k → k ≤ hi → ¬ k.Prime → HasPrimeRemainder k

private theorem joinBlocks {lo mid hi : ℕ}
    (left : CoversComposites lo mid) (right : CoversComposites (mid + 1) hi) :
    CoversComposites lo hi := by
  intro k hlo hhi hprime
  by_cases h : k ≤ mid
  · exact left k hlo h hprime
  · exact right k (by omega) hhi hprime

/- Each composite row records the removed totative and the totative sum.
Lean computes the sum and checks the resulting prime for that input. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block0 : CoversComposites 2 21 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact (hprime (by norm_num1)).elim
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 4 1 4 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 6 1 6 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 8 3 16 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 9 4 27 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 10 1 20 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 12 1 24 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 14 1 42 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 15 1 60 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 16 3 64 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 18 1 54 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 20 1 80 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 21 13 126 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block20 : CoversComposites 22 41 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 22 1 110 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 24 7 96 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 25 9 250 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 26 5 156 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 27 2 243 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 28 1 168 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 30 7 120 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 32 5 256 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 33 13 330 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 34 1 272 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 35 1 420 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 36 5 216 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 38 5 342 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 39 1 468 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 40 3 320 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block40 : CoversComposites 42 61 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 42 1 252 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 44 1 440 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 45 17 540 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 46 3 506 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 48 1 384 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 49 8 1029 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 50 1 500 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 51 5 816 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 52 5 624 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 54 7 486 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 55 3 1100 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 56 11 672 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 57 5 1026 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 58 1 812 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 60 1 480 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block60 : CoversComposites 62 81 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 62 1 930 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 63 5 1134 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 64 3 1024 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 65 1 1560 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 66 1 660 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 68 1 1088 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 69 7 1518 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 70 1 840 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 72 1 864 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 74 5 1332 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 75 1 1500 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 76 1 1368 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 77 1 2310 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 78 7 936 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 80 1 1280 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 81 8 2187 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block80 : CoversComposites 82 101 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 82 3 1640 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 84 11 1008 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 85 1 2720 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 86 5 1806 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 87 13 2436 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 88 1 1760 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 90 11 1080 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 91 5 3276 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 92 7 2024 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 93 1 2790 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 94 1 2162 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 95 7 3420 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 96 5 1536 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 98 5 2058 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 99 1 2970 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 100 1 2000 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block100 : CoversComposites 102 121 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 102 5 1632 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 104 19 2496 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 105 17 2520 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 106 3 2756 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 108 11 1944 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 110 21 2200 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 111 7 3996 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 112 1 2688 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 114 13 2052 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 115 1 5060 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 116 19 3248 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 117 1 4212 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 118 9 3422 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 119 1 5712 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 120 7 1920 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 121 2 6655 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block120 : CoversComposites 122 141 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 122 1 3660 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 123 1 4920 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 124 1 3720 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 125 3 6250 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 126 1 2268 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 128 3 4096 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 129 1 5418 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 130 1 3120 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 132 7 2640 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 133 5 7182 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 134 1 4422 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 135 29 4860 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 136 3 4352 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 138 13 3036 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 140 1 3360 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 141 5 6486 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block140 : CoversComposites 142 161 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 142 1 4970 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 143 7 8580 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 144 7 3456 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 145 3 8120 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 146 19 5256 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 147 1 6174 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 148 5 5328 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 150 1 3000 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 152 1 5472 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 153 11 7344 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 154 17 4620 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 155 7 9300 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 156 5 3744 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 158 11 6162 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 159 5 8268 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 160 1 5120 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 161 13 10626 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block160 : CoversComposites 162 181 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 162 1 4374 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 164 7 6560 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 165 1 6600 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 166 3 6806 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 168 5 4032 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 169 5 13182 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 170 3 5440 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 171 7 9234 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 172 5 7224 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 174 1 4872 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 175 1 10500 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 176 1 7040 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 177 7 10266 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 178 3 7832 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 180 23 4320 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block180 : CoversComposites 182 201 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 182 1 6552 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 183 1 10980 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 184 3 8096 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 185 7 13320 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 186 7 5580 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 187 3 14960 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 188 1 8648 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 189 13 10206 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 190 7 6840 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 192 1 6144 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 194 1 9312 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 195 11 9360 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 196 1 8232 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 198 1 5940 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 200 7 8000 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 201 7 13266 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block200 : CoversComposites 202 221 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 202 1 10100 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 203 5 17052 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 204 7 6528 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 205 19 16400 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 206 5 10506 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 207 13 13662 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 208 11 9984 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 209 7 18810 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 210 1 5040 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 212 21 11024 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 213 13 14910 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 214 13 11342 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 215 1 18060 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 216 17 7776 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 217 23 19530 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 218 29 11772 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 219 1 15768 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 220 17 8800 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 221 5 21216 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block220 : CoversComposites 222 241 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 222 29 7992 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 224 13 10752 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 225 1 13500 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 226 3 12656 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 228 17 8208 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 230 9 10120 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 231 1 13860 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 232 9 12992 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 234 1 8424 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 235 3 21620 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 236 1 13688 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 237 5 18486 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 238 1 11424 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 240 7 7680 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block240 : CoversComposites 242 261 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 242 1 13310 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 243 2 19683 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 244 1 14640 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 245 17 20580 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 246 1 9840 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 247 7 26676 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 248 1 14880 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 249 7 20418 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 250 3 12500 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 252 5 9072 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 253 3 27830 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 254 1 16002 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 255 1 16320 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 256 3 16384 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 258 5 10836 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 259 5 27972 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 260 1 12480 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 261 13 21924 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block260 : CoversComposites 262 281 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 262 1 17030 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 264 1 10560 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 265 9 27560 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 266 17 14364 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 267 23 23496 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 268 5 17688 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 270 1 9720 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 272 7 17408 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 273 47 19656 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 274 15 18632 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 275 13 27500 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 276 1 12144 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 278 1 19182 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 279 13 25110 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 280 19 13440 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block280 : CoversComposites 282 301 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 282 5 12972 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 284 13 19880 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 285 11 20520 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 286 1 17160 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 287 1 34440 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 288 17 13824 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 289 3 39304 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 290 9 16240 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 291 17 27936 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 292 1 21024 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 294 1 12348 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 295 3 34220 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 296 29 21312 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 297 1 26730 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 298 1 22052 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 299 7 39468 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 300 13 12000 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 301 19 37926 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block300 : CoversComposites 302 321 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 302 7 22650 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 303 7 30300 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 304 7 21888 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 305 1 36600 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 306 5 14688 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 308 19 18480 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 309 1 31518 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 310 7 18600 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 312 7 14976 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 314 11 24492 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 315 1 22680 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 316 17 24648 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 318 7 16536 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 319 3 44660 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 320 1 20480 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 321 7 34026 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block320 : CoversComposites 322 341 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 322 5 21252 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 323 1 46512 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 324 5 17496 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 325 7 39000 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 326 7 26406 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 327 5 35316 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 328 3 26240 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 329 13 45402 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 330 13 13200 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 332 13 27224 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 333 1 35964 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 334 21 27722 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 335 13 44220 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 336 1 16128 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 338 7 26364 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 339 1 37968 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 340 3 21760 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 341 13 51150 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block340 : CoversComposites 342 361 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 342 7 18468 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 343 4 50421 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 344 17 28896 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 345 13 30360 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 346 3 29756 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 348 5 19488 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 350 17 21000 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 351 1 37908 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 352 9 28160 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 354 11 20532 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 355 3 49700 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 356 1 31328 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 357 5 34272 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 358 3 31862 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 360 23 17280 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 361 2 61731 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block360 : CoversComposites 362 381 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 362 1 32580 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 363 1 39930 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 364 5 26208 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 365 7 52560 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 366 17 21960 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 368 3 32384 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 369 1 44280 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 370 7 26640 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 371 17 57876 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 372 13 22320 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 374 3 29920 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 375 7 37500 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 376 1 34592 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 377 5 63336 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 378 1 20412 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 380 23 27360 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 381 25 48006 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block380 : CoversComposites 382 401 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 382 13 36290 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 384 5 24576 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 385 1 46200 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 386 7 37056 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 387 1 48762 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 388 5 37248 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 390 1 18720 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 391 3 68816 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 392 11 32928 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 393 19 51090 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 394 1 38612 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 395 7 61620 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 396 7 23760 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 398 5 39402 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 399 25 43092 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 400 9 32000 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block400 : CoversComposites 402 421 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 402 19 26532 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 403 7 72540 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 404 13 40400 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 405 19 43740 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 406 43 34104 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 407 1 73260 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 408 1 26112 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 410 3 32800 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 411 7 55896 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 412 1 42024 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 413 1 71862 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 414 25 27324 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 415 1 68060 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 416 7 39936 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 417 17 57546 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 418 1 37620 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 420 11 20160 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block420 : CoversComposites 422 441 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 422 17 44310 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 423 5 58374 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 424 7 44096 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 425 7 68000 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 426 1 29820 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 427 13 76860 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 428 7 45368 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 429 1 51480 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 430 11 36120 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 432 13 31104 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 434 13 39060 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 435 41 48720 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 436 1 47088 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 437 17 86526 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 438 5 31536 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 440 29 35200 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 441 19 55566 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block440 : CoversComposites 442 461 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 442 23 42432 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 444 5 31968 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 445 3 78320 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 446 7 49506 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 447 19 66156 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 448 5 43008 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 450 7 27000 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 451 1 90200 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 452 25 50624 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 453 7 67950 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 454 15 51302 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 455 1 65520 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 456 1 32832 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 458 11 52212 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 459 7 66096 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 460 9 40480 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block460 : CoversComposites 462 481 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 462 19 27720 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 464 19 51968 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 465 1 55800 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 466 7 54056 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 468 17 33696 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 469 1 92862 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 470 3 43240 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 471 5 73476 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 472 1 54752 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 473 13 99330 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 474 25 36972 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 475 13 85500 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 476 5 45696 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 477 1 74412 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 478 9 56882 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 480 7 30720 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 481 7 103896 (by decide +kernel) (by decide +kernel) (by norm_num1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block480 : CoversComposites 482 500 := by
  intro k hlo hhi hprime
  interval_cases k
  · exact verifiedWitness 482 1 57840 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 483 13 63756 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 484 1 53240 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 485 7 93120 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 486 7 39366 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 488 11 58560 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 489 17 79218 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 490 11 41160 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 492 1 39360 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 493 1 110432 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 494 25 53352 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 495 1 59400 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 496 7 59520 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 497 1 104370 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact verifiedWitness 498 7 40836 (by decide +kernel) (by decide +kernel) (by norm_num1)
  · exact (hprime (by norm_num1)).elim
  · exact verifiedWitness 500 1 50000 (by decide +kernel) (by decide +kernel) (by norm_num1)

private theorem checked : CoversComposites 2 500 :=
  joinBlocks (mid := 241)
    (joinBlocks (mid := 121)
      (joinBlocks (mid := 61)
        (joinBlocks (mid := 21)
          (block0)
          (joinBlocks (mid := 41)
            (block20)
            (block40)))
        (joinBlocks (mid := 81)
          (block60)
          (joinBlocks (mid := 101)
            (block80)
            (block100))))
      (joinBlocks (mid := 181)
        (joinBlocks (mid := 141)
          (block120)
          (joinBlocks (mid := 161)
            (block140)
            (block160)))
        (joinBlocks (mid := 201)
          (block180)
          (joinBlocks (mid := 221)
            (block200)
            (block220)))))
    (joinBlocks (mid := 361)
      (joinBlocks (mid := 301)
        (joinBlocks (mid := 261)
          (block240)
          (joinBlocks (mid := 281)
            (block260)
            (block280)))
        (joinBlocks (mid := 321)
          (block300)
          (joinBlocks (mid := 341)
            (block320)
            (block340))))
      (joinBlocks (mid := 421)
        (joinBlocks (mid := 381)
          (block360)
          (joinBlocks (mid := 401)
            (block380)
            (block400)))
        (joinBlocks (mid := 461)
          (joinBlocks (mid := 441)
            (block420)
            (block440))
          (joinBlocks (mid := 481)
            (block460)
            (block480)))))

theorem OMA.solution : OMA.R_oeis_a354846_R1.H1 := by
  intro k hk hle hprime
  exact checked k hk hle hprime
