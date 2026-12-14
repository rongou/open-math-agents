import OMAReductions.R_OeisA238902_conjecture_1_R1_H1_R2

/-!
Fourteen remaining double prime counts for A238902.
Credit: @damred

Reuse the two checkpoints in @Eloitor's parent table and extend them
independently. The inner counts start at 99811931 and the outer counts
at 5500000. All positions are exclusive bounds, so a query π(x)
uses the position x+1. Successive windows have at most 500000 bits.
The packed data are checked by table_sound against later_mask in each
window. No candidate count is taken on trust.
-/

namespace A238902Extension

open OMA.R_OeisA238902_conjecture_1_R1_H1_R2

def outerPos (i : ℕ) : ℕ := (0x875f4e81b320816fa780540d7d69e07a12007270e06db0c76c01716bab3c6acfc0632ea06241f65c500e5b8d805b62b85ac50f59935459454259453f53ec60 >>> (24*i)) % 16777216
def outerCount (i : ℕ) : ℕ := (0x912098b6ef8b2a98a1008724083c817c1657749975964753f9745e86c9556ba406591964cb164a046400062c1062719627195cf80 >>> (20*i)) % 1048576

theorem outer0 : ∀ i ≤ 0, Nat.count Nat.Prime (outerPos i) = outerCount i := by
  intro i hi
  have h : i = 0 := by omega
  subst i
  exact counts 1603 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem outer20 : ∀ i ≤ 20, Nat.count Nat.Prime (outerPos i) = outerCount i := by
  have h6 : ∀ i ≤ 6, Nat.count Nat.Prime (outerPos i) = outerCount i :=
    table_sound (later_mask (lo := 5500000) (S := 500000) (D := 2450)
      (by decide) (by decide) (by decide) (by decide))
      6 outer0 (by unfold outerPos outerCount; decide +kernel)
  have h9 : ∀ i ≤ 9, Nat.count Nat.Prime (outerPos i) = outerCount i :=
    table_sound (later_mask (lo := 6000000) (S := 500000) (D := 2550)
      (by decide) (by decide) (by decide) (by decide))
      3 h6 (by unfold outerPos outerCount; decide +kernel)
  have h10 : ∀ i ≤ 10, Nat.count Nat.Prime (outerPos i) = outerCount i :=
    table_sound (later_mask (lo := 6500000) (S := 500000) (D := 2646)
      (by decide) (by decide) (by decide) (by decide))
      1 h9 (by unfold outerPos outerCount; decide +kernel)
  have h14 : ∀ i ≤ 14, Nat.count Nat.Prime (outerPos i) = outerCount i :=
    table_sound (later_mask (lo := 7000000) (S := 500000) (D := 2739)
      (by decide) (by decide) (by decide) (by decide))
      4 h10 (by unfold outerPos outerCount; decide +kernel)
  have h15 : ∀ i ≤ 15, Nat.count Nat.Prime (outerPos i) = outerCount i :=
    table_sound (later_mask (lo := 7500000) (S := 500000) (D := 2829)
      (by decide) (by decide) (by decide) (by decide))
      1 h14 (by unfold outerPos outerCount; decide +kernel)
  have h19 : ∀ i ≤ 19, Nat.count Nat.Prime (outerPos i) = outerCount i :=
    table_sound (later_mask (lo := 8000000) (S := 500000) (D := 2916)
      (by decide) (by decide) (by decide) (by decide))
      4 h15 (by unfold outerPos outerCount; decide +kernel)
  have h20 : ∀ i ≤ 20, Nat.count Nat.Prime (outerPos i) = outerCount i :=
    table_sound (later_mask (lo := 8500000) (S := 371758) (D := 2979)
      (by decide) (by decide) (by decide) (by decide))
      1 h19 (by unfold outerPos outerCount; decide +kernel)
  exact h20

def innerPos (i : ℕ) : ℕ := (0x96bc7dd96804db96063bb958c29b951217b949805b941df3b93a3e1b9329cfb92afbdb9235abb91bb99b914187b90c775b904d63b8fd351b8fbdaa38f593fb8edf2db8e6f4968e651bb8deb09b8d70f7b8cf6e5b8c7cd3b8c02c1b8b88afb8b0e9db8b025b98a948bb8a1a79b89a067b892655b88ac43b883231b87b81fb873e0db86c3fbb8649e9b85cfd7b8555c5b84dbb3b8461a1b83e78fb836d7db82f36bb827959b81ff47b818535b810b23b809111b8016ffb7f9cedb7f22dbb7ea8c9b7e2eb7b7db4a5b7d3a93b7cc081b7c466fb7bcc5db7b524bb7ad839b7a5e27b79e415b796a03b78eff1b789ab6e7875dfb77fbcdb7781bbb7707a9b76a4511768d97b764031b761385b759973b751f61b74a54fb742b3db73b12bb733719b72bd07b7242f5b71c8e3b714ed1b70d4bfb705aadb6fe09bb6f6689b6eec77b6e7265b6df853b6d7e41b6d042fb6c8a1db6c100bb6b95f9b6b4feb96b1be7b6aa1d5b6a27c3b69adb1b69339fb68b98db683f7bb67c569b674b57b66d145b665733b65dd21b65630fb64e8fdb646ffbd646eebb63f4d9b637ac7b635e0b16300b5b62a83fe6286a3b620c91b61927fb61484d461186db60ee48c60ee44d609e5bb602449b5faa37b5f3025b >>> (28*i)) % 268435456
def innerCount (i : ℕ) : ℕ := (0x875f4d872c2586c4b6865d3985f5c7858df285267084becd84571383efb483880083206c82b86082514281e9af818256816fa6811ab180b2f880540c804b637fe39e7f7bee7f140d7eac517e44437ddc8b7d74397d69df7d0c437ca4c67c3cef7bd4cd7b6ca47b04207a9be57a338279cb697963bf78fbdf7893c7782b3c77c315775ad876f357768af176231175ba0d75520074ea387481a474193373b0e97348aa72e05c72781d720ff671a740713e8670d5f2706e177005486f9ca26f33986ecafb6e62626df9e66db0c66d911c6d282b6cbf676c568b6c01706bede46bab3b6b84be6b1bcc6ab2cf6a4a1069e10e697822690f2368a6df683d5667d478676c1f670341669a0166312165c7e1655eb364f52a648c386422e163ba126350e062e804627e856241f562154b61ab9961425060d8f9606fe760066b5f9cc25f33585ec9475e5fbb5df5d35d8be15d225e5cb8cf5c500d5c4f355be55c5b7bf85b62b75b116d5ac50e5aa7b55a3dec59d41359935359699359454159453e58ffa958954d582bfb57c1a8 >>> (24*i)) % 16777216

theorem inner0 : ∀ i ≤ 0, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  intro i hi
  have h : i = 0 := by omega
  subst i
  exact counts 2719 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner12 : ∀ i ≤ 12, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h1 : ∀ i ≤ 1, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 99811931) (S := 500000) (D := 10016)
      (by decide) (by decide) (by decide) (by decide))
      1 inner0 (by unfold innerPos innerCount; decide +kernel)
  have h2 : ∀ i ≤ 2, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 100311931) (S := 500000) (D := 10041)
      (by decide) (by decide) (by decide) (by decide))
      1 h1 (by unfold innerPos innerCount; decide +kernel)
  have h3 : ∀ i ≤ 3, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 100811931) (S := 500000) (D := 10066)
      (by decide) (by decide) (by decide) (by decide))
      1 h2 (by unfold innerPos innerCount; decide +kernel)
  have h6 : ∀ i ≤ 6, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 101311931) (S := 500000) (D := 10091)
      (by decide) (by decide) (by decide) (by decide))
      3 h3 (by unfold innerPos innerCount; decide +kernel)
  have h8 : ∀ i ≤ 8, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 101811931) (S := 500000) (D := 10115)
      (by decide) (by decide) (by decide) (by decide))
      2 h6 (by unfold innerPos innerCount; decide +kernel)
  have h9 : ∀ i ≤ 9, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 102311931) (S := 500000) (D := 10140)
      (by decide) (by decide) (by decide) (by decide))
      1 h8 (by unfold innerPos innerCount; decide +kernel)
  have h10 : ∀ i ≤ 10, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 102811931) (S := 500000) (D := 10165)
      (by decide) (by decide) (by decide) (by decide))
      1 h9 (by unfold innerPos innerCount; decide +kernel)
  have h12 : ∀ i ≤ 12, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 103311931) (S := 500000) (D := 10189)
      (by decide) (by decide) (by decide) (by decide))
      2 h10 (by unfold innerPos innerCount; decide +kernel)
  exact h12

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner22 : ∀ i ≤ 22, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h14 : ∀ i ≤ 14, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 103811931) (S := 500000) (D := 10214)
      (by decide) (by decide) (by decide) (by decide))
      2 inner12 (by unfold innerPos innerCount; decide +kernel)
  have h15 : ∀ i ≤ 15, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 104311931) (S := 500000) (D := 10238)
      (by decide) (by decide) (by decide) (by decide))
      1 h14 (by unfold innerPos innerCount; decide +kernel)
  have h16 : ∀ i ≤ 16, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 104811931) (S := 500000) (D := 10263)
      (by decide) (by decide) (by decide) (by decide))
      1 h15 (by unfold innerPos innerCount; decide +kernel)
  have h18 : ∀ i ≤ 18, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 105311931) (S := 500000) (D := 10287)
      (by decide) (by decide) (by decide) (by decide))
      2 h16 (by unfold innerPos innerCount; decide +kernel)
  have h19 : ∀ i ≤ 19, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 105811931) (S := 500000) (D := 10311)
      (by decide) (by decide) (by decide) (by decide))
      1 h18 (by unfold innerPos innerCount; decide +kernel)
  have h20 : ∀ i ≤ 20, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 106311931) (S := 500000) (D := 10335)
      (by decide) (by decide) (by decide) (by decide))
      1 h19 (by unfold innerPos innerCount; decide +kernel)
  have h21 : ∀ i ≤ 21, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 106811931) (S := 500000) (D := 10360)
      (by decide) (by decide) (by decide) (by decide))
      1 h20 (by unfold innerPos innerCount; decide +kernel)
  have h22 : ∀ i ≤ 22, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 107311931) (S := 500000) (D := 10384)
      (by decide) (by decide) (by decide) (by decide))
      1 h21 (by unfold innerPos innerCount; decide +kernel)
  exact h22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner30 : ∀ i ≤ 30, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h23 : ∀ i ≤ 23, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 107811931) (S := 500000) (D := 10408)
      (by decide) (by decide) (by decide) (by decide))
      1 inner22 (by unfold innerPos innerCount; decide +kernel)
  have h24 : ∀ i ≤ 24, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 108311931) (S := 500000) (D := 10432)
      (by decide) (by decide) (by decide) (by decide))
      1 h23 (by unfold innerPos innerCount; decide +kernel)
  have h25 : ∀ i ≤ 25, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 108811931) (S := 500000) (D := 10456)
      (by decide) (by decide) (by decide) (by decide))
      1 h24 (by unfold innerPos innerCount; decide +kernel)
  have h26 : ∀ i ≤ 26, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 109311931) (S := 500000) (D := 10480)
      (by decide) (by decide) (by decide) (by decide))
      1 h25 (by unfold innerPos innerCount; decide +kernel)
  have h27 : ∀ i ≤ 27, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 109811931) (S := 500000) (D := 10503)
      (by decide) (by decide) (by decide) (by decide))
      1 h26 (by unfold innerPos innerCount; decide +kernel)
  have h28 : ∀ i ≤ 28, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 110311931) (S := 500000) (D := 10527)
      (by decide) (by decide) (by decide) (by decide))
      1 h27 (by unfold innerPos innerCount; decide +kernel)
  have h29 : ∀ i ≤ 29, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 110811931) (S := 500000) (D := 10551)
      (by decide) (by decide) (by decide) (by decide))
      1 h28 (by unfold innerPos innerCount; decide +kernel)
  have h30 : ∀ i ≤ 30, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 111311931) (S := 500000) (D := 10575)
      (by decide) (by decide) (by decide) (by decide))
      1 h29 (by unfold innerPos innerCount; decide +kernel)
  exact h30

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner39 : ∀ i ≤ 39, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h31 : ∀ i ≤ 31, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 111811931) (S := 500000) (D := 10598)
      (by decide) (by decide) (by decide) (by decide))
      1 inner30 (by unfold innerPos innerCount; decide +kernel)
  have h33 : ∀ i ≤ 33, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 112311931) (S := 500000) (D := 10622)
      (by decide) (by decide) (by decide) (by decide))
      2 h31 (by unfold innerPos innerCount; decide +kernel)
  have h34 : ∀ i ≤ 34, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 112811931) (S := 500000) (D := 10645)
      (by decide) (by decide) (by decide) (by decide))
      1 h33 (by unfold innerPos innerCount; decide +kernel)
  have h35 : ∀ i ≤ 35, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 113311931) (S := 500000) (D := 10669)
      (by decide) (by decide) (by decide) (by decide))
      1 h34 (by unfold innerPos innerCount; decide +kernel)
  have h36 : ∀ i ≤ 36, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 113811931) (S := 500000) (D := 10692)
      (by decide) (by decide) (by decide) (by decide))
      1 h35 (by unfold innerPos innerCount; decide +kernel)
  have h37 : ∀ i ≤ 37, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 114311931) (S := 500000) (D := 10716)
      (by decide) (by decide) (by decide) (by decide))
      1 h36 (by unfold innerPos innerCount; decide +kernel)
  have h38 : ∀ i ≤ 38, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 114811931) (S := 500000) (D := 10739)
      (by decide) (by decide) (by decide) (by decide))
      1 h37 (by unfold innerPos innerCount; decide +kernel)
  have h39 : ∀ i ≤ 39, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 115311931) (S := 500000) (D := 10762)
      (by decide) (by decide) (by decide) (by decide))
      1 h38 (by unfold innerPos innerCount; decide +kernel)
  exact h39

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner47 : ∀ i ≤ 47, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h40 : ∀ i ≤ 40, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 115811931) (S := 500000) (D := 10785)
      (by decide) (by decide) (by decide) (by decide))
      1 inner39 (by unfold innerPos innerCount; decide +kernel)
  have h41 : ∀ i ≤ 41, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 116311931) (S := 500000) (D := 10808)
      (by decide) (by decide) (by decide) (by decide))
      1 h40 (by unfold innerPos innerCount; decide +kernel)
  have h42 : ∀ i ≤ 42, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 116811931) (S := 500000) (D := 10832)
      (by decide) (by decide) (by decide) (by decide))
      1 h41 (by unfold innerPos innerCount; decide +kernel)
  have h43 : ∀ i ≤ 43, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 117311931) (S := 500000) (D := 10855)
      (by decide) (by decide) (by decide) (by decide))
      1 h42 (by unfold innerPos innerCount; decide +kernel)
  have h44 : ∀ i ≤ 44, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 117811931) (S := 500000) (D := 10878)
      (by decide) (by decide) (by decide) (by decide))
      1 h43 (by unfold innerPos innerCount; decide +kernel)
  have h45 : ∀ i ≤ 45, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 118311931) (S := 500000) (D := 10901)
      (by decide) (by decide) (by decide) (by decide))
      1 h44 (by unfold innerPos innerCount; decide +kernel)
  have h46 : ∀ i ≤ 46, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 118811931) (S := 500000) (D := 10924)
      (by decide) (by decide) (by decide) (by decide))
      1 h45 (by unfold innerPos innerCount; decide +kernel)
  have h47 : ∀ i ≤ 47, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 119311931) (S := 500000) (D := 10946)
      (by decide) (by decide) (by decide) (by decide))
      1 h46 (by unfold innerPos innerCount; decide +kernel)
  exact h47

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner55 : ∀ i ≤ 55, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h48 : ∀ i ≤ 48, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 119811931) (S := 500000) (D := 10969)
      (by decide) (by decide) (by decide) (by decide))
      1 inner47 (by unfold innerPos innerCount; decide +kernel)
  have h49 : ∀ i ≤ 49, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 120311931) (S := 500000) (D := 10992)
      (by decide) (by decide) (by decide) (by decide))
      1 h48 (by unfold innerPos innerCount; decide +kernel)
  have h50 : ∀ i ≤ 50, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 120811931) (S := 500000) (D := 11015)
      (by decide) (by decide) (by decide) (by decide))
      1 h49 (by unfold innerPos innerCount; decide +kernel)
  have h51 : ∀ i ≤ 51, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 121311931) (S := 500000) (D := 11037)
      (by decide) (by decide) (by decide) (by decide))
      1 h50 (by unfold innerPos innerCount; decide +kernel)
  have h52 : ∀ i ≤ 52, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 121811931) (S := 500000) (D := 11060)
      (by decide) (by decide) (by decide) (by decide))
      1 h51 (by unfold innerPos innerCount; decide +kernel)
  have h53 : ∀ i ≤ 53, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 122311931) (S := 500000) (D := 11083)
      (by decide) (by decide) (by decide) (by decide))
      1 h52 (by unfold innerPos innerCount; decide +kernel)
  have h54 : ∀ i ≤ 54, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 122811931) (S := 500000) (D := 11105)
      (by decide) (by decide) (by decide) (by decide))
      1 h53 (by unfold innerPos innerCount; decide +kernel)
  have h55 : ∀ i ≤ 55, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 123311931) (S := 500000) (D := 11128)
      (by decide) (by decide) (by decide) (by decide))
      1 h54 (by unfold innerPos innerCount; decide +kernel)
  exact h55

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner66 : ∀ i ≤ 66, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h57 : ∀ i ≤ 57, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 123811931) (S := 500000) (D := 11150)
      (by decide) (by decide) (by decide) (by decide))
      2 inner55 (by unfold innerPos innerCount; decide +kernel)
  have h59 : ∀ i ≤ 59, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 124311931) (S := 500000) (D := 11172)
      (by decide) (by decide) (by decide) (by decide))
      2 h57 (by unfold innerPos innerCount; decide +kernel)
  have h60 : ∀ i ≤ 60, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 124811931) (S := 500000) (D := 11195)
      (by decide) (by decide) (by decide) (by decide))
      1 h59 (by unfold innerPos innerCount; decide +kernel)
  have h61 : ∀ i ≤ 61, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 125311931) (S := 500000) (D := 11217)
      (by decide) (by decide) (by decide) (by decide))
      1 h60 (by unfold innerPos innerCount; decide +kernel)
  have h62 : ∀ i ≤ 62, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 125811931) (S := 500000) (D := 11239)
      (by decide) (by decide) (by decide) (by decide))
      1 h61 (by unfold innerPos innerCount; decide +kernel)
  have h64 : ∀ i ≤ 64, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 126311931) (S := 500000) (D := 11262)
      (by decide) (by decide) (by decide) (by decide))
      2 h62 (by unfold innerPos innerCount; decide +kernel)
  have h65 : ∀ i ≤ 65, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 126811931) (S := 500000) (D := 11284)
      (by decide) (by decide) (by decide) (by decide))
      1 h64 (by unfold innerPos innerCount; decide +kernel)
  have h66 : ∀ i ≤ 66, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 127311931) (S := 500000) (D := 11306)
      (by decide) (by decide) (by decide) (by decide))
      1 h65 (by unfold innerPos innerCount; decide +kernel)
  exact h66

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner74 : ∀ i ≤ 74, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h67 : ∀ i ≤ 67, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 127811931) (S := 500000) (D := 11328)
      (by decide) (by decide) (by decide) (by decide))
      1 inner66 (by unfold innerPos innerCount; decide +kernel)
  have h68 : ∀ i ≤ 68, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 128311931) (S := 500000) (D := 11350)
      (by decide) (by decide) (by decide) (by decide))
      1 h67 (by unfold innerPos innerCount; decide +kernel)
  have h69 : ∀ i ≤ 69, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 128811931) (S := 500000) (D := 11372)
      (by decide) (by decide) (by decide) (by decide))
      1 h68 (by unfold innerPos innerCount; decide +kernel)
  have h70 : ∀ i ≤ 70, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 129311931) (S := 500000) (D := 11394)
      (by decide) (by decide) (by decide) (by decide))
      1 h69 (by unfold innerPos innerCount; decide +kernel)
  have h71 : ∀ i ≤ 71, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 129811931) (S := 500000) (D := 11416)
      (by decide) (by decide) (by decide) (by decide))
      1 h70 (by unfold innerPos innerCount; decide +kernel)
  have h72 : ∀ i ≤ 72, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 130311931) (S := 500000) (D := 11438)
      (by decide) (by decide) (by decide) (by decide))
      1 h71 (by unfold innerPos innerCount; decide +kernel)
  have h73 : ∀ i ≤ 73, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 130811931) (S := 500000) (D := 11460)
      (by decide) (by decide) (by decide) (by decide))
      1 h72 (by unfold innerPos innerCount; decide +kernel)
  have h74 : ∀ i ≤ 74, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 131311931) (S := 500000) (D := 11481)
      (by decide) (by decide) (by decide) (by decide))
      1 h73 (by unfold innerPos innerCount; decide +kernel)
  exact h74

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner82 : ∀ i ≤ 82, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h75 : ∀ i ≤ 75, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 131811931) (S := 500000) (D := 11503)
      (by decide) (by decide) (by decide) (by decide))
      1 inner74 (by unfold innerPos innerCount; decide +kernel)
  have h76 : ∀ i ≤ 76, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 132311931) (S := 500000) (D := 11525)
      (by decide) (by decide) (by decide) (by decide))
      1 h75 (by unfold innerPos innerCount; decide +kernel)
  have h77 : ∀ i ≤ 77, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 132811931) (S := 500000) (D := 11547)
      (by decide) (by decide) (by decide) (by decide))
      1 h76 (by unfold innerPos innerCount; decide +kernel)
  have h78 : ∀ i ≤ 78, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 133311931) (S := 500000) (D := 11568)
      (by decide) (by decide) (by decide) (by decide))
      1 h77 (by unfold innerPos innerCount; decide +kernel)
  have h79 : ∀ i ≤ 79, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 133811931) (S := 500000) (D := 11590)
      (by decide) (by decide) (by decide) (by decide))
      1 h78 (by unfold innerPos innerCount; decide +kernel)
  have h80 : ∀ i ≤ 80, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 134311931) (S := 500000) (D := 11611)
      (by decide) (by decide) (by decide) (by decide))
      1 h79 (by unfold innerPos innerCount; decide +kernel)
  have h81 : ∀ i ≤ 81, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 134811931) (S := 500000) (D := 11633)
      (by decide) (by decide) (by decide) (by decide))
      1 h80 (by unfold innerPos innerCount; decide +kernel)
  have h82 : ∀ i ≤ 82, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 135311931) (S := 500000) (D := 11654)
      (by decide) (by decide) (by decide) (by decide))
      1 h81 (by unfold innerPos innerCount; decide +kernel)
  exact h82

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner90 : ∀ i ≤ 90, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h83 : ∀ i ≤ 83, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 135811931) (S := 500000) (D := 11676)
      (by decide) (by decide) (by decide) (by decide))
      1 inner82 (by unfold innerPos innerCount; decide +kernel)
  have h84 : ∀ i ≤ 84, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 136311931) (S := 500000) (D := 11697)
      (by decide) (by decide) (by decide) (by decide))
      1 h83 (by unfold innerPos innerCount; decide +kernel)
  have h85 : ∀ i ≤ 85, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 136811931) (S := 500000) (D := 11719)
      (by decide) (by decide) (by decide) (by decide))
      1 h84 (by unfold innerPos innerCount; decide +kernel)
  have h86 : ∀ i ≤ 86, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 137311931) (S := 500000) (D := 11740)
      (by decide) (by decide) (by decide) (by decide))
      1 h85 (by unfold innerPos innerCount; decide +kernel)
  have h87 : ∀ i ≤ 87, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 137811931) (S := 500000) (D := 11761)
      (by decide) (by decide) (by decide) (by decide))
      1 h86 (by unfold innerPos innerCount; decide +kernel)
  have h88 : ∀ i ≤ 88, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 138311931) (S := 500000) (D := 11782)
      (by decide) (by decide) (by decide) (by decide))
      1 h87 (by unfold innerPos innerCount; decide +kernel)
  have h89 : ∀ i ≤ 89, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 138811931) (S := 500000) (D := 11804)
      (by decide) (by decide) (by decide) (by decide))
      1 h88 (by unfold innerPos innerCount; decide +kernel)
  have h90 : ∀ i ≤ 90, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 139311931) (S := 500000) (D := 11825)
      (by decide) (by decide) (by decide) (by decide))
      1 h89 (by unfold innerPos innerCount; decide +kernel)
  exact h90

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner98 : ∀ i ≤ 98, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h91 : ∀ i ≤ 91, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 139811931) (S := 500000) (D := 11846)
      (by decide) (by decide) (by decide) (by decide))
      1 inner90 (by unfold innerPos innerCount; decide +kernel)
  have h92 : ∀ i ≤ 92, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 140311931) (S := 500000) (D := 11867)
      (by decide) (by decide) (by decide) (by decide))
      1 h91 (by unfold innerPos innerCount; decide +kernel)
  have h93 : ∀ i ≤ 93, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 140811931) (S := 500000) (D := 11888)
      (by decide) (by decide) (by decide) (by decide))
      1 h92 (by unfold innerPos innerCount; decide +kernel)
  have h94 : ∀ i ≤ 94, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 141311931) (S := 500000) (D := 11909)
      (by decide) (by decide) (by decide) (by decide))
      1 h93 (by unfold innerPos innerCount; decide +kernel)
  have h95 : ∀ i ≤ 95, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 141811931) (S := 500000) (D := 11930)
      (by decide) (by decide) (by decide) (by decide))
      1 h94 (by unfold innerPos innerCount; decide +kernel)
  have h96 : ∀ i ≤ 96, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 142311931) (S := 500000) (D := 11951)
      (by decide) (by decide) (by decide) (by decide))
      1 h95 (by unfold innerPos innerCount; decide +kernel)
  have h97 : ∀ i ≤ 97, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 142811931) (S := 500000) (D := 11972)
      (by decide) (by decide) (by decide) (by decide))
      1 h96 (by unfold innerPos innerCount; decide +kernel)
  have h98 : ∀ i ≤ 98, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 143311931) (S := 500000) (D := 11993)
      (by decide) (by decide) (by decide) (by decide))
      1 h97 (by unfold innerPos innerCount; decide +kernel)
  exact h98

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner107 : ∀ i ≤ 107, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h99 : ∀ i ≤ 99, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 143811931) (S := 500000) (D := 12013)
      (by decide) (by decide) (by decide) (by decide))
      1 inner98 (by unfold innerPos innerCount; decide +kernel)
  have h100 : ∀ i ≤ 100, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 144311931) (S := 500000) (D := 12034)
      (by decide) (by decide) (by decide) (by decide))
      1 h99 (by unfold innerPos innerCount; decide +kernel)
  have h101 : ∀ i ≤ 101, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 144811931) (S := 500000) (D := 12055)
      (by decide) (by decide) (by decide) (by decide))
      1 h100 (by unfold innerPos innerCount; decide +kernel)
  have h103 : ∀ i ≤ 103, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 145311931) (S := 500000) (D := 12076)
      (by decide) (by decide) (by decide) (by decide))
      2 h101 (by unfold innerPos innerCount; decide +kernel)
  have h104 : ∀ i ≤ 104, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 145811931) (S := 500000) (D := 12096)
      (by decide) (by decide) (by decide) (by decide))
      1 h103 (by unfold innerPos innerCount; decide +kernel)
  have h105 : ∀ i ≤ 105, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 146311931) (S := 500000) (D := 12117)
      (by decide) (by decide) (by decide) (by decide))
      1 h104 (by unfold innerPos innerCount; decide +kernel)
  have h106 : ∀ i ≤ 106, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 146811931) (S := 500000) (D := 12138)
      (by decide) (by decide) (by decide) (by decide))
      1 h105 (by unfold innerPos innerCount; decide +kernel)
  have h107 : ∀ i ≤ 107, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 147311931) (S := 500000) (D := 12158)
      (by decide) (by decide) (by decide) (by decide))
      1 h106 (by unfold innerPos innerCount; decide +kernel)
  exact h107

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner117 : ∀ i ≤ 117, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h108 : ∀ i ≤ 108, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 147811931) (S := 500000) (D := 12179)
      (by decide) (by decide) (by decide) (by decide))
      1 inner107 (by unfold innerPos innerCount; decide +kernel)
  have h109 : ∀ i ≤ 109, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 148311931) (S := 500000) (D := 12199)
      (by decide) (by decide) (by decide) (by decide))
      1 h108 (by unfold innerPos innerCount; decide +kernel)
  have h110 : ∀ i ≤ 110, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 148811931) (S := 500000) (D := 12220)
      (by decide) (by decide) (by decide) (by decide))
      1 h109 (by unfold innerPos innerCount; decide +kernel)
  have h112 : ∀ i ≤ 112, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 149311931) (S := 500000) (D := 12240)
      (by decide) (by decide) (by decide) (by decide))
      2 h110 (by unfold innerPos innerCount; decide +kernel)
  have h113 : ∀ i ≤ 113, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 149811931) (S := 500000) (D := 12261)
      (by decide) (by decide) (by decide) (by decide))
      1 h112 (by unfold innerPos innerCount; decide +kernel)
  have h115 : ∀ i ≤ 115, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 150311931) (S := 500000) (D := 12281)
      (by decide) (by decide) (by decide) (by decide))
      2 h113 (by unfold innerPos innerCount; decide +kernel)
  have h116 : ∀ i ≤ 116, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 150811931) (S := 500000) (D := 12301)
      (by decide) (by decide) (by decide) (by decide))
      1 h115 (by unfold innerPos innerCount; decide +kernel)
  have h117 : ∀ i ≤ 117, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 151311931) (S := 500000) (D := 12322)
      (by decide) (by decide) (by decide) (by decide))
      1 h116 (by unfold innerPos innerCount; decide +kernel)
  exact h117

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner125 : ∀ i ≤ 125, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h118 : ∀ i ≤ 118, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 151811931) (S := 500000) (D := 12342)
      (by decide) (by decide) (by decide) (by decide))
      1 inner117 (by unfold innerPos innerCount; decide +kernel)
  have h119 : ∀ i ≤ 119, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 152311931) (S := 500000) (D := 12362)
      (by decide) (by decide) (by decide) (by decide))
      1 h118 (by unfold innerPos innerCount; decide +kernel)
  have h120 : ∀ i ≤ 120, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 152811931) (S := 500000) (D := 12382)
      (by decide) (by decide) (by decide) (by decide))
      1 h119 (by unfold innerPos innerCount; decide +kernel)
  have h121 : ∀ i ≤ 121, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 153311931) (S := 500000) (D := 12403)
      (by decide) (by decide) (by decide) (by decide))
      1 h120 (by unfold innerPos innerCount; decide +kernel)
  have h122 : ∀ i ≤ 122, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 153811931) (S := 500000) (D := 12423)
      (by decide) (by decide) (by decide) (by decide))
      1 h121 (by unfold innerPos innerCount; decide +kernel)
  have h123 : ∀ i ≤ 123, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 154311931) (S := 500000) (D := 12443)
      (by decide) (by decide) (by decide) (by decide))
      1 h122 (by unfold innerPos innerCount; decide +kernel)
  have h124 : ∀ i ≤ 124, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 154811931) (S := 500000) (D := 12463)
      (by decide) (by decide) (by decide) (by decide))
      1 h123 (by unfold innerPos innerCount; decide +kernel)
  have h125 : ∀ i ≤ 125, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 155311931) (S := 500000) (D := 12483)
      (by decide) (by decide) (by decide) (by decide))
      1 h124 (by unfold innerPos innerCount; decide +kernel)
  exact h125

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem inner130 : ∀ i ≤ 130, Nat.count Nat.Prime (innerPos i) = innerCount i := by
  have h126 : ∀ i ≤ 126, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 155811931) (S := 500000) (D := 12503)
      (by decide) (by decide) (by decide) (by decide))
      1 inner125 (by unfold innerPos innerCount; decide +kernel)
  have h127 : ∀ i ≤ 127, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 156311931) (S := 500000) (D := 12523)
      (by decide) (by decide) (by decide) (by decide))
      1 h126 (by unfold innerPos innerCount; decide +kernel)
  have h128 : ∀ i ≤ 128, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 156811931) (S := 500000) (D := 12543)
      (by decide) (by decide) (by decide) (by decide))
      1 h127 (by unfold innerPos innerCount; decide +kernel)
  have h129 : ∀ i ≤ 129, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 157311931) (S := 500000) (D := 12563)
      (by decide) (by decide) (by decide) (by decide))
      1 h128 (by unfold innerPos innerCount; decide +kernel)
  have h130 : ∀ i ≤ 130, Nat.count Nat.Prime (innerPos i) = innerCount i :=
    table_sound (later_mask (lo := 157811931) (S := 246530) (D := 12573)
      (by decide) (by decide) (by decide) (by decide))
      1 h129 (by unfold innerPos innerCount; decide +kernel)
  exact h130

theorem twice (x j i k : ℕ) (hi : i ≤ 130) (hk : k ≤ 20)
    (hx : innerPos i = x+1) (hy : outerPos k = innerCount i+1)
    (hj : outerCount k = j*j) :
    Nat.primeCounting (Nat.primeCounting x) = j*j := by
  have h := inner130 i hi
  rw [hx] at h
  change Nat.primeCounting x = innerCount i at h
  rw [h]
  have g := outer20 k hk
  rw [hy,hj] at g
  exact g

end A238902Extension

open A238902Extension

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R1_H1_R2.H1 := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact twice 145761720 744 102 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact twice 101639307 635 5 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact twice 102008019 636 7 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact twice 149353621 752 111 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact twice 112524984 664 32 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact twice 126462829 699 63 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact twice 101639244 635 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact twice 123994906 693 56 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact twice 104194224 642 13 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact twice 150723234 755 114 18 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact twice 105316284 645 17 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact twice 124405008 694 58 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact twice 103449597 640 11 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact twice 158058460 771 130 20 (by decide) (by decide) (by decide) (by decide) (by decide)
