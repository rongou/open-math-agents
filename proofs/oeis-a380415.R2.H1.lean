import OMAReductions.R_oeis_a380415_R2

-- Credit: @longvvy

open OMA.S_oeis_a380415

/-- Evaluate the totient by stripping one smallest prime factor at each step. -/
private def fastTotient : ℕ → ℕ → ℕ
  | 0, n => n.totient
  | fuel + 1, n =>
    if n ≤ 1 then n else
      let p := n.minFac
      let q := n / p
      (if q % p = 0 then p else p - 1) * fastTotient fuel q

private theorem fastTotient_eq (fuel n : ℕ) : fastTotient fuel n = n.totient := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    by_cases small : n ≤ 1
    · interval_cases n <;> simp [fastTotient]
    · let p := n.minFac
      let q := n / p
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have product : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      simp only [fastTotient, if_neg small, ih]
      change (if q % p = 0 then p else p - 1) * q.totient = n.totient
      by_cases divides : p ∣ q
      · rw [if_pos (Nat.mod_eq_zero_of_dvd divides), ← product,
          Nat.totient_mul_of_prime_of_dvd hp divides]
      · rw [if_neg (fun h => divides (Nat.dvd_of_mod_eq_zero h)), ← product,
          Nat.totient_mul_of_prime_of_not_dvd hp divides]

/-- Each word contains 64 totients of consecutive odd arguments, in base 4096. -/
private def totientWords : List ℕ := [
    0x7e06405006e06004805807004806c06a03006606403c06004803c04805803804005203604e03c02804804602c04203002403c03a02402803402002a02e01802a02801802401801401e01c01201401600c01201000800c00a006006004002001,
    0x800dc0fa0a40d80a80a20f00ee09c0b80e80780e40e20780de0c00900b40a808c0d20b40840a00a80840c60c40600c00be06c0a00900780b40b20740780ac06c09c0a60500a208406809c07806009609405407007805c08a08804806c082054,
    0x17e0fc17a1500c81741380f016e1200dc1561660c01181600d815c15a0b012612c0e01501080d814a1140d80f01200d411813c0901381360cc1320f00c80fc1080b40e81240c01100f009011a1180b41140c809010e10c0b00d01060a80d8100,
    0x1b01fc1381901f614c1f21a40f01c01ea1441e61801081b01de1381681a413818c1d20f01ce1cc1201c812012c1901c01281601ba0fc1b618c0e01b01ae0f01681401141a41a211414815c1101981680d81681900d818c1381041601840fc0f0,
    0x1a41f81f81a42762401681f421018c26a26814026422815025e1b818c25825618c18025018821c24a1202081ec1802401b817c23a2381441c02321401f822c1201d41f81682221b016821c1a41641a81e015c1fa1e00f020a2081581cc198144,
    0x2b81802882f81b82f42581f42ee27c1ec2502e61b02e22941502dc2a01e62d62301e02642ce1dc1e02941d42c42581702882bc1d02802281682b22701c82202aa1c42402a41682a02581bc2681b01802942921b020828c168244286150282280,
    0x2c833c21c2f43761d037237024836c25824031830c2202b035e1e035a3581b035431823429427023032c34621c2982a022833c33a1903363341b02f428821c32a3282182102d02102e031c1a02d02a020c3122701f82bc2d01b0258304200300,
    0x2583fc3fa2a02a03f42a03f03a82103a02d02883e43182943de39c2283103d62883703d01e033c3ca2403c630027c3a23302302f83b82783603b21b03703ac2703a828026c2f43a02642d034826439630c1e033438e25838a2d01f8340348210,
    0x47e2fc4383902f43cc4202f43883fc2a046839c2584624142e845c3782703e84542d030044e2dc3a844824044444229443e2d02ac3f43d82cc3483f024042c3c02304264242c038434828841a4182b82d03782b440e3c021040840624c3a8320,
    0x4fe4fc2804a44b033c4383703484804ea3443e842c33c4e04982904604802b84d43603304ce4cc3303484c62d04784c02884bc4082d04603c03204b04382883b84a83184604a22703a849c30c4243982c04923e43083a048a2f44384201e0480,
    0x3184605283a45764ec2d04a44f839c5104503985644983603e855c3905345562405085503844fc4383204804ec3804304e03784c84742c04ec4ba37452e4102f452852636c4184b03183c051a2a051651436051036035c50a5082d04005022d0,
    0x4c83605fa5643f84b05f23a84ec5a03205805e63ec5503f03e457c5da3e44205d43485d05ce2d05ca5c83804ec4883d45be5403cc4904383cc5b25643005ac5aa3185a644036051459e3bc3c05983a85945922d058e4983485104683a8520580,
    0x67e5dc3a86785283f05e86004384506184445c866436060457043865a4b043865465234848064c42c6486463505586403c063c4604145e854c3f44f062e3c062a5c42d052862241461e4e04105346164084d861039860c4803306065ac3cc5b0,
    0x4a46fc6fa3006f66604a06f05784985286904385806904946de5dc3606d86604106d25703d86cc6784805686c44805106183706ba6b84746404984746586ac4704b06183cc6a26a038069c6304645a05403c06686303f0528594458684682360,
    0x7084ec5f87783f070c7723f06b876c4ec6545e84ec7087604805406484387567543e875074e42074a5d04a47446184d44e06c04d070e7363c06c06244c867c5b84507266cc3f05a071e4bc6a06b43705e87124a46785584b07086004ac598654,
    0x79066054c7507f64805a07745487ec7ea43866078c5407e05a04b07da6905346407d24d07ce7cc3607c87084807c263052869c7ba5246187b45106f469041070875051872c58043879e79c48861073850c6786f03f078c78a5047304b0500700,
    0x4608207c85a07a86c04c88707e059c6b886859472c7e03c085e85c5288585a057c8528505886407804b07987e045084083e5106e469057876c8325706886305008288264508228204387bc6685647988144e057080e5587a86e04408046d8554,
    0x78c5707bc8f84808f48885108ee7205f08e88885285a08e05e88dc8da4b08706c05dc8706405dc8ca8104f87008c25c48be8bc4a06908405cc8206e05108ac7685c46e88a452887289e3f089a8345b87ec6d85407507bc5b26308285ac882744,
    0x78081c6507809766489109704208dc96a5a08f86c063080a95e5c07789586389547084e094e94c5a09487085409428c46246908a06247e09344e087092e5e892a6305789249225a074891c5108808584b08988346087bc738600906904600730,
    0x6a89fc6c06309f69f469c7f09ee5289ea9844e09409e26908047d06589d88e868c7d88646549009485309c69605408d47c86789589246786908e86749489ac4b09a884066c9a270066891c99a5107a88ac5e892498e510828988654984798654,
    0xa7e590a7a8f4678a74848654a6e9c05e8780a666eca62a605708dc9606e4a567e86e09b47e06d8780a486d894c9d84b09d8a3c6c0a388286308b8a306188209906609a0888560a20a1e6bc9487305a09a0a126b47f899c6b0894960510910930,
    0x8c8a80750ac4960500af2af0744aec7e05e8ae6ae47408b097472c948ad85a0a6ca20690ace75072c9c4a5072c7e0ac0618abca505a09d8ab466884088871caaaaa8708870918714a9e8705a0a98a965e8a92870680a20a8a690690a84630a80,
    0x798ac0b7a6e09289cc7a0af0b6e5a0af8ad4678b64820794af0b5c6c07b0b5678ca68b50600a3c984774b46900744ad4b3e6608989c0690a8cac85f0990b2c770b288e8768b228706c08e0b1a764a60b14510b10a686e0a008c0758870b02750,
    0xb88708bfa9907f8bf49487f48a0b7c7e0be8ac8540b20be07e8bdc9787e0a20ae07e0898bce750bcaa14630b2cbc2740b409605a0bb8bb6798958b407c89d8b28630af8a8c7bcab07807bcb9ab98738940b92678a78b8c620b88a987ac9d8870,
    0xab0bdc690bf4c7684cc727e0848c6caa08409d8bac708c60c5e690c5abd07989609d8834bb0bdc830900a80828bd0c405a0b40bb86f0bc89c481cc30c2e81c840b04780c24b28630b98a5c810b649a880caf0c106e49a0c0a750c06b40640a44,
    0x8a8870cfa870cf6c6c600cf09d889cceaa50894ce4ce2750a48c60890a50c186c0ad4c00888c40a28884cc6aec7bca30bb887ccbacb85a0cb4cb2804be09107e8ad4c307b0a18c30864c9cac8690b68c947e0c90a086c0af8c88858a00c82780,
    0xac88fca80d788f49c0c30870ca8b7c720d68cf08dccb8aa0798c1cc48840aa8d548dcb64d4e710cd0c847f8ccc9007e0d3ed3c8d0a90c60738ca8bf4708d2cd2a8c4a20a80828d20d1e8b8960b348b8c40d126f0d0ec00750c949a07d0d02d00,
    0xdfedfc950bd0960948df2d748c0a50be8944de6de4750b40d68750ddab10938dd4dd2924960dcc848dc8dc6730ca8bc4840dbca20924db6c087c8af0d20918daac90740bacda2914c58a008dcd5eb7c870ac8ce4840d8cd8a5a0d86d84900d80,
    0x9a8e7cd206c0bdce74990e70b8899ce6ab40998a50dc8990d38e5c690e58e5698cd80b70870c3ce4a8f0a80d20980dc0c30798e3ace4978e34b58810e2ed5c870af0e268c0ac8e20780e1cd68960e16990960cf0d98870b38e08798d80d20770,
    0xd989fcae0ef89f8ccce70780eeeeec948d84a20960e58db09b4be0eda870e38ed46e0ed0de09d8ca8bd0900decec29d4bb8b7c9cceb8eb67d0e38eb0858cc0bb89b4ce4dec9c09f0dc8930e9ae107b0e94b408c0e8eb90900e4ce86828b98e04,
    0xf7eb40a50e80ee8a4ca80ef4a44dfcf6a830f66d2c960ec4c48948f5af58780c30f52a34f4ef4c7e0bd0f46a2cf42af0a28ebcd08a20b40e40a20f30d686c0dc0f28a14f24bb8a14cccea0a10c10f16870e20bd0800f0cf0aa04f06c00870e44]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem totientWords_eq (row : Fin 31) :
    Nat.digits 4096 (totientWords.getD row.val 0) =
      (List.range 64).map (fun j => fastTotient 16 (2 * (64 * row.val + j) + 1)) := by
  fin_cases row <;> decide +kernel

private def cachedTotient (n : ℕ) : ℕ :=
  if n < 3968 ∧ n % 2 = 1 then
    totientWords.getD (n / 2 / 64) 0 / 4096 ^ (n / 2 % 64) % 4096
  else fastTotient 16 n

private theorem cachedTotient_eq (n : ℕ) : cachedTotient n = n.totient := by
  by_cases h : n < 3968 ∧ n % 2 = 1
  · let row : Fin 31 := ⟨n / 2 / 64, by omega⟩
    let col := n / 2 % 64
    have hc : col < 64 := by dsimp [col]; omega
    have index : 2 * (64 * row.val + col) + 1 = n := by
      dsimp [row, col]
      omega
    have digit := Nat.getD_digits (totientWords.getD row.val 0) col (by decide : 1 < 4096)
    rw [totientWords_eq row] at digit
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc,
      Option.map_some, Option.getD_some, index, fastTotient_eq] at digit
    rw [cachedTotient, if_pos h]
    exact digit.symm
  · rw [cachedTotient, if_neg h, fastTotient_eq]

private def distinctFrom : List ℕ → ℕ → List ℕ
  | [], _ => []
  | v :: vs, seen =>
    if seen.testBit v then distinctFrom vs seen
    else v :: distinctFrom vs (seen ||| 2 ^ v)

private theorem mem_distinctFrom (x : ℕ) (xs : List ℕ) (seen : ℕ) :
    x ∈ distinctFrom xs seen ↔ x ∈ xs ∧ seen.testBit x = false := by
  induction xs generalizing seen with
  | nil => simp [distinctFrom]
  | cons v vs ih =>
    by_cases equal : x = v
    · subst v
      cases h : seen.testBit x <;> simp [distinctFrom, ih, h]
    · have reverse : v ≠ x := Ne.symm equal
      cases h : seen.testBit v <;>
        simp [distinctFrom, ih, h, equal, reverse, Nat.testBit_two_pow]

/-- Apply one layer to each distinct output of the layers farther inside.
A zero accumulator also accounts for a horizon ending before this layer. -/
private def advance (lower start : ℕ) (inner : List ℕ) : List ℕ :=
  let outer := distinctFrom (inner.map (fun v => cachedTotient (2 * start + 1 + v))) 0
  if lower ≤ start then 0 :: outer else outer

private def values (lower : ℕ) : ℕ → ℕ → List ℕ
  | 0, start => if lower ≤ start then [0] else []
  | fuel + 1, start => advance lower start (values lower fuel (start + 1))

private def extend (lower : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, inner => inner
  | depth + 1, start, inner => advance lower start (extend lower depth (start + 1) inner)

private theorem extend_values (lower depth fuel start : ℕ) :
    extend lower depth start (values lower fuel (start + depth)) =
      values lower (depth + fuel) start := by
  induction depth generalizing start with
  | zero => simp [extend]
  | succ depth ih =>
    rw [show depth + 1 + fuel = depth + fuel + 1 by omega, values, extend]
    rw [show start + (depth + 1) = start + 1 + depth by omega, ih]

private theorem mem_values (lower fuel start len : ℕ)
    (within : len ≤ fuel) (allowed : lower ≤ start + len) :
    nest ((List.range' start len).map (fun i => 2 * i + 1)) ∈ values lower fuel start := by
  induction fuel generalizing start len with
  | zero =>
    have h : len = 0 := by omega
    subst len
    simp [values, nest, show lower ≤ start by omega]
  | succ fuel ih =>
    cases len with
    | zero => simp [values, advance, nest, show lower ≤ start by omega]
    | succ len =>
      rw [List.range'_succ, List.map_cons, nest, values, advance]
      have tail := ih (start + 1) len (by omega) (by omega)
      have head : (2 * start + 1 + nest ((List.range' (start + 1) len).map
          (fun i => 2 * i + 1))).totient ∈
          distinctFrom ((values lower fuel (start + 1)).map
            (fun v => cachedTotient (2 * start + 1 + v))) 0 := by
        apply (mem_distinctFrom _ _ _).mpr
        exact ⟨List.mem_map.mpr ⟨_, tail, cachedTotient_eq _⟩, Nat.zero_testBit _⟩
      split_ifs with h
      · exact List.mem_cons_of_mem _ head
      · exact head

/- The checkpoints record the distinct accumulator values every sixteen layers.
Each equality checks only the layers since the previous checkpoint. -/

set_option maxRecDepth 4096 in
private theorem checkpoint_1_399 : values 1 0 399 = [0] := by decide

set_option maxRecDepth 4096 in
private theorem checkpoint_1_383 :
    values 1 (16 + 0) 383 =
      [0, 696, 1224, 1486, 2880, 2240, 1680, 2420, 2926, 2530, 4716, 2856, 1944, 5280, 2120] := by
  rw [← extend_values 1 16 0 383]
  rw [show 383 + 16 = 399 by decide, checkpoint_1_399]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_367 :
    values 1 (16 + 16) 367 =
      [0, 336, 720, 1512, 2484, 3690, 1416, 2600, 1392, 2248, 2544, 2016, 1560, 2520, 2216, 3390, 3342, 3160, 4812, 4176, 6006, 4656, 7000, 2176, 2904, 2760] := by
  rw [← extend_values 1 16 16 367]
  rw [show 367 + 16 = 383 by decide, checkpoint_1_383]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_351 :
    values 1 (16 + 32) 351 =
      [0, 648, 576, 1000, 1656, 1470, 1376, 3202, 2464, 2718, 1560, 2178, 1980, 4384, 2632, 1600, 3744, 2760, 2112, 3582, 2448, 3696, 2248, 3670, 2142, 1944, 3960, 4462] := by
  rw [← extend_values 1 16 32 351]
  rw [show 351 + 16 = 367 by decide, checkpoint_1_367]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_335 :
    values 1 (16 + 48) 335 =
      [0, 600, 1248, 1560, 2110, 2136, 2310, 2184, 4012, 2686, 2520, 2688, 1680, 4672, 3432, 3358, 3000, 3960, 2938, 2664, 1800, 1920, 3552, 4320, 4126, 2640, 2880, 3420, 2392, 2728, 1848] := by
  rw [← extend_values 1 16 48 335]
  rw [show 335 + 16 = 351 by decide, checkpoint_1_351]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_319 :
    values 1 (16 + 64) 319 =
      [0, 420, 1278, 1792, 720, 2064, 1500, 2238, 2398, 3258, 2016, 2024, 1848, 2962, 2790, 1680, 1920, 3538, 2760, 2344, 3078, 2568, 1992, 1860, 3384, 4908, 2136, 1944, 2048, 4078] := by
  rw [← extend_values 1 16 64 319]
  rw [show 319 + 16 = 335 by decide, checkpoint_1_335]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_303 :
    values 1 (16 + 80) 303 =
      [0, 606, 880, 1288, 2436, 1830, 3016, 1184, 1872, 3606, 3342, 2224, 2686, 4968, 2968, 2178, 3876, 4512, 3916, 4296, 4320, 2766, 3766, 1470, 3760, 2052, 3360, 2286] := by
  rw [← extend_values 1 16 80 303]
  rw [show 303 + 16 = 319 by decide, checkpoint_1_319]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_287 :
    values 1 (16 + 96) 287 =
      [0, 440, 1150, 1008, 1560, 1906, 2520, 2904, 2112, 1920, 4824, 1752, 2184, 1944, 2760, 2136, 4080, 4320, 2842, 2944, 2144, 3346, 2662, 2686, 1810, 4344, 1056, 2280, 4750, 4282, 1746, 1440] := by
  rw [← extend_values 1 16 96 287]
  rw [show 287 + 16 = 303 by decide, checkpoint_1_303]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_271 :
    values 1 (16 + 112) 271 =
      [0, 360, 480, 1540, 1992, 972, 2736, 1400, 1980, 2464, 1080, 1440, 1932, 4180, 1536, 1800, 2446, 2080, 2592, 2360, 1512, 5178, 1752, 984, 1416, 2680, 2224, 1920, 3000, 2120, 1104, 2248, 3342] := by
  rw [← extend_values 1 16 112 271]
  rw [show 271 + 16 = 287 by decide, checkpoint_1_287]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_255 :
    values 1 (16 + 128) 255 =
      [0, 432, 664, 1122, 1170, 936, 1000, 1656, 1278, 2398, 1240, 1560, 2130, 2206, 4048, 2688, 3652, 1512, 1872, 1624, 4192, 5256, 2710, 2400, 1224, 2052, 2310, 1248, 2718, 2886, 1632, 2680, 5232, 1008, 3960, 1752] := by
  rw [← extend_values 1 16 128 255]
  rw [show 255 + 16 = 271 by decide, checkpoint_1_271]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_239 :
    values 1 (16 + 144) 239 =
      [0, 478, 910, 576, 1278, 2410, 1248, 1440, 1080, 2350, 1512, 1860, 1800, 1184, 1640, 1102, 2280, 3432, 1992, 3520, 2398, 2760, 2062, 2712, 1704, 1870, 1822, 2184, 2856, 3250, 1400, 2088, 2818, 2420, 2016] := by
  rw [← extend_values 1 16 144 239]
  rw [show 239 + 16 = 255 by decide, checkpoint_1_255]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_223 :
    values 1 (16 + 160) 223 =
      [0, 296, 712, 672, 1016, 1656, 1416, 1542, 1392, 1848, 2728, 1008, 1980, 2736, 1864, 2544, 2086, 2142, 864, 1880, 1640, 1464, 1728, 1384, 2886, 1080, 4002, 2016, 2350, 3120, 2384, 3160, 920] := by
  rw [← extend_values 1 16 160 223]
  rw [show 223 + 16 = 239 by decide, checkpoint_1_239]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_207 :
    values 1 (16 + 176) 207 =
      [0, 328, 690, 984, 1128, 1458, 1278, 1360, 1440, 2344, 2268, 2592, 1120, 1936, 2916, 1056, 1368, 2040, 1512, 2502, 2112, 2422, 1152, 1384, 4144, 1312, 2662, 1008] := by
  rw [← extend_values 1 16 176 207]
  rw [show 207 + 16 = 223 by decide, checkpoint_1_223]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_191 :
    values 1 (16 + 192) 191 =
      [0, 382, 528, 886, 776, 1056, 1128, 864, 576, 1102, 2110, 1992, 1120, 3190, 1224, 1272, 1080, 2038, 2440, 920, 1870, 2940, 4200, 768, 1600, 2280, 1570, 2232] := by
  rw [← extend_values 1 16 192 191]
  rw [show 191 + 16 = 207 by decide, checkpoint_1_207]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_175 :
    values 1 (16 + 208) 175 =
      [0, 216, 648, 512, 792, 600, 1150, 1446, 1400, 1056, 576, 776, 1782, 1620, 1200, 972, 2592, 840, 1542, 1296, 2992, 1352, 1112, 2350, 2340, 744] := by
  rw [← extend_values 1 16 208 175]
  rw [show 175 + 16 = 191 by decide, checkpoint_1_191]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_159 :
    values 1 (16 + 224) 159 =
      [0, 280, 348, 520, 1200, 1000, 1248, 480, 1620, 840, 990, 1560, 1260, 1038, 1432, 1288, 864, 1746, 1224, 2038, 2376, 1086, 2028] := by
  rw [← extend_values 1 16 224 159]
  rw [show 159 + 16 = 175 by decide, checkpoint_1_175]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_143 :
    values 1 (16 + 240) 143 =
      [0, 240, 504, 718, 576, 672, 1282, 936, 1080, 1486, 1656, 1438, 864, 1128, 1224, 1160, 1536, 1012, 1008, 1584, 1210, 2400, 3552, 720] := by
  rw [← extend_values 1 16 240 143]
  rw [show 143 + 16 = 159 by decide, checkpoint_1_159]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_127 :
    values 1 (16 + 256) 127 =
      [0, 128, 432, 360, 792, 648, 756, 480, 1384, 696, 704, 2520, 896, 1662, 1446, 1440, 612, 744, 1080, 720, 2382, 1740, 936] := by
  rw [← extend_values 1 16 256 127]
  rw [show 127 + 16 = 143 by decide, checkpoint_1_143]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_111 :
    values 1 (16 + 272) 111 =
      [0, 222, 294, 528, 546, 520, 750, 664, 600, 1248, 712, 1188, 480, 1302, 1080, 552, 990, 936, 1422, 1668, 1024, 504] := by
  rw [← extend_values 1 16 272 111]
  rw [show 111 + 16 = 127 by decide, checkpoint_1_127]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_95 :
    values 1 (16 + 288) 95 =
      [0, 190, 382, 462, 528, 392, 658, 690, 512, 1428, 910, 862, 640, 1152, 924, 720, 584, 960, 718] := by
  rw [← extend_values 1 16 288 95]
  rw [show 95 + 16 = 111 by decide, checkpoint_1_111]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_79 :
    values 1 (16 + 304) 79 =
      [0, 104, 192, 296, 240, 456, 1086, 392, 816, 812, 432, 1128, 900, 966, 440, 1140, 984, 632, 696, 792, 760, 480, 756] := by
  rw [← extend_values 1 16 304 79]
  rw [show 79 + 16 = 95 by decide, checkpoint_1_95]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_63 :
    values 1 (16 + 320) 63 =
      [0, 126, 210, 294, 448, 224, 592, 462, 264, 1092, 546, 296, 648, 400, 736, 1296, 1116, 432, 936, 1438, 630, 392, 990, 1056, 918] := by
  rw [← extend_values 1 16 320 63]
  rw [show 63 + 16 = 79 by decide, checkpoint_1_79]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_47 :
    values 1 (16 + 336) 47 =
      [0, 72, 190, 250, 216, 238, 296, 280, 328, 288, 306, 360, 346, 430, 600, 440, 696, 792, 264, 336] := by
  rw [← extend_values 1 16 336 47]
  rw [show 47 + 16 = 63 by decide, checkpoint_1_63]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_31 :
    values 1 (16 + 352) 31 =
      [0, 36, 72, 192, 198, 120, 132, 224, 264, 324, 200, 448, 288, 262, 630] := by
  rw [← extend_values 1 16 352 31]
  rw [show 31 + 16 = 47 by decide, checkpoint_1_47]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_15 :
    values 1 (16 + 368) 15 =
      [0, 30, 32, 66, 108, 78, 120, 88, 126, 156, 102, 162, 96, 132, 252, 220, 262, 150] := by
  rw [← extend_values 1 16 368 15]
  rw [show 15 + 16 = 31 by decide, checkpoint_1_31]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_1_0 :
    values 1 (15 + 384) 0 =
      [1, 2, 6, 12, 18, 22, 42, 72, 20, 48, 108, 36, 96] := by
  rw [← extend_values 1 15 384 0]
  rw [show 0 + 15 = 15 by decide, checkpoint_1_15]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_399 : values 320 0 399 = [0] := by decide

set_option maxRecDepth 4096 in
private theorem checkpoint_320_383 :
    values 320 (16 + 0) 383 =
      [0, 696, 1224, 1486, 2880, 2240, 1680, 2420, 2926, 2530, 4716, 2856, 1944, 5280, 2120] := by
  rw [← extend_values 320 16 0 383]
  rw [show 383 + 16 = 399 by decide, checkpoint_320_399]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_367 :
    values 320 (16 + 16) 367 =
      [0, 336, 720, 1512, 2484, 3690, 1416, 2600, 1392, 2248, 2544, 2016, 1560, 2520, 2216, 3390, 3342, 3160, 4812, 4176, 6006, 4656, 7000, 2176, 2904, 2760] := by
  rw [← extend_values 320 16 16 367]
  rw [show 367 + 16 = 383 by decide, checkpoint_320_383]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_351 :
    values 320 (16 + 32) 351 =
      [0, 648, 576, 1000, 1656, 1470, 1376, 3202, 2464, 2718, 1560, 2178, 1980, 4384, 2632, 1600, 3744, 2760, 2112, 3582, 2448, 3696, 2248, 3670, 2142, 1944, 3960, 4462] := by
  rw [← extend_values 320 16 32 351]
  rw [show 351 + 16 = 367 by decide, checkpoint_320_367]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_335 :
    values 320 (16 + 48) 335 =
      [0, 600, 1248, 1560, 2110, 2136, 2310, 2184, 4012, 2686, 2520, 2688, 1680, 4672, 3432, 3358, 3000, 3960, 2938, 2664, 1800, 1920, 3552, 4320, 4126, 2640, 2880, 3420, 2392, 2728, 1848] := by
  rw [← extend_values 320 16 48 335]
  rw [show 335 + 16 = 351 by decide, checkpoint_320_351]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_319 :
    values 320 (16 + 64) 319 =
      [420, 1278, 1792, 720, 2064, 1500, 2238, 2398, 3258, 2016, 2024, 1848, 2962, 2790, 1680, 1920, 3538, 2760, 2344, 3078, 2568, 1992, 1860, 3384, 4908, 2136, 1944, 2048, 4078] := by
  rw [← extend_values 320 16 64 319]
  rw [show 319 + 16 = 335 by decide, checkpoint_320_335]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_303 :
    values 320 (16 + 80) 303 =
      [3876, 4512, 3916, 4296, 4320, 2766, 3766, 1470, 3760, 2052, 3360, 4968, 2286] := by
  rw [← extend_values 320 16 80 303]
  rw [show 303 + 16 = 319 by decide, checkpoint_320_319]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_287 :
    values 320 (16 + 96) 287 =
      [1056, 2280, 2184, 4750, 3346, 1810, 2842, 2760, 4282, 1746, 2686, 1440] := by
  rw [← extend_values 320 16 96 287]
  rw [show 287 + 16 = 303 by decide, checkpoint_320_303]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_271 :
    values 320 (16 + 112) 271 =
      [2248, 1920, 2224, 3342, 3000, 2120, 1992, 2080, 2446, 2680] := by
  rw [← extend_values 320 16 112 271]
  rw [show 271 + 16 = 287 by decide, checkpoint_320_287]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_255 :
    values 320 (16 + 128) 255 =
      [5256, 1752, 2052, 1000, 1624, 2718, 1248, 3960] := by
  rw [← extend_values 320 16 128 255]
  rw [show 255 + 16 = 271 by decide, checkpoint_320_271]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_239 :
    values 320 (16 + 144) 239 =
      [2856, 1860, 3520, 3432, 2088, 1400, 2016] := by
  rw [← extend_values 320 16 144 239]
  rw [show 239 + 16 = 255 by decide, checkpoint_320_255]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_223 :
    values 320 (16 + 160) 223 =
      [2086, 2350, 1640, 864, 3160, 920] := by
  rw [← extend_values 320 16 160 223]
  rw [show 223 + 16 = 239 by decide, checkpoint_320_239]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_207 :
    values 320 (16 + 176) 207 =
      [1368, 1312, 1512, 1384, 1008] := by
  rw [← extend_values 320 16 176 207]
  rw [show 207 + 16 = 223 by decide, checkpoint_320_223]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_191 :
    values 320 (16 + 192) 191 =
      [768, 2280, 1600, 2232, 2440] := by
  rw [← extend_values 320 16 192 191]
  rw [show 191 + 16 = 207 by decide, checkpoint_320_207]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_175 :
    values 320 (16 + 208) 175 =
      [972, 1620, 744, 840] := by
  rw [← extend_values 320 16 208 175]
  rw [show 175 + 16 = 191 by decide, checkpoint_320_191]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_159 :
    values 320 (16 + 224) 159 =
      [1086, 1746, 864] := by
  rw [← extend_values 320 16 224 159]
  rw [show 159 + 16 = 175 by decide, checkpoint_320_175]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_143 :
    values 320 (16 + 240) 143 =
      [1536, 2400, 1438] := by
  rw [← extend_values 320 16 240 143]
  rw [show 143 + 16 = 159 by decide, checkpoint_320_159]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_127 :
    values 320 (16 + 256) 127 =
      [720, 1740, 1446] := by
  rw [← extend_values 320 16 256 127]
  rw [show 127 + 16 = 143 by decide, checkpoint_320_143]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_111 :
    values 320 (16 + 272) 111 =
      [480, 1188, 712] := by
  rw [← extend_values 320 16 272 111]
  rw [show 111 + 16 = 127 by decide, checkpoint_320_127]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_95 :
    values 320 (16 + 288) 95 =
      [720, 862] := by
  rw [← extend_values 320 16 288 95]
  rw [show 95 + 16 = 111 by decide, checkpoint_320_111]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_79 :
    values 320 (16 + 304) 79 =
      [480, 696] := by
  rw [← extend_values 320 16 304 79]
  rw [show 79 + 16 = 95 by decide, checkpoint_320_95]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_63 :
    values 320 (16 + 320) 63 =
      [918, 630] := by
  rw [← extend_values 320 16 320 63]
  rw [show 63 + 16 = 79 by decide, checkpoint_320_79]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_47 :
    values 320 (16 + 336) 47 =
      [600, 696] := by
  rw [← extend_values 320 16 336 47]
  rw [show 47 + 16 = 63 by decide, checkpoint_320_63]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_31 :
    values 320 (16 + 352) 31 =
      [200] := by
  rw [← extend_values 320 16 352 31]
  rw [show 31 + 16 = 47 by decide, checkpoint_320_47]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_15 :
    values 320 (16 + 368) 15 =
      [162] := by
  rw [← extend_values 320 16 368 15]
  rw [show 15 + 16 = 31 by decide, checkpoint_320_31]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checkpoint_320_0 :
    values 320 (15 + 384) 0 =
      [20] := by
  rw [← extend_values 320 15 384 0]
  rw [show 0 + 15 = 15 by decide, checkpoint_320_15]
  decide +kernel

private theorem short_values :
    (values 1 399 0).all (fun v =>
      decide (v ∈ ({1, 2, 6, 12, 18, 20, 22, 36, 42, 48, 72, 96, 108} : Finset ℕ))) = true := by
  rw [show values 1 399 0 = _ from checkpoint_1_0]
  decide

private theorem stable_values : values 320 399 0 = [20] := checkpoint_320_0

theorem OMA.solution : OMA.R_oeis_a380415_R2.H1 := by
  intro n hn upper
  have mem (lower : ℕ) (h : lower ≤ n) : a n ∈ values lower 399 0 := by
    unfold a
    rw [List.range_eq_range']
    exact mem_values lower 399 0 n (by omega) (by omega)
  refine ⟨of_decide_eq_true (List.all_eq_true.mp short_values _ (mem 1 hn)), fun h => ?_⟩
  simpa only [stable_values, List.mem_singleton] using mem 320 h
