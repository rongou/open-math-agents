import OMAReductions.R_oeis_a000720_R1

namespace OMA.R_oeis_a000720_R1_H2_R1

private lemma prime_seventeen : Nat.Prime 17 := by
  refine Nat.prime_def_lt'.mpr ⟨by omega, fun m hm2 hmlt => ?_⟩
  have hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨
      m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma prime_17_of_sieve {n : ℕ} (hn : n ≤ 300)
    (hs : (2 ≤ n && (n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 || n == 17 ||
      (n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 && n % 13 != 0 && n % 17 != 0))) = true) :
    Nat.Prime n := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hs
  rcases hs with ⟨hn2, hdisj⟩
  rcases hdisj with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
      ⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact Nat.prime_five
  · decide
  · decide
  · decide
  · exact prime_seventeen
  · by_contra hnp
    have hqp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hsq : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hlt19 : n.minFac < 19 := by nlinarith
    have hge2 := hqp.two_le
    have hcases : n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ n.minFac = 5 ∨ n.minFac = 6 ∨
        n.minFac = 7 ∨ n.minFac = 8 ∨ n.minFac = 9 ∨ n.minFac = 10 ∨ n.minFac = 11 ∨
        n.minFac = 12 ∨ n.minFac = 13 ∨ n.minFac = 14 ∨ n.minFac = 15 ∨ n.minFac = 16 ∨
        n.minFac = 17 ∨ n.minFac = 18 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hdvd
    · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact h3 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact h2 (Nat.mod_eq_zero_of_dvd (dvd_trans (by omega : 2 ∣ 4) hdvd))
    · exact h5 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact h2 (Nat.mod_eq_zero_of_dvd (dvd_trans (by omega : 2 ∣ 6) hdvd))
    · exact h7 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact h2 (Nat.mod_eq_zero_of_dvd (dvd_trans (by omega : 2 ∣ 8) hdvd))
    · exact h3 (Nat.mod_eq_zero_of_dvd (dvd_trans (by omega : 3 ∣ 9) hdvd))
    · exact h2 (Nat.mod_eq_zero_of_dvd (dvd_trans (by omega : 2 ∣ 10) hdvd))
    · exact h11 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact h2 (Nat.mod_eq_zero_of_dvd (dvd_trans (by omega : 2 ∣ 12) hdvd))
    · exact h13 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact h2 (Nat.mod_eq_zero_of_dvd (dvd_trans (by omega : 2 ∣ 14) hdvd))
    · exact h3 (Nat.mod_eq_zero_of_dvd (dvd_trans (by omega : 3 ∣ 15) hdvd))
    · exact h2 (Nat.mod_eq_zero_of_dvd (dvd_trans (by omega : 2 ∣ 16) hdvd))
    · exact h17 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact h2 (Nat.mod_eq_zero_of_dvd (dvd_trans (by omega : 2 ∣ 18) hdvd))

private lemma lt_two_pow_of_bits_false :
    ∀ N n : ℕ, (∀ j : ℕ, N ≤ j → n.testBit j = false) → n < 2 ^ N := by
  intro N
  induction N with
  | zero =>
      intro n h
      have hn0 : n = 0 := Nat.eq_of_testBit_eq (fun j => by simp [h j (by omega)])
      subst hn0
      simp
  | succ N ih =>
      intro n h
      have hdiv : n / 2 < 2 ^ N := by
        apply ih
        intro j hj
        rw [Nat.testBit_div_two]
        exact h (j + 1) (by omega)
      rw [pow_succ']
      omega

private lemma list_nodup_range' (s n : ℕ) : (List.range' s n).Nodup := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
      rw [List.range'_succ]
      refine List.nodup_cons.mpr ⟨?_, ih (s + 1)⟩
      intro hmem
      rw [List.mem_range'] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      omega

private lemma pi_list_le_primeCounting :
    ∀ k : Fin 42, ([47, 47, 47, 48, 48, 49, 50, 50, 51, 51, 51, 52, 53, 53, 53, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 56, 57, 58, 58, 58, 59, 59, 60, 61, 61, 61, 61, 61, 62, 62, 62, 62] : List ℕ)[k.val]'(by simp) ≤ Nat.primeCounting (218 + 2 * k.val) := by
  have hdec : (List.range' 0 42).all (fun k =>
      ([47, 47, 47, 48, 48, 49, 50, 50, 51, 51, 51, 52, 53, 53, 53, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 56, 57, 58, 58, 58, 59, 59, 60, 61, 61, 61, 61, 61, 62, 62, 62, 62] : List ℕ)[k]! ≤
        ((List.range' 0 (218 + 2 * k + 1)).filter (fun n =>
          2 ≤ n && (n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 || n == 17 ||
            (n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 && n % 13 != 0 && n % 17 != 0)))).length) = true := by
    decide +kernel
  intro k
  rw [List.all_eq_true] at hdec
  have hk := hdec k.val (List.mem_range'.mpr ⟨k.val, k.isLt, by omega⟩)
  simp only [decide_eq_true_eq] at hk
  have hget : ([47, 47, 47, 48, 48, 49, 50, 50, 51, 51, 51, 52, 53, 53, 53, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 56, 57, 58, 58, 58, 59, 59, 60, 61, 61, 61, 61, 61, 62, 62, 62, 62] : List ℕ)[k.val]! = ([47, 47, 47, 48, 48, 49, 50, 50, 51, 51, 51, 52, 53, 53, 53, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 56, 57, 58, 58, 58, 59, 59, 60, 61, 61, 61, 61, 61, 62, 62, 62, 62] : List ℕ)[k.val]'(by simp) := by
    simp
  rw [hget] at hk
  refine hk.trans ?_
  rw [← Nat.primesLE_card_eq_primeCounting]
  set primesL := (List.range' 0 (218 + 2 * k.val + 1)).filter (fun n =>
    2 ≤ n && (n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 || n == 17 ||
      (n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 && n % 13 != 0 && n % 17 != 0)))
  have hnodup : primesL.Nodup := (list_nodup_range' 0 _).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  apply Finset.card_le_card
  intro p hp
  rw [List.mem_toFinset, List.mem_filter, List.mem_range'] at hp
  obtain ⟨⟨i, hi, rfl⟩, hps⟩ := hp
  rw [Nat.mem_primesLE]
  have hle300 : 0 + 1 * i ≤ 300 := by have := k.isLt; omega
  exact ⟨by omega, prime_17_of_sieve hle300 hps⟩

private lemma pi_list_ge_47 : ∀ k : Fin 42, 47 ≤ ([47, 47, 47, 48, 48, 49, 50, 50, 51, 51, 51, 52, 53, 53, 53, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 56, 57, 58, 58, 58, 59, 59, 60, 61, 61, 61, 61, 61, 62, 62, 62, 62] : List ℕ)[k.val]'(by simp) := by
  decide

private lemma pi_list_le_62 : ∀ k : Fin 42, ([47, 47, 47, 48, 48, 49, 50, 50, 51, 51, 51, 52, 53, 53, 53, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 56, 57, 58, 58, 58, 59, 59, 60, 61, 61, 61, 61, 61, 62, 62, 62, 62] : List ℕ)[k.val]'(by simp) ≤ 62 := by
  decide

private lemma tree_all_eq_true (P : ℕ → Bool) :
    ∀ d r0 : ℕ,
      Nat.rec (motive := fun _ => ℕ → Bool) P (fun k rec r => rec r && rec (r + (1 <<< k))) d r0 = true ↔
        ∀ i < 2 ^ d, P (r0 + i) = true := by
  intro d
  induction d with
  | zero =>
      intro r0
      simp only [pow_zero]
      constructor
      · intro h i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa using h
      · intro h
        simpa using h 0 (by omega)
  | succ d ih =>
      intro r0
      change ((Nat.rec (motive := fun _ => ℕ → Bool) P (fun k rec r => rec r && rec (r + (1 <<< k))) d r0) &&
          (Nat.rec (motive := fun _ => ℕ → Bool) P (fun k rec r => rec r && rec (r + (1 <<< k))) d (r0 + (1 <<< d)))) = true ↔
        ∀ i < 2 ^ (d + 1), P (r0 + i) = true
      rw [Bool.and_eq_true, ih r0, ih (r0 + (1 <<< d))]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      have hsh : (1 <<< d) = 2 ^ d := by simp [Nat.shiftLeft_eq]
      constructor
      · rintro ⟨hL, hR⟩ i hi
        by_cases hid : i < 2 ^ d
        · exact hL i hid
        · have hi' : i - 2 ^ d < 2 ^ d := by omega
          have hadd : r0 + (1 <<< d) + (i - 2 ^ d) = r0 + i := by rw [hsh]; omega
          rw [← hadd]
          exact hR (i - 2 ^ d) hi'
      · intro h
        refine ⟨fun i hi => h i (by omega), fun i hi => ?_⟩
        have hadd : r0 + (1 <<< d) + i = r0 + (2 ^ d + i) := by rw [hsh]; omega
        rw [hadd]
        exact h (2 ^ d + i) (by omega)

private lemma maskOdd_eq_cop :
    ∀ d : ℕ, d < 15175 →
      Nat.testBit 0x2d029a6490cb4106c325261940b6894d325a6580c06996932ca45b40a6192930d820b4c24996502d22434c92994430da45a08b2906c12926434c961869325225948b28945221865b0c368169328845a44a4992d30d861944b4916422ca2134496994c20da65a0c90916d120a60b48b6086d30d225948a6894d325244b0c36196132ca44b0426982d12d86134cb09941225a2534892996c20d065a4c12806d129a24b4cb41825329265948b6814c325861a0436990930ca45a4486992d32c861348b4196520da2530c84996c305260a4cb28165129a4490ca6186d12d245148b60949325a64b0c32996902c845b4422890d329861b48b4992422d22514c96906c30da21a44b29145129a64a4c96106d32c065848b6090d305a25b0426996932c244344a6992522d841b0cb49865025a2134c968968305a6584ca2916d029844b4c36086932926494834890d125a6590c32914832ca41b40a6990c32d061a4c94986522ca25348961964309a25a4ca2916d129064a4cb6182530d245900b6884d124a6530c369969224a45b04a0992d225861b4c348965229a2514c84992c30da4584cb21168129a60b4436184d12d26584892894d324a65b0836196830c205b4486982d32d020b4cb49965229a0530c96906c10d86524cb29129101a64b44b2186d22c06514836894d221a65b0c349929324a41944a6812c32d861944a4994522da0524c96196830ca64a4832116d109a24b4ca2184d32d264948b68944325245b0c16986912ca05344a69921321861b4cb0916522d82524c16892c309a65a44b0912d128a6414cb6106c22d261900b4894d325a61a0c16896932ca45940a6192d30d801b4ca4196122d22434c16996410da45a0cb2904d129a64348b6186832526594892884d225825b0c368961328a45b44a4912d32d86184cb4912420da2134496994c30ca6524c92916d028a64b08b4186d305221948a6894d32526490c26996132ca45b04a6182912d86034c349961025a2534c92994c20d865a4832816c129264b4c94182d32d225948b68144321a61b0436914932c845a4486992d30c861b40b4196520ca2534c86996c20d264a0cb09165121a40b0cb6086d12d265148a68949325a45b0c32196922c844b4426892d129861b4cb0990522da2514896916c30d261a4492904d129a24a4c961865328265948b6014d305825a0c26992930c244b44a6992532c84130cb4986502da2530c949968305a61a4cb2816d02986494c26086d329245948b40909325a6490c36916812ca41b44a2990d32d861a4894996422c22534896186c30da25a4ca29165129264b4cb6106532d045808b6880d105a65304369969324a45344a2992d22d861b0c348965221a2134c94892c30da6584ca2916c129a40b44b6184932d26484816894d124a65b0832194930ca05b40a6992c32d060b4c94986522da0530c969864109a6524cb29169121864a4cb2182d20d06594036894d320a6530c34992922ca45904a4912c325861b44b4894522da2504c86996c30ca45a48b21169109a24b4c26186d12d264948b28945325a45b0836986812c245344869829325821b4cb0996522982534c16816c309865a4cb0912d109a64944b6106c32c261140b6894d225a65a0c149969324a41b40a6092d30d82194ca4996522d20434c96196030da44a0c32906d129a6434cb21849325265948b2894c225065b0c168869328a05b44a4992532986194cb4916422d82124496990c30da65a4492916d128a64348b6186d20d225908a4894d325260b0c36896132ca45904a6982d12d84134cb41961225a2434c12996c00d865a4c32814d129a64b48b4182c32d26594896804c325a21b04369941328a45a4486912d32c861a48b4192520da2534486996c30c26424cb29165029a44b0cb4186d125261148b68949325a6590c22996922c845b44260929329860b4c34992502da2514c92914c30da61a40b2914c129264a4c96186d32c225948b60945301a25b0c26916932c044a44a6992530d841b04b4986502ca2534c969968205a65a0cb0916d021860b4c36086d329265948a4890d325a4590c36116832ca40b4426990d12d861a4c90994522ca2534896196c30d225a4c82906d129224b4cb61865329245908b6804d12586520c369929304a45b44a2992d22c86134c348965229a2530c94992c305a6184cb2816c129a60944a6184d32d245848960949324a64b0836196910ca05b44a2990d32d060b48b4996422d20530c96986c10da2524cb29161121a64b4cb2106d22d06584836890d301a65b0434992932ca45144a6912c22d861b04b49945225a2124c96896c30ca65848a2116d109a04b4ca6186932d264948368945125a45b0c32984912ca45340a69928325061b4c90986522d82534c168964309a65a4cb0912d12986484cb6102c30d261940b6894d324a6520c16996922ca45b00a4192d305821b4ca4896522d22414c86996430da45a0cb21069129a6434c361869125265948b2894d225865b08368968328245b4484982d32d82194cb49164229a2134496914c30d865a4c92912d108a64b40b6186d30c225148a6894d225264b0c349961324a41b04a6882d12d86114ca49961225a0534c92196820d864a4c32816d129a64b4cb01 d =
        ((2 * d + 1) % 2 != 0 && (2 * d + 1) % 3 != 0 && (2 * d + 1) % 5 != 0 &&
         (2 * d + 1) % 7 != 0 && (2 * d + 1) % 11 != 0 && (2 * d + 1) % 13 != 0) := by
  have htree : Nat.rec (motive := fun _ => ℕ → Bool)
      (fun d => !(d < 15175) ||
        (Nat.testBit 0x2d029a6490cb4106c325261940b6894d325a6580c06996932ca45b40a6192930d820b4c24996502d22434c92994430da45a08b2906c12926434c961869325225948b28945221865b0c368169328845a44a4992d30d861944b4916422ca2134496994c20da65a0c90916d120a60b48b6086d30d225948a6894d325244b0c36196132ca44b0426982d12d86134cb09941225a2534892996c20d065a4c12806d129a24b4cb41825329265948b6814c325861a0436990930ca45a4486992d32c861348b4196520da2530c84996c305260a4cb28165129a4490ca6186d12d245148b60949325a64b0c32996902c845b4422890d329861b48b4992422d22514c96906c30da21a44b29145129a64a4c96106d32c065848b6090d305a25b0426996932c244344a6992522d841b0cb49865025a2134c968968305a6584ca2916d029844b4c36086932926494834890d125a6590c32914832ca41b40a6990c32d061a4c94986522ca25348961964309a25a4ca2916d129064a4cb6182530d245900b6884d124a6530c369969224a45b04a0992d225861b4c348965229a2514c84992c30da4584cb21168129a60b4436184d12d26584892894d324a65b0836196830c205b4486982d32d020b4cb49965229a0530c96906c10d86524cb29129101a64b44b2186d22c06514836894d221a65b0c349929324a41944a6812c32d861944a4994522da0524c96196830ca64a4832116d109a24b4ca2184d32d264948b68944325245b0c16986912ca05344a69921321861b4cb0916522d82524c16892c309a65a44b0912d128a6414cb6106c22d261900b4894d325a61a0c16896932ca45940a6192d30d801b4ca4196122d22434c16996410da45a0cb2904d129a64348b6186832526594892884d225825b0c368961328a45b44a4912d32d86184cb4912420da2134496994c30ca6524c92916d028a64b08b4186d305221948a6894d32526490c26996132ca45b04a6182912d86034c349961025a2534c92994c20d865a4832816c129264b4c94182d32d225948b68144321a61b0436914932c845a4486992d30c861b40b4196520ca2534c86996c20d264a0cb09165121a40b0cb6086d12d265148a68949325a45b0c32196922c844b4426892d129861b4cb0990522da2514896916c30d261a4492904d129a24a4c961865328265948b6014d305825a0c26992930c244b44a6992532c84130cb4986502da2530c949968305a61a4cb2816d02986494c26086d329245948b40909325a6490c36916812ca41b44a2990d32d861a4894996422c22534896186c30da25a4ca29165129264b4cb6106532d045808b6880d105a65304369969324a45344a2992d22d861b0c348965221a2134c94892c30da6584ca2916c129a40b44b6184932d26484816894d124a65b0832194930ca05b40a6992c32d060b4c94986522da0530c969864109a6524cb29169121864a4cb2182d20d06594036894d320a6530c34992922ca45904a4912c325861b44b4894522da2504c86996c30ca45a48b21169109a24b4c26186d12d264948b28945325a45b0836986812c245344869829325821b4cb0996522982534c16816c309865a4cb0912d109a64944b6106c32c261140b6894d225a65a0c149969324a41b40a6092d30d82194ca4996522d20434c96196030da44a0c32906d129a6434cb21849325265948b2894c225065b0c168869328a05b44a4992532986194cb4916422d82124496990c30da65a4492916d128a64348b6186d20d225908a4894d325260b0c36896132ca45904a6982d12d84134cb41961225a2434c12996c00d865a4c32814d129a64b48b4182c32d26594896804c325a21b04369941328a45a4486912d32c861a48b4192520da2534486996c30c26424cb29165029a44b0cb4186d125261148b68949325a6590c22996922c845b44260929329860b4c34992502da2514c92914c30da61a40b2914c129264a4c96186d32c225948b60945301a25b0c26916932c044a44a6992530d841b04b4986502ca2534c969968205a65a0cb0916d021860b4c36086d329265948a4890d325a4590c36116832ca40b4426990d12d861a4c90994522ca2534896196c30d225a4c82906d129224b4cb61865329245908b6804d12586520c369929304a45b44a2992d22c86134c348965229a2530c94992c305a6184cb2816c129a60944a6184d32d245848960949324a64b0836196910ca05b44a2990d32d060b48b4996422d20530c96986c10da2524cb29161121a64b4cb2106d22d06584836890d301a65b0434992932ca45144a6912c22d861b04b49945225a2124c96896c30ca65848a2116d109a04b4ca6186932d264948368945125a45b0c32984912ca45340a69928325061b4c90986522d82534c168964309a65a4cb0912d12986484cb6102c30d261940b6894d324a6520c16996922ca45b00a4192d305821b4ca4896522d22414c86996430da45a0cb21069129a6434c361869125265948b2894d225865b08368968328245b4484982d32d82194cb49164229a2134496914c30d865a4c92912d108a64b40b6186d30c225148a6894d225264b0c349961324a41b04a6882d12d86114ca49961225a0534c92196820d864a4c32816d129a64b4cb01 d ==
          ((2 * d + 1) % 2 != 0 && (2 * d + 1) % 3 != 0 && (2 * d + 1) % 5 != 0 &&
           (2 * d + 1) % 7 != 0 && (2 * d + 1) % 11 != 0 && (2 * d + 1) % 13 != 0)))
      (fun k rec r => rec r && rec (r + (1 <<< k))) 14 0 = true := by
    decide +kernel
  rw [tree_all_eq_true] at htree
  intro d hd
  have h := htree d (by have : d < 15175 := hd; omega)
  simp only [Nat.zero_add, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h
  rcases h with hge | heq
  · exact absurd hd hge
  · exact heq

private lemma spread6_lane (b : Fin 64) (m : Fin 6) :
    ((((b.val * 0x201008040201) &&& 0x4010040100401) >>> (10 * m.val)) &&& 0x3FF) =
      if b.val.testBit m.val then 1 else 0 := by
  revert b m
  decide

private lemma spread6_lt_2_60 (b : Fin 64) :
    ((b.val * 0x201008040201) &&& 0x4010040100401) < 2 ^ 60 := by
  revert b
  decide

private lemma onesMask_lane (k : Fin 42) :
    ((0x4010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401 >>> (10 * k.val)) &&& 0x3FF) = 1 := by
  revert k
  decide

private lemma onesMask_lt_1024_42 : 0x4010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401 < 1024 ^ 42 := by
  rw [show (1024 : ℕ) ^ 42 = (2 ^ 210) ^ 2 by rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_mul, ← pow_mul]]
  have h412 : 0x4010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401 < (2 ^ 206) ^ 2 := by decide
  have hpow : (2 ^ 206 : ℕ) ^ 2 ≤ (2 ^ 210) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by omega)) 2
  exact lt_of_lt_of_le h412 hpow

private lemma initS_lane (k : Fin 42) :
    ((0x7e9fa7e9fa7edfa7e9f97e5fa7e9f97e9f97e5fa7e9f97e5fa7e5f97e9f97e5fa7e5f97e5f97e9fa7e5f97e9f97e9fa7e5fa7e5f9 >>> (10 * k.val)) &&& 0x3FF) =
      511 - ([47, 47, 47, 48, 48, 49, 50, 50, 51, 51, 51, 52, 53, 53, 53, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 56, 57, 58, 58, 58, 59, 59, 60, 61, 61, 61, 61, 61, 62, 62, 62, 62] : List ℕ)[k.val]'(by simp) +
        ((Finset.Icc 1 (109 + k.val)).filter (fun d => Nat.testBit 0x2d029a6490cb4106c325261940b6894d325a6580c06996932ca45b40a6192930d820b4c24996502d22434c92994430da45a08b2906c12926434c961869325225948b28945221865b0c368169328845a44a4992d30d861944b4916422ca2134496994c20da65a0c90916d120a60b48b6086d30d225948a6894d325244b0c36196132ca44b0426982d12d86134cb09941225a2534892996c20d065a4c12806d129a24b4cb41825329265948b6814c325861a0436990930ca45a4486992d32c861348b4196520da2530c84996c305260a4cb28165129a4490ca6186d12d245148b60949325a64b0c32996902c845b4422890d329861b48b4992422d22514c96906c30da21a44b29145129a64a4c96106d32c065848b6090d305a25b0426996932c244344a6992522d841b0cb49865025a2134c968968305a6584ca2916d029844b4c36086932926494834890d125a6590c32914832ca41b40a6990c32d061a4c94986522ca25348961964309a25a4ca2916d129064a4cb6182530d245900b6884d124a6530c369969224a45b04a0992d225861b4c348965229a2514c84992c30da4584cb21168129a60b4436184d12d26584892894d324a65b0836196830c205b4486982d32d020b4cb49965229a0530c96906c10d86524cb29129101a64b44b2186d22c06514836894d221a65b0c349929324a41944a6812c32d861944a4994522da0524c96196830ca64a4832116d109a24b4ca2184d32d264948b68944325245b0c16986912ca05344a69921321861b4cb0916522d82524c16892c309a65a44b0912d128a6414cb6106c22d261900b4894d325a61a0c16896932ca45940a6192d30d801b4ca4196122d22434c16996410da45a0cb2904d129a64348b6186832526594892884d225825b0c368961328a45b44a4912d32d86184cb4912420da2134496994c30ca6524c92916d028a64b08b4186d305221948a6894d32526490c26996132ca45b04a6182912d86034c349961025a2534c92994c20d865a4832816c129264b4c94182d32d225948b68144321a61b0436914932c845a4486992d30c861b40b4196520ca2534c86996c20d264a0cb09165121a40b0cb6086d12d265148a68949325a45b0c32196922c844b4426892d129861b4cb0990522da2514896916c30d261a4492904d129a24a4c961865328265948b6014d305825a0c26992930c244b44a6992532c84130cb4986502da2530c949968305a61a4cb2816d02986494c26086d329245948b40909325a6490c36916812ca41b44a2990d32d861a4894996422c22534896186c30da25a4ca29165129264b4cb6106532d045808b6880d105a65304369969324a45344a2992d22d861b0c348965221a2134c94892c30da6584ca2916c129a40b44b6184932d26484816894d124a65b0832194930ca05b40a6992c32d060b4c94986522da0530c969864109a6524cb29169121864a4cb2182d20d06594036894d320a6530c34992922ca45904a4912c325861b44b4894522da2504c86996c30ca45a48b21169109a24b4c26186d12d264948b28945325a45b0836986812c245344869829325821b4cb0996522982534c16816c309865a4cb0912d109a64944b6106c32c261140b6894d225a65a0c149969324a41b40a6092d30d82194ca4996522d20434c96196030da44a0c32906d129a6434cb21849325265948b2894c225065b0c168869328a05b44a4992532986194cb4916422d82124496990c30da65a4492916d128a64348b6186d20d225908a4894d325260b0c36896132ca45904a6982d12d84134cb41961225a2434c12996c00d865a4c32814d129a64b48b4182c32d26594896804c325a21b04369941328a45a4486912d32c861a48b4192520da2534486996c30c26424cb29165029a44b0cb4186d125261148b68949325a6590c22996922c845b44260929329860b4c34992502da2514c92914c30da61a40b2914c129264a4c96186d32c225948b60945301a25b0c26916932c044a44a6992530d841b04b4986502ca2534c969968205a65a0cb0916d021860b4c36086d329265948a4890d325a4590c36116832ca40b4426990d12d861a4c90994522ca2534896196c30d225a4c82906d129224b4cb61865329245908b6804d12586520c369929304a45b44a2992d22c86134c348965229a2530c94992c305a6184cb2816c129a60944a6184d32d245848960949324a64b0836196910ca05b44a2990d32d060b48b4996422d20530c96986c10da2524cb29161121a64b4cb2106d22d06584836890d301a65b0434992932ca45144a6912c22d861b04b49945225a2124c96896c30ca65848a2116d109a04b4ca6186932d264948368945125a45b0c32984912ca45340a69928325061b4c90986522d82534c168964309a65a4cb0912d12986484cb6102c30d261940b6894d324a6520c16996922ca45b00a4192d305821b4ca4896522d22414c86996430da45a0cb21069129a6434c361869125265948b2894d225865b08368968328245b4484982d32d82194cb49164229a2134496914c30d865a4c92912d108a64b40b6186d30c225148a6894d225264b0c349961324a41b04a6882d12d86114ca49961225a0534c92196820d864a4c32816d129a64b4cb01 d = true)).card := by
  have hdec : (List.range' 0 42).all (fun i =>
      ((0x7e9fa7e9fa7edfa7e9f97e5fa7e9f97e9f97e5fa7e9f97e5fa7e5f97e9f97e5fa7e5f97e5f97e9fa7e5f97e9f97e9fa7e5fa7e5f9 >>> (10 * i)) &&& 0x3FF) ==
        511 - ([47, 47, 47, 48, 48, 49, 50, 50, 51, 51, 51, 52, 53, 53, 53, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 56, 57, 58, 58, 58, 59, 59, 60, 61, 61, 61, 61, 61, 62, 62, 62, 62] : List ℕ)[i]! +
          ((List.range' 1 (109 + i)).countP (fun d => Nat.testBit 0x2d029a6490cb4106c325261940b6894d325a6580c06996932ca45b40a6192930d820b4c24996502d22434c92994430da45a08b2906c12926434c961869325225948b28945221865b0c368169328845a44a4992d30d861944b4916422ca2134496994c20da65a0c90916d120a60b48b6086d30d225948a6894d325244b0c36196132ca44b0426982d12d86134cb09941225a2534892996c20d065a4c12806d129a24b4cb41825329265948b6814c325861a0436990930ca45a4486992d32c861348b4196520da2530c84996c305260a4cb28165129a4490ca6186d12d245148b60949325a64b0c32996902c845b4422890d329861b48b4992422d22514c96906c30da21a44b29145129a64a4c96106d32c065848b6090d305a25b0426996932c244344a6992522d841b0cb49865025a2134c968968305a6584ca2916d029844b4c36086932926494834890d125a6590c32914832ca41b40a6990c32d061a4c94986522ca25348961964309a25a4ca2916d129064a4cb6182530d245900b6884d124a6530c369969224a45b04a0992d225861b4c348965229a2514c84992c30da4584cb21168129a60b4436184d12d26584892894d324a65b0836196830c205b4486982d32d020b4cb49965229a0530c96906c10d86524cb29129101a64b44b2186d22c06514836894d221a65b0c349929324a41944a6812c32d861944a4994522da0524c96196830ca64a4832116d109a24b4ca2184d32d264948b68944325245b0c16986912ca05344a69921321861b4cb0916522d82524c16892c309a65a44b0912d128a6414cb6106c22d261900b4894d325a61a0c16896932ca45940a6192d30d801b4ca4196122d22434c16996410da45a0cb2904d129a64348b6186832526594892884d225825b0c368961328a45b44a4912d32d86184cb4912420da2134496994c30ca6524c92916d028a64b08b4186d305221948a6894d32526490c26996132ca45b04a6182912d86034c349961025a2534c92994c20d865a4832816c129264b4c94182d32d225948b68144321a61b0436914932c845a4486992d30c861b40b4196520ca2534c86996c20d264a0cb09165121a40b0cb6086d12d265148a68949325a45b0c32196922c844b4426892d129861b4cb0990522da2514896916c30d261a4492904d129a24a4c961865328265948b6014d305825a0c26992930c244b44a6992532c84130cb4986502da2530c949968305a61a4cb2816d02986494c26086d329245948b40909325a6490c36916812ca41b44a2990d32d861a4894996422c22534896186c30da25a4ca29165129264b4cb6106532d045808b6880d105a65304369969324a45344a2992d22d861b0c348965221a2134c94892c30da6584ca2916c129a40b44b6184932d26484816894d124a65b0832194930ca05b40a6992c32d060b4c94986522da0530c969864109a6524cb29169121864a4cb2182d20d06594036894d320a6530c34992922ca45904a4912c325861b44b4894522da2504c86996c30ca45a48b21169109a24b4c26186d12d264948b28945325a45b0836986812c245344869829325821b4cb0996522982534c16816c309865a4cb0912d109a64944b6106c32c261140b6894d225a65a0c149969324a41b40a6092d30d82194ca4996522d20434c96196030da44a0c32906d129a6434cb21849325265948b2894c225065b0c168869328a05b44a4992532986194cb4916422d82124496990c30da65a4492916d128a64348b6186d20d225908a4894d325260b0c36896132ca45904a6982d12d84134cb41961225a2434c12996c00d865a4c32814d129a64b48b4182c32d26594896804c325a21b04369941328a45a4486912d32c861a48b4192520da2534486996c30c26424cb29165029a44b0cb4186d125261148b68949325a6590c22996922c845b44260929329860b4c34992502da2514c92914c30da61a40b2914c129264a4c96186d32c225948b60945301a25b0c26916932c044a44a6992530d841b04b4986502ca2534c969968205a65a0cb0916d021860b4c36086d329265948a4890d325a4590c36116832ca40b4426990d12d861a4c90994522ca2534896196c30d225a4c82906d129224b4cb61865329245908b6804d12586520c369929304a45b44a2992d22c86134c348965229a2530c94992c305a6184cb2816c129a60944a6184d32d245848960949324a64b0836196910ca05b44a2990d32d060b48b4996422d20530c96986c10da2524cb29161121a64b4cb2106d22d06584836890d301a65b0434992932ca45144a6912c22d861b04b49945225a2124c96896c30ca65848a2116d109a04b4ca6186932d264948368945125a45b0c32984912ca45340a69928325061b4c90986522d82534c168964309a65a4cb0912d12986484cb6102c30d261940b6894d324a6520c16996922ca45b00a4192d305821b4ca4896522d22414c86996430da45a0cb21069129a6434c361869125265948b2894d225865b08368968328245b4484982d32d82194cb49164229a2134496914c30d865a4c92912d108a64b40b6186d30c225148a6894d225264b0c349961324a41b04a6882d12d86114ca49961225a0534c92196820d864a4c32816d129a64b4cb01 d))) = true := by
    decide +kernel
  rw [List.all_eq_true] at hdec
  have hk := hdec k.val (List.mem_range'.mpr ⟨k.val, k.isLt, by omega⟩)
  simp only [beq_iff_eq] at hk
  have hget : ([47, 47, 47, 48, 48, 49, 50, 50, 51, 51, 51, 52, 53, 53, 53, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 56, 57, 58, 58, 58, 59, 59, 60, 61, 61, 61, 61, 61, 62, 62, 62, 62] : List ℕ)[k.val]! = ([47, 47, 47, 48, 48, 49, 50, 50, 51, 51, 51, 52, 53, 53, 53, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 56, 57, 58, 58, 58, 59, 59, 60, 61, 61, 61, 61, 61, 62, 62, 62, 62] : List ℕ)[k.val]'(by simp) := by
    simp
  rw [hget] at hk
  rw [hk]
  congr 1
  have hnodup : ((List.range' 1 (109 + k.val)).filter (fun d => Nat.testBit 0x2d029a6490cb4106c325261940b6894d325a6580c06996932ca45b40a6192930d820b4c24996502d22434c92994430da45a08b2906c12926434c961869325225948b28945221865b0c368169328845a44a4992d30d861944b4916422ca2134496994c20da65a0c90916d120a60b48b6086d30d225948a6894d325244b0c36196132ca44b0426982d12d86134cb09941225a2534892996c20d065a4c12806d129a24b4cb41825329265948b6814c325861a0436990930ca45a4486992d32c861348b4196520da2530c84996c305260a4cb28165129a4490ca6186d12d245148b60949325a64b0c32996902c845b4422890d329861b48b4992422d22514c96906c30da21a44b29145129a64a4c96106d32c065848b6090d305a25b0426996932c244344a6992522d841b0cb49865025a2134c968968305a6584ca2916d029844b4c36086932926494834890d125a6590c32914832ca41b40a6990c32d061a4c94986522ca25348961964309a25a4ca2916d129064a4cb6182530d245900b6884d124a6530c369969224a45b04a0992d225861b4c348965229a2514c84992c30da4584cb21168129a60b4436184d12d26584892894d324a65b0836196830c205b4486982d32d020b4cb49965229a0530c96906c10d86524cb29129101a64b44b2186d22c06514836894d221a65b0c349929324a41944a6812c32d861944a4994522da0524c96196830ca64a4832116d109a24b4ca2184d32d264948b68944325245b0c16986912ca05344a69921321861b4cb0916522d82524c16892c309a65a44b0912d128a6414cb6106c22d261900b4894d325a61a0c16896932ca45940a6192d30d801b4ca4196122d22434c16996410da45a0cb2904d129a64348b6186832526594892884d225825b0c368961328a45b44a4912d32d86184cb4912420da2134496994c30ca6524c92916d028a64b08b4186d305221948a6894d32526490c26996132ca45b04a6182912d86034c349961025a2534c92994c20d865a4832816c129264b4c94182d32d225948b68144321a61b0436914932c845a4486992d30c861b40b4196520ca2534c86996c20d264a0cb09165121a40b0cb6086d12d265148a68949325a45b0c32196922c844b4426892d129861b4cb0990522da2514896916c30d261a4492904d129a24a4c961865328265948b6014d305825a0c26992930c244b44a6992532c84130cb4986502da2530c949968305a61a4cb2816d02986494c26086d329245948b40909325a6490c36916812ca41b44a2990d32d861a4894996422c22534896186c30da25a4ca29165129264b4cb6106532d045808b6880d105a65304369969324a45344a2992d22d861b0c348965221a2134c94892c30da6584ca2916c129a40b44b6184932d26484816894d124a65b0832194930ca05b40a6992c32d060b4c94986522da0530c969864109a6524cb29169121864a4cb2182d20d06594036894d320a6530c34992922ca45904a4912c325861b44b4894522da2504c86996c30ca45a48b21169109a24b4c26186d12d264948b28945325a45b0836986812c245344869829325821b4cb0996522982534c16816c309865a4cb0912d109a64944b6106c32c261140b6894d225a65a0c149969324a41b40a6092d30d82194ca4996522d20434c96196030da44a0c32906d129a6434cb21849325265948b2894c225065b0c168869328a05b44a4992532986194cb4916422d82124496990c30da65a4492916d128a64348b6186d20d225908a4894d325260b0c36896132ca45904a6982d12d84134cb41961225a2434c12996c00d865a4c32814d129a64b48b4182c32d26594896804c325a21b04369941328a45a4486912d32c861a48b4192520da2534486996c30c26424cb29165029a44b0cb4186d125261148b68949325a6590c22996922c845b44260929329860b4c34992502da2514c92914c30da61a40b2914c129264a4c96186d32c225948b60945301a25b0c26916932c044a44a6992530d841b04b4986502ca2534c969968205a65a0cb0916d021860b4c36086d329265948a4890d325a4590c36116832ca40b4426990d12d861a4c90994522ca2534896196c30d225a4c82906d129224b4cb61865329245908b6804d12586520c369929304a45b44a2992d22c86134c348965229a2530c94992c305a6184cb2816c129a60944a6184d32d245848960949324a64b0836196910ca05b44a2990d32d060b48b4996422d20530c96986c10da2524cb29161121a64b4cb2106d22d06584836890d301a65b0434992932ca45144a6912c22d861b04b49945225a2124c96896c30ca65848a2116d109a04b4ca6186932d264948368945125a45b0c32984912ca45340a69928325061b4c90986522d82534c168964309a65a4cb0912d12986484cb6102c30d261940b6894d324a6520c16996922ca45b00a4192d305821b4ca4896522d22414c86996430da45a0cb21069129a6434c361869125265948b2894d225865b08368968328245b4484982d32d82194cb49164229a2134496914c30d865a4c92912d108a64b40b6186d30c225148a6894d225264b0c349961324a41b04a6882d12d86114ca49961225a0534c92196820d864a4c32816d129a64b4cb01 d)).Nodup :=
    (list_nodup_range' 1 _).filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext d
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range', Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hd⟩
    exact ⟨⟨by omega, by omega⟩, hd⟩
  · rintro ⟨⟨h1, h2⟩, hd⟩
    exact ⟨⟨d - 1, by omega, by omega⟩, hd⟩

private lemma initS_lt_1024_42 : 0x7e9fa7e9fa7edfa7e9f97e5fa7e9f97e9f97e5fa7e9f97e5fa7e5f97e9f97e5fa7e5f97e5f97e9fa7e5f97e9f97e9fa7e5fa7e5f9 < 1024 ^ 42 := by
  rw [show (1024 : ℕ) ^ 42 = (2 ^ 210) ^ 2 by rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_mul, ← pow_mul]]
  decide

private lemma lor_shiftLeft_lane_lo {a b k : ℕ} (_ha : a < 2 ^ 60) (hk : k < 6) :
    (((a ||| (b <<< 60)) >>> (10 * k)) &&& 0x3FF) = ((a >>> (10 * k)) &&& 0x3FF) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_lor, Nat.testBit_shiftLeft]
  by_cases hj : j < 10
  · have hnot : ¬ 60 ≤ 10 * k + j := by omega
    simp [hnot]
  · have h1024 : (0x3FF : ℕ).testBit j = false := by
      have hlt : (0x3FF : ℕ) < 2 ^ 10 := by decide
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h1024]

private lemma lor_shiftLeft_lane_hi {a b k : ℕ} (ha : a < 2 ^ 60) (hk : 6 ≤ k) :
    (((a ||| (b <<< 60)) >>> (10 * k)) &&& 0x3FF) = ((b >>> (10 * (k - 6))) &&& 0x3FF) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_lor, Nat.testBit_shiftLeft]
  have hge60 : 60 ≤ 10 * k + j := by omega
  have ha0 : a.testBit (10 * k + j) = false :=
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge60))
  have hsub : 10 * k + j - 60 = 10 * (k - 6) + j := by omega
  simp [ha0, hge60, hsub]

private lemma div_pow_1024_add :
    ∀ k u v : ℕ,
      (∀ j ≤ k, (u / 1024 ^ j) % 1024 + (v / 1024 ^ j) % 1024 < 1024) →
      ((u + v) / 1024 ^ k) % 1024 = (u / 1024 ^ k) % 1024 + (v / 1024 ^ k) % 1024 ∧
      (u + v) / 1024 ^ (k + 1) = u / 1024 ^ (k + 1) + v / 1024 ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
      intro u v h
      have h0 := h 0 (le_refl 0)
      simp only [pow_zero, Nat.div_one] at h0 ⊢
      omega
  | succ k ih =>
      intro u v h
      have hk := ih u v (fun j hj => h j (Nat.le_succ_of_le hj))
      have h1 := h (k + 1) (le_refl _)
      have hdiv : ∀ z : ℕ, z / 1024 ^ (k + 2) = (z / 1024 ^ (k + 1)) / 1024 := by
        intro z
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hdiv (u + v), hdiv u, hdiv v, hk.2]
      omega

private lemma div_pow_1024_sub :
    ∀ k u w : ℕ,
      w ≤ u →
      (∀ j ≤ k, (w / 1024 ^ j) % 1024 ≤ (u / 1024 ^ j) % 1024) →
      ((u - w) / 1024 ^ k) % 1024 = (u / 1024 ^ k) % 1024 - (w / 1024 ^ k) % 1024 ∧
      (u - w) / 1024 ^ (k + 1) = u / 1024 ^ (k + 1) - w / 1024 ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
      intro u w hwu h
      have h0 := h 0 (le_refl 0)
      simp only [pow_zero, Nat.div_one] at h0 ⊢
      omega
  | succ k ih =>
      intro u w hwu h
      have hk := ih u w hwu (fun j hj => h j (Nat.le_succ_of_le hj))
      have h1 := h (k + 1) (le_refl _)
      have hdiv : ∀ z : ℕ, z / 1024 ^ (k + 2) = (z / 1024 ^ (k + 1)) / 1024 := by
        intro z
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hdiv (u - w), hdiv u, hdiv w, hk.2]
      have hle_div : w / 1024 ^ (k + 1) ≤ u / 1024 ^ (k + 1) := Nat.div_le_div_right hwu
      omega

private lemma le_of_digits_le_1024 :
    ∀ N u w : ℕ, u < 1024 ^ N → w < 1024 ^ N →
      (∀ j < N, (w / 1024 ^ j) % 1024 ≤ (u / 1024 ^ j) % 1024) → w ≤ u := by
  intro N
  induction N with
  | zero =>
      intro u w hu hw _
      simp only [pow_zero] at hu hw
      omega
  | succ N ih =>
      intro u w hu hw hdig
      have h0 := hdig 0 (by omega)
      simp only [pow_zero, Nat.div_one] at h0
      have hu' : u / 1024 < 1024 ^ N := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [pow_succ'] at hu
        omega
      have hw' : w / 1024 < 1024 ^ N := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [pow_succ'] at hw
        omega
      have hrest : w / 1024 ≤ u / 1024 := by
        apply ih (u / 1024) (w / 1024) hu' hw'
        intro j hj
        have h := hdig (j + 1) (by omega)
        rw [pow_succ'] at h
        simp only [← Nat.div_div_eq_div_mul] at h
        exact h
      omega

private lemma lane_eq_div_mod (x k : ℕ) :
    ((x >>> (10 * k)) &&& 0x3FF) = (x / 1024 ^ k) % 1024 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 10]
  have hpow : (2 : ℕ) ^ (10 * k) = 1024 ^ k := by
    rw [pow_mul]
    norm_num
  rw [hpow]

private lemma lor_shift60_lt_pow1024 {a b M : ℕ} (ha : a < 2 ^ 60) (hb : b < 1024 ^ M) :
    (a ||| (b <<< 60)) < 1024 ^ (M + 6) := by
  have h2M : 1024 ^ M = 2 ^ (10 * M) := by rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_mul]
  have h2M6 : 1024 ^ (M + 6) = 2 ^ (10 * M + 60) := by
    rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_mul, show 10 * (M + 6) = 10 * M + 60 by ring]
  rw [h2M] at hb
  rw [h2M6]
  apply lt_two_pow_of_bits_false
  intro j hj
  rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
  have ha0 : a.testBit j = false :=
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
  have h60 : 60 ≤ j := by omega
  have hsub : 10 * M ≤ j - 60 := by omega
  have hb0 : b.testBit (j - 60) = false :=
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hsub))
  simp [ha0, hb0]

private lemma addVec_spec (w : ℕ) :
    let spread6 := fun b : ℕ => (b * 0x201008040201) &&& 0x4010040100401
    let blk := w >>> 109
    let l1 := spread6 (blk &&& 63)
    let l2 := spread6 ((blk >>> 6) &&& 63)
    let l3 := spread6 ((blk >>> 12) &&& 63)
    let l4 := spread6 ((blk >>> 18) &&& 63)
    let l5 := spread6 ((blk >>> 24) &&& 63)
    let l6 := spread6 ((blk >>> 30) &&& 63)
    let l7 := spread6 ((blk >>> 36) &&& 63)
    let addVec := l1 ||| ((l2 ||| ((l3 ||| ((l4 ||| ((l5 ||| ((l6 ||| (l7 <<< 60)) <<< 60)) <<< 60)) <<< 60)) <<< 60)) <<< 60)
    addVec < 1024 ^ 42 ∧
    ∀ k : ℕ, k < 42 → ((addVec / 1024 ^ k) % 1024 = if w.testBit (109 + k) then 1 else 0) := by
  intro spread6 blk l1 l2 l3 l4 l5 l6 l7 addVec
  have hlt64 : ∀ z : ℕ, z &&& 63 < 64 := by
    intro z
    rw [Nat.and_two_pow_sub_one_eq_mod _ 6]
    exact Nat.mod_lt _ (by decide)
  have hl1 : l1 < 2 ^ 60 := spread6_lt_2_60 ⟨_, hlt64 _⟩
  have hl2 : l2 < 2 ^ 60 := spread6_lt_2_60 ⟨_, hlt64 _⟩
  have hl3 : l3 < 2 ^ 60 := spread6_lt_2_60 ⟨_, hlt64 _⟩
  have hl4 : l4 < 2 ^ 60 := spread6_lt_2_60 ⟨_, hlt64 _⟩
  have hl5 : l5 < 2 ^ 60 := spread6_lt_2_60 ⟨_, hlt64 _⟩
  have hl6 : l6 < 2 ^ 60 := spread6_lt_2_60 ⟨_, hlt64 _⟩
  have hl7 : l7 < 2 ^ 60 := spread6_lt_2_60 ⟨_, hlt64 _⟩
  have hl7_6 : l7 < 1024 ^ 6 := by
    rwa [show (1024 : ℕ) ^ 6 = 2 ^ 60 by norm_num]
  have h42 : addVec < 1024 ^ 42 :=
    lor_shift60_lt_pow1024 hl1 (lor_shift60_lt_pow1024 hl2 (lor_shift60_lt_pow1024 hl3
      (lor_shift60_lt_pow1024 hl4 (lor_shift60_lt_pow1024 hl5 (lor_shift60_lt_pow1024 hl6 hl7_6)))))
  refine ⟨h42, fun k hk => ?_⟩
  rw [← lane_eq_div_mod]
  have hblk_bit : ∀ q i : ℕ, i < 6 → ((blk >>> q) &&& 63).testBit i = w.testBit (109 + q + i) := by
    intro q i hi
    rw [Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    have h63 : (63 : ℕ).testBit i = true := by
      have : ∀ j : Fin 6, (63 : ℕ).testBit j.val = true := by decide
      exact this ⟨i, hi⟩
    rw [h63, Bool.and_true]
    congr 1; omega
  by_cases h6 : k < 6
  · have hb0 := hblk_bit 0 k h6
    simp only [Nat.shiftRight_zero] at hb0
    rw [lor_shiftLeft_lane_lo hl1 h6, spread6_lane ⟨_, hlt64 _⟩ ⟨k, h6⟩, hb0]
  · rw [lor_shiftLeft_lane_hi hl1 (by omega)]
    by_cases h12 : k < 12
    · have hb6 := hblk_bit 6 (k - 6) (by omega)
      rw [lor_shiftLeft_lane_lo hl2 (by omega), spread6_lane ⟨_, hlt64 _⟩ ⟨k - 6, by omega⟩, hb6]
      simp [show 109 + 6 + (k - 6) = 109 + k by omega]
    · rw [lor_shiftLeft_lane_hi hl2 (by omega), show k - 6 - 6 = k - 12 by omega]
      by_cases h18 : k < 18
      · have hb12 := hblk_bit 12 (k - 12) (by omega)
        rw [lor_shiftLeft_lane_lo hl3 (by omega), spread6_lane ⟨_, hlt64 _⟩ ⟨k - 12, by omega⟩, hb12]
        simp [show 109 + 12 + (k - 12) = 109 + k by omega]
      · rw [lor_shiftLeft_lane_hi hl3 (by omega), show k - 12 - 6 = k - 18 by omega]
        by_cases h24 : k < 24
        · have hb18 := hblk_bit 18 (k - 18) (by omega)
          rw [lor_shiftLeft_lane_lo hl4 (by omega), spread6_lane ⟨_, hlt64 _⟩ ⟨k - 18, by omega⟩, hb18]
          simp [show 109 + 18 + (k - 18) = 109 + k by omega]
        · rw [lor_shiftLeft_lane_hi hl4 (by omega), show k - 18 - 6 = k - 24 by omega]
          by_cases h30 : k < 30
          · have hb24 := hblk_bit 24 (k - 24) (by omega)
            rw [lor_shiftLeft_lane_lo hl5 (by omega), spread6_lane ⟨_, hlt64 _⟩ ⟨k - 24, by omega⟩, hb24]
            simp [show 109 + 24 + (k - 24) = 109 + k by omega]
          · rw [lor_shiftLeft_lane_hi hl5 (by omega), show k - 24 - 6 = k - 30 by omega]
            by_cases h36 : k < 36
            · have hb30 := hblk_bit 30 (k - 30) (by omega)
              rw [lor_shiftLeft_lane_lo hl6 (by omega), spread6_lane ⟨_, hlt64 _⟩ ⟨k - 30, by omega⟩, hb30]
              simp [show 109 + 30 + (k - 30) = 109 + k by omega]
            · rw [lor_shiftLeft_lane_hi hl6 (by omega), show k - 30 - 6 = k - 36 by omega]
              have h42' : k - 36 < 6 := by omega
              have hb36 := hblk_bit 36 (k - 36) h42'
              rw [spread6_lane ⟨_, hlt64 _⟩ ⟨k - 36, h42'⟩, hb36]
              simp [show 109 + 36 + (k - 36) = 109 + k by omega]

private lemma hiMask_and_zero_iff (s : ℕ) (k : ℕ) (hk : k < 42) :
    (s &&& 0x802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200) = 0 → ((s / 1024 ^ k) % 1024) < 512 := by
  intro hz
  have hbit : (0x802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200 : ℕ).testBit (10 * k + 9) = true := by
    have hdec : (List.range' 0 42).all (fun i => (0x802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200 : ℕ).testBit (10 * i + 9)) = true := by decide
    rw [List.all_eq_true] at hdec
    exact hdec k (List.mem_range'.mpr ⟨k, hk, by omega⟩)
  have hsbit : s.testBit (10 * k + 9) = false := by
    have h := congrArg (fun n => Nat.testBit n (10 * k + 9)) hz
    rw [Nat.testBit_land, Nat.zero_testBit, hbit, Bool.and_true] at h
    exact h
  rw [← lane_eq_div_mod, show (512 : ℕ) = 2 ^ 9 by norm_num]
  have hlt : ((s >>> (10 * k)) &&& 0x3FF) < 2 ^ 10 := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 10]
    exact Nat.mod_lt _ (by decide)
  have ht9 : (((s >>> (10 * k)) &&& 0x3FF)).testBit 9 = false := by
    rw [Nat.testBit_land, Nat.testBit_shiftRight]
    simp [hsbit]
  apply lt_two_pow_of_bits_false
  intro j hj
  by_cases hj9 : j = 9
  · subst hj9; exact ht9
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))

private lemma range'_append_one (s n : ℕ) : List.range' s (n + 1) = List.range' s n ++ [s + n] := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
      rw [List.range'_succ, ih (s + 1)]
      conv_rhs => rw [List.range'_succ]
      simp [show s + 1 + n = s + (n + 1) by omega]

private lemma foldl_range_inv (f : ℕ × Bool → ℕ → ℕ × Bool) (P : ℕ → ℕ → Prop)
    (base : ℕ)
    (hfalse : ∀ s x, (f (s, false) x).2 = false)
    (hstep : ∀ i s, P (base + i) s → (f (s, true) i).2 = true → P (base + (i + 1)) (f (s, true) i).1) :
    ∀ n s0, P base s0 → (List.foldl f (s0, true) (List.range' 0 n)).2 = true →
      P (base + n) (List.foldl f (s0, true) (List.range' 0 n)).1 := by
  intro n
  induction n with
  | zero => intro s0 hp _; simpa using hp
  | succ n ih =>
      intro s0 hp hok
      rw [range'_append_one, List.foldl_append] at hok ⊢
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add] at hok ⊢
      set st := List.foldl f (s0, true) (List.range' 0 n)
      cases hb : st.2 with
      | false =>
          exfalso
          have hf := hfalse st.1 n
          have hst : st = (st.1, false) := Prod.ext rfl hb
          rw [hst, hf] at hok
          contradiction
      | true =>
          have hp_n := ih s0 hp hb
          have hst : st = (st.1, true) := Prod.ext rfl hb
          rw [hst] at hok ⊢
          have hres := hstep n st.1 hp_n hok
          exact hres

private lemma foldl_range_split (f : ℕ × Bool → ℕ → ℕ × Bool)
    (hfalse : ∀ s x, (f (s, false) x).2 = false) :
    ∀ n i s0, i < n → (List.foldl f (s0, true) (List.range' 0 n)).2 = true →
      (List.foldl f (s0, true) (List.range' 0 i)).2 = true ∧
      (f ((List.foldl f (s0, true) (List.range' 0 i)).1, true) i).2 = true := by
  intro n
  induction n with
  | zero => intro i _ hi; omega
  | succ n ih =>
      intro i s0 hi hok
      rw [range'_append_one, List.foldl_append] at hok
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add] at hok
      set st := List.foldl f (s0, true) (List.range' 0 n)
      cases hb : st.2 with
      | false =>
          exfalso
          have hst : st = (st.1, false) := Prod.ext rfl hb
          rw [hst, hfalse st.1 n] at hok
          contradiction
      | true =>
          by_cases hin : i < n
          · exact ih i s0 hin hb
          · have hieq : i = n := by omega
            subst hieq
            have hst : st = (st.1, true) := Prod.ext rfl hb
            rw [hst] at hok
            exact ⟨hb, hok⟩

private lemma test_42_lanes_true :
    let maskOdd : ℕ := 0x2d029a6490cb4106c325261940b6894d325a6580c06996932ca45b40a6192930d820b4c24996502d22434c92994430da45a08b2906c12926434c961869325225948b28945221865b0c368169328845a44a4992d30d861944b4916422ca2134496994c20da65a0c90916d120a60b48b6086d30d225948a6894d325244b0c36196132ca44b0426982d12d86134cb09941225a2534892996c20d065a4c12806d129a24b4cb41825329265948b6814c325861a0436990930ca45a4486992d32c861348b4196520da2530c84996c305260a4cb28165129a4490ca6186d12d245148b60949325a64b0c32996902c845b4422890d329861b48b4992422d22514c96906c30da21a44b29145129a64a4c96106d32c065848b6090d305a25b0426996932c244344a6992522d841b0cb49865025a2134c968968305a6584ca2916d029844b4c36086932926494834890d125a6590c32914832ca41b40a6990c32d061a4c94986522ca25348961964309a25a4ca2916d129064a4cb6182530d245900b6884d124a6530c369969224a45b04a0992d225861b4c348965229a2514c84992c30da4584cb21168129a60b4436184d12d26584892894d324a65b0836196830c205b4486982d32d020b4cb49965229a0530c96906c10d86524cb29129101a64b44b2186d22c06514836894d221a65b0c349929324a41944a6812c32d861944a4994522da0524c96196830ca64a4832116d109a24b4ca2184d32d264948b68944325245b0c16986912ca05344a69921321861b4cb0916522d82524c16892c309a65a44b0912d128a6414cb6106c22d261900b4894d325a61a0c16896932ca45940a6192d30d801b4ca4196122d22434c16996410da45a0cb2904d129a64348b6186832526594892884d225825b0c368961328a45b44a4912d32d86184cb4912420da2134496994c30ca6524c92916d028a64b08b4186d305221948a6894d32526490c26996132ca45b04a6182912d86034c349961025a2534c92994c20d865a4832816c129264b4c94182d32d225948b68144321a61b0436914932c845a4486992d30c861b40b4196520ca2534c86996c20d264a0cb09165121a40b0cb6086d12d265148a68949325a45b0c32196922c844b4426892d129861b4cb0990522da2514896916c30d261a4492904d129a24a4c961865328265948b6014d305825a0c26992930c244b44a6992532c84130cb4986502da2530c949968305a61a4cb2816d02986494c26086d329245948b40909325a6490c36916812ca41b44a2990d32d861a4894996422c22534896186c30da25a4ca29165129264b4cb6106532d045808b6880d105a65304369969324a45344a2992d22d861b0c348965221a2134c94892c30da6584ca2916c129a40b44b6184932d26484816894d124a65b0832194930ca05b40a6992c32d060b4c94986522da0530c969864109a6524cb29169121864a4cb2182d20d06594036894d320a6530c34992922ca45904a4912c325861b44b4894522da2504c86996c30ca45a48b21169109a24b4c26186d12d264948b28945325a45b0836986812c245344869829325821b4cb0996522982534c16816c309865a4cb0912d109a64944b6106c32c261140b6894d225a65a0c149969324a41b40a6092d30d82194ca4996522d20434c96196030da44a0c32906d129a6434cb21849325265948b2894c225065b0c168869328a05b44a4992532986194cb4916422d82124496990c30da65a4492916d128a64348b6186d20d225908a4894d325260b0c36896132ca45904a6982d12d84134cb41961225a2434c12996c00d865a4c32814d129a64b48b4182c32d26594896804c325a21b04369941328a45a4486912d32c861a48b4192520da2534486996c30c26424cb29165029a44b0cb4186d125261148b68949325a6590c22996922c845b44260929329860b4c34992502da2514c92914c30da61a40b2914c129264a4c96186d32c225948b60945301a25b0c26916932c044a44a6992530d841b04b4986502ca2534c969968205a65a0cb0916d021860b4c36086d329265948a4890d325a4590c36116832ca40b4426990d12d861a4c90994522ca2534896196c30d225a4c82906d129224b4cb61865329245908b6804d12586520c369929304a45b44a2992d22c86134c348965229a2530c94992c305a6184cb2816c129a60944a6184d32d245848960949324a64b0836196910ca05b44a2990d32d060b48b4996422d20530c96986c10da2524cb29161121a64b4cb2106d22d06584836890d301a65b0434992932ca45144a6912c22d861b04b49945225a2124c96896c30ca65848a2116d109a04b4ca6186932d264948368945125a45b0c32984912ca45340a69928325061b4c90986522d82534c168964309a65a4cb0912d12986484cb6102c30d261940b6894d324a6520c16996922ca45b00a4192d305821b4ca4896522d22414c86996430da45a0cb21069129a6434c361869125265948b2894d225865b08368968328245b4484982d32d82194cb49164229a2134496914c30d865a4c92912d108a64b40b6186d30c225148a6894d225264b0c349961324a41b04a6882d12d86114ca49961225a0534c92196820d864a4c32816d129a64b4cb01
    let initS : ℕ := 0x7e9fa7e9fa7edfa7e9f97e5fa7e9f97e9f97e5fa7e9f97e5fa7e5f97e9f97e5fa7e5f97e5f97e9fa7e5f97e9f97e9fa7e5fa7e5f9
    let hiMask : ℕ := 0x802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200
    let onesMask : ℕ := 0x4010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401
    let mul6 : ℕ := 0x201008040201
    let mask6 : ℕ := 0x4010040100401
    let spread6 := fun (b : ℕ) => (b * mul6) &&& mask6
    let hitsAll := fun (t dmax q : ℕ) =>
      (List.range' 0 q).all (fun rem =>
        (List.range' 1 dmax).any (fun d =>
          maskOdd.testBit (t + d) && ((2 * (t + d) + 1) % q == rem)))
    let checkExcess := fun (s t : ℕ) =>
      (List.range' 0 42).all (fun k =>
        let lane := (s >>> (10 * k)) &&& 0x3FF
        if lane < 512 then true
        else
          let dmax := 109 + k
          !maskOdd.testBit (t + dmax) ||
          (lane == 512 && (hitsAll t dmax 17 || hitsAll t dmax 19)))
    let step := fun (st : ℕ × Bool) (t : ℕ) =>
      if !st.2 then (0, false)
      else
        let s := st.1
        let ok := ((s &&& hiMask) == 0) || checkExcess s t
        let w := maskOdd >>> (t + 1)
        let blk := w >>> 109
        let l1 := spread6 (blk &&& 63)
        let l2 := spread6 ((blk >>> 6) &&& 63)
        let l3 := spread6 ((blk >>> 12) &&& 63)
        let l4 := spread6 ((blk >>> 18) &&& 63)
        let l5 := spread6 ((blk >>> 24) &&& 63)
        let l6 := spread6 ((blk >>> 30) &&& 63)
        let l7 := spread6 ((blk >>> 36) &&& 63)
        let addVec := l1 ||| ((l2 ||| ((l3 ||| ((l4 ||| ((l5 ||| ((l6 ||| (l7 <<< 60)) <<< 60)) <<< 60)) <<< 60)) <<< 60)) <<< 60)
        let s' := if maskOdd.testBit (t + 1) then s + addVec - onesMask else s + addVec
        (s', ok)
    ((List.range' 0 105).foldl (fun (st : ℕ × Bool) a =>
      if !st.2 then (0, false) else (List.range' 0 143).foldl (fun st2 b => step st2 (a * 143 + b)) st)
      (initS, true)).2 = true := by
  decide +kernel

/-- Admissible-tuple regime (`300 < x ≤ 3158`), `x + 1` prime boundary:
`π(x + y) ≤ π(x) + π(y)` for critical skew pairs with `300 < x ≤ 3158`, `x` even, `x ^ 2 < y`,
`y` odd, `x + y` prime, and `x + 1` prime. -/
def H1 : Prop :=
  ∀ x y : ℕ, 300 < x → x ≤ 3158 → x % 2 = 0 → x ^ 2 < y → y % 2 = 1 →
    Nat.Prime (x + y) → Nat.Prime (x + 1) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

/-- Admissible-tuple regime (`300 < x ≤ 3158`), `y` prime boundary:
`π(x + y) ≤ π(x) + π(y)` for critical skew pairs with `300 < x ≤ 3158`, `x` even, `x ^ 2 < y`,
`y` odd, `x + y` prime, `x + 1` composite, and `y` prime. -/
def H2 : Prop :=
  ∀ x y : ℕ, 300 < x → x ≤ 3158 → x % 2 = 0 → x ^ 2 < y → y % 2 = 1 →
    Nat.Prime (x + y) → ¬ Nat.Prime (x + 1) → Nat.Prime y →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

/-- Hensley–Richards regime (`3158 < x`), `x + 1` prime boundary:
`π(x + y) ≤ π(x) + π(y)` for super-quadratic skew pairs above the Engelsma–Richards threshold
with `3158 < x`, `x` even, `x ^ 2 < y`, `y` odd, `x + y` prime, and `x + 1` prime. -/
def H3 : Prop :=
  ∀ x y : ℕ, 3158 < x → x % 2 = 0 → x ^ 2 < y → y % 2 = 1 →
    Nat.Prime (x + y) → Nat.Prime (x + 1) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

/-- Hensley–Richards regime (`3158 < x`), `y` prime boundary:
`π(x + y) ≤ π(x) + π(y)` for super-quadratic skew pairs above the Engelsma–Richards threshold
with `3158 < x`, `x` even, `x ^ 2 < y`, `y` odd, `x + y` prime, `x + 1` composite, and `y` prime. -/
def H4 : Prop :=
  ∀ x y : ℕ, 3158 < x → x % 2 = 0 → x ^ 2 < y → y % 2 = 1 →
    Nat.Prime (x + y) → ¬ Nat.Prime (x + 1) → Nat.Prime y →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

section

private lemma primeCounting_add_le_of_Ioc (x y : ℕ)
    (hcard : ((Finset.Ioc y (y + x)).filter Nat.Prime).card ≤ Nat.primeCounting x) :
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  simp only [← Nat.primesLE_card_eq_primeCounting] at hcard ⊢
  calc
    (Nat.primesLE (x + y)).card ≤
        (Nat.primesLE y ∪ (Finset.Ioc y (y + x)).filter Nat.Prime).card := by
      apply Finset.card_le_card
      intro p hp
      rw [Nat.mem_primesLE] at hp
      rw [Finset.mem_union, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
      by_cases hpy : p ≤ y
      · exact Or.inl ⟨hpy, hp.2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp.2⟩
    _ ≤ (Nat.primesLE y).card + ((Finset.Ioc y (y + x)).filter Nat.Prime).card :=
      Finset.card_union_le _ _
    _ ≤ (Nat.primesLE x).card + (Nat.primesLE y).card := by omega

private lemma finset_icc_shift_card (p : ℕ → Bool) (t R : ℕ) (hR : 1 ≤ R) :
    ((Finset.Icc (t + 2) (t + 1 + R)).filter (fun d => p d = true)).card =
      ((Finset.Icc (t + 1) (t + R)).filter (fun d => p d = true)).card + (if p (t + 1 + R) then 1 else 0) -
        (if p (t + 1) then 1 else 0) := by
  have h1 : Finset.Icc (t + 1) (t + 1 + R) = insert (t + 1 + R) (Finset.Icc (t + 1) (t + R)) := by
    ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h2 : Finset.Icc (t + 1) (t + 1 + R) = insert (t + 1) (Finset.Icc (t + 2) (t + 1 + R)) := by
    ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot1 : t + 1 + R ∉ (Finset.Icc (t + 1) (t + R)).filter (fun d => p d = true) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hnot2 : t + 1 ∉ (Finset.Icc (t + 2) (t + 1 + R)).filter (fun d => p d = true) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hc1 : ((Finset.Icc (t + 1) (t + 1 + R)).filter (fun d => p d = true)).card =
      ((Finset.Icc (t + 1) (t + R)).filter (fun d => p d = true)).card + (if p (t + 1 + R) then 1 else 0) := by
    rw [h1, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem hnot1]
    · simp
  have hc2 : ((Finset.Icc (t + 1) (t + 1 + R)).filter (fun d => p d = true)).card =
      ((Finset.Icc (t + 2) (t + 1 + R)).filter (fun d => p d = true)).card + (if p (t + 1) then 1 else 0) := by
    rw [h2, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem hnot2]
    · simp
  omega

private lemma small_x_300_bound {x y : ℕ} (hx216 : 216 < x) (hx300 : x ≤ 300)
    (hx_even : x % 2 = 0) (hsq : x ^ 2 < y) (hy_odd : y % 2 = 1) (hpsum : Nat.Prime (x + y)) :
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  have hy_gt : 46656 < y := by nlinarith
  apply primeCounting_add_le_of_Ioc
  set k : ℕ := (x - 218) / 2
  have hk_lt : k < 42 := by omega
  have hx_eq : x = 218 + 2 * k := by omega
  have hdiv_xy : (x + y - y) / 2 = 109 + k := by omega
  set t : ℕ := (y % 30030) / 2
  have ht_lt : t < 15015 := by omega
  have hy_mod_odd : (y % 30030) % 2 = 1 := by
    have h2 : 2 ∣ 30030 := by decide
    rw [Nat.mod_mod_of_dvd _ h2]
    exact hy_odd
  have hy_rem : y % 30030 = 2 * t + 1 := by omega
  let maskOdd : ℕ := 0x2d029a6490cb4106c325261940b6894d325a6580c06996932ca45b40a6192930d820b4c24996502d22434c92994430da45a08b2906c12926434c961869325225948b28945221865b0c368169328845a44a4992d30d861944b4916422ca2134496994c20da65a0c90916d120a60b48b6086d30d225948a6894d325244b0c36196132ca44b0426982d12d86134cb09941225a2534892996c20d065a4c12806d129a24b4cb41825329265948b6814c325861a0436990930ca45a4486992d32c861348b4196520da2530c84996c305260a4cb28165129a4490ca6186d12d245148b60949325a64b0c32996902c845b4422890d329861b48b4992422d22514c96906c30da21a44b29145129a64a4c96106d32c065848b6090d305a25b0426996932c244344a6992522d841b0cb49865025a2134c968968305a6584ca2916d029844b4c36086932926494834890d125a6590c32914832ca41b40a6990c32d061a4c94986522ca25348961964309a25a4ca2916d129064a4cb6182530d245900b6884d124a6530c369969224a45b04a0992d225861b4c348965229a2514c84992c30da4584cb21168129a60b4436184d12d26584892894d324a65b0836196830c205b4486982d32d020b4cb49965229a0530c96906c10d86524cb29129101a64b44b2186d22c06514836894d221a65b0c349929324a41944a6812c32d861944a4994522da0524c96196830ca64a4832116d109a24b4ca2184d32d264948b68944325245b0c16986912ca05344a69921321861b4cb0916522d82524c16892c309a65a44b0912d128a6414cb6106c22d261900b4894d325a61a0c16896932ca45940a6192d30d801b4ca4196122d22434c16996410da45a0cb2904d129a64348b6186832526594892884d225825b0c368961328a45b44a4912d32d86184cb4912420da2134496994c30ca6524c92916d028a64b08b4186d305221948a6894d32526490c26996132ca45b04a6182912d86034c349961025a2534c92994c20d865a4832816c129264b4c94182d32d225948b68144321a61b0436914932c845a4486992d30c861b40b4196520ca2534c86996c20d264a0cb09165121a40b0cb6086d12d265148a68949325a45b0c32196922c844b4426892d129861b4cb0990522da2514896916c30d261a4492904d129a24a4c961865328265948b6014d305825a0c26992930c244b44a6992532c84130cb4986502da2530c949968305a61a4cb2816d02986494c26086d329245948b40909325a6490c36916812ca41b44a2990d32d861a4894996422c22534896186c30da25a4ca29165129264b4cb6106532d045808b6880d105a65304369969324a45344a2992d22d861b0c348965221a2134c94892c30da6584ca2916c129a40b44b6184932d26484816894d124a65b0832194930ca05b40a6992c32d060b4c94986522da0530c969864109a6524cb29169121864a4cb2182d20d06594036894d320a6530c34992922ca45904a4912c325861b44b4894522da2504c86996c30ca45a48b21169109a24b4c26186d12d264948b28945325a45b0836986812c245344869829325821b4cb0996522982534c16816c309865a4cb0912d109a64944b6106c32c261140b6894d225a65a0c149969324a41b40a6092d30d82194ca4996522d20434c96196030da44a0c32906d129a6434cb21849325265948b2894c225065b0c168869328a05b44a4992532986194cb4916422d82124496990c30da65a4492916d128a64348b6186d20d225908a4894d325260b0c36896132ca45904a6982d12d84134cb41961225a2434c12996c00d865a4c32814d129a64b48b4182c32d26594896804c325a21b04369941328a45a4486912d32c861a48b4192520da2534486996c30c26424cb29165029a44b0cb4186d125261148b68949325a6590c22996922c845b44260929329860b4c34992502da2514c92914c30da61a40b2914c129264a4c96186d32c225948b60945301a25b0c26916932c044a44a6992530d841b04b4986502ca2534c969968205a65a0cb0916d021860b4c36086d329265948a4890d325a4590c36116832ca40b4426990d12d861a4c90994522ca2534896196c30d225a4c82906d129224b4cb61865329245908b6804d12586520c369929304a45b44a2992d22c86134c348965229a2530c94992c305a6184cb2816c129a60944a6184d32d245848960949324a64b0836196910ca05b44a2990d32d060b48b4996422d20530c96986c10da2524cb29161121a64b4cb2106d22d06584836890d301a65b0434992932ca45144a6912c22d861b04b49945225a2124c96896c30ca65848a2116d109a04b4ca6186932d264948368945125a45b0c32984912ca45340a69928325061b4c90986522d82534c168964309a65a4cb0912d12986484cb6102c30d261940b6894d324a6520c16996922ca45b00a4192d305821b4ca4896522d22414c86996430da45a0cb21069129a6434c361869125265948b2894d225865b08368968328245b4484982d32d82194cb49164229a2134496914c30d865a4c92912d108a64b40b6186d30c225148a6894d225264b0c349961324a41b04a6882d12d86114ca49961225a0534c92196820d864a4c32816d129a64b4cb01
  let initS : ℕ := 0x7e9fa7e9fa7edfa7e9f97e5fa7e9f97e9f97e5fa7e9f97e5fa7e5f97e9f97e5fa7e5f97e5f97e9fa7e5f97e9f97e9fa7e5fa7e5f9
  let hiMask : ℕ := 0x802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200
  let onesMask : ℕ := 0x4010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401
  let mul6 : ℕ := 0x201008040201
  let mask6 : ℕ := 0x4010040100401
  let spread6 := fun (b : ℕ) => (b * mul6) &&& mask6
  let hitsAll := fun (t0 dmax q : ℕ) =>
    (List.range' 0 q).all (fun rem =>
      (List.range' 1 dmax).any (fun d =>
        maskOdd.testBit (t0 + d) && ((2 * (t0 + d) + 1) % q == rem)))
  let checkExcess := fun (s t0 : ℕ) =>
    (List.range' 0 42).all (fun i =>
      let lane := (s >>> (10 * i)) &&& 0x3FF
      if lane < 512 then true
      else
        let dmax := 109 + i
        !maskOdd.testBit (t0 + dmax) ||
        (lane == 512 && (hitsAll t0 dmax 17 || hitsAll t0 dmax 19)))
  let step := fun (st : ℕ × Bool) (t0 : ℕ) =>
    if !st.2 then (0, false)
    else
      let s := st.1
      let ok := ((s &&& hiMask) == 0) || checkExcess s t0
      let w := maskOdd >>> (t0 + 1)
      let blk := w >>> 109
      let l1 := spread6 (blk &&& 63)
      let l2 := spread6 ((blk >>> 6) &&& 63)
      let l3 := spread6 ((blk >>> 12) &&& 63)
      let l4 := spread6 ((blk >>> 18) &&& 63)
      let l5 := spread6 ((blk >>> 24) &&& 63)
      let l6 := spread6 ((blk >>> 30) &&& 63)
      let l7 := spread6 ((blk >>> 36) &&& 63)
      let addVec := l1 ||| ((l2 ||| ((l3 ||| ((l4 ||| ((l5 ||| ((l6 ||| (l7 <<< 60)) <<< 60)) <<< 60)) <<< 60)) <<< 60)) <<< 60)
      let s' := if maskOdd.testBit (t0 + 1) then s + addVec - onesMask else s + addVec
      (s', ok)
  let outer := fun (st : ℕ × Bool) (a : ℕ) =>
    if !st.2 then (0, false) else (List.range' 0 143).foldl (fun st2 b => step st2 (a * 143 + b)) st
  let Inv : ℕ → ℕ → Prop := fun t0 s =>
    s < 1024 ^ 42 ∧
    ∀ i : Fin 42, (s / 1024 ^ i.val) % 1024 =
      511 - ([47, 47, 47, 48, 48, 49, 50, 50, 51, 51, 51, 52, 53, 53, 53, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 56, 57, 58, 58, 58, 59, 59, 60, 61, 61, 61, 61, 61, 62, 62, 62, 62] : List ℕ)[i.val]'(by simp) +
        ((Finset.Icc (t0 + 1) (t0 + 109 + i.val)).filter (fun d => maskOdd.testBit d = true)).card
  have hstep_inv : ∀ t0 s, Inv t0 s → (step (s, true) t0).2 = true → Inv (t0 + 1) (step (s, true) t0).1 := by
    intro t0 s ⟨hs_lt, hs_lanes⟩ _
    dsimp [step]
    set w := maskOdd >>> (t0 + 1)
    set blk := w >>> 109
    set l1 := spread6 (blk &&& 63)
    set l2 := spread6 ((blk >>> 6) &&& 63)
    set l3 := spread6 ((blk >>> 12) &&& 63)
    set l4 := spread6 ((blk >>> 18) &&& 63)
    set l5 := spread6 ((blk >>> 24) &&& 63)
    set l6 := spread6 ((blk >>> 30) &&& 63)
    set l7 := spread6 ((blk >>> 36) &&& 63)
    set addVec := l1 ||| ((l2 ||| ((l3 ||| ((l4 ||| ((l5 ||| ((l6 ||| (l7 <<< 60)) <<< 60)) <<< 60)) <<< 60)) <<< 60)) <<< 60)
    obtain ⟨hadd_lt, hadd_lanes⟩ := addVec_spec w
    have hbit_w : ∀ j : ℕ, w.testBit (109 + j) = maskOdd.testBit (t0 + 1 + 109 + j) := by
      intro j
      rw [Nat.testBit_shiftRight]
      congr 1; omega
    have hno_carry : ∀ j ≤ 41, (s / 1024 ^ j) % 1024 + (addVec / 1024 ^ j) % 1024 < 1024 := by
      intro j hj
      have hj42 : j < 42 := by omega
      have hsl := hs_lanes ⟨j, hj42⟩
      dsimp only at hsl
      have hpi47 := pi_list_ge_47 ⟨j, hj42⟩
      have hpi62 := pi_list_le_62 ⟨j, hj42⟩
      have hcard_le : ((Finset.Icc (t0 + 1) (t0 + 109 + j)).filter (fun d => maskOdd.testBit d = true)).card ≤ 109 + j := by
        calc
          _ ≤ (Finset.Icc (t0 + 1) (t0 + 109 + j)).card := Finset.card_filter_le _ _
          _ = 109 + j := by rw [Nat.card_Icc]; omega
      have hal := hadd_lanes j hj42
      have hadd_le : (addVec / 1024 ^ j) % 1024 ≤ 1 := by rw [hal]; split_ifs <;> omega
      omega
    have hsadd_lt : s + addVec < 1024 ^ 42 := by
      have h41 := (div_pow_1024_add 41 s addVec hno_carry).2
      have hs0 : s / 1024 ^ 42 = 0 := Nat.div_eq_of_lt hs_lt
      have ha0 : addVec / 1024 ^ 42 = 0 := Nat.div_eq_of_lt hadd_lt
      rw [hs0, ha0, add_zero] at h41
      exact Nat.lt_of_div_eq_zero (by positivity) h41
    have hsadd_lanes : ∀ j < 42, ((s + addVec) / 1024 ^ j) % 1024 =
        (s / 1024 ^ j) % 1024 + (addVec / 1024 ^ j) % 1024 := fun j hj =>
      (div_pow_1024_add j s addVec (fun i hi => hno_carry i (by omega))).1
    by_cases hleft : maskOdd.testBit (t0 + 1) = true
    · rw [if_pos hleft]
      have hno_borrow : ∀ j < 42, (onesMask / 1024 ^ j) % 1024 ≤ ((s + addVec) / 1024 ^ j) % 1024 := by
        intro j hj
        have h1 : (onesMask / 1024 ^ j) % 1024 = 1 := by
          rw [← lane_eq_div_mod]; exact onesMask_lane ⟨j, hj⟩
        have hsl := hs_lanes ⟨j, hj⟩
        have hpi62 := pi_list_le_62 ⟨j, hj⟩
        have hadd := hsadd_lanes j hj
        dsimp only at hsl hpi62
        rw [hadd, hsl]
        omega
      have hle_sa : onesMask ≤ s + addVec :=
        le_of_digits_le_1024 42 (s + addVec) onesMask hsadd_lt onesMask_lt_1024_42 hno_borrow
      refine ⟨lt_of_le_of_lt (Nat.sub_le _ _) hsadd_lt, fun i => ?_⟩
      have hsub := (div_pow_1024_sub i.val (s + addVec) onesMask hle_sa (fun j hj => hno_borrow j (by omega))).1
      have h1 : (onesMask / 1024 ^ i.val) % 1024 = 1 := by
        rw [← lane_eq_div_mod]; exact onesMask_lane i
      rw [hsub, hsadd_lanes i.val i.isLt, h1, hs_lanes i, hadd_lanes i.val i.isLt, hbit_w i.val]
      have hshift := finset_icc_shift_card maskOdd.testBit t0 (109 + i.val) (by omega)
      rw [show t0 + (109 + i.val) = t0 + 109 + i.val by omega,
          show t0 + 1 + (109 + i.val) = t0 + 1 + 109 + i.val by omega,
          show t0 + 2 = t0 + 1 + 1 by omega] at hshift
      rw [show t0 + 1 + 109 + i.val = (t0 + 1) + 109 + i.val by omega] at hshift ⊢
      rw [hleft, if_pos rfl] at hshift
      have hc_ge1 : 1 ≤ ((Finset.Icc (t0 + 1) (t0 + 109 + i.val)).filter (fun d => maskOdd.testBit d = true)).card := by
        have hmem : t0 + 1 ∈ (Finset.Icc (t0 + 1) (t0 + 109 + i.val)).filter (fun d => maskOdd.testBit d = true) := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hleft⟩
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      have hpi62 := pi_list_le_62 i
      omega
    · rw [if_neg hleft]
      refine ⟨hsadd_lt, fun i => ?_⟩
      rw [hsadd_lanes i.val i.isLt, hs_lanes i, hadd_lanes i.val i.isLt, hbit_w i.val]
      have hshift := finset_icc_shift_card maskOdd.testBit t0 (109 + i.val) (by omega)
      rw [show t0 + (109 + i.val) = t0 + 109 + i.val by omega,
          show t0 + 1 + (109 + i.val) = t0 + 1 + 109 + i.val by omega,
          show t0 + 2 = t0 + 1 + 1 by omega] at hshift
      rw [show t0 + 1 + 109 + i.val = (t0 + 1) + 109 + i.val by omega] at hshift ⊢
      have hlf : maskOdd.testBit (t0 + 1) = false := Bool.eq_false_iff.mpr hleft
      rw [hlf] at hshift
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hshift
      have hpi62 := pi_list_le_62 i
      omega
  have hinv0 : Inv 0 initS := by
    refine ⟨initS_lt_1024_42, fun i => ?_⟩
    rw [← lane_eq_div_mod, initS_lane i]
  have hmain := test_42_lanes_true
  change ((List.range' 0 105).foldl outer (initS, true)).2 = true at hmain
  set a0 := t / 143
  set b0 := t % 143
  have ha0 : a0 < 105 := by omega
  have hb0 : b0 < 143 := by omega
  have ht_eq : a0 * 143 + b0 = t := Nat.div_add_mod' t 143 |>.symm ▸ by ring
  have houter_split := foldl_range_split outer (fun _ _ => rfl) 105 a0 initS ha0 hmain
  have hinv_a0 : Inv (a0 * 143) ((List.foldl outer (initS, true) (List.range' 0 a0)).1) := by
    have hinv_aux : Inv ((0 + a0) * 143) ((List.foldl outer (initS, true) (List.range' 0 a0)).1) := by
      apply foldl_range_inv outer (fun n s => Inv (n * 143) s) 0 (fun _ _ => rfl)
      · intro a s hp hok
        dsimp [outer] at hok ⊢
        rw [Nat.zero_add] at hp ⊢
        have hres := foldl_range_inv (fun st2 b => step st2 (a * 143 + b)) Inv (a * 143)
          (fun _ _ => rfl) (fun b s' hp' hok' => hstep_inv (a * 143 + b) s' hp' hok') 143 s hp hok
        rwa [show a * 143 + 143 = (a + 1) * 143 by ring] at hres
      · simpa using hinv0
      · exact houter_split.1
    simpa using hinv_aux
  have hchunk_ok : (List.foldl (fun st2 b => step st2 (a0 * 143 + b))
      ((List.foldl outer (initS, true) (List.range' 0 a0)).1, true) (List.range' 0 143)).2 = true := by
    simpa [outer] using houter_split.2
  have hinner_split := foldl_range_split (fun st2 b => step st2 (a0 * 143 + b))
    (fun _ _ => rfl) 143 b0 ((List.foldl outer (initS, true) (List.range' 0 a0)).1) hb0 hchunk_ok
  set s_t := (List.foldl (fun st2 b => step st2 (a0 * 143 + b))
    ((List.foldl outer (initS, true) (List.range' 0 a0)).1, true) (List.range' 0 b0)).1
  have hinv_t : Inv t s_t := by
    have hinv_b0 := foldl_range_inv (fun st2 b => step st2 (a0 * 143 + b)) Inv (a0 * 143)
      (fun _ _ => rfl) (fun b s' hp' hok' => hstep_inv (a0 * 143 + b) s' hp' hok')
      b0 ((List.foldl outer (initS, true) (List.range' 0 a0)).1) hinv_a0 hinner_split.1
    rwa [ht_eq] at hinv_b0
  have hok_t : (((s_t &&& hiMask) == 0) || checkExcess s_t t) = true := by
    rw [ht_eq] at hinner_split
    exact hinner_split.2
  have hcop_prime : ∀ p : ℕ, p ∈ (Finset.Ioc y (y + x)).filter Nat.Prime →
      (2 * (t + (p - y) / 2) + 1) < 2 * 15175 ∧
      p = y + 2 * ((p - y) / 2) ∧ 1 ≤ (p - y) / 2 ∧ (p - y) / 2 ≤ 109 + k ∧
      maskOdd.testBit (t + (p - y) / 2) = true := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hyp, hpy⟩, hpp⟩ := hp
    have hp_gt : 13 < p := by omega
    have hmod_ne : ∀ q : ℕ, 1 < q → q ≤ 13 → p % q ≠ 0 := by
      intro q hq1 hq13 h0
      rcases hpp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl <;> omega
    have hp_odd : p % 2 = 1 := by
      have := hmod_ne 2 (by omega) (by omega)
      omega
    have hpeq : p = y + 2 * ((p - y) / 2) := by omega
    have hd1 : 1 ≤ (p - y) / 2 := by omega
    have hdk : (p - y) / 2 ≤ 109 + k := by omega
    have hlt15 : t + (p - y) / 2 < 15175 := by omega
    have hmod30030 : ∀ q : ℕ, q ∣ 30030 → (2 * (t + (p - y) / 2) + 1) % q = p % q := by
      intro q hq
      rw [show 2 * (t + (p - y) / 2) + 1 = (2 * t + 1) + 2 * ((p - y) / 2) by omega, ← hy_rem]
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hq, ← Nat.add_mod, ← hpeq]
    have hcop_bool : ((2 * (t + (p - y) / 2) + 1) % 2 != 0 &&
        (2 * (t + (p - y) / 2) + 1) % 3 != 0 &&
        (2 * (t + (p - y) / 2) + 1) % 5 != 0 &&
        (2 * (t + (p - y) / 2) + 1) % 7 != 0 &&
        (2 * (t + (p - y) / 2) + 1) % 11 != 0 &&
        (2 * (t + (p - y) / 2) + 1) % 13 != 0) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [hmod30030 2 (by decide)]; exact hmod_ne 2 (by omega) (by omega)
      · rw [hmod30030 3 (by decide)]; exact hmod_ne 3 (by omega) (by omega)
      · rw [hmod30030 5 (by decide)]; exact hmod_ne 5 (by omega) (by omega)
      · rw [hmod30030 7 (by decide)]; exact hmod_ne 7 (by omega) (by omega)
      · rw [hmod30030 11 (by decide)]; exact hmod_ne 11 (by omega) (by omega)
      · rw [hmod30030 13 (by decide)]; exact hmod_ne 13 (by omega) (by omega)
    refine ⟨by omega, hpeq, hd1, hdk, ?_⟩
    rw [maskOdd_eq_cop _ hlt15]
    exact hcop_bool
  set S_cop := (Finset.Icc (t + 1) (t + 109 + k)).filter (fun d => maskOdd.testBit d = true)
  have hsub_inj : ∀ p₁ ∈ (Finset.Ioc y (y + x)).filter Nat.Prime,
      ∀ p₂ ∈ (Finset.Ioc y (y + x)).filter Nat.Prime,
        t + (p₁ - y) / 2 = t + (p₂ - y) / 2 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (hcop_prime p₁ hp₁).2.1
    have h2 := (hcop_prime p₂ hp₂).2.1
    omega
  have hmap_mem : ∀ p ∈ (Finset.Ioc y (y + x)).filter Nat.Prime, t + (p - y) / 2 ∈ S_cop := by
    intro p hp
    obtain ⟨_, _, hd1, hdk, hmask⟩ := hcop_prime p hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hmask⟩
  have hcard_le_cop : ((Finset.Ioc y (y + x)).filter Nat.Prime).card ≤ S_cop.card :=
    Finset.card_le_card_of_injOn (fun p => t + (p - y) / 2) hmap_mem hsub_inj
  have hpi_k := pi_list_le_primeCounting ⟨k, hk_lt⟩
  rw [← hx_eq] at hpi_k
  have hsl := hinv_t.2 ⟨k, hk_lt⟩
  have hpi_le_62 := pi_list_le_62 ⟨k, hk_lt⟩
  dsimp only [S_cop] at hcard_le_cop
  dsimp only at hsl hpi_k hpi_le_62
  simp only [Bool.or_eq_true, beq_iff_eq] at hok_t
  rcases hok_t with hzero | hexcess
  · have hlt512 := hiMask_and_zero_iff s_t k hk_lt hzero
    omega
  · by_cases hlt512 : ((s_t >>> (10 * k)) &&& 0x3FF) < 512
    · rw [lane_eq_div_mod] at hlt512
      omega
    · rw [List.all_eq_true] at hexcess
      have hchk := hexcess k (List.mem_range'.mpr ⟨k, hk_lt, by omega⟩)
      dsimp at hchk
      rw [if_neg hlt512] at hchk
      have hsum_mem : x + y ∈ (Finset.Ioc y (y + x)).filter Nat.Prime := by
        rw [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨by omega, by omega⟩, hpsum⟩
      have hmask_end : maskOdd.testBit (t + (109 + k)) = true := by
        have h := (hcop_prime (x + y) hsum_mem).2.2.2.2
        rw [hdiv_xy] at h
        exact h
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.and_eq_true] at hchk
      rcases hchk with hfalse | ⟨hlane512, hhits⟩
      · rw [hmask_end] at hfalse; cases hfalse
      · have hcard_eq : S_cop.card = ([47, 47, 47, 48, 48, 49, 50, 50, 51, 51, 51, 52, 53, 53, 53, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 56, 57, 58, 58, 58, 59, 59, 60, 61, 61, 61, 61, 61, 62, 62, 62, 62] : List ℕ)[k]'hk_lt + 1 := by
          dsimp only [S_cop]
          rw [lane_eq_div_mod] at hlane512
          rw [hlane512] at hsl
          omega
        have hexists_comp : ∀ q : ℕ, 1 < q → q ≤ 19 →
            (List.range' 0 q).all (fun rem =>
              (List.range' 1 (109 + k)).any (fun d =>
                maskOdd.testBit (t + d) && ((2 * (t + d) + 1) % q == rem))) = true →
            ∃ d : ℕ, 1 ≤ d ∧ d ≤ 109 + k ∧ maskOdd.testBit (t + d) = true ∧ ¬ Nat.Prime (y + 2 * d) := by
          intro q hq1 hq19 hqall
          rw [List.all_eq_true] at hqall
          set rem := ((2 * t + 1) + (q - y % q)) % q
          have hrem_lt : rem < q := Nat.mod_lt _ (by omega)
          have hrem := hqall rem (List.mem_range'.mpr ⟨rem, hrem_lt, by omega⟩)
          rw [List.any_eq_true] at hrem
          obtain ⟨d, hdMem, hdOk⟩ := hrem
          rw [List.mem_range'] at hdMem
          obtain ⟨i, hi, rfl⟩ := hdMem
          simp only [Bool.and_eq_true, beq_iff_eq] at hdOk
          obtain ⟨hmaskd, hmodq⟩ := hdOk
          refine ⟨1 + 1 * i, by omega, by omega, hmaskd, ?_⟩
          have hdvdq : q ∣ y + 2 * (1 + 1 * i) := by
            rw [← ZMod.natCast_eq_zero_iff]
            have hz : ((2 * (t + (1 + 1 * i)) + 1 : ℕ) : ZMod q) = ((rem : ℕ) : ZMod q) := by
              rw [← ZMod.natCast_mod, hmodq, ZMod.natCast_mod]
            have hyq : ((y % q : ℕ) : ZMod q) = (y : ZMod q) := ZMod.natCast_mod y q
            have hle_yq : y % q ≤ q := le_of_lt (Nat.mod_lt _ (by omega))
            have hrem_z : ((rem : ℕ) : ZMod q) = ((2 * t + 1 : ℕ) : ZMod q) - (y : ZMod q) := by
              dsimp [rem]
              rw [ZMod.natCast_mod]
              push_cast
              rw [Nat.cast_sub hle_yq]
              push_cast
              rw [hyq, ZMod.natCast_self]
              ring
            have heq_z : ((y + 2 * (1 + 1 * i) : ℕ) : ZMod q) =
                (y : ZMod q) + ((2 * (t + (1 + 1 * i)) + 1 : ℕ) : ZMod q) - ((2 * t + 1 : ℕ) : ZMod q) := by
              push_cast; ring
            rw [heq_z, hz, hrem_z]
            ring
          intro hpd
          rcases hpd.eq_one_or_self_of_dvd _ hdvdq with h1 | hself <;> omega
        have ⟨d, hd1, hdk, hmaskd, hnpd⟩ :
            ∃ d : ℕ, 1 ≤ d ∧ d ≤ 109 + k ∧ maskOdd.testBit (t + d) = true ∧ ¬ Nat.Prime (y + 2 * d) := by
          rcases hhits with h17 | h19
          · exact hexists_comp 17 (by omega) (by omega) h17
          · exact hexists_comp 19 (by omega) (by omega) h19
        have htd_mem : t + d ∈ S_cop := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hmaskd⟩
        have hnot_img : ∀ p ∈ (Finset.Ioc y (y + x)).filter Nat.Prime, t + (p - y) / 2 ≠ t + d := by
          intro p hp heq
          have hpeq := (hcop_prime p hp).2.1
          have hpp := (Finset.mem_filter.mp hp).2
          have hpd : p = y + 2 * d := by omega
          rw [hpd] at hpp
          exact hnpd hpp
        have hcard_erase : ((Finset.Ioc y (y + x)).filter Nat.Prime).card ≤ (S_cop.erase (t + d)).card := by
          apply Finset.card_le_card_of_injOn (fun p => t + (p - y) / 2)
          · intro p hp
            exact Finset.mem_erase.mpr ⟨hnot_img p hp, hmap_mem p hp⟩
          · exact hsub_inj
        rw [Finset.card_erase_of_mem htd_mem, hcard_eq, Nat.add_sub_cancel] at hcard_erase
        exact hcard_erase.trans hpi_k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000720_R1.H2 := by
  intro h1 h2 h3 h4 x y hx216 hxy hsq h8000 hpsum hb
  have hnx1 : ¬ y ≤ x + 1 := by nlinarith
  have hb' : Nat.Prime (x + 1) ∨ Nat.Prime y := by
    rcases hb with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hnx1
  have hsum_odd : (x + y) % 2 = 1 := by
    have hne2 : x + y ≠ 2 := by omega
    exact Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hpsum hne2)
  have hx_even : x % 2 = 0 := by
    rcases hb' with hx1 | hy
    · have hx1_odd : (x + 1) % 2 = 1 := by
        have hne2 : x + 1 ≠ 2 := by omega
        exact Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hx1 hne2)
      omega
    · have hy_odd : y % 2 = 1 := by
        have hne2 : y ≠ 2 := by nlinarith
        exact Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hy hne2)
      omega
  have hy_odd : y % 2 = 1 := by omega
  by_cases hx300 : x ≤ 300
  · exact small_x_300_bound hx216 hx300 hx_even hsq hy_odd hpsum
  · by_cases hx3158 : x ≤ 3158
    · rcases hb' with hx1 | hy
      · exact h1 x y (by omega) hx3158 hx_even hsq hy_odd hpsum hx1
      · by_cases hx1p : Nat.Prime (x + 1)
        · exact h1 x y (by omega) hx3158 hx_even hsq hy_odd hpsum hx1p
        · exact h2 x y (by omega) hx3158 hx_even hsq hy_odd hpsum hx1p hy
    · rcases hb' with hx1 | hy
      · exact h3 x y (by omega) hx_even hsq hy_odd hpsum hx1
      · by_cases hx1p : Nat.Prime (x + 1)
        · exact h3 x y (by omega) hx_even hsq hy_odd hpsum hx1p
        · exact h4 x y (by omega) hx_even hsq hy_odd hpsum hx1p hy

end

end OMA.R_oeis_a000720_R1_H2_R1
