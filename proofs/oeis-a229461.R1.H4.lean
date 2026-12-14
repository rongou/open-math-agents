import OMAReductions.R_oeis_a229461_R1

/-! The finite pentagon exception list. A sorted pair of positive legs has
a bound from the strict triangle inequality. The exclusions are checked
within that bound, and the other inputs use explicit pairs of legs. -/

namespace A229461Finite
open OMA.S_oeis_a229461

private def exceptions : Finset ℕ := {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 16, 18, 21, 22, 24, 25, 30, 33, 37, 40, 42, 45, 48, 57, 58, 70, 72, 78, 85, 88, 93, 102, 105, 120, 130, 133, 165, 168, 177, 190, 210, 232, 253, 273, 280, 312, 330, 345, 357, 385, 408, 462, 520, 760, 840, 1320, 1365, 1848}

private def limit (k y : ℕ) : ℕ := (k - 2 * y - 1) / (2 * y + 2)

private def valid (k y z : ℕ) : Prop :=
  let m := k + y ^ 2 + z ^ 2
  1 ≤ y ∧ 1 ≤ z ∧ y + z < m.sqrt ∧ m.sqrt ^ 2 = m

private instance (k y z : ℕ) : Decidable (valid k y z) := by
  unfold valid
  infer_instance

private def search (k : ℕ) : Bool :=
  (List.range' 1 (k / 2).sqrt).any fun y =>
    (List.range' y (limit k y + 1 - y)).any fun z => decide (valid k y z)

private theorem found_of_sorted {k x y z : ℕ} (hy : 1 ≤ y) (hyz : y ≤ z) (h : y + z < x)
    (hx : x ^ 2 = k + y ^ 2 + z ^ 2) : search k = true := by
  have hlow : 2 * y * z + 2 * y + 2 * z + 1 ≤ k := by
    have hs : (y + z + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith only [hs, hx]
  have hy0 : y ≤ (k / 2).sqrt := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    have hmul : y * y ≤ y * z := Nat.mul_le_mul_left _ hyz
    nlinarith only [hlow, hmul]
  have hz0 : z ≤ limit k y := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * y + 2)).mpr
    have hmul : z * (2 * y + 2) + 2 * y + 1 ≤ k := by nlinarith only [hlow]
    omega
  apply List.any_eq_true.mpr
  refine ⟨y, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩
  refine List.any_eq_true.mpr ⟨z, List.mem_range'_1.mpr ⟨hyz, by omega⟩, ?_⟩
  apply decide_eq_true
  change 1 ≤ y ∧ 1 ≤ z ∧ y + z < (k + y ^ 2 + z ^ 2).sqrt ∧
    (k + y ^ 2 + z ^ 2).sqrt ^ 2 = k + y ^ 2 + z ^ 2
  rw [← hx, Nat.sqrt_eq']
  exact ⟨hy, by omega, h, rfl⟩

private theorem no_of_search (k : ℕ) (h : search k = false) : NoPentagon k := by
  rintro ⟨x, y, z, hy, hz, hxy, hx⟩
  have hn : search k = true := by
    rcases le_total y z with hyz | hzy
    · exact found_of_sorted hy hyz hxy hx
    · exact found_of_sorted (x := x) (y := z) (z := y) hz hzy (by omega)
        (by simpa only [add_right_comm k] using hx)
  rw [h] at hn
  contradiction

private def denied (ks : List ℕ) : Prop := ks.all (fun k => !search k) = true

private def neg0 : List ℕ := [1, 2, 3, 4, 5, 6]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
section
private def negProof0 : PLift (denied neg0) := ⟨by unfold denied; decide +kernel⟩

private def neg6 : List ℕ := [8, 9, 10, 12, 13, 16]

private def negProof6 : PLift (denied neg6) := ⟨by unfold denied; decide +kernel⟩

private def neg12 : List ℕ := [18, 21, 22, 24, 25, 30]

private def negProof12 : PLift (denied neg12) := ⟨by unfold denied; decide +kernel⟩

private def neg18 : List ℕ := [33, 37, 40, 42, 45, 48]

private def negProof18 : PLift (denied neg18) := ⟨by unfold denied; decide +kernel⟩

private def neg24 : List ℕ := [57, 58, 70, 72, 78, 85]

private def negProof24 : PLift (denied neg24) := ⟨by unfold denied; decide +kernel⟩

private def neg30 : List ℕ := [88, 93, 102, 105, 120, 130]

private def negProof30 : PLift (denied neg30) := ⟨by unfold denied; decide +kernel⟩

private def neg36 : List ℕ := [133, 165, 168, 177, 190, 210]

private def negProof36 : PLift (denied neg36) := ⟨by unfold denied; decide +kernel⟩

private def neg42 : List ℕ := [232, 253, 273, 280, 312, 330]

private def negProof42 : PLift (denied neg42) := ⟨by unfold denied; decide +kernel⟩

private def neg48 : List ℕ := [345, 357, 385, 408, 462, 520]

private def negProof48 : PLift (denied neg48) := ⟨by unfold denied; decide +kernel⟩

private def neg54 : List ℕ := [760, 840, 1320, 1365, 1848]

private def negProof54 : PLift (denied neg54) := ⟨by unfold denied; decide +kernel⟩

private def exceptionList : List ℕ := neg0 ++ neg6 ++ neg12 ++ neg18 ++ neg24 ++ neg30 ++ neg36 ++ neg42 ++ neg48 ++ neg54

private theorem exceptionList_finset : exceptionList.toFinset = exceptions := by decide +kernel

private theorem exceptionList_pos : (exceptionList.all (fun k => decide (1 ≤ k))) = true := by decide +kernel

private theorem allDenied : denied exceptionList := by
  unfold denied exceptionList
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨?_, negProof54.down⟩
  repeat' rw [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨negProof0.down, negProof6.down⟩, negProof12.down⟩,
    negProof18.down⟩, negProof24.down⟩, negProof30.down⟩, negProof36.down⟩,
    negProof42.down⟩, negProof48.down⟩

private theorem allNegative (k : ℕ) (h : k ∈ exceptions) : 1 ≤ k ∧ NoPentagon k := by
  have hm : k ∈ exceptionList := List.mem_toFinset.mp (exceptionList_finset.symm ▸ h)
  have hp := of_decide_eq_true (List.all_eq_true.mp exceptionList_pos k hm)
  have hb := List.all_eq_true.mp allDenied k hm
  exact ⟨hp, no_of_search k (by simpa using hb)⟩

private def unpack (word offset : ℕ) : ℕ × ℕ :=
  let r := word >>> (18 * offset)
  (r % 512, r / 512 % 512)

private def verified (lo len word : ℕ) : Prop :=
  (List.range' lo len).all (fun k =>
    let yz := unpack word (k - lo)
    decide (k ∈ exceptions ∨ valid k yz.1 yz.2)) = true

private theorem verified_spec {lo len word k : ℕ} (h : verified lo len word)
    (hl : lo ≤ k) (hh : k < lo + len) (he : k ∉ exceptions) : ¬ NoPentagon k := by
  have hv := of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨hl, hh⟩))
  rcases hv.resolve_left he with ⟨hy, hz, hg, hs⟩
  intro hno
  exact hno ⟨_, _, _, hy, hz, hg, hs⟩

private def positive1 : PLift (verified 1 64 0x20040c01008040802030080401000000000040040a010180410020280818010380408040000002010180c0000010041401000000402000000601028040000018081001008040000020040401000000802010080c01018040000000000201000000000010040801000000402000000601008040000000000401000000000000000201000000000000000000000000000) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive65 : PLift (verified 65 64 0xa00408010180c2802050043c01098041402000000201028040c04010043801048040402020100601088041404018080c010480c0000020041601000000802058083001008040c060200c0401038040000070042c01018041c020000012010680400000300408010180c0c02060040201000001802010042401028040402000000601000000c040500420010280c1402) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive129 : PLift (verified 129 64 0x48100401000002404030045c01018040c02080042a010e80420020a80808010180c00000e0040e010480438020380854010280420040000002010480c00000100450010280c04020400406010c8041002018081401068040c06020042201048140802088084801038041004060040a010080418020b00404010380c2c02010081e01018040000030041001000000c02) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive193 : PLift (verified 193 64 0x400818010080400000300404010780c0c02140043a01018045002070047801048041c020601008010180c0c041300474010a8044c02000003601028041c040d80820010a80c14060400402010280c1002010040c01118040402060040601098041802110046801000004402020041201038040802090041c01058042402100040a010380c4002028086001008040804) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive257 : PLift (verified 257 64 0x1a0040401048046802010089c01018042804000000e010480c0c041900408010180c64020e0041e011880438020900414010280424020400446010d80410021180890011780438040400c0201088042404010048c01058240402000000601058041408018082801038040000020041a010580c08020680884011580424060c0040a01088143002050041001078041402) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive321 : PLift (verified 321 64 0x600408010180c18021f0041c010880c7c02040045a010280410021680838010b80418040800426010280c2002110040c010580444020300802010681c000001004b0011080404020981006010380444040180834011080c00000200452010a80408020500418011b8041402060080a010f804200607004a401000001c020a0044e011a8042802030043001008040c02) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive385 : PLift (verified 385 64 0xc8100c012480418061500444010780c54020a00402010782c280201004d8010380404020a00c060105814540405004d4010d80414020200466010980408021980810010d80c1808220040a011380488020d004cc0121804340200000160106804280603004c801048040c02028101e01008043404078080401128041406200040e0101804800203808c001088040000) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive449 : PLift (verified 449 64 0x2004100110804080204008fc01068042c0a180040a011080c60022900428010680ca402100043601048044002030044c010981c0c022800476010480ca00217004f001008045c020600404010381c18020b0041401018042c020800472012680420020f00408010180c3c020400432010000010020c8082401028042004090081a01058043c0425004e001078049402) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive513 : PLift (verified 513 64 0xc0080e01008040c042f004040104814bc02010088a01018044c041b00458010881c6c02040040801078041002020091401058040c061200422010280448020d00510010580c34021a00412012c8046802048080c010980448042c004820119804b0020700418010c8041c020600802010380410060100504010c80c04020000006012a8041c04090045001188042402) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive577 : PLift (verified 577 64 0x80080c010f804380a0900464011e8042402340049a010f80cd0020500538010380414021e00402011480478020100434010380c04020d00806010680414040180810010880478040200416010680c08020b0052c010e8042c020200c0a0114814180a31005280104804c402058104201308042c04030041c010480c0c02060048e010a80418021300430012f8044c02) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive641 : PLift (verified 641 64 0x80040a01048042002028082401398040804060042e012180418020300558010a8140c020a0044e01388042802210041401178148402380040e0116804e0020380950010080428041381004010c8048404370054c0101804dc0204004a2010580410022880808010180c0c06100044a011f80440021280944010280410040c00412011f80c30020700420010280c1c02) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive705 : PLift (verified 705 64 0x400c08010b8043c04070057c01198041c020000012010280430060480818012480418083e00456010280cf802190040c011280464022400432010b81490020500440011280c14020e0041e010380438020780874010680490041200402010380c48020100568013b80404021800406010b81c60023b00564010a804ec0202004ae011180408022b8087001178046004) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive769 : PLift (verified 769 64 0x80040601448042002018081c012880c140602004ca01108140802328084801048042004060040a01278041802430042c010480d0c020b008c6014280444080300480010f8040c02140041401078045002050098c01098041c0a0c0040e011a80430024100588010980d0402260042a010080498020f0040401058043c0204004be010180410022f80980013f8049804) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive833 : PLift (verified 833 64 0x400404012b804100207005bc01018041c021e0043e012b80c78020b00408010180c2c02020081201488041c04048088c0102804780416004d6010d80458021100430010880444022a0040c010d80ca802050044c010880c140213008d20106804440434808880103804a8044600462011080518020d005a4014580434020000002011080c5806010041001288040402) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive897 : PLift (verified 897 64 0x800c020120804840401005dc012e80404020581006014e804bc040f00498012e80c3c02020046e010480408021b80854014d8048406150080a01098043c044d005d0010780534021b8102a011780414080300414010e8040c024c0041a011780d30021f005c8010b8047c02120040e0109814480217005c4010b80c5c022c004de0105804b002090042001008042402) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive961 : PLift (verified 961 64 0x400430010080410020c00804011080c0c061a004fa010180468023e808180153804100406008080108804300a0d005f4010a8043402100041e0102804400207808a001308041c06520042e010280d4802050040c0106804140230004460108814c0021900438011380464020e00872010380414042100424011380c84020800416010380c20022f005e00118804bc02) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive1025 : PLift (verified 1025 64 0x1600402010e80c5802010061c01098040402060040601118041802590061801048056402020047e010780408021f808ac011580418040e0040a010780c3802028086001578040804240041401338049002030060c01048140c022400d0201568041806090042801238042402560040e010a82d58020b0043c01058042c020f0084a011181c2404070060001108041c02) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive1089 : PLift (verified 1089 64 0x400c04010a80ce4045f0044401018057c023800412011d804e0022700408010c8049c025e0048601378057802170063401028045c02048105201068049c040500630010280c14020a0040c015c8042802030082c013680460080800512011680420024480a28010380428040c00416011680c30025b0041c01258056c02070090e010e8044c084380810012580c3004) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive1153 : PLift (verified 1153 64 0x1c008060104804580a01808c401298041804020052a010d80408023b004480163804ec02120080a011880480060900414013a804240205009260162804ec040300420013a80c0c02100043a011380440020e8086c011e8043808180040e010580460020700648011e80c1c02280048a0160804a00239004bc0119824e4020400426010a8041002130064001008044c02) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive1217 : PLift (verified 1217 64 0xa00408010180c2802020082401068043c060c0045e010280430020500678012b8041402080049601688042002150040c012b80c54026800536013d805a0022b006700120804ac02258101601038045404110066c011980444020e0042a010980438020a808c8010b80414062000410010980c80020400a6401658043804060040201038141802010047001078040402) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive1281 : PLift (verified 1281 64 0x420040a010f8050802230047c01168048c022e0054a0112804b8020300438011b8040c026e0049e011280db802070069401058041c02000000e010f8140c046d004500140805b4021600442010880458020f004d4014080c3c020400542010880c10025080818016b8045804060081e01008043c046b00404011681dac020100812010180434083f004d0011b81cfc02) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive1345 : PLift (verified 1345 64 0x1800c0c010b8041404450041c010980514027400416010b80dd0021d006b80103804740230004220117804c00273006b4010d805cc024400556017280510025580810012f804c0040600446010780418021180854017180510041500802010780c00000100428010480404020a008060123804c00609004dc01428042402020041a012e80408020d006a0016f8043402) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive1409 : PLift (verified 1409 64 0x7a0040e010580de80219006dc01268046402480046e010e80520027900488012680de402040041801148041002060082c010881520040a00566011480c280211006d0010080444021e00404010e814780277006cc0101805dc021e00d62010680444045880808010180c780408004aa010680c2002050048401028041402180046a0145804600225006c001108049402) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive1473 : PLift (verified 1473 64 0x600410014b80418020d006fc010780c3402200057a017e804800209004f8011281424021a004020104804680201006f4011580404021200406010480c48027d00420011f805f402020044e012780408020f00414011f80c3c027c0040a010a805f0020280ae8010c80408041381026010a80c3c04030045c010c80c0c0217008360105804480633004400108804cc02) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive1537 : PLift (verified 1537 64 0x30810120100804300604808040106804ac06080058a010180420023700718010b804dc024e00408010180d38020500494010b80c14021000586010280440021b0050001068146c02820041c010280e08024d0040c0181805340236004160122824d8022900708014c804a4023600cba010380534042e808440112804d804160057e010380c58020b0043001078042c02) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive1601 : PLift (verified 1601 64 0x200414013a8140802230049c010e8048c02270080a015180454080700468011c8041c0214004c601088045002030050c01058040c02880043e012280620020f80b30011780450040c0040e013880430022b00434011780cac020a0041e0186804280207808180105814300404004c2011080410023080824012a8042804090087a011080c180a170072001378045c02) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive1665 : PLift (verified 1665 64 0x120040c012480448020b0075c010d81c2c021200c42012d8047c081500428010380454028e004ce01078063802338086c018d80420080600482011d80418020900410011682c2402040085a01188044806168084c011180418048c005a2013a8063002530074801048054c021681002010c80428120100744010a80404023a00406018a804e8020180910010a80c2406) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive1729 : PLift (verified 1729 64 0x2600418012f80498020600924015880c240a04005ba012f80c10021f004a801938047c022a00832010b80428062f00774010d804bc02080041201068042002570045001008055c029200404010680e48023d0076c0101804f402048108601158055c040500408010180c140256004d2010f8055802348081c0102804bc062e004220155804b8020880b60018f8055804) :=
  ⟨by unfold verified; decide +kernel⟩

private def positive1793 : PLift (verified 1793 56 0x2010480c18060100798011380404024000406019880500022700414015a8049c0202005c601048140802070079001088041c020c0040a01288243002970042c01168065c020e005c2010580438020300528011680c0c020a004da011f8042802130043c01958044c020f0080e013e8040c04950078001588065402) :=
  ⟨by unfold verified; decide +kernel⟩

end
private theorem allPositive {k : ℕ} (lo : 1 ≤ k) (hi : k ≤ 1848)
    (he : k ∉ exceptions) : ¬ NoPentagon k := by

  by_cases h : k < 65
  · exact verified_spec positive1.down (by omega) h he

  by_cases h : k < 129
  · exact verified_spec positive65.down (by omega) h he

  by_cases h : k < 193
  · exact verified_spec positive129.down (by omega) h he

  by_cases h : k < 257
  · exact verified_spec positive193.down (by omega) h he

  by_cases h : k < 321
  · exact verified_spec positive257.down (by omega) h he

  by_cases h : k < 385
  · exact verified_spec positive321.down (by omega) h he

  by_cases h : k < 449
  · exact verified_spec positive385.down (by omega) h he

  by_cases h : k < 513
  · exact verified_spec positive449.down (by omega) h he

  by_cases h : k < 577
  · exact verified_spec positive513.down (by omega) h he

  by_cases h : k < 641
  · exact verified_spec positive577.down (by omega) h he

  by_cases h : k < 705
  · exact verified_spec positive641.down (by omega) h he

  by_cases h : k < 769
  · exact verified_spec positive705.down (by omega) h he

  by_cases h : k < 833
  · exact verified_spec positive769.down (by omega) h he

  by_cases h : k < 897
  · exact verified_spec positive833.down (by omega) h he

  by_cases h : k < 961
  · exact verified_spec positive897.down (by omega) h he

  by_cases h : k < 1025
  · exact verified_spec positive961.down (by omega) h he

  by_cases h : k < 1089
  · exact verified_spec positive1025.down (by omega) h he

  by_cases h : k < 1153
  · exact verified_spec positive1089.down (by omega) h he

  by_cases h : k < 1217
  · exact verified_spec positive1153.down (by omega) h he

  by_cases h : k < 1281
  · exact verified_spec positive1217.down (by omega) h he

  by_cases h : k < 1345
  · exact verified_spec positive1281.down (by omega) h he

  by_cases h : k < 1409
  · exact verified_spec positive1345.down (by omega) h he

  by_cases h : k < 1473
  · exact verified_spec positive1409.down (by omega) h he

  by_cases h : k < 1537
  · exact verified_spec positive1473.down (by omega) h he

  by_cases h : k < 1601
  · exact verified_spec positive1537.down (by omega) h he

  by_cases h : k < 1665
  · exact verified_spec positive1601.down (by omega) h he

  by_cases h : k < 1729
  · exact verified_spec positive1665.down (by omega) h he

  by_cases h : k < 1793
  · exact verified_spec positive1729.down (by omega) h he

  exact verified_spec positive1793.down (by omega) (by omega) he

end A229461Finite

open A229461Finite OMA.S_oeis_a229461

theorem OMA.solution : OMA.R_oeis_a229461_R1.H4 := by
  intro k hk
  change (1 ≤ k ∧ NoPentagon k) ↔ k ∈ exceptions
  constructor
  · rintro ⟨hk1, hno⟩
    by_contra he
    exact (allPositive hk1 hk he) hno
  · exact allNegative k
