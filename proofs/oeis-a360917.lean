import OMAStatements.S_oeis_a360917
import Mathlib


namespace OMA.Aux360917U

def bt (x i : ℕ) : ℕ := Nat.mod (Nat.shiftRight x i) 2

def pc (b : ℕ) : ℕ := Nat.add (Nat.add (bt b 0) (bt b 1)) (Nat.add (bt b 2) (bt b 3))

def vd0 (a b c : ℕ) : ℕ := Nat.add (bt b 1) (Nat.add (bt a 0) (bt c 0))
def vd1 (a b c : ℕ) : ℕ := Nat.add (Nat.add (bt b 0) (bt b 2)) (Nat.add (bt a 1) (bt c 1))
def vd2 (a b c : ℕ) : ℕ := Nat.add (Nat.add (bt b 1) (bt b 3)) (Nat.add (bt a 2) (bt c 2))
def vd3 (a b c : ℕ) : ℕ := Nat.add (bt b 2) (Nat.add (bt a 3) (bt c 3))

def lw (x d : ℕ) : ℕ := cond (Nat.ble d 1) x 0

def ld (a b c : ℕ) : ℕ :=
  Nat.add (Nat.add (lw (bt b 0) (vd0 a b c)) (lw (bt b 1) (vd1 a b c)))
    (Nat.add (lw (bt b 2) (vd2 a b c)) (lw (bt b 3) (vd3 a b c)))

def okd (x d : ℕ) : Bool := Nat.beq x 0 || Nat.ble d 2

def nob (b c i : ℕ) : Bool :=
  Nat.beq (Nat.mul (Nat.mul (bt b i) (bt b (i+1))) (Nat.mul (bt c i) (bt c (i+1)))) 0

def okv (a b c : ℕ) : Bool :=
  okd (bt b 0) (vd0 a b c) && okd (bt b 1) (vd1 a b c) && okd (bt b 2) (vd2 a b c) &&
  okd (bt b 3) (vd3 a b c) && nob b c 0 && nob b c 1 && nob b c 2

def tab (r : ℕ) : ℕ :=
  match r with
  | 0 => 0x1a0030006000b0018002c005800a0018002c005800a001600280050009
  | 1 => 0x781c0000000000000000000000000e03400000000000000000001e00380e001a000000000000000003800681a0030000000000000000007800e001c0034007800e001c003400000000000000000000000000000000038006800d00180038006800d001806800c0018002c000000f001e0000000000e001c0000000000e001c0000000000d001a0000007800e001c0034007000d001a0030007000d001a0030006800c0018002c007800e001c0034007000d001a0030007000d001a0030006800c0018002c00038006800d00180034006000c00160034006000c00160030005800b001400000000000781c0000000000e034000000000000701a0000000000d03000000000000e001a003800681a003000000000000d00180034006018002c007800e001c0034007000d001a0030007000d001a0030006800c0018002c00038006800d00180034006000c00160034006000c00160030005800b00140000007000e03400000006800d03000000006800d03000000006000c02c00038006800d00180034006000c00160034006000c00160030005800b00140038006800d00180034006000c00160034006000c00160030005800b00140001a0030006000b0018002c005800a0018002c005800a001600280050009
  | 2 => 0x781e0000000000000000000000000f03c00000000000000000041e07b9f0039e000000000000000083c0f7020003c0000000000000000088250882008be009000f0022003800044100001003c000000000000000008440f801f0039e083c0f701ee039a08000f001e0038000001200220902200001100200882000000f00211040000000e001f003c00902510461103e0088230041f0039e08440f8020003c007c00e781e00380090271902209422088250882008be008c811002110400084410001f003c008c8108821103e008440f801f0039e08b4106020c03d608300f581eb0394000000000107c1e000000001f004000000000000f73dc000000001cf03c000000000230041e08c010781e003800000000020f03dc083c0f701c00340090250882208be0084410001f003c008822f80200839e07c00f001cf038008c4108021003de08340f601ec039608400f781ef039c07b00e581cb035400001078211040000000f701f003c000000f701f003c000000e681cf038008c4108020d03d808400f781ec039608400f781ec039607bc0e701cb035408c811682110418084410601f003d6084410601f003d607c00f581cf039408b9b06b20d63d8b8358f62dec5b96a8358f62dec5b96a7b16e5a9cb53549
  | 3 => 0x1683a960000000000000000000000014b0280b000000000000000620eb3994a025200000000000000005b00a581605280900000000000000062d8a5816a5a540601ab60160629605300b0012b028000000000000000005ac0a5014a025205b00a5814b025405800a00140024000000c0358b629800000b0316a5a5600000b6014b02c000000a5812a028006ad8c52d8b02d406296b4a96a0292052c0950140024004a8084812002000601ab60160629605818a581405a5405b00b0014b0280052c0a0012a024005b00a5814b0254052c095012a021205940a201440246051009181230204000000001883ad80000000014a02c0a000000016732960000000012902809000000014b0254052c095014002400000000012a021204a80848120020006ad8a5818a5a54062c0a0016a024006296950169521205a80900149020005ac0a5014a02520514092012402060528094812902100490081810301c400000b6016b02c000000a5814a028000000a5814a028000000950129024005ac0a50145024805280948124020605280948124020604a4084010301c405b00b2814b0288052c0a2012a0246052c0a2012a024604a8091810902040598aa29145224835148920d241a0625148920d241a062490681890311c41
  | 4 => 0x1a83b1a0000000000000000000000018d0300d000000000000000720ed399ae031a00000000000000006b80c681ab7314d0000000000000007b5cd681cc6b1807b9ed701cd731a06b80d0018d0300000000000000000073c0d701ae031a073c0d701ae031a07000d001a0030000000f73ded735c00000e6b9cc6b1a00000d701ad034000000c6818c030007b60e63dcf035c0731ed5b9ae031a073c0d701c0034006b80c681a0030007b9ed701cd731a0735cc681ac6ad806b80d0018d030006340c0016c02c0073c0d701ae031a06b80c6818d02d807340d601ac031606b00c5818b02d4000000001c83b5c000000001ae0356e00000001a7331a0000000018d0314d00000001cf035c073c0d701c00340000000001ae031a06b80c681a0030007b60e781cc7b5c073c0e001ae03400731ed701ab731a06b80d0018d0300073c0d701ae031a07140d201a4030606b80c6818d02d806900c1818302c400000e781cf038000000d701ae034000000d701ae034000000c6818d0300073c0d701c5034806b80c681a4030606b80c681a4030606340b6018302c4073c0e681ae035806b80d6018d031606b80d6018d031606340c5816c02d40719ed2b9a57308d695cc235846ac6c695cc235846ac6c611ab1b1636284b
  | 5 => 0x2108c200000000000000000000000021003dcf0000000000000008c2307c21103e000000000000000008400f7820f83dcf00000000000000094651882308c20094a3180231841e08c4100021003c000000000000000008c4108021003de08c4108021003de08000f001e003800000129465194620000118c2308c200000118023104000000107821003c009465184631042008c2307c21003de08c4108020003c008400f781e00380094a3180231841e08c610782107bdc08c00f0020f0380083c0e001ee034008c8108821103e008440f801f0039e08440f801f0039e07c00e781cf035c000000002308c2000000000211041f0000000020f83de000000001f003dcf000000021103e008440f8020003c0000000001f0039e07c00e781e00380094651882308c2008c4100021003c008c2308020f83de08400f001ef038008c4108021003de083c0f701ee039a08400f781ef039c07b80e681cd03580000118823104000000108021003c00000108021003c000000f781ef038008c4108020f03dc08400f781ee039a08400f781ee039a07bc0e701cd035808c8108821103e008440f801f0039e08440f801f0039e07c00e781cf035c08c2307c20f83dcf83e0f73dee7b9ae83e0f73dee7b9ae7b9ee6b9cd7358d
  | 6 => 0x16a5a960000000000000000000000014b029490000000000000005b16a5a96b029400000000000000005ac0a5016b5294900000000000000062d8b5816a5a9406b1ab6018b629605b00b0014b028000000000000000005ac0a5014a025206300b5816b029405800a00140024000000d6358b62d800000c5b16a5a9600000b6016b02c000000a5814a028006b58c62d8b02d406316b5a96a0292062c0b50140024005a80a48120020006b1ac6018b62d6062d8b5816a5a9406300b0016b028005ac0a0014a024006300b5816b029405ac0a5014a025205ac0a5014a02520528094812902100000000016c5ad60000000016b02d6a000000014b52940000000014a02949000000018b02d4062c0b5014002400000000016a029205a80a48120020006b58c5818c5ad4062c0a0016a024006316b5016b529205a809001490200062c0b5016a029205240940128020e05a80a48149025004a0083810701cc00000c6016b02c000000b5814a028000000b5814a028000000a501290240062c0b50149025005a80a48128020e05a80a48128020e0524094010701cc06300b5816b029405ac0a5014a025205ac0a5014a025205280948129021005a96a4a9495250952549425284a0e852549425284a0e84a1283a10741cc7
  | _ => 0x1ac6b5a000000000000000000000001ad0358d000000000000000739ad6b1ce035a00000000000000007380d681cd7358d0000000000000007bdce681ce6b5807b9ed701cd731a07380d001ad030000000000000000007380d681ad0318073c0d701ae031a07000d001a0030000000f73def739c00000e6b9ce6b5a00000d701cd034000000c681ac0300083e0f73dcf035c07b9ee6b9ae031a073c0d701c0034006b80c681a0030007b9ee701cd735a0735cd681ac6b1807380d001ad030006b40c0018c02c007bc0e701ce035a07380d681ad031807340d601ac031606b00c5818b02d4000000001ce6b9c000000001ce039ae00000001ad635a000000001ad0358d00000001cf035c073c0d701c00340000000001ae031a06b80c681a00300083e0e781ee7b5c073c0e001ae034007b9ed701cd731a06b80d0018d0300073c0d701ae031a072c0d501aa031206b80c6818d02d806a80c4818902d000000e781ce038000000d701ad034000000d701ad034000000c6818c0300073c0d701cb035406b80c681aa031206b80c681aa031206340b6018902d007bc0e681ce035807380d601ad031607380d601ad031606b40c5818c02d40739ad6b1ad6318b6b58c62d8c5ad6a6b58c62d8c5ad6a6316b5a96b52949

def P (r s : ℕ) : ℕ := Nat.land (Nat.shiftRight (tab r) (Nat.mul 5 s)) 31

def idx (a b e : ℕ) : ℕ := Nat.add (Nat.mul (Nat.add (Nat.mul a 16) b) 3) e

def nx (r : ℕ) : ℕ := cond (Nat.blt r 7) (Nat.succ r) 5

def dd (r : ℕ) : ℕ := cond (Nat.beq (Nat.mod r 3) 2) 8 0

def GG (r : ℕ) : ℕ := Nat.land (Nat.shiftRight 0x41631640 (Nat.mul 4 r)) 15

def allB (N : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun i acc => acc && p i) N

def allB_spec (N : ℕ) (p : ℕ → Bool) (h : allB N p = true) : ∀ i < N, p i = true := by
  induction N with
  | zero => intro i hi; omega
  | succ N ih =>
    intro i hi
    have h' : (allB N p && p N) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · exact ih h'.1 i h1
    · subst h1; exact h'.2

def stepc (r a b e c : ℕ) : Bool :=
  !(okv a b c) || Nat.blt 2 (Nat.add e (ld a b c)) ||
  (!(Nat.beq (P (nx r) (idx b c (Nat.add e (ld a b c)))) 0) &&
    Nat.ble (Nat.add (P r (idx a b e)) (pc c)) (Nat.add (P (nx r) (idx b c (Nat.add e (ld a b c)))) (dd r)))

def inner (r a : ℕ) : Bool :=
  allB 16 (fun b => allB 3 (fun e =>
    Nat.beq (P r (idx a b e)) 0 || allB 16 (fun c => stepc r a b e c)))

def chkHalf (r h : ℕ) : Bool := allB 8 (fun a => inner r (Nat.add a (Nat.mul 8 h)))

def chkStep (r : ℕ) : Bool := chkHalf r 0 && chkHalf r 1

def chkRest : Bool :=
  allB 16 (fun b => !(Nat.beq (P 0 (idx 0 b 0)) 0) && Nat.ble (Nat.add (pc b) 9) (P 0 (idx 0 b 0))) &&
  allB 8 (fun r => allB 16 (fun b => allB 3 (fun e =>
    Nat.beq e 0 || Nat.beq (P r (idx b 0 e)) 0 || Nat.beq r 0 ||
      Nat.ble (P r (idx b 0 e)) (Nat.add (GG r) 9))))


def chkAll : Prop := allB 8 chkStep = true ∧ chkRest = true

def chkAll_ok : chkAll := by
  have h : chkHalf 0 0 = true ∧ chkHalf 0 1 = true ∧ chkHalf 1 0 = true ∧ chkHalf 1 1 = true ∧ chkHalf 2 0 = true ∧ chkHalf 2 1 = true ∧ chkHalf 3 0 = true ∧ chkHalf 3 1 = true ∧ chkHalf 4 0 = true ∧ chkHalf 4 1 = true ∧ chkHalf 5 0 = true ∧ chkHalf 5 1 = true ∧ chkHalf 6 0 = true ∧ chkHalf 6 1 = true ∧ chkHalf 7 0 = true ∧ chkHalf 7 1 = true ∧ chkRest = true := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  obtain ⟨h0_0, h0_1, h1_0, h1_1, h2_0, h2_1, h3_0, h3_1, h4_0, h4_1, h5_0, h5_1, h6_0, h6_1, h7_0, h7_1, hR⟩ := h
  refine ⟨?_, hR⟩
  show ((((((((true && chkStep 0) && chkStep 1) && chkStep 2) && chkStep 3) && chkStep 4) &&
    chkStep 5) && chkStep 6) && chkStep 7) = true
  simp only [chkStep, h0_0, h0_1, h1_0, h1_1, h2_0, h2_1, h3_0, h3_1, h4_0, h4_1, h5_0, h5_1, h6_0, h6_1, h7_0, h7_1]
  rfl

def rr (j : ℕ) : ℕ := if j < 5 then j else 5 + (j - 5) % 3

def rr_lt (j : ℕ) : rr j < 8 := by unfold rr; split_ifs <;> omega

def rr_pos (j : ℕ) (h : 1 ≤ j) : rr j ≠ 0 := by unfold rr; split_ifs <;> omega

def nx_rr (j : ℕ) : nx (rr j) = rr (j + 1) := by
  unfold nx rr
  by_cases h : j < 5
  · rw [if_pos h]
    have : Nat.blt j 7 = true := by simp [Nat.blt_eq]; omega
    rw [this]
    show j + 1 = _
    split_ifs <;> omega
  · rw [if_neg h, if_neg (by omega)]
    by_cases h2 : 5 + (j - 5) % 3 < 7
    · have : Nat.blt (5 + (j - 5) % 3) 7 = true := by simp [Nat.blt_eq]; omega
      rw [this]; show 5 + (j - 5) % 3 + 1 = _; omega
    · have : Nat.blt (5 + (j - 5) % 3) 7 = false :=
        Bool.eq_false_iff.mpr (fun h' => h2 (by simpa [Nat.blt_eq] using h'))
      rw [this]; show 5 = _; omega

def dd_rr (j : ℕ) : 8 * ((j + 1) / 3) = 8 * (j / 3) + dd (rr j) := by
  have hm : rr j % 3 = j % 3 := by unfold rr; split_ifs <;> omega
  unfold dd
  by_cases h : j % 3 = 2
  · have hv : Nat.mod (rr j) 3 = 2 := by show rr j % 3 = 2; omega
    rw [hv]; show _ = _ + 8; omega
  · have : Nat.beq (Nat.mod (rr j) 3) 2 = false :=
      Bool.eq_false_iff.mpr (fun h' => (show rr j % 3 ≠ 2 by omega) (Nat.eq_of_beq_eq_true h'))
    rw [this]; show _ = _ + 0; omega

def Esum (m : ℕ → ℕ) (j : ℕ) : ℕ := ∑ t ∈ Finset.range (j + 1), ld (m (t - 1)) (m t) (m (t + 1))

def Ssum (m : ℕ → ℕ) (j : ℕ) : ℕ := ∑ t ∈ Finset.range (j + 2), pc (m t)

def ld_zero (a c : ℕ) : ld a 0 c = 0 := by
  simp [ld, lw, bt]

def pc_zero : pc 0 = 0 := rfl

def ub (m : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) (h0 : m 0 = 0) (hz : m (n + 1) = 0)
    (hlt : ∀ t, m t < 16)
    (hv : ∀ t, 1 ≤ t → t ≤ n → okv (m (t - 1)) (m t) (m (t + 1)) = true)
    (hE1 : 1 ≤ Esum m n) (hE2 : Esum m n ≤ 2) :
    Ssum m n ≤ GG (rr n) + 8 * (n / 3) := by
  obtain ⟨hS, hR⟩ := chkAll_ok
  have hEmono : ∀ j ≤ n, Esum m j ≤ Esum m n := fun j hj =>
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  have inv : ∀ j ≤ n, P (rr j) (idx (m j) (m (j + 1)) (Esum m j)) ≠ 0 ∧
      Ssum m j + 9 ≤ P (rr j) (idx (m j) (m (j + 1)) (Esum m j)) + 8 * (j / 3) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hb := allB_spec 16 _ (Bool.and_eq_true _ _ ▸ hR).1 (m 1) (hlt 1)
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.add_eq] at hb
      have hE0 : Esum m 0 = 0 := by simp [Esum, h0, ld_zero]
      have hS0 : Ssum m 0 = pc (m 1) := by simp [Ssum, Finset.sum_range_succ, h0, pc_zero]
      rw [hE0, hS0, h0]
      exact ⟨Nat.ne_of_beq_eq_false hb.1, by simpa [rr] using hb.2⟩
    | succ j ih =>
      intro hj
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hEj : Esum m (j + 1) = Esum m j + ld (m j) (m (j + 1)) (m (j + 2)) := by
        simp [Esum, Finset.sum_range_succ]
      have hSj : Ssum m (j + 1) = Ssum m j + pc (m (j + 2)) := by
        simp [Ssum, Finset.sum_range_succ]
      have he2 : Esum m (j + 1) ≤ 2 := le_trans (hEmono _ hj) hE2
      have hst := allB_spec 8 _ hS (rr j) (rr_lt j)
      obtain ⟨hA, hB⟩ := (Bool.and_eq_true _ _).mp hst
      have h1 : inner (rr j) (m j) = true := by
        by_cases h8 : m j < 8
        · have := allB_spec 8 _ hA (m j) h8
          simpa using this
        · have := allB_spec 8 _ hB (m j - 8) (by have := hlt j; omega)
          rw [Nat.add_eq, Nat.mul_eq, show m j - 8 + 8 * 1 = m j by omega] at this
          exact this
      have h2 := allB_spec 16 _ h1 (m (j + 1)) (hlt _)
      have h3 := allB_spec 3 _ h2 (Esum m j) (by omega)
      simp only [Bool.or_eq_true, Nat.beq_eq] at h3
      rcases h3 with h3 | h3
      · exact absurd h3 ih1
      have h4 := allB_spec 16 _ h3 (m (j + 2)) (hlt _)
      have hok := hv (j + 1) (by omega) hj
      simp only [Nat.add_sub_cancel] at hok
      unfold stepc at h4
      rw [hok] at h4
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq,
        Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h4
      rw [← hEj] at h4
      rcases h4 with h4 | ⟨h5, h6⟩
      · omega
      rw [nx_rr] at h5 h6
      show P (rr (j + 1)) (idx (m (j + 1)) (m (j + 2)) (Esum m (j + 1))) ≠ 0 ∧
        Ssum m (j + 1) + 9 ≤ P (rr (j + 1)) (idx (m (j + 1)) (m (j + 2)) (Esum m (j + 1))) +
          8 * ((j + 1) / 3)
      refine ⟨Nat.ne_of_beq_eq_false h5, ?_⟩
      rw [hSj, dd_rr]
      omega
  obtain ⟨i1, i2⟩ := inv n le_rfl
  rw [hz] at i1 i2
  have hf := allB_spec 8 _ (Bool.and_eq_true _ _ ▸ hR).2 (rr n) (rr_lt n)
  have hf2 := allB_spec 16 _ hf (m n) (hlt _)
  have hf3 := allB_spec 3 _ hf2 (Esum m n) (by omega)
  simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.add_eq] at hf3
  rcases hf3 with ((hf3 | hf3) | hf3) | hf3
  · omega
  · exact absurd hf3 i1
  · exact absurd hf3 (rr_pos n hn)
  · omega

def GG_eq (n : ℕ) (hn : 1 ≤ n) :
    GG (rr n) + 8 * (n / 3) = OMA.S_oeis_a360917.a047408 (n + 1) - (if n = 4 then 1 else 0) := by
  unfold OMA.S_oeis_a360917.a047408
  by_cases h5 : n < 5
  · interval_cases n <;> rfl
  · have hr : rr n = 5 + (n - 5) % 3 := by unfold rr; rw [if_neg h5]
    rw [hr, if_neg (show ¬ n = 4 by omega)]
    have : (n - 5) % 3 = 0 ∨ (n - 5) % 3 = 1 ∨ (n - 5) % 3 = 2 := by omega
    rcases this with h | h | h
    · rw [h]; show 6 + _ = _; simp only [Nat.add_sub_cancel]; split_ifs <;> omega
    · rw [h]; show 1 + _ = _; simp only [Nat.add_sub_cancel]; split_ifs <;> omega
    · rw [h]; show 4 + _ = _; simp only [Nat.add_sub_cancel]; split_ifs <;> omega



structure Hyp (k n : ℕ) (R C : ℕ → ℕ) : Prop where
  bd : ∀ t < k, R t < 4 ∧ C t < n
  adj : ∀ s < k, ∀ t < k, (((R s + 1 = R t ∨ R t + 1 = R s) ∧ C s = C t) ∨
    ((C s + 1 = C t ∨ C t + 1 = C s) ∧ R s = R t)) ↔ (s + 1 = t ∨ t + 1 = s)
  inj : ∀ s < k, ∀ t < k, R s = R t → C s = C t → s = t

def occ (k : ℕ) (R C : ℕ → ℕ) (i j : ℕ) : Prop := ∃ t < k, R t = i ∧ C t = j

open Classical in
noncomputable def nb (k : ℕ) (R C : ℕ → ℕ) (i j : ℕ) : ℕ := if occ k R C i j then 1 else 0

noncomputable def degS (k : ℕ) (R C : ℕ → ℕ) (i j : ℕ) : ℕ :=
  (if 1 ≤ i then nb k R C (i - 1) j else 0) + nb k R C (i + 1) j +
    (if 1 ≤ j then nb k R C i (j - 1) else 0) + nb k R C i (j + 1)

def nb_eq {k n : ℕ} {R C : ℕ → ℕ} (H : Hyp k n R C) (u : ℕ) (hu : u < k) (i j : ℕ)
    (hc : ((i + 1 = R u ∨ R u + 1 = i) ∧ j = C u) ∨ ((j + 1 = C u ∨ C u + 1 = j) ∧ i = R u)) :
    nb k R C i j = if (1 ≤ u ∧ R (u - 1) = i ∧ C (u - 1) = j) ∨
      (u + 1 < k ∧ R (u + 1) = i ∧ C (u + 1) = j) then 1 else 0 := by
  unfold nb
  by_cases h1 : occ k R C i j
  · rw [if_pos h1]
    obtain ⟨t, ht, hR, hC⟩ := h1
    have := (H.adj t ht u hu).mp (by subst hR hC; exact hc)
    rw [if_pos]
    rcases this with h | h
    · left; refine ⟨by omega, ?_⟩
      have : u - 1 = t := by omega
      rw [this]; exact ⟨hR, hC⟩
    · right; refine ⟨by omega, ?_⟩
      rw [h]; exact ⟨hR, hC⟩
  · rw [if_neg h1, if_neg]
    rintro (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩)
    · exact h1 ⟨u - 1, by omega, h3, h4⟩
    · exact h1 ⟨u + 1, h2, h3, h4⟩

def nb_le (k : ℕ) (R C : ℕ → ℕ) (i j : ℕ) : nb k R C i j ≤ 1 := by
  unfold nb; split_ifs <;> omega

def dir1 (r c a b : ℕ) (G : Prop) [Decidable G]
    (h : G → (((a + 1 = r ∨ r + 1 = a) ∧ b = c) ∨ ((b + 1 = c ∨ c + 1 = b) ∧ a = r))) :
    (if 1 ≤ r then (if G ∧ a = r - 1 ∧ b = c then 1 else 0) else 0) +
      (if G ∧ a = r + 1 ∧ b = c then 1 else 0) +
      (if 1 ≤ c then (if G ∧ a = r ∧ b = c - 1 then 1 else 0) else 0) +
      (if G ∧ a = r ∧ b = c + 1 then 1 else 0) = if G then 1 else 0 := by
  by_cases hG : G
  · have := h hG
    simp only [hG, true_and, if_true]
    split_ifs <;> omega
  · simp [hG]

def ite_or01 (A B : Prop) [Decidable A] [Decidable B] (h : ¬ (A ∧ B)) :
    (if A ∨ B then 1 else 0) = (if A then 1 else 0) + (if B then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp_all

def ite_add01 (p : Prop) [Decidable p] (x y : ℕ) :
    (if p then x + y else 0) = (if p then x else 0) + (if p then y else 0) := by
  split_ifs <;> simp

def deg_eq {k n : ℕ} {R C : ℕ → ℕ} (H : Hyp k n R C) (u : ℕ) (hu : u < k) :
    degS k R C (R u) (C u) = (if 1 ≤ u then 1 else 0) + (if u + 1 < k then 1 else 0) := by
  have A1 : 1 ≤ u → (((R (u - 1) + 1 = R u ∨ R u + 1 = R (u - 1)) ∧ C (u - 1) = C u) ∨
      ((C (u - 1) + 1 = C u ∨ C u + 1 = C (u - 1)) ∧ R (u - 1) = R u)) := fun h =>
    (H.adj (u - 1) (by omega) u hu).mpr (by omega)
  have A2 : u + 1 < k → (((R (u + 1) + 1 = R u ∨ R u + 1 = R (u + 1)) ∧ C (u + 1) = C u) ∨
      ((C (u + 1) + 1 = C u ∨ C u + 1 = C (u + 1)) ∧ R (u + 1) = R u)) := fun h =>
    (H.adj (u + 1) h u hu).mpr (by omega)
  have A3 : ∀ i j, ¬ ((1 ≤ u ∧ R (u - 1) = i ∧ C (u - 1) = j) ∧
      (u + 1 < k ∧ R (u + 1) = i ∧ C (u + 1) = j)) := by
    rintro i j ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
    have := H.inj (u - 1) (by omega) (u + 1) h4 (h2.trans h5.symm) (h3.trans h6.symm)
    omega
  have E : ∀ i j, (((i + 1 = R u ∨ R u + 1 = i) ∧ j = C u) ∨
      ((j + 1 = C u ∨ C u + 1 = j) ∧ i = R u)) →
      nb k R C i j = (if 1 ≤ u ∧ R (u - 1) = i ∧ C (u - 1) = j then 1 else 0) +
        (if u + 1 < k ∧ R (u + 1) = i ∧ C (u + 1) = j then 1 else 0) := fun i j hc => by
    rw [nb_eq H u hu i j hc, ite_or01 _ _ (A3 i j)]
  have X := dir1 (R u) (C u) (R (u - 1)) (C (u - 1)) (1 ≤ u) A1
  have Y := dir1 (R u) (C u) (R (u + 1)) (C (u + 1)) (u + 1 < k) A2
  unfold degS
  rw [E (R u + 1) (C u) (by omega), E (R u) (C u + 1) (by omega)]
  by_cases g1 : 1 ≤ R u <;> by_cases g2 : 1 ≤ C u
  · rw [if_pos g1, if_pos g2, E (R u - 1) (C u) (by omega), E (R u) (C u - 1) (by omega)]
    rw [if_pos g1, if_pos g2] at X Y
    simp only [eq_comm (a := R (u - 1)), eq_comm (a := C (u - 1)), eq_comm (a := R (u + 1)),
      eq_comm (a := C (u + 1))] at X Y ⊢
    omega
  · rw [if_pos g1, if_neg g2, E (R u - 1) (C u) (by omega)]
    rw [if_pos g1, if_neg g2] at X Y
    simp only [eq_comm (a := R (u - 1)), eq_comm (a := C (u - 1)), eq_comm (a := R (u + 1)),
      eq_comm (a := C (u + 1))] at X Y ⊢
    omega
  · rw [if_neg g1, if_pos g2, E (R u) (C u - 1) (by omega)]
    rw [if_neg g1, if_pos g2] at X Y
    simp only [eq_comm (a := R (u - 1)), eq_comm (a := C (u - 1)), eq_comm (a := R (u + 1)),
      eq_comm (a := C (u + 1))] at X Y ⊢
    omega
  · rw [if_neg g1, if_neg g2]
    rw [if_neg g1, if_neg g2] at X Y
    simp only [eq_comm (a := R (u - 1)), eq_comm (a := C (u - 1)), eq_comm (a := R (u + 1)),
      eq_comm (a := C (u + 1))] at X Y ⊢
    omega

def deg_le {k n : ℕ} {R C : ℕ → ℕ} (H : Hyp k n R C) (i j : ℕ) (h : occ k R C i j) :
    degS k R C i j ≤ 2 := by
  obtain ⟨u, hu, rfl, rfl⟩ := h
  rw [deg_eq H u hu]; split_ifs <;> omega

def noblock {k n : ℕ} {R C : ℕ → ℕ} (H : Hyp k n R C) (i j : ℕ) :
    ¬ (occ k R C i j ∧ occ k R C (i + 1) j ∧ occ k R C i (j + 1) ∧ occ k R C (i + 1) (j + 1)) := by
  rintro ⟨⟨a, ha, ra, ca⟩, ⟨b, hb, rb, cb⟩, ⟨c, hc, rc, cc⟩, ⟨d, hd, rd, cd⟩⟩
  have ab := (H.adj a ha b hb).mp (by omega)
  have ac := (H.adj a ha c hc).mp (by omega)
  have bd := (H.adj b hb d hd).mp (by omega)
  have cd' := (H.adj c hc d hd).mp (by omega)
  have bc : b ≠ c := by
    intro e; subst e; omega
  have ad : a ≠ d := by
    intro e; subst e; omega
  omega

def mk (p0 p1 p2 p3 : Bool) : ℕ := p0.toNat + 2 * p1.toNat + 4 * p2.toNat + 8 * p3.toNat

def mk_spec (p0 p1 p2 p3 : Bool) : mk p0 p1 p2 p3 < 16 ∧ bt (mk p0 p1 p2 p3) 0 = p0.toNat ∧
    bt (mk p0 p1 p2 p3) 1 = p1.toNat ∧ bt (mk p0 p1 p2 p3) 2 = p2.toNat ∧
    bt (mk p0 p1 p2 p3) 3 = p3.toNat := by
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> decide

open Classical in
noncomputable def col (k : ℕ) (R C : ℕ → ℕ) (j : ℕ) : ℕ :=
  mk (decide (occ k R C 0 j)) (decide (occ k R C 1 j)) (decide (occ k R C 2 j))
    (decide (occ k R C 3 j))

noncomputable def mm (k : ℕ) (R C : ℕ → ℕ) (t : ℕ) : ℕ := if t = 0 then 0 else col k R C (t - 1)

def toNat_dec (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

def bt_zero (i : ℕ) : bt 0 i = 0 := by simp [bt]

open Classical in
def bt_mm (k : ℕ) (R C : ℕ → ℕ) (t i : ℕ) (hi : i < 4) :
    bt (mm k R C t) i = if t = 0 then 0 else nb k R C i (t - 1) := by
  unfold mm
  split_ifs with h
  · exact bt_zero i
  · unfold col nb
    have := mk_spec (decide (occ k R C 0 (t - 1))) (decide (occ k R C 1 (t - 1)))
      (decide (occ k R C 2 (t - 1))) (decide (occ k R C 3 (t - 1)))
    interval_cases i
    · rw [this.2.1, toNat_dec]
    · rw [this.2.2.1, toNat_dec]
    · rw [this.2.2.2.1, toNat_dec]
    · rw [this.2.2.2.2, toNat_dec]

def mm_lt (k : ℕ) (R C : ℕ → ℕ) (t : ℕ) : mm k R C t < 16 := by
  unfold mm col; split_ifs
  · omega
  · exact (mk_spec _ _ _ _).1

def nb_out {k n : ℕ} {R C : ℕ → ℕ} (H : Hyp k n R C) (i j : ℕ) (h : 4 ≤ i ∨ n ≤ j) :
    nb k R C i j = 0 := by
  unfold nb; rw [if_neg]
  rintro ⟨t, ht, rfl, rfl⟩
  have := H.bd t ht; omega

def vd_eq {k n : ℕ} {R C : ℕ → ℕ} (H : Hyp k n R C) (j : ℕ) :
    vd0 (mm k R C j) (mm k R C (j + 1)) (mm k R C (j + 2)) = degS k R C 0 j ∧
    vd1 (mm k R C j) (mm k R C (j + 1)) (mm k R C (j + 2)) = degS k R C 1 j ∧
    vd2 (mm k R C j) (mm k R C (j + 1)) (mm k R C (j + 2)) = degS k R C 2 j ∧
    vd3 (mm k R C j) (mm k R C (j + 1)) (mm k R C (j + 2)) = degS k R C 3 j := by
  have h4 := nb_out H 4 j (Or.inl le_rfl)
  unfold vd0 vd1 vd2 vd3 degS
  simp only [Nat.add_eq, bt_mm k R C _ _ (show 0 < 4 by omega), bt_mm k R C _ _ (show 1 < 4 by omega),
    bt_mm k R C _ _ (show 2 < 4 by omega), bt_mm k R C _ _ (show 3 < 4 by omega)]
  by_cases hj : j = 0
  · subst hj; simp [h4]
  · have hj' : 1 ≤ j := by omega
    have h4' : nb k R C 4 j = 0 := h4
    simp [hj, hj', h4']
    refine ⟨by omega, by omega, by omega, by omega⟩



open Classical


def count {k n : ℕ} {R C : ℕ → ℕ} (H : Hyp k n R C) (Q : ℕ → ℕ → Prop)
    [∀ i j, Decidable (Q i j)] :
    ((Finset.range k).filter (fun t => Q (R t) (C t))).card =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range 4, (if occ k R C i j ∧ Q i j then 1 else 0) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (C t, R t))
    (t := Finset.range n ×ˢ Finset.range 4)]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    split_ifs with h
    · obtain ⟨⟨t, ht, hR, hC⟩, hq⟩ := h
      rw [Finset.card_eq_one]
      refine ⟨t, ?_⟩
      ext s
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hs, -⟩, h1, h2⟩
        exact H.inj s hs t ht (h2.trans hR.symm) (h1.trans hC.symm)
      · rintro rfl
        exact ⟨⟨ht, by rw [hR, hC]; exact hq⟩, hC, hR⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs h'
      simp only [Finset.mem_filter, Finset.mem_range, Prod.mk.injEq] at hs h'
      exact h ⟨⟨s, hs.1, h'.2, h'.1⟩, by rw [← h'.1, ← h'.2]; exact hs.2⟩
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range] at ht
    have := H.bd t ht.1
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    omega

def lw_nb (k : ℕ) (R C : ℕ → ℕ) (i j : ℕ) :
    lw (nb k R C i j) (degS k R C i j) =
      (if occ k R C i j ∧ degS k R C i j ≤ 1 then 1 else 0) := by
  unfold lw
  by_cases h1 : degS k R C i j ≤ 1
  · have : Nat.ble (degS k R C i j) 1 = true := Nat.ble_eq.mpr h1
    rw [this]; unfold nb; by_cases h2 : occ k R C i j <;> simp [h1, h2]
  · have : Nat.ble (degS k R C i j) 1 = false :=
      Bool.eq_false_iff.mpr (fun h => h1 (Nat.ble_eq.mp h))
    rw [this]; simp [h1]

def ld_mm {k n : ℕ} {R C : ℕ → ℕ} (H : Hyp k n R C) (j : ℕ) :
    ld (mm k R C j) (mm k R C (j + 1)) (mm k R C (j + 2)) =
      ∑ i ∈ Finset.range 4, (if occ k R C i j ∧ degS k R C i j ≤ 1 then 1 else 0) := by
  obtain ⟨e0, e1, e2, e3⟩ := vd_eq H j
  unfold ld
  rw [e0, e1, e2, e3]
  simp only [bt_mm k R C _ _ (show 0 < 4 by omega), bt_mm k R C _ _ (show 1 < 4 by omega),
    bt_mm k R C _ _ (show 2 < 4 by omega), bt_mm k R C _ _ (show 3 < 4 by omega),
    show (j + 1 = 0) = False by simp, if_false, Nat.add_sub_cancel, lw_nb, Nat.add_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  omega

def pc_mm {k : ℕ} {R C : ℕ → ℕ} (j : ℕ) :
    pc (mm k R C (j + 1)) =
      ∑ i ∈ Finset.range 4, (if occ k R C i j ∧ True then 1 else 0) := by
  unfold pc
  simp only [bt_mm k R C _ _ (show 0 < 4 by omega), bt_mm k R C _ _ (show 1 < 4 by omega),
    bt_mm k R C _ _ (show 2 < 4 by omega), bt_mm k R C _ _ (show 3 < 4 by omega),
    show (j + 1 = 0) = False by simp, if_false, Nat.add_sub_cancel, Nat.add_eq, and_true]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, nb]
  omega

def okv_mm {k n : ℕ} {R C : ℕ → ℕ} (H : Hyp k n R C) (j : ℕ) :
    okv (mm k R C j) (mm k R C (j + 1)) (mm k R C (j + 2)) = true := by
  have hd : ∀ i, nb k R C i j = 0 ∨ degS k R C i j ≤ 2 := fun i => by
    by_cases h : occ k R C i j
    · exact Or.inr (deg_le H i j h)
    · left; unfold nb; rw [if_neg h]
  have hb : ∀ i, nb k R C i j * nb k R C (i + 1) j * (nb k R C i (j + 1) * nb k R C (i + 1) (j + 1))
      = 0 := fun i => by
    have := noblock H i j
    unfold nb
    by_cases a : occ k R C i j <;> by_cases b : occ k R C (i + 1) j <;>
      by_cases c : occ k R C i (j + 1) <;> by_cases d : occ k R C (i + 1) (j + 1) <;> simp_all
  obtain ⟨e0, e1, e2, e3⟩ := vd_eq H j
  unfold okv okd nob
  rw [e0, e1, e2, e3]
  simp only [bt_mm k R C _ _ (show 0 < 4 by omega), bt_mm k R C _ _ (show 1 < 4 by omega),
    bt_mm k R C _ _ (show 2 < 4 by omega), bt_mm k R C _ _ (show 3 < 4 by omega),
    show (j + 1 = 0) = False by simp, show (j + 2 = 0) = False by simp, if_false,
    Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega, Nat.mul_eq, Bool.and_eq_true,
    Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, and_assoc]
  exact ⟨hd 0, hd 1, hd 2, hd 3, hb 0, hb 1, hb 2⟩

def upper_core {k n : ℕ} {R C : ℕ → ℕ} (H : Hyp k n R C) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k ≤ GG (rr n) + 8 * (n / 3) := by
  have hno : ∀ i, ¬ occ k R C i n := by
    rintro i ⟨t, ht, -, h⟩
    have := H.bd t ht; omega
  have h0 : mm k R C 0 = 0 := by simp [mm]
  have hz : mm k R C (n + 1) = 0 := by simp [mm, col, hno, mk]
  have hE : Esum (mm k R C) n = ((Finset.range k).filter
      (fun t => degS k R C (R t) (C t) ≤ 1)).card := by
    rw [count H (fun i j => degS k R C i j ≤ 1)]
    unfold Esum
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, h0, ld_zero, add_zero]
    exact Finset.sum_congr rfl (fun j _ => ld_mm H j)
  have hS : Ssum (mm k R C) n = k := by
    have := count H (fun _ _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_range] at this
    conv_rhs => rw [this]
    unfold Ssum
    rw [Finset.sum_range_succ', Finset.sum_range_succ, hz, h0, pc_zero]
    simp only [add_zero]
    exact Finset.sum_congr rfl (fun j _ => pc_mm j)
  have hsub : (Finset.range k).filter (fun t => degS k R C (R t) (C t) ≤ 1) ⊆ {0, k - 1} := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    have := deg_eq H t ht.1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [this] at ht
    split_ifs at ht <;> omega
  have hmem : 0 ∈ (Finset.range k).filter (fun t => degS k R C (R t) (C t) ≤ 1) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [deg_eq H 0 (by omega)]
    split_ifs <;> omega
  have hE1 : 1 ≤ Esum (mm k R C) n := by
    rw [hE]; exact Finset.card_pos.mpr ⟨0, hmem⟩
  have hE2 : Esum (mm k R C) n ≤ 2 := by
    rw [hE]
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  have key := ub (mm k R C) n hn h0 hz (mm_lt k R C) (fun t h1 h2 => by
    obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
    simpa using okv_mm H j) hE1 hE2
  rw [hS] at key
  exact key

def upper (n : ℕ) (hn : 1 ≤ n) (k : ℕ)
    (hk : Nonempty (SimpleGraph.pathGraph k ↪g OMA.S_oeis_a360917.grid 4 n)) :
    k ≤ OMA.S_oeis_a360917.a047408 (n + 1) - (if n = 4 then 1 else 0) := by
  rw [← GG_eq n hn]
  obtain ⟨f⟩ := hk
  rcases Nat.eq_zero_or_pos k with h | h
  · omega
  let R : ℕ → ℕ := fun t => if ht : t < k then ((f ⟨t, ht⟩).1 : ℕ) else 0
  let C : ℕ → ℕ := fun t => if ht : t < k then ((f ⟨t, ht⟩).2 : ℕ) else 0
  have H : Hyp k n R C := by
    refine ⟨fun t ht => ?_, fun s hs t ht => ?_, fun s hs t ht h1 h2 => ?_⟩
    · simp only [R, C, dif_pos ht]
      exact ⟨(f ⟨t, ht⟩).1.isLt, (f ⟨t, ht⟩).2.isLt⟩
    · have := SimpleGraph.Embedding.map_adj_iff f (v := (⟨s, hs⟩ : Fin k)) (w := ⟨t, ht⟩)
      simp only [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff] at this
      simp only [R, C, dif_pos hs, dif_pos ht]
      exact this
    · simp only [R, C, dif_pos hs, dif_pos ht] at h1 h2
      have : f ⟨s, hs⟩ = f ⟨t, ht⟩ := Prod.ext (Fin.ext h1) (Fin.ext h2)
      have := f.injective this
      exact congrArg Fin.val this
  exact upper_core H hn h

end OMA.Aux360917U

namespace OMA.Aux360917L

open OMA.S_oeis_a360917

abbrev far (a b : ℕ × ℕ) : Prop :=
  a.1 + 2 ≤ b.1 ∨ b.1 + 2 ≤ a.1 ∨ a.2 + 2 ≤ b.2 ∨ b.2 + 2 ≤ a.2 ∨ (a.1 ≠ b.1 ∧ a.2 ≠ b.2)

abbrev near (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨ (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

def grid_adj_iff {n : ℕ} (x y : Fin 4 × Fin n) :
    (grid 4 n).Adj x y ↔ near (x.1.val, x.2.val) (y.1.val, y.2.val) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff, near]
  constructor <;> intro h <;> omega

def emb_of (K n : ℕ) (p : ℕ → ℕ × ℕ) (hb : ∀ i < K, (p i).1 < 4 ∧ (p i).2 < n)
    (hc : ∀ i, i + 1 < K → near (p i) (p (i + 1)))
    (hf : ∀ i j, j < K → i + 2 ≤ j → far (p i) (p j)) :
    Nonempty (SimpleGraph.pathGraph K ↪g grid 4 n) := by
  have key : ∀ i j : Fin K, near (p i) (p j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
    intro i j
    have hi2 := i.2
    have hj2 := j.2
    constructor
    · intro h
      by_contra hne
      unfold near at h
      rcases lt_trichotomy i.val j.val with h1 | h1 | h1
      · have := hf i j j.2 (by omega)
        unfold far at this
        omega
      · have e : i = j := Fin.ext h1
        subst e
        omega
      · have := hf j i i.2 (by omega)
        unfold far at this
        omega
    · rintro (h | h)
      · have := hc i (by omega)
        rw [h] at this
        exact this
      · have := hc j (by omega)
        rw [h] at this
        unfold near at this ⊢
        omega
  refine ⟨⟨⟨fun i => (⟨(p i).1, (hb i i.2).1⟩, ⟨(p i).2, (hb i i.2).2⟩), ?_⟩, ?_⟩⟩
  · intro i j h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_ge i.val j.val with h1 | h1
    · by_cases h2 : i.val + 1 = j.val
      · have := (key i j).2 (Or.inl h2)
        unfold near at this
        omega
      · have := hf i j j.2 (by omega)
        unfold far at this
        omega
    · by_cases h2 : j.val + 1 = i.val
      · have := (key i j).2 (Or.inr h2)
        unfold near at this
        omega
      · have := hf j i i.2 (by omega)
        unfold far at this
        omega
  · intro i j
    rw [grid_adj_iff, SimpleGraph.pathGraph_adj]
    exact key i j

def top (t : ℕ) : ℕ × ℕ := ((t % 8) / 3 % 2, 6 * (t / 8) + (2 * (t % 8) + 2) / 3)

def bot (t : ℕ) : ℕ × ℕ :=
  (3 - (t + 4) % 8 / 3 % 2, 6 * ((t + 4) / 8) + (2 * ((t + 4) % 8) + 2) / 3 - 3)

def P (A B : ℕ) (tl : ℕ → ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  if i < A then top (A - 1 - i) else if i = A then (1, 0) else
    if i < A + 1 + B then bot (i - A - 1) else tl (i - A - 1 - B)

def far_symm {a b : ℕ × ℕ} (h : far b a) : far a b := by
  unfold far at *
  omega

def near_symm {a b : ℕ × ℕ} (h : near b a) : near a b := by
  unfold near at *
  omega

def far_shift (a b : ℕ × ℕ) (x : ℕ) (h : far a b) : far (a.1, a.2 + x) (b.1, b.2 + x) := by
  unfold far at *
  simp only
  omega

def near_shift (a b : ℕ × ℕ) (x : ℕ) (h : near a b) : near (a.1, a.2 + x) (b.1, b.2 + x) := by
  unfold near at *
  simp only
  omega

def top_shift (s q : ℕ) : top (s + 8 * q) = ((top s).1, (top s).2 + 6 * q) := by
  unfold top
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by norm_num : 0 < 8)]
  ext
  · rfl
  · simp only
    ring

def bot_shift (s q : ℕ) : bot (s + 8 * q) = ((bot s).1, (bot s).2 + 6 * q) := by
  unfold bot
  rw [show s + 8 * q + 4 = (s + 4) + 8 * q by ring, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 8)]
  ext
  · rfl
  · simp only
    have : 3 ≤ 6 * ((s + 4) / 8) + (2 * ((s + 4) % 8) + 2) / 3 := by omega
    omega

def topF : ∀ s < 8, near (top s) (top (s + 1)) ∧ far (top s) (top (s + 2)) ∧
    far (top s) (top (s + 3)) ∧ (top s).2 ≤ (top (s + 1)).2 ∧ 4 * (top s).2 ≤ 3 * s + 2 ∧
    3 * s ≤ 4 * (top s).2 + 2 ∧ (top s).1 ≤ 1 ∧ (top s).2 ≤ 5 ∧
    ((top s).1 = 1 → 2 ≤ (top s).2 ∧ (top s).2 ≤ 4) := by
  decide

def botF : ∀ s < 8, near (bot s) (bot (s + 1)) ∧ far (bot s) (bot (s + 2)) ∧
    far (bot s) (bot (s + 3)) ∧ (bot s).2 ≤ (bot (s + 1)).2 ∧ 4 * (bot s).2 ≤ 3 * s + 2 ∧
    3 * s ≤ 4 * (bot s).2 + 2 ∧ 2 ≤ (bot s).1 ∧ (bot s).1 ≤ 3 ∧ (bot s).2 ≤ 5 ∧
    ((bot s).1 = 2 → (bot s).2 ≤ 1 ∨ (bot s).2 = 5) := by
  decide

def top_near (t : ℕ) : near (top t) (top (t + 1)) := by
  obtain ⟨s, q, hs, rfl⟩ : ∃ s q, s < 8 ∧ t = s + 8 * q :=
    ⟨t % 8, t / 8, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div t 8).symm⟩
  rw [show s + 8 * q + 1 = (s + 1) + 8 * q by ring, top_shift, top_shift]
  exact near_shift _ _ _ (topF s hs).1

def bot_near (t : ℕ) : near (bot t) (bot (t + 1)) := by
  obtain ⟨s, q, hs, rfl⟩ : ∃ s q, s < 8 ∧ t = s + 8 * q :=
    ⟨t % 8, t / 8, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div t 8).symm⟩
  rw [show s + 8 * q + 1 = (s + 1) + 8 * q by ring, bot_shift, bot_shift]
  exact near_shift _ _ _ (botF s hs).1

def top_info (t : ℕ) : 4 * (top t).2 ≤ 3 * t + 2 ∧ 3 * t ≤ 4 * (top t).2 + 2 ∧ (top t).1 ≤ 1 := by
  obtain ⟨s, q, hs, rfl⟩ : ∃ s q, s < 8 ∧ t = s + 8 * q :=
    ⟨t % 8, t / 8, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div t 8).symm⟩
  rw [top_shift]
  have h := topF s hs
  simp only
  omega

def bot_info (t : ℕ) : 4 * (bot t).2 ≤ 3 * t + 2 ∧ 3 * t ≤ 4 * (bot t).2 + 2 ∧
    2 ≤ (bot t).1 ∧ (bot t).1 ≤ 3 := by
  obtain ⟨s, q, hs, rfl⟩ : ∃ s q, s < 8 ∧ t = s + 8 * q :=
    ⟨t % 8, t / 8, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div t 8).symm⟩
  rw [bot_shift]
  have h := botF s hs
  simp only
  omega

def top_mono : Monotone (fun t => (top t).2) := by
  apply monotone_nat_of_le_succ
  intro t
  obtain ⟨s, q, hs, rfl⟩ : ∃ s q, s < 8 ∧ t = s + 8 * q :=
    ⟨t % 8, t / 8, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div t 8).symm⟩
  show (top (s + 8 * q)).2 ≤ (top (s + 8 * q + 1)).2
  rw [show s + 8 * q + 1 = (s + 1) + 8 * q by ring, top_shift, top_shift]
  have h := topF s hs
  try simp only
  omega

def bot_mono : Monotone (fun t => (bot t).2) := by
  apply monotone_nat_of_le_succ
  intro t
  obtain ⟨s, q, hs, rfl⟩ : ∃ s q, s < 8 ∧ t = s + 8 * q :=
    ⟨t % 8, t / 8, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div t 8).symm⟩
  show (bot (s + 8 * q)).2 ≤ (bot (s + 8 * q + 1)).2
  rw [show s + 8 * q + 1 = (s + 1) + 8 * q by ring, bot_shift, bot_shift]
  have h := botF s hs
  try simp only
  omega

def top_far (t u : ℕ) (h : t + 2 ≤ u) : far (top t) (top u) := by
  rcases (show u = t + 2 ∨ u = t + 3 ∨ t + 4 ≤ u by omega) with rfl | rfl | h4
  · obtain ⟨s, q, hs, rfl⟩ : ∃ s q, s < 8 ∧ t = s + 8 * q :=
      ⟨t % 8, t / 8, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div t 8).symm⟩
    rw [show s + 8 * q + 2 = (s + 2) + 8 * q by ring, top_shift, top_shift]
    exact far_shift _ _ _ (topF s hs).2.1
  · obtain ⟨s, q, hs, rfl⟩ : ∃ s q, s < 8 ∧ t = s + 8 * q :=
      ⟨t % 8, t / 8, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div t 8).symm⟩
    rw [show s + 8 * q + 3 = (s + 3) + 8 * q by ring, top_shift, top_shift]
    exact far_shift _ _ _ (topF s hs).2.2.1
  · have h1 := top_info t
    have h2 := top_info u
    unfold far
    omega

def bot_far (t u : ℕ) (h : t + 2 ≤ u) : far (bot t) (bot u) := by
  rcases (show u = t + 2 ∨ u = t + 3 ∨ t + 4 ≤ u by omega) with rfl | rfl | h4
  · obtain ⟨s, q, hs, rfl⟩ : ∃ s q, s < 8 ∧ t = s + 8 * q :=
      ⟨t % 8, t / 8, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div t 8).symm⟩
    rw [show s + 8 * q + 2 = (s + 2) + 8 * q by ring, bot_shift, bot_shift]
    exact far_shift _ _ _ (botF s hs).2.1
  · obtain ⟨s, q, hs, rfl⟩ : ∃ s q, s < 8 ∧ t = s + 8 * q :=
      ⟨t % 8, t / 8, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div t 8).symm⟩
    rw [show s + 8 * q + 3 = (s + 3) + 8 * q by ring, bot_shift, bot_shift]
    exact far_shift _ _ _ (botF s hs).2.2.1
  · have h1 := bot_info t
    have h2 := bot_info u
    unfold far
    omega

def Ftb : ∀ s < 8, ∀ s' < 8, (top s).1 + 2 ≤ (bot s').1 ∨
    ((top s).1 + 1 = (bot s').1 ∧ (top s).2 ≠ (bot s').2) := by
  decide

def col_ne (a b q q' : ℕ) (ha : a ≤ 5) (hb : b ≤ 5) (hab : a ≠ b) : a + 6 * q ≠ b + 6 * q' := by
  omega

def top_bot (t u : ℕ) : far (top t) (bot u) := by
  obtain ⟨s, q, hs, rfl⟩ : ∃ s q, s < 8 ∧ t = s + 8 * q :=
    ⟨t % 8, t / 8, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div t 8).symm⟩
  obtain ⟨s', q', hs', rfl⟩ : ∃ s q, s < 8 ∧ u = s + 8 * q :=
    ⟨u % 8, u / 8, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div u 8).symm⟩
  rw [top_shift, bot_shift]
  have h1 := (topF s hs).2.2.2.2.2.2.2.1
  have h2 := (botF s' hs').2.2.2.2.2.2.2.2.1
  rcases Ftb s hs s' hs' with h | ⟨h3, h4⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp only; omega, col_ne _ _ _ _ h1 h2 h4⟩)))

def top_conn (t : ℕ) (ht : 1 ≤ t) : far (top t) (1, 0) := by
  rcases (show t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | h3
  · decide
  · decide
  · have h1 := top_info t
    unfold far
    simp only
    omega

def conn_bot (t : ℕ) (ht : 1 ≤ t) : far (1, 0) (bot t) := by
  have h1 := bot_info t
  unfold far
  simp only
  omega

def top0_conn : near (top 0) (1, 0) := by decide

def conn_bot0 : near (1, 0) (bot 0) := by decide

def P_top {A B : ℕ} {tl : ℕ → ℕ × ℕ} {i : ℕ} (h : i < A) : P A B tl i = top (A - 1 - i) := by
  unfold P
  rw [if_pos h]

def P_conn {A B : ℕ} {tl : ℕ → ℕ × ℕ} : P A B tl A = (1, 0) := by
  unfold P
  rw [if_neg (by omega), if_pos rfl]

def P_bot {A B : ℕ} {tl : ℕ → ℕ × ℕ} {i : ℕ} (h1 : A < i) (h2 : i < A + 1 + B) :
    P A B tl i = bot (i - A - 1) := by
  unfold P
  rw [if_neg (by omega), if_neg (by omega), if_pos h2]

def P_tail {A B : ℕ} {tl : ℕ → ℕ × ℕ} {i : ℕ} (h : A + 1 + B ≤ i) :
    P A B tl i = tl (i - A - 1 - B) := by
  unfold P
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

def nontail (A B n : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hAn : (top (A - 1)).2 < n)
    (hBn : (bot (B - 1)).2 < n) :
    Nonempty (SimpleGraph.pathGraph (A + 1 + B) ↪g grid 4 n) := by
  apply emb_of (A + 1 + B) n (P A B (fun _ => (0, 0)))
  · intro i hi
    rcases (show i < A ∨ i = A ∨ (A < i ∧ i < A + 1 + B) by omega) with h | h | ⟨h, h'⟩
    · rw [P_top h]
      have h1 := top_info (A - 1 - i)
      have h2 : (top (A - 1 - i)).2 ≤ (top (A - 1)).2 := top_mono (by omega)
      omega
    · rw [h, P_conn]
      simp only
      omega
    · rw [P_bot h h']
      have h1 := bot_info (i - A - 1)
      have h2 : (bot (i - A - 1)).2 ≤ (bot (B - 1)).2 := bot_mono (by omega)
      omega
  · intro i hi
    rcases (show i + 1 < A ∨ i + 1 = A ∨ i = A ∨ (A < i ∧ i + 1 < A + 1 + B) by omega)
      with h | h | h | ⟨h, h'⟩
    · rw [P_top h, P_top (by omega), show A - 1 - i = (A - 1 - (i + 1)) + 1 by omega]
      exact near_symm (top_near _)
    · rw [P_top (by omega), ← h, P_conn, show i + 1 - 1 - i = 0 by omega]
      exact top0_conn
    · rw [h, P_conn, P_bot (by omega) (by omega), show A + 1 - A - 1 = 0 by omega]
      exact conn_bot0
    · rw [P_bot h (by omega), P_bot (by omega) h', show i + 1 - A - 1 = (i - A - 1) + 1 by omega]
      exact bot_near _
  · intro i j hj hij
    rcases (show j < A ∨ j = A ∨ A < j by omega) with h | h | h
    · rw [P_top (by omega), P_top h]
      exact far_symm (top_far _ _ (by omega))
    · rw [P_top (by omega), h, P_conn]
      exact top_conn _ (by omega)
    · rw [P_bot h hj]
      rcases (show i < A ∨ i = A ∨ A < i by omega) with h' | h' | h'
      · rw [P_top h']
        exact top_bot _ _
      · rw [h', P_conn]
        exact conn_bot _ (by omega)
      · rw [P_bot h' (by omega)]
        exact bot_far _ _ (by omega)

def sh (n : ℕ) (C : ℕ → ℕ × ℕ) (k : ℕ) : ℕ × ℕ := ((C k).1, n - 4 + (C k).2)

def gen (A B n R0 : ℕ) (C : ℕ → ℕ × ℕ) (hA : 1 ≤ A) (hB : 2 ≤ B) (hn : 7 ≤ n)
    (htop : ∀ t, t ≤ A - 1 → (top t).2 + 5 ≤ n ∧ ((top t).2 + 5 = n → (top t).1 ≠ R0))
    (hbot : ∀ u, u ≤ B - 2 → (bot u).2 + 5 ≤ n ∧ ((bot u).2 + 5 = n → (bot u).1 ≠ R0))
    (hlast : (bot (B - 1)).2 + 4 = n)
    (hCb : ∀ k < 10, (C k).1 < 4 ∧ (C k).2 ≤ 3 ∧ (1 ≤ k → 1 ≤ (C k).2) ∧
      ((C k).2 = 0 → (C k).1 = R0))
    (hCn : ∀ k < 9, near (C k) (C (k + 1)))
    (hCf : ∀ j < 10, ∀ k < 10, k + 2 ≤ j → far (C k) (C j))
    (hcon : near ((bot (B - 1)).1, 0) (C 0))
    (hlf : ∀ k < 10, 1 ≤ k → far ((bot (B - 1)).1, 0) (C k)) :
    Nonempty (SimpleGraph.pathGraph (A + 1 + B + 10) ↪g grid 4 n) := by
  apply emb_of (A + 1 + B + 10) n (P A B (sh n C))
  · intro i hi
    rcases (show i < A ∨ i = A ∨ (A < i ∧ i < A + 1 + B) ∨ A + 1 + B ≤ i by omega)
      with h | h | ⟨h, h'⟩ | h
    · rw [P_top h]
      have h1 := top_info (A - 1 - i)
      have h2 := htop (A - 1 - i) (by omega)
      omega
    · rw [h, P_conn]
      simp only
      omega
    · rw [P_bot h h']
      have h1 := bot_info (i - A - 1)
      have h2 : (bot (i - A - 1)).2 ≤ (bot (B - 1)).2 := bot_mono (by omega)
      omega
    · rw [P_tail h]
      have h1 := hCb (i - A - 1 - B) (by omega)
      unfold sh
      simp only
      omega
  · intro i hi
    rcases (show i + 1 < A ∨ i + 1 = A ∨ i = A ∨ (A < i ∧ i + 1 < A + 1 + B) ∨
      i + 1 = A + 1 + B ∨ A + 1 + B ≤ i by omega)
      with h | h | h | ⟨h, h'⟩ | h | h
    · rw [P_top h, P_top (by omega), show A - 1 - i = (A - 1 - (i + 1)) + 1 by omega]
      exact near_symm (top_near _)
    · rw [P_top (by omega), ← h, P_conn, show i + 1 - 1 - i = 0 by omega]
      exact top0_conn
    · rw [h, P_conn, P_bot (by omega) (by omega), show A + 1 - A - 1 = 0 by omega]
      exact conn_bot0
    · rw [P_bot h (by omega), P_bot (by omega) h', show i + 1 - A - 1 = (i - A - 1) + 1 by omega]
      exact bot_near _
    · rw [P_bot (by omega) (by omega), P_tail (by omega), show i - A - 1 = B - 1 by omega,
        show i + 1 - A - 1 - B = 0 by omega]
      have h1 := hcon
      unfold near at h1 ⊢
      unfold sh
      simp only at h1 ⊢
      omega
    · rw [P_tail h, P_tail (by omega), show i + 1 - A - 1 - B = (i - A - 1 - B) + 1 by omega]
      have h1 := hCn (i - A - 1 - B) (by omega)
      unfold near at h1 ⊢
      unfold sh
      simp only
      omega
  · intro i j hj hij
    rcases (show j < A ∨ j = A ∨ (A < j ∧ j < A + 1 + B) ∨ A + 1 + B ≤ j by omega)
      with h | h | ⟨h, h2⟩ | h
    · rw [P_top (by omega), P_top h]
      exact far_symm (top_far _ _ (by omega))
    · rw [P_top (by omega), h, P_conn]
      exact top_conn _ (by omega)
    · rw [P_bot h h2]
      rcases (show i < A ∨ i = A ∨ A < i by omega) with h' | h' | h'
      · rw [P_top h']
        exact top_bot _ _
      · rw [h', P_conn]
        exact conn_bot _ (by omega)
      · rw [P_bot h' (by omega)]
        exact bot_far _ _ (by omega)
    · rw [P_tail h]
      have hk := hCb (j - A - 1 - B) (by omega)
      rcases (show i < A ∨ i = A ∨ (A < i ∧ i + 1 < A + 1 + B) ∨ i + 1 = A + 1 + B ∨
        A + 1 + B ≤ i by omega) with h' | h' | ⟨h', h3⟩ | h' | h'
      · rw [P_top h']
        have h1 := htop (A - 1 - i) (by omega)
        unfold far sh
        simp only
        omega
      · rw [h', P_conn]
        unfold far sh
        simp only
        omega
      · rw [P_bot h' (by omega)]
        have h1 := hbot (i - A - 1) (by omega)
        unfold far sh
        simp only
        omega
      · rw [P_bot (by omega) (by omega), show i - A - 1 = B - 1 by omega]
        have h1 := hlf (j - A - 1 - B) (by omega) (by omega)
        unfold far at h1 ⊢
        unfold sh
        simp only at h1 ⊢
        omega
      · rw [P_tail h']
        have h1 := hCf (j - A - 1 - B) (by omega) (i - A - 1 - B) (by omega) (by omega)
        unfold far at h1 ⊢
        unfold sh
        simp only
        omega

def C1 (k : ℕ) : ℕ × ℕ := match k with
  | 0 => (2, 0) | 1 => (2, 1) | 2 => (1, 1) | 3 => (0, 1) | 4 => (0, 2)
  | 5 => (0, 3) | 6 => (1, 3) | 7 => (2, 3) | 8 => (3, 3) | _ => (3, 2)

def C4 (k : ℕ) : ℕ × ℕ := match k with
  | 0 => (1, 0) | 1 => (1, 1) | 2 => (0, 1) | 3 => (0, 2) | 4 => (0, 3)
  | 5 => (1, 3) | 6 => (2, 3) | 7 => (2, 2) | 8 => (3, 2) | _ => (3, 1)

def tail1 (q : ℕ) (hq : 1 ≤ q) :
    Nonempty (SimpleGraph.pathGraph ((8 * q - 4) + 1 + (8 * q - 3) + 10) ↪g grid 4 (6 * q + 1)) := by
  have e3 : top 3 = (1, 2) := by decide
  have b2 : bot 2 = (3, 1) := by decide
  have b3 : bot 3 = (3, 2) := by decide
  have b4 : bot 4 = (3, 3) := by decide
  have eT : top (8 * q - 4 - 1) = (1, 2 + 6 * (q - 1)) := by
    rw [show 8 * q - 4 - 1 = 3 + 8 * (q - 1) by omega, top_shift, e3]
  have eB2 : bot (8 * q - 3 - 2) = (3, 2 + 6 * (q - 1)) := by
    rw [show 8 * q - 3 - 2 = 3 + 8 * (q - 1) by omega, bot_shift, b3]
  have eB3 : bot (8 * q - 3 - 3) = (3, 1 + 6 * (q - 1)) := by
    rw [show 8 * q - 3 - 3 = 2 + 8 * (q - 1) by omega, bot_shift, b2]
  have eB1 : bot (8 * q - 3 - 1) = (3, 3 + 6 * (q - 1)) := by
    rw [show 8 * q - 3 - 1 = 4 + 8 * (q - 1) by omega, bot_shift, b4]
  apply gen (8 * q - 4) (8 * q - 3) (6 * q + 1) 2 C1 (by omega) (by omega) (by omega)
  · intro t ht
    have h1 : (top t).2 ≤ (top (8 * q - 4 - 1)).2 := top_mono ht
    have h2 := top_info t
    rw [eT] at h1
    simp only at h1
    omega
  · intro u hu
    have h2 := bot_info u
    rcases (show u = 8 * q - 3 - 2 ∨ u ≤ 8 * q - 3 - 3 by omega) with h | h
    · rw [h, eB2]
      simp only
      omega
    · have h1 : (bot u).2 ≤ (bot (8 * q - 3 - 3)).2 := bot_mono h
      rw [eB3] at h1
      simp only at h1
      omega
  · rw [eB1]
    simp only
    omega
  · decide
  · decide
  · decide
  · rw [eB1]
    exact (by decide : near (3, 0) (C1 0))
  · rw [eB1]
    exact (by decide : ∀ k < 10, 1 ≤ k → far (3, 0) (C1 k))

def tail4 (q : ℕ) (hq : 1 ≤ q) :
    Nonempty (SimpleGraph.pathGraph ((8 * q) + 1 + (8 * q + 1) + 10) ↪g grid 4 (6 * q + 4)) := by
  have e6 : top 6 = (0, 4) := by decide
  have e7 : top 7 = (0, 5) := by decide
  have b7 : bot 7 = (2, 5) := by decide
  have b0 : bot 0 = (2, 0) := by decide
  have eT1 : top (8 * q - 1) = (0, 5 + 6 * (q - 1)) := by
    rw [show 8 * q - 1 = 7 + 8 * (q - 1) by omega, top_shift, e7]
  have eT2 : top (8 * q - 2) = (0, 4 + 6 * (q - 1)) := by
    rw [show 8 * q - 2 = 6 + 8 * (q - 1) by omega, top_shift, e6]
  have eB2 : bot (8 * q + 1 - 2) = (2, 5 + 6 * (q - 1)) := by
    rw [show 8 * q + 1 - 2 = 7 + 8 * (q - 1) by omega, bot_shift, b7]
  have eB1 : bot (8 * q + 1 - 1) = (2, 0 + 6 * q) := by
    rw [show 8 * q + 1 - 1 = 0 + 8 * q by omega, bot_shift, b0]
  apply gen (8 * q) (8 * q + 1) (6 * q + 4) 1 C4 (by omega) (by omega) (by omega)
  · intro t ht
    have h2 := top_info t
    rcases (show t = 8 * q - 1 ∨ t ≤ 8 * q - 2 by omega) with h | h
    · rw [h, eT1]
      simp only
      omega
    · have h1 : (top t).2 ≤ (top (8 * q - 2)).2 := top_mono h
      rw [eT2] at h1
      simp only at h1
      omega
  · intro u hu
    have h2 := bot_info u
    have h1 : (bot u).2 ≤ (bot (8 * q + 1 - 2)).2 := bot_mono hu
    rw [eB2] at h1
    simp only at h1
    omega
  · rw [eB1]
    simp only
    omega
  · decide
  · decide
  · decide
  · rw [eB1]
    exact (by decide : near (2, 0) (C4 0))
  · rw [eB1]
    exact (by decide : ∀ k < 10, 1 ≤ k → far (2, 0) (C4 k))

def lower (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (SimpleGraph.pathGraph (OMA.S_oeis_a360917.a047408 (n + 1) - (if n = 4 then 1 else 0)) ↪g
      OMA.S_oeis_a360917.grid 4 n) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ n = 6 * q + r :=
    ⟨n / 6, n % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 6).symm⟩
  interval_cases r
  · have h := nontail (8 * q) (8 * q) (6 * q + 0) (by omega) (by omega) (by unfold top; omega)
      (by unfold bot; omega)
    have e : a047408 (6 * q + 0 + 1) - (if 6 * q + 0 = 4 then 1 else 0) = 8 * q + 1 + 8 * q := by
      unfold a047408; split_ifs <;> omega
    rw [e]; exact h
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · have h := emb_of 4 1 (fun i => (i, 0)) (by intro i hi; simp only; omega)
        (by intro i hi; exact Or.inr ⟨rfl, Or.inl rfl⟩) (by intro i j hj hij; exact Or.inl hij)
      have e : a047408 (6 * 0 + 1 + 1) - (if 6 * 0 + 1 = 4 then 1 else 0) = 4 := by decide
      rw [e]; exact h
    · have h := tail1 q hq
      have e : a047408 (6 * q + 1 + 1) - (if 6 * q + 1 = 4 then 1 else 0) =
          (8 * q - 4) + 1 + (8 * q - 3) + 10 := by
        unfold a047408; split_ifs <;> omega
      rw [e]; exact h
  · have h := nontail (8 * q + 2) (8 * q + 3) (6 * q + 2) (by omega) (by omega) (by unfold top; omega)
      (by unfold bot; omega)
    have e : a047408 (6 * q + 2 + 1) - (if 6 * q + 2 = 4 then 1 else 0) = 8 * q + 2 + 1 + (8 * q + 3) := by
      unfold a047408; split_ifs <;> omega
    rw [e]; exact h
  · have h := nontail (8 * q + 4) (8 * q + 4) (6 * q + 3) (by omega) (by omega) (by unfold top; omega)
      (by unfold bot; omega)
    have e : a047408 (6 * q + 3 + 1) - (if 6 * q + 3 = 4 then 1 else 0) = 8 * q + 4 + 1 + (8 * q + 4) := by
      unfold a047408; split_ifs <;> omega
    rw [e]; exact h
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · have h := nontail 5 5 (6 * 0 + 4) (by omega) (by omega) (by unfold top; omega)
        (by unfold bot; omega)
      have e : a047408 (6 * 0 + 4 + 1) - (if 6 * 0 + 4 = 4 then 1 else 0) = 5 + 1 + 5 := by decide
      rw [e]; exact h
    · have h := tail4 q hq
      have e : a047408 (6 * q + 4 + 1) - (if 6 * q + 4 = 4 then 1 else 0) =
          (8 * q) + 1 + (8 * q + 1) + 10 := by
        unfold a047408; split_ifs <;> omega
      rw [e]; exact h
  · have h := nontail (8 * q + 7) (8 * q + 6) (6 * q + 5) (by omega) (by omega) (by unfold top; omega)
      (by unfold bot; omega)
    have e : a047408 (6 * q + 5 + 1) - (if 6 * q + 5 = 4 then 1 else 0) = 8 * q + 7 + 1 + (8 * q + 6) := by
      unfold a047408; split_ifs <;> omega
    rw [e]; exact h

end OMA.Aux360917L

theorem OMA.solution : type_of% @OMA.S_oeis_a360917.main := by
  intro n hn
  unfold OMA.S_oeis_a360917.T
  apply IsGreatest.csSup_eq
  exact ⟨OMA.Aux360917L.lower n hn, fun k hk => OMA.Aux360917U.upper n hn k hk⟩
