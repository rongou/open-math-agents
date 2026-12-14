import OMAStatements.S_mo_37621

open OMA.S_mo_37621

private lemma ordinal_lt_add_one (o : Ordinal) : o < o + 1 := by
  rw [← Order.succ_eq_add_one]
  exact Order.lt_succ o

private lemma ordinal_add_one_le_iff {a b : Ordinal} : a + 1 ≤ b ↔ a < b := by
  rw [← Order.succ_eq_add_one]
  exact Order.succ_le_iff

private lemma ordinal_add_one_lt_add_two (o : Ordinal) : o + 1 < o + 2 := by
  have h12 : (1 : Ordinal) < 2 := by norm_num
  exact add_lt_add_right h12 o

private lemma rank_pair_le {a b : ZFSet} {o : Ordinal}
    (ha : ZFSet.rank a ≤ o) (hb : ZFSet.rank b ≤ o) :
    ZFSet.rank (ZFSet.pair a b) ≤ o + 2 := by
  rw [ZFSet.rank_le_iff]
  intro z hz
  rw [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
  rcases hz with rfl | rfl
  · rw [ZFSet.rank_singleton]
    have h1 : Order.succ (ZFSet.rank a) ≤ o + 1 := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_succ ha
    exact lt_of_le_of_lt h1 (ordinal_add_one_lt_add_two o)
  · have h2 : ZFSet.rank ({a, b} : ZFSet) ≤ o + 1 := by
      rw [ZFSet.rank_le_iff]
      intro w hw
      rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact lt_of_le_of_lt ha (ordinal_lt_add_one o)
      · exact lt_of_le_of_lt hb (ordinal_lt_add_one o)
    exact lt_of_le_of_lt h2 (ordinal_add_one_lt_add_two o)

private lemma rank_pair_lt_omega {a b : ZFSet}
    (ha : ZFSet.rank a < Ordinal.omega0) (hb : ZFSet.rank b < Ordinal.omega0) :
    ZFSet.rank (ZFSet.pair a b) < Ordinal.omega0 := by
  have hle : ZFSet.rank (ZFSet.pair a b) ≤ max (ZFSet.rank a) (ZFSet.rank b) + 2 :=
    rank_pair_le (le_max_left _ _) (le_max_right _ _)
  have hlt : max (ZFSet.rank a) (ZFSet.rank b) < Ordinal.omega0 := max_lt ha hb
  have hlt1 : max (ZFSet.rank a) (ZFSet.rank b) + 1 < Ordinal.omega0 := by
    rw [← Order.succ_eq_add_one]
    exact Ordinal.isSuccLimit_omega0.succ_lt hlt
  have hlt2 : max (ZFSet.rank a) (ZFSet.rank b) + 1 + 1 < Ordinal.omega0 := by
    rw [← Order.succ_eq_add_one]
    exact Ordinal.isSuccLimit_omega0.succ_lt hlt1
  have h2eq : max (ZFSet.rank a) (ZFSet.rank b) + 2 = max (ZFSet.rank a) (ZFSet.rank b) + 1 + 1 := by
    rw [add_assoc, one_add_one_eq_two]
  rw [h2eq] at hle
  exact lt_of_le_of_lt hle hlt2

private lemma rank_pair_ge_add_two {a b : ZFSet} {o : Ordinal}
    (ha : o ≤ ZFSet.rank a) : o + 2 ≤ ZFSet.rank (ZFSet.pair a b) := by
  have h1 : a ∈ ({a} : ZFSet) := ZFSet.mem_singleton.mpr rfl
  have h2 : ({a} : ZFSet) ∈ ZFSet.pair a b := ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  have h3 : o < ZFSet.rank ({a} : ZFSet) := lt_of_le_of_lt ha (ZFSet.rank_lt_of_mem h1)
  have h4 : o + 1 ≤ ZFSet.rank ({a} : ZFSet) := ordinal_add_one_le_iff.mpr h3
  have h5 : o + 1 < ZFSet.rank (ZFSet.pair a b) := lt_of_le_of_lt h4 (ZFSet.rank_lt_of_mem h2)
  have h6 : (o + 1) + 1 ≤ ZFSet.rank (ZFSet.pair a b) := ordinal_add_one_le_iff.mpr h5
  rwa [add_assoc, one_add_one_eq_two] at h6

private lemma rank_pair_right_ge_add_two {a b : ZFSet} {o : Ordinal}
    (hb : o ≤ ZFSet.rank b) : o + 2 ≤ ZFSet.rank (ZFSet.pair a b) := by
  have h1 : b ∈ ({a, b} : ZFSet) := ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
  have h2 : ({a, b} : ZFSet) ∈ ZFSet.pair a b :=
    ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
  have h3 : o < ZFSet.rank ({a, b} : ZFSet) := lt_of_le_of_lt hb (ZFSet.rank_lt_of_mem h1)
  have h4 : o + 1 ≤ ZFSet.rank ({a, b} : ZFSet) := ordinal_add_one_le_iff.mpr h3
  have h5 : o + 1 < ZFSet.rank (ZFSet.pair a b) := lt_of_le_of_lt h4 (ZFSet.rank_lt_of_mem h2)
  have h6 : (o + 1) + 1 ≤ ZFSet.rank (ZFSet.pair a b) := ordinal_add_one_le_iff.mpr h5
  rwa [add_assoc, one_add_one_eq_two] at h6

private def vnNat : ℕ → ZFSet
  | 0 => ∅
  | n + 1 => insert (vnNat n) (vnNat n)

private lemma vnNat_mem_omega (n : ℕ) : vnNat n ∈ ZFSet.omega := by
  induction n with
  | zero => exact ZFSet.omega_zero
  | succ n ih => exact ZFSet.omega_succ ih

private lemma rank_vnNat (n : ℕ) : ZFSet.rank (vnNat n) = (n : Ordinal) := by
  induction n with
  | zero =>
    simp [vnNat]
  | succ n ih =>
    apply le_antisymm
    · rw [ZFSet.rank_le_iff]
      intro y hy
      rw [vnNat, ZFSet.mem_insert_iff] at hy
      rw [Nat.cast_succ]
      rcases hy with rfl | hy
      · rw [ih]; exact ordinal_lt_add_one _
      · exact lt_trans (ZFSet.rank_lt_of_mem hy) (by rw [ih]; exact ordinal_lt_add_one _)
    · rw [Nat.cast_succ]
      have hmem : vnNat n ∈ vnNat (n + 1) := ZFSet.mem_insert_iff.mpr (Or.inl rfl)
      have hlt : (n : Ordinal) < ZFSet.rank (vnNat (n + 1)) := by
        rw [← ih]; exact ZFSet.rank_lt_of_mem hmem
      exact ordinal_add_one_le_iff.mpr hlt

private lemma vnNat_injective : Function.Injective vnNat := by
  intro m n h
  have hrank : ZFSet.rank (vnNat m) = ZFSet.rank (vnNat n) := congrArg ZFSet.rank h
  rw [rank_vnNat, rank_vnNat] at hrank
  exact Nat.cast_injective hrank

private noncomputable def carrier : ZFSet :=
  ZFSet.sep (fun x => ∃ n : ℕ, x = vnNat n) ZFSet.omega

private lemma mem_carrier_iff (x : ZFSet) : x ∈ carrier ↔ ∃ n : ℕ, x = vnNat n := by
  unfold carrier
  rw [ZFSet.mem_sep]
  constructor
  · exact fun h => h.2
  · rintro ⟨n, rfl⟩
    exact ⟨vnNat_mem_omega n, n, rfl⟩

private lemma rank_carrier_le : ZFSet.rank carrier ≤ Ordinal.omega0 := by
  rw [ZFSet.rank_le_iff]
  intro y hy
  rcases (mem_carrier_iff y).mp hy with ⟨n, rfl⟩
  rw [rank_vnNat]
  exact Ordinal.natCast_lt_omega0 n

private noncomputable def natToCarrier : ℕ ≃ {x // x ∈ carrier} where
  toFun n := ⟨vnNat n, (mem_carrier_iff _).mpr ⟨n, rfl⟩⟩
  invFun x := Classical.choose ((mem_carrier_iff x.1).mp x.2)
  left_inv n := by
    have h := Classical.choose_spec ((mem_carrier_iff (vnNat n)).mp ((mem_carrier_iff _).mpr ⟨n, rfl⟩))
    exact vnNat_injective h.symm
  right_inv x :=
    Subtype.ext (Classical.choose_spec ((mem_carrier_iff x.1).mp x.2)).symm

private noncomputable def intToCarrier : ℤ ≃ {x // x ∈ carrier} :=
  (Equiv.intEquivNat).trans natToCarrier

private noncomputable def mkOpSet
    (op : {x // x ∈ carrier} → {x // x ∈ carrier} → {x // x ∈ carrier}) : ZFSet :=
  ZFSet.sep
    (fun z => ∃ (a b : {x // x ∈ carrier}), z = ZFSet.pair (ZFSet.pair a.1 b.1) (op a b).1)
    (ZFSet.prod (ZFSet.prod carrier carrier) carrier)

private lemma mkOpSet_isOpGraph
    (op : {x // x ∈ carrier} → {x // x ∈ carrier} → {x // x ∈ carrier}) :
    isOpGraph carrier (mkOpSet op) op := by
  intro z
  unfold mkOpSet
  rw [ZFSet.mem_sep]
  constructor
  · exact fun h => h.2
  · rintro ⟨a, b, rfl⟩
    refine ⟨?_, a, b, rfl⟩
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨a.2, b.2⟩, (op a b).2⟩

private lemma rank_mkOpSet_le
    (op : {x // x ∈ carrier} → {x // x ∈ carrier} → {x // x ∈ carrier}) :
    ZFSet.rank (mkOpSet op) ≤ Ordinal.omega0 := by
  rw [ZFSet.rank_le_iff]
  intro z hz
  rw [mkOpSet_isOpGraph op z] at hz
  rcases hz with ⟨a, b, rfl⟩
  have ha : ZFSet.rank a.1 < Ordinal.omega0 := by
    rcases (mem_carrier_iff a.1).mp a.2 with ⟨n, hn⟩
    rw [hn, rank_vnNat]; exact Ordinal.natCast_lt_omega0 n
  have hb : ZFSet.rank b.1 < Ordinal.omega0 := by
    rcases (mem_carrier_iff b.1).mp b.2 with ⟨n, hn⟩
    rw [hn, rank_vnNat]; exact Ordinal.natCast_lt_omega0 n
  have hc : ZFSet.rank (op a b).1 < Ordinal.omega0 := by
    rcases (mem_carrier_iff (op a b).1).mp (op a b).2 with ⟨n, hn⟩
    rw [hn, rank_vnNat]; exact Ordinal.natCast_lt_omega0 n
  exact rank_pair_lt_omega (rank_pair_lt_omega ha hb) hc

theorem OMA.solution : type_of% @OMA.S_mo_37621.main := by
  intro R add mul hR hrank
  let add' := mkOpSet (fun a b => intToCarrier (intToCarrier.symm a + intToCarrier.symm b))
  let mul' := mkOpSet (fun a b => intToCarrier (intToCarrier.symm a * intToCarrier.symm b))
  refine ⟨carrier, add', mul', ?_, ?_⟩
  · exact ⟨intToCarrier, mkOpSet_isOpGraph _, mkOpSet_isOpGraph _⟩
  · have h_upper : ZFSet.rank (ZFSet.pair carrier (ZFSet.pair add' mul')) ≤ Ordinal.omega0 + 4 := by
      have h1 : ZFSet.rank (ZFSet.pair add' mul') ≤ Ordinal.omega0 + 2 :=
        rank_pair_le (rank_mkOpSet_le _) (rank_mkOpSet_le _)
      have h2 : ZFSet.rank carrier ≤ Ordinal.omega0 + 2 :=
        le_trans rank_carrier_le (by simpa using add_le_add_right (Ordinal.zero_le 2) Ordinal.omega0)
      have h3 : ZFSet.rank (ZFSet.pair carrier (ZFSet.pair add' mul')) ≤ (Ordinal.omega0 + 2) + 2 :=
        rank_pair_le h2 h1
      have h22 : (Ordinal.omega0 + 2) + 2 = Ordinal.omega0 + 4 := by
        rw [add_assoc]; norm_num
      rwa [h22] at h3
    have h_lower : Ordinal.omega0 + 5 ≤ ZFSet.rank (ZFSet.pair R (ZFSet.pair add mul)) := by
      rcases hR with ⟨e, hadd, _⟩
      let a0 := e 0
      have ha0 : Ordinal.omega0 ≤ ZFSet.rank a0.1 := hrank a0.1 a0.2
      have hmem : ZFSet.pair (ZFSet.pair a0.1 a0.1) (e (e.symm a0 + e.symm a0)).1 ∈ add :=
        (hadd _).mpr ⟨a0, a0, rfl⟩
      have h1 : Ordinal.omega0 + 2 ≤ ZFSet.rank (ZFSet.pair a0.1 a0.1) :=
        rank_pair_ge_add_two ha0
      have h2 : (Ordinal.omega0 + 2) + 2 ≤
          ZFSet.rank (ZFSet.pair (ZFSet.pair a0.1 a0.1) (e (e.symm a0 + e.symm a0)).1) :=
        rank_pair_ge_add_two h1
      have h3 : Ordinal.omega0 + 4 < ZFSet.rank add := by
        have h22 : (Ordinal.omega0 + 2) + 2 = Ordinal.omega0 + 4 := by rw [add_assoc]; norm_num
        rw [h22] at h2
        exact lt_of_le_of_lt h2 (ZFSet.rank_lt_of_mem hmem)
      have h4 : Ordinal.omega0 + 5 ≤ ZFSet.rank add := by
        have := ordinal_add_one_le_iff.mpr h3
        have h41 : (Ordinal.omega0 + 4) + 1 = Ordinal.omega0 + 5 := by rw [add_assoc]; norm_num
        rwa [h41] at this
      have h5 : (Ordinal.omega0 + 5) + 2 ≤ ZFSet.rank (ZFSet.pair add mul) :=
        rank_pair_ge_add_two h4
      have h6 : ((Ordinal.omega0 + 5) + 2) + 2 ≤ ZFSet.rank (ZFSet.pair R (ZFSet.pair add mul)) :=
        rank_pair_right_ge_add_two h5
      have hle1 : Ordinal.omega0 + 5 ≤ (Ordinal.omega0 + 5) + 2 := by
        simpa using add_le_add_right (Ordinal.zero_le 2) (Ordinal.omega0 + 5)
      have hle2 : (Ordinal.omega0 + 5) + 2 ≤ ((Ordinal.omega0 + 5) + 2) + 2 := by
        simpa using add_le_add_right (Ordinal.zero_le 2) ((Ordinal.omega0 + 5) + 2)
      exact le_trans hle1 (le_trans hle2 h6)
    have h45 : Ordinal.omega0 + 4 < Ordinal.omega0 + 5 :=
      add_lt_add_right (by norm_num) Ordinal.omega0
    exact lt_of_le_of_lt h_upper (lt_of_lt_of_le h45 h_lower)
