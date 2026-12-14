import OMAReductions.R_erdos_866_R1

open Finset

lemma u45_mono {k : ℕ} {A B : Finset ℕ} (h : A ⊆ B)
    (hc : OMA.S_erdos_866.HasPairwiseSums k A) :
    OMA.S_erdos_866.HasPairwiseSums k B := by
  obtain ⟨b, hi, hp, hs⟩ := hc
  exact ⟨b, hi, hp, fun i j hij => h (hs i j hij)⟩

lemma u45_restrict {A : Finset ℕ}
    (hc : OMA.S_erdos_866.HasPairwiseSums 5 A) :
    OMA.S_erdos_866.HasPairwiseSums 4 A := by
  obtain ⟨b, hi, hp, hs⟩ := hc
  refine ⟨fun i => b (Fin.castLE (by omega) i), ?_, ?_, ?_⟩
  · intro i j h
    have he := congrArg (fun z : Fin 5 => z.val) (hi h)
    exact Fin.ext he
  · intro i
    exact hp _
  · intro i j hij
    exact hs _ _ hij

lemma u45_difference (Q u B : ℕ) (S T : Finset ℕ)
    (hS : S ⊆ Icc (u + 1) (u + Q))
    (hsize : 4 * T.card + 4 ≤ S.card) (hB : 0 < B)
    (hpow : 4 * Q * B ≤ S.card ^ 2) :
    ∃ d, 0 < d ∧ d ∉ T ∧ B ≤ (S.filter (fun x => x + d ∈ S)).card := by
  classical
  let P := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let V := P.filter (fun p => p.2 - p.1 ∈ T)
  let W := P.filter (fun p => p.2 - p.1 ∉ T)
  have hsplit : V.card + W.card = P.card :=
    card_filter_add_card_filter_not (fun p : ℕ × ℕ => p.2 - p.1 ∈ T)
  have hv : V.card ≤ T.card * S.card := by
    apply (card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2 - p.1, p.1)) ?_ ?_).trans_eq
      (card_product T S)
    · intro p hp
      simp only [V, P, mem_coe, mem_filter, mem_product] at hp ⊢
      exact ⟨hp.2, hp.1.1.1⟩
    · intro p hp q hq he
      simp only [V, P, mem_coe, mem_filter, mem_product] at hp hq
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      apply Prod.ext <;> dsimp at * <;> omega
  have hp : S.card * (S.card - 1) ≤ 2 * P.card + 1 := by
    have he : P.card = S.card * (S.card - 1) / 2 := by
      dsimp [P]
      rw [card_product_filter_lt, Nat.choose_two_right]
    omega
  have hs : 0 < S.card := by omega
  have hcalc : Q * B ≤ W.card := by
    have hsub : S.card - 1 + 1 = S.card := Nat.sub_add_cancel hs
    nlinarith
  have hQ : 0 < Q := by
    obtain ⟨x, hx⟩ := card_pos.mp hs
    have := mem_Icc.mp (hS hx)
    omega
  have hw : W.Nonempty := card_pos.mp (by nlinarith)
  let U := (Icc 1 Q) \ T
  have maps : ∀ p ∈ W, p.2 - p.1 ∈ U := by
    intro p hp
    simp only [W, P, mem_filter, mem_product] at hp
    have h1 := mem_Icc.mp (hS hp.1.1.1)
    have h2 := mem_Icc.mp (hS hp.1.1.2)
    simp only [U, mem_sdiff, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hu : U.Nonempty := by
    obtain ⟨p, hp⟩ := hw
    exact ⟨_, maps p hp⟩
  have huc : U.card ≤ Q := by
    have := card_le_card (sdiff_subset : U ⊆ Icc 1 Q)
    simpa using this
  obtain ⟨d, hd, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps hu
    ((Nat.mul_le_mul_right B huc).trans hcalc)
  have hd' := mem_sdiff.mp hd
  refine ⟨d, (mem_Icc.mp hd'.1).1, hd'.2, hc.trans ?_⟩
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
  · intro p hp
    simp only [mem_coe, mem_filter, W, P, mem_product] at hp ⊢
    refine ⟨hp.1.1.1.1, ?_⟩
    have he : p.1 + d = p.2 := by omega
    rw [he]
    exact hp.1.1.1.2
  · intro p hp q hq he
    simp only [mem_coe, mem_filter, W, P, mem_product] at hp hq
    apply Prod.ext <;> dsimp at * <;> omega

lemma u45_extend (Q u B : ℕ) (D S T : Finset ℕ)
    (hS : S ⊆ Icc (u + 1) (u + Q))
    (hsize : 4 * T.card + 4 ≤ S.card) (hB : 0 < B)
    (hpow : 4 * Q * B ≤ S.card ^ 2)
    (hinv : ∀ x ∈ S, x ∈ D ∧ (∀ d ∈ T, x + d ∈ D) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → x + a + b ∈ D)) :
    ∃ S' T' : Finset ℕ, S' ⊆ Icc (u + 1) (u + Q) ∧
      T'.card = T.card + 1 ∧ B ≤ S'.card ∧
      (∀ x ∈ S', x ∈ D ∧ (∀ d ∈ T', x + d ∈ D) ∧
        (∀ a ∈ T', ∀ b ∈ T', a ≠ b → x + a + b ∈ D)) := by
  classical
  obtain ⟨d, hd, hdt, hc⟩ := u45_difference Q u B S T hS hsize hB hpow
  refine ⟨S.filter (fun x => x + d ∈ S), insert d T,
    (filter_subset _ _).trans hS, card_insert_of_notMem hdt, hc, ?_⟩
  intro x hx
  obtain ⟨hx, hxd⟩ := mem_filter.mp hx
  obtain ⟨hxD, hsingle, hpair⟩ := hinv x hx
  obtain ⟨hxdD, hsingle', hpair'⟩ := hinv (x + d) hxd
  refine ⟨hxD, ?_, ?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hxdD
    · exact hsingle a ha
  · intro a ha b hb hab
    by_cases had : a = d
    · subst a
      have hbT : b ∈ T := (mem_insert.mp hb).resolve_left (Ne.symm hab)
      exact hsingle' b hbT
    · have haT : a ∈ T := (mem_insert.mp ha).resolve_left had
      by_cases hbd : b = d
      · subst b
        simpa only [Nat.add_right_comm] using hsingle' a haT
      · exact hpair a haT b ((mem_insert.mp hb).resolve_left hbd) hab

lemma u45_cube (Q u : ℕ) (hQ : Q = 2 ^ 260) (D : Finset ℕ)
    (hD : D ⊆ Icc (u + 1) (u + Q)) (hc : 2 ^ 254 ≤ D.card) :
    OMA.S_erdos_866.HasPairwiseSums 5 (D.image (fun x => 2 * x)) := by
  classical
  have hQnum : Q = 1852673427797059126777135760139006525652319754650249024631321344126610074238976 := by
    rw [hQ, show 260 = 130 + 130 from rfl, pow_add]
    norm_num
  have h0 : ∀ x ∈ D, x ∈ D ∧ (∀ d ∈ (∅ : Finset ℕ), x + d ∈ D) ∧
      (∀ a ∈ (∅ : Finset ℕ), ∀ b ∈ (∅ : Finset ℕ), a ≠ b → x + a + b ∈ D) := by
    simp
  obtain ⟨S1, T1, hs1, ht1, hc1, h1⟩ :=
    u45_extend Q u (2 ^ 246) D D (∅) hD
      (by simp only [card_empty];
          have hb : 4 ≤ (2 : ℕ) ^ 254 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 246 = ((2 : ℕ) ^ 254) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc 2) h0
  simp only [card_empty] at ht1
  obtain ⟨S2, T2, hs2, ht2, hc2, h2⟩ :=
    u45_extend Q u (2 ^ 230) D S1 (T1) hs1
      (by rw [ht1];
          have hb : 8 ≤ (2 : ℕ) ^ 246 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 230 = ((2 : ℕ) ^ 246) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc1 2) h1
  obtain ⟨S3, T3, hs3, ht3, hc3, h3⟩ :=
    u45_extend Q u (2 ^ 198) D S2 (T2) hs2
      (by rw [ht2];
          have hb : 12 ≤ (2 : ℕ) ^ 230 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 198 = ((2 : ℕ) ^ 230) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc2 2) h2
  obtain ⟨S4, T4, hs4, ht4, hc4, h4⟩ :=
    u45_extend Q u (2 ^ 134) D S3 (T3) hs3
      (by rw [ht3];
          have hb : 16 ≤ (2 : ℕ) ^ 198 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 134 = ((2 : ℕ) ^ 198) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc3 2) h3
  obtain ⟨S5, T5, hs5, ht5, hc5, h5⟩ :=
    u45_extend Q u (2 ^ 6) D S4 (T4) hs4
      (by rw [ht4];
          have hb : 20 ≤ (2 : ℕ) ^ 134 := by norm_num
          omega)
      (by positivity)
      (by have hb : 4 * Q * 2 ^ 6 = ((2 : ℕ) ^ 134) ^ 2 := by rw [hQnum]; norm_num
          rw [hb]
          exact Nat.pow_le_pow_left hc4 2) h4
  have ht : T5.card = 5 := by omega
  obtain ⟨c, hcS⟩ := card_pos.mp (show 0 < S5.card by
    have : 0 < (2 : ℕ) ^ 6 := by positivity
    omega)
  have hcpos := (mem_Icc.mp (hs5 hcS)).1
  let d := T5.orderEmbOfFin ht
  have hd (i : Fin 5) : d i ∈ T5 := T5.orderEmbOfFin_mem ht i
  refine ⟨fun i => c + 2 * d i, ?_, ?_, ?_⟩
  · intro i j he
    apply d.injective
    dsimp at he
    omega
  · intro i
    dsimp
    omega
  · intro i j hij
    have hne : d i ≠ d j := fun he => (ne_of_lt hij) (d.injective he)
    have hm := (h5 c hcS).2.2 (d i) (hd i) (d j) (hd j) hne
    apply mem_image.mpr
    refine ⟨c + d i + d j, hm, ?_⟩
    dsimp
    ring

lemma u45_sparse (Q : ℕ) (hQ : Q = 2 ^ 260) (E : Finset ℕ)
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 5 (E.image (fun x => 2 * x))) :
    ∀ t u : ℕ, 64 * (E ∩ Icc (u + 1) (u + t)).card ≤ t + 64 * Q := by
  classical
  have hQpos : 0 < Q := by rw [hQ]; positivity
  have hQB : 64 * (2 : ℕ) ^ 254 = Q := by
    rw [hQ, show 260 = 254 + 6 from rfl, pow_add]
    ring
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro u
    by_cases ht : t < Q
    · have hc := card_le_card (inter_subset_right : E ∩ Icc (u + 1) (u + t) ⊆ Icc (u + 1) (u + t))
      have he : (Icc (u + 1) (u + t)).card = t := by rw [Nat.card_Icc]; omega
      rw [he] at hc
      omega
    · have hb : 64 * (E ∩ Icc (u + 1) (u + Q)).card ≤ Q := by
        have hc : (E ∩ Icc (u + 1) (u + Q)).card < 2 ^ 254 := by
          by_contra hh
          apply hn
          apply u45_mono (image_subset_image inter_subset_left)
          exact u45_cube Q u hQ _ inter_subset_right (by omega)
        omega
      have hi := ih (t - Q) (by omega) (u + Q)
      have he : E ∩ Icc (u + 1) (u + t) =
          (E ∩ Icc (u + 1) (u + Q)) ∪
          (E ∩ Icc (u + Q + 1) (u + Q + (t - Q))) := by
        ext x
        simp only [mem_inter, mem_union, mem_Icc]
        by_cases hx : x ∈ E <;> simp only [hx, true_and, false_and, false_or]
        have hqt : Q ≤ t := Nat.le_of_not_gt ht
        have heqt : Q + (t - Q) = t := Nat.add_sub_of_le hqt
        omega
      rw [he]
      have hc := card_union_le (E ∩ Icc (u + 1) (u + Q))
        (E ∩ Icc (u + Q + 1) (u + Q + (t - Q)))
      omega

lemma u45_top (Q : ℕ) (E : Finset ℕ) (hQ : 1 ≤ Q)
    (hp : ∀ x ∈ E, 1 ≤ x) (hc : 4 * Q < E.card)
    (hsp : ∀ t u : ℕ, 64 * (E ∩ Icc (u + 1) (u + t)).card ≤ t + 64 * Q) :
    ∃ L ∈ E, 16 * E.card < L ∧
      E.card < 2 * (E ∩ Icc 1 (L - 16 * E.card)).card := by
  classical
  have hne : E.Nonempty := card_pos.mp (by omega)
  let L := E.max' hne
  have hL : L ∈ E := E.max'_mem hne
  have hmax : ∀ x ∈ E, x ≤ L := fun x hx => E.le_max' x hx
  have he : E ∩ Icc 1 L = E := by
    apply inter_eq_left.mpr
    intro x hx
    exact mem_Icc.mpr ⟨hp x hx, hmax x hx⟩
  have hall := hsp L 0
  simp only [zero_add, he] at hall
  have hmargin : 16 * E.card < L := by omega
  let F := E ∩ Icc 1 (L - 16 * E.card)
  have htail : E \ F ⊆ E ∩ Icc (L - 16 * E.card + 1)
      (L - 16 * E.card + 16 * E.card) := by
    intro x hx
    simp only [mem_sdiff, F, mem_inter, mem_Icc] at hx ⊢
    have hxp := hp x hx.1
    have hxm := hmax x hx.1
    have hxn : ¬ x ≤ L - 16 * E.card := by
      intro hh
      exact hx.2 ⟨hx.1, hxp, hh⟩
    exact ⟨hx.1, by omega, by omega⟩
  have ht := hsp (16 * E.card) (L - 16 * E.card)
  have htc := card_le_card htail
  have hsplit : (E \ F).card + F.card = E.card :=
    card_sdiff_add_card_eq_card inter_subset_left
  refine ⟨L, hL, hmargin, ?_⟩
  change E.card < 2 * F.card
  omega

lemma u45_parity (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 (2 * N)) :
    A.card + (((range N).image (fun i => 2 * i + 1)) \ A).card =
      N + ((Icc 1 N).filter (fun e => 2 * e ∈ A)).card := by
  classical
  let O := (range N).image (fun i => 2 * i + 1)
  let E := (Icc 1 N).filter (fun e => 2 * e ∈ A)
  have he : A = (O ∩ A) ∪ E.image (fun e => 2 * e) := by
    ext x
    constructor
    · intro hx
      have hb := mem_Icc.mp (hA hx)
      by_cases hodd : x % 2 = 1
      · exact mem_union_left _ (mem_inter.mpr ⟨
          (OMA.R_erdos_866_R1.odd_image N x).mpr ⟨hb.1, hb.2, hodd⟩, hx⟩)
      · apply mem_union_right
        apply mem_image.mpr
        refine ⟨x / 2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
        · convert hx using 1; omega
        · omega
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · exact (mem_inter.mp hx).2
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp he).2
  have hdis : Disjoint (O ∩ A) (E.image (fun e => 2 * e)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    have ho := (OMA.R_erdos_866_R1.odd_image N x).mp (mem_inter.mp hx).1
    obtain ⟨e, he, hxe⟩ := mem_image.mp hx'
    omega
  have hec : (E.image (fun e => 2 * e)).card = E.card :=
    card_image_of_injective _ (by intro a b h; dsimp at h; omega)
  have hc : A.card = (O ∩ A).card + E.card := by
    conv_lhs => rw [he]
    rw [card_union_of_disjoint hdis, hec]
  have ho : O.card = N := OMA.R_erdos_866_R1.odd_card N
  have hs := card_sdiff_add_card_inter O A
  change A.card + (O \ A).card = N + E.card
  omega


lemma u45_append (r : ℕ) (A : Finset ℕ) (x : Fin r → ℕ)
    (hi : Function.Injective x) (hp : ∀ i, 0 < x i)
    (hs : ∀ i j, i ≠ j → x i + x j ∈ A)
    (y z : ℕ) (hy : 0 < y) (hz : 0 < z) (hyz : y ≠ z)
    (hcross : ∀ i, x i ≠ y ∧ x i ≠ z ∧ x i + y ∈ A ∧ x i + z ∈ A)
    (hsum : y + z ∈ A) : OMA.S_erdos_866.HasPairwiseSums (r + 2) A := by
  refine ⟨Fin.append x ![y, z], ?_, ?_, ?_⟩
  · intro i j he
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at he
        exact congrArg (Fin.castAdd 2) (hi he)
      | right j =>
        fin_cases j <;> simp at he
        · exact ((hcross i).1 he).elim
        · exact ((hcross i).2.1 he).elim
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        fin_cases i <;> simp at he
        · exact ((hcross j).1 he.symm).elim
        · exact ((hcross j).2.1 he.symm).elim
      | right j =>
        fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using hp i
    | right i => fin_cases i <;> simpa
  · intro i j hij
    have hne := ne_of_lt hij
    clear hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact hs i j (fun he => hne (congrArg (Fin.castAdd 2) he))
      | right j =>
        fin_cases j
        · simpa using (hcross i).2.2.1
        · simpa using (hcross i).2.2.2
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        fin_cases i
        · simpa [Nat.add_comm] using (hcross j).2.2.1
        · simpa [Nat.add_comm] using (hcross j).2.2.2
      | right j =>
        fin_cases i <;> fin_cases j <;> simp_all [Nat.add_comm]

lemma u45_complete (N L h r p : ℕ) (A : Finset ℕ)
    (hL : L ≤ N) (hcenter : 2 * L ∈ A) (hh : 0 < h)
    (hm : (((range N).image (fun i => 2 * i + 1)) \ A).card ≤ h)
    (hmargin : 16 * h < L) (hr : r ≤ 3) (hpp : p < 2)
    (x : Fin r → ℕ) (hi : Function.Injective x)
    (hp : ∀ i, 0 < x i) (hb : ∀ i, x i ≤ L - 16 * h)
    (hpar : ∀ i, x i % 2 = p) (hs : ∀ i j, i ≠ j → x i + x j ∈ A) :
    OMA.S_erdos_866.HasPairwiseSums (r + 2) A := by
  classical
  let M := ((range N).image (fun i => 2 * i + 1)) \ A
  let e := if (L + 1) % 2 = p then 2 else 1
  have he : 1 ≤ e ∧ e ≤ 2 ∧ (L + e) % 2 ≠ p := by
    dsimp [e]
    split_ifs <;> omega
  let P := (range (8 * h)).image (fun j => 2 * j + e)
  have hPc : P.card = 8 * h := by
    rw [card_image_of_injective _ (by intro a b heq; dsimp at heq; omega), card_range]
  have hP (d : ℕ) (hd : d ∈ P) : 1 ≤ d ∧ d ≤ 16 * h ∧ (L + d) % 2 ≠ p := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    have hj' := mem_range.mp hj
    omega
  let f : (Fin r × Fin 2) → ℕ → ℕ := fun v d =>
    if v.2 = 0 then x v.1 + (L - d) else x v.1 + (L + d)
  have hfb (v : Fin r × Fin 2) (d : ℕ) (hd : d ∈ P) :
      1 ≤ f v d ∧ f v d ≤ 2 * N ∧ f v d % 2 = 1 := by
    have hd' := hP d hd
    have hxp := hp v.1
    have hxb := hb v.1
    have hxp' := hpar v.1
    dsimp [f]
    split_ifs <;> omega
  have hfi (v : Fin r × Fin 2) : Set.InjOn (f v) ↑P := by
    intro d hd d' hd' heq
    have hd1 := hP d hd
    have hd2 := hP d' hd'
    dsimp [f] at heq
    split_ifs at heq <;> omega
  let Bad := (univ : Finset (Fin r × Fin 2)).biUnion
    (fun v => P.filter (fun d => f v d ∉ A))
  have hbad : Bad.card ≤ 2 * r * h := by
    calc
      Bad.card ≤ ∑ v : Fin r × Fin 2, (P.filter (fun d => f v d ∉ A)).card := card_biUnion_le
      _ ≤ ∑ _v : Fin r × Fin 2, M.card := by
        apply sum_le_sum
        intro v hv
        apply card_le_card_of_injOn (f v)
        · intro d hd
          obtain ⟨hd, hdn⟩ := mem_filter.mp hd
          exact mem_sdiff.mpr ⟨(OMA.R_erdos_866_R1.odd_image N _).mpr (hfb v d hd), hdn⟩
        · exact (hfi v).mono (filter_subset _ _)
      _ = 2 * r * M.card := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
        ring
      _ ≤ 2 * r * h := Nat.mul_le_mul_left _ hm
  obtain ⟨d, hdP, hdB⟩ : ∃ d ∈ P, d ∉ Bad := by
    by_contra hn
    push Not at hn
    have hc := card_le_card hn
    have hh' : 2 * r * h ≤ 6 * h := Nat.mul_le_mul_right h (by omega)
    omega
  have hd := hP d hdP
  have hgood (i : Fin r) : x i + (L - d) ∈ A ∧ x i + (L + d) ∈ A := by
    constructor
    · by_contra hn
      apply hdB
      exact mem_biUnion.mpr ⟨(i, 0), mem_univ _, mem_filter.mpr ⟨hdP, by simpa [f] using hn⟩⟩
    · by_contra hn
      apply hdB
      exact mem_biUnion.mpr ⟨(i, 1), mem_univ _, mem_filter.mpr ⟨hdP, by simpa [f] using hn⟩⟩
  apply u45_append r A x hi hp hs (L - d) (L + d) (by omega) (by omega) (by omega)
  · intro i
    have hpi := hpar i
    exact ⟨by omega, by omega, (hgood i).1, (hgood i).2⟩
  · convert hcenter using 1; omega


lemma u45_ordered_three (S : Finset ℕ) (hc : 2 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp hc
  rcases lt_or_gt_of_ne hab with hab | hab
  · rcases lt_or_gt_of_ne hbc with hbc | hbc
    · exact ⟨a, ha, b, hb, c, hc, hab, hbc⟩
    · rcases lt_or_gt_of_ne hac with hac | hac
      · exact ⟨a, ha, c, hc, b, hb, hac, hbc⟩
      · exact ⟨c, hc, a, ha, b, hb, hac, hab⟩
  · rcases lt_or_gt_of_ne hac with hac | hac
    · exact ⟨b, hb, a, ha, c, hc, hab, hac⟩
    · rcases lt_or_gt_of_ne hbc with hbc | hbc
      · exact ⟨b, hb, c, hc, a, ha, hbc, hac⟩
      · exact ⟨c, hc, b, hb, a, ha, hbc, hab⟩

lemma u45_triangle_count (t : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 t)
    (hn : ¬ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧ c < a + b) :
    S.card ≤ 2 * Nat.log 2 t + 2 := by
  classical
  have hh := card_le_mul_card_image_of_maps_to
    (f := fun a : ℕ => Nat.log 2 a) (s := S) (t := range (Nat.log 2 t + 1))
    (fun a ha => ?_) 2 (fun j hj => ?_)
  · simpa only [card_range, Nat.mul_add, Nat.mul_one] using hh
  · apply mem_range.mpr
    have ha' := mem_Icc.mp (hS ha)
    have := Nat.log_mono_right ha'.2 (b := 2)
    omega
  · by_contra hc
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc⟩ := u45_ordered_three
      (S.filter (fun a => Nat.log 2 a = j)) (by omega)
    simp only [mem_filter] at ha hb hc
    have hap := (mem_Icc.mp (hS ha.1)).1
    have hbp := (mem_Icc.mp (hS hb.1)).1
    have hpa := Nat.pow_log_le_self 2 (show a ≠ 0 by omega)
    have hpb := Nat.pow_log_le_self 2 (show b ≠ 0 by omega)
    have hpc := Nat.lt_pow_succ_log_self (by omega : 1 < 2) c
    rw [ha.2] at hpa
    rw [hb.2] at hpb
    rw [hc.2, pow_succ] at hpc
    exact hn ⟨a, ha.1, b, hb.1, c, hc.1, hab, hbc, by omega⟩

lemma u45_triangle_exists (t : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 t)
    (hc : 2 * Nat.log 2 t + 2 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧ c < a + b := by
  by_contra hn
  have := u45_triangle_count t S hS hn
  omega

lemma u45_balanced (t : ℕ) (F : Finset ℕ) (hF : F ⊆ Icc 1 t)
    (hc : 4 * Nat.log 2 t + 5 < F.card) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F,
      a < b ∧ b < c ∧ c < a + b ∧ b + c ≤ a + t := by
  classical
  let S := F.erase t
  let U := S.filter (fun x => 2 * x ≤ t)
  let V := S.filter (fun x => ¬ 2 * x ≤ t)
  have hSc : F.card - 1 ≤ S.card := pred_card_le_card_erase
  have hsplit : U.card + V.card = S.card := card_filter_add_card_filter_not _
  have hS (x : ℕ) (hx : x ∈ S) : x ∈ F ∧ 1 ≤ x ∧ x < t := by
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    have hb := mem_Icc.mp (hF hx)
    exact ⟨hx, hb.1, by omega⟩
  by_cases hU : 2 * Nat.log 2 t + 2 < U.card
  · have hsub : U ⊆ Icc 1 t := (filter_subset _ _).trans (erase_subset _ _ |>.trans hF)
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, htri⟩ := u45_triangle_exists t U hsub hU
    have ha' := hS a (mem_filter.mp ha).1
    have hb' := hS b (mem_filter.mp hb).1
    have hc' := hS c (mem_filter.mp hc).1
    have hct := (mem_filter.mp hc).2
    exact ⟨a, ha'.1, b, hb'.1, c, hc'.1, hab, hbc, htri, by omega⟩
  · have hV : 2 * Nat.log 2 t + 2 < V.card := by omega
    let R := V.image (fun x => t - x)
    have hRc : R.card = V.card := by
      apply card_image_of_injOn
      intro a ha b hb he
      have ha' := hS a (mem_filter.mp ha).1
      have hb' := hS b (mem_filter.mp hb).1
      dsimp at he
      omega
    have hR : R ⊆ Icc 1 t := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have hy' := hS y (mem_filter.mp hy).1
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨a', ha', b', hb', c', hc', hab, hbc, htri⟩ :=
      u45_triangle_exists t R hR (by omega)
    obtain ⟨c, hc, hec⟩ := mem_image.mp ha'
    obtain ⟨b, hb, heb⟩ := mem_image.mp hb'
    obtain ⟨a, ha, hea⟩ := mem_image.mp hc'
    have ha' := hS a (mem_filter.mp ha).1
    have hb' := hS b (mem_filter.mp hb).1
    have hc' := hS c (mem_filter.mp hc).1
    have hat := (mem_filter.mp ha).2
    exact ⟨a, ha'.1, b, hb'.1, c, hc'.1, by omega, by omega, by omega, by omega⟩

lemma u45_three_witnesses (t : ℕ) (F A : Finset ℕ) (hF : F ⊆ Icc 1 t)
    (hc : 4 * Nat.log 2 t + 5 < F.card) (hA : ∀ e ∈ F, 2 * e ∈ A) :
    ∃ x : Fin 3 → ℕ, Function.Injective x ∧ (∀ i, 0 < x i) ∧
      (∀ i, x i ≤ t) ∧ (∀ i, x i % 2 = x 0 % 2) ∧
      (∀ i j, i ≠ j → x i + x j ∈ A) := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, htri, hbal⟩ := u45_balanced t F hF hc
  have hap := (mem_Icc.mp (hF ha)).1
  have h1 : 0 < a + b - c := by omega
  have h2 : a + b - c < a + c - b := by omega
  have h3 : a + c - b < b + c - a := by omega
  have h4 : b + c - a ≤ t := by omega
  have haA := hA a ha
  have hbA := hA b hb
  have hcA := hA c hc
  have hs01 : (a + b - c) + (a + c - b) ∈ A := by
    convert haA using 1; omega
  have hs02 : (a + b - c) + (b + c - a) ∈ A := by
    convert hbA using 1; omega
  have hs12 : (a + c - b) + (b + c - a) ∈ A := by
    convert hcA using 1; omega
  refine ⟨![a + b - c, a + c - b, b + c - a], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp at he ⊢
    all_goals omega
  · intro i
    fin_cases i <;> simp
    all_goals omega
  · intro i
    fin_cases i <;> simp
    all_goals omega
  · intro i
    fin_cases i <;> simp
    all_goals omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Nat.add_comm]

lemma u45_threshold5 (Q : ℕ) (hQ : Q = 2 ^ 260) (N : ℕ) :
    OMA.S_erdos_866.IsThreshold 5 N (4 * Q + 8 * Nat.log 2 N + 11) := by
  classical
  intro A hA hc
  by_contra hn
  let E := (Icc 1 N).filter (fun e => 2 * e ∈ A)
  have hE (e : ℕ) (he : e ∈ E) : 1 ≤ e ∧ e ≤ N ∧ 2 * e ∈ A := by
    obtain ⟨he, heA⟩ := mem_filter.mp he
    exact ⟨(mem_Icc.mp he).1, (mem_Icc.mp he).2, heA⟩
  have hpar := u45_parity N A hA
  change A.card + (((range N).image (fun i => 2 * i + 1)) \ A).card = N + E.card at hpar
  have hlarge : 4 * Q < E.card := by omega
  have hloglarge : 8 * Nat.log 2 N + 10 < E.card := by omega
  have hm : (((range N).image (fun i => 2 * i + 1)) \ A).card ≤ E.card := by omega
  have hdouble : E.image (fun e => 2 * e) ⊆ A := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact (hE e he).2.2
  have hfree : ¬ OMA.S_erdos_866.HasPairwiseSums 5 (E.image (fun e => 2 * e)) :=
    fun hh => hn (u45_mono hdouble hh)
  have hQ1 : 1 ≤ Q := by
    have hh : 0 < Q := by rw [hQ]; positivity
    omega
  obtain ⟨L, hLE, hmargin, hF⟩ := u45_top Q E hQ1
    (fun e he => (hE e he).1) hlarge (u45_sparse Q hQ E hfree)
  let T := L - 16 * E.card
  let F := E ∩ Icc 1 T
  have hLb := hE L hLE
  have hTN : T ≤ N := by dsimp [T]; omega
  have hlog : Nat.log 2 T ≤ Nat.log 2 N := Nat.log_mono_right hTN
  have hFc : 4 * Nat.log 2 T + 5 < F.card := by
    change E.card < 2 * F.card at hF
    omega
  obtain ⟨x, hi, hp, hb, hxp, hs⟩ := u45_three_witnesses T F A inter_subset_right hFc
    (fun e he => (hE e (mem_inter.mp he).1).2.2)
  exact hn (u45_complete N L E.card 3 (x 0 % 2) A hLb.2.1 hLb.2.2
    (by omega) hm hmargin (by omega) (Nat.mod_lt _ (by omega)) x hi hp hb hxp hs)

lemma u45_log_upper (Q : ℕ) (hQ : Q = 2 ^ 260) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ => (OMA.S_erdos_866.g 5 N : ℝ)) (fun N : ℕ => Real.log N) := by
  apply Asymptotics.IsBigO.of_bound ((4 * (Q : ℝ) + 19) / Real.log 2)
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hJ : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.pow_log_le_self 2 (show N ≠ 0 by omega))
  have hg : OMA.S_erdos_866.g 5 N ≤ 4 * Q + 8 * Nat.log 2 N + 11 :=
    Nat.sInf_le (u45_threshold5 Q hQ N)
  have hgR : (OMA.S_erdos_866.g 5 N : ℝ) ≤ 4 * (Q : ℝ) + 8 * (Nat.log 2 N : ℝ) + 11 := by
    exact_mod_cast hg
  have hconst := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 4 * (Q : ℝ) + 11 by positivity)
  have hscaled := mul_le_mul_of_nonneg_right hgR hl2.le
  have hbound : (OMA.S_erdos_866.g 5 N : ℝ) ≤ ((4 * (Q : ℝ) + 19) / Real.log 2) * Real.log N := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hl2).mpr
    nlinarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (OMA.S_erdos_866.g 5 N : ℝ) by positivity),
    abs_of_nonneg hlog0] using hbound

theorem OMA.solution : OMA.R_erdos_866_R1.H2 := by
  exact u45_log_upper (2 ^ 260) rfl
