import OMAStatements.S_mo_93688

namespace OMA.S_mo_93688

private lemma polyX_single {k : Type} [Field k] (n : ℕ) (c : k) :
    polyX k (Finsupp.single n c) = Finsupp.single (n + 1) c := by
  simp [polyX]

private lemma polyD_single_zero {k : Type} [Field k] (c : k) :
    polyD k (Finsupp.single 0 c) = 0 := by
  simp [polyD]

private lemma polyD_single_succ {k : Type} [Field k] (m : ℕ) (c : k) :
    polyD k (Finsupp.single (m + 1) c) = Finsupp.single m (c * ((m + 1 : ℕ) : k)) := by
  simp only [polyD, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Finsupp.smul_single,
    smul_eq_mul]

private lemma laurentX_single {k : Type} [Field k] (n : ℤ) (c : k) :
    laurentX k (Finsupp.single n c) = Finsupp.single (n + 1) c := by
  simp [laurentX]

private lemma laurentD_single {k : Type} [Field k] (n : ℤ) (c : k) :
    laurentD k (Finsupp.single n c) = Finsupp.single (n - 1) (c * (n : k)) := by
  simp [laurentD]

private lemma deltaX_single_zero {k : Type} [Field k] (c : k) :
    deltaX k (Finsupp.single 0 c) = 0 := by
  simp [deltaX]

private lemma deltaX_single_succ {k : Type} [Field k] (r : ℕ) (c : k) :
    deltaX k (Finsupp.single (r + 1) c) = Finsupp.single r (c * -((r + 1 : ℕ) : k)) := by
  simp only [deltaX, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Finsupp.smul_single,
    smul_eq_mul]

private lemma deltaD_single {k : Type} [Field k] (m : ℕ) (c : k) :
    deltaD k (Finsupp.single m c) = Finsupp.single (m + 1) c := by
  simp [deltaD]

private lemma iota_single {k : Type} [Field k] (n : ℕ) (c : k) :
    iota k (Finsupp.single n c) = Finsupp.single (n : ℤ) c := by
  simp [iota]

private lemma pi_single_ofNat {k : Type} [Field k] (n : ℕ) (c : k) :
    pi k (Finsupp.single (Int.ofNat n) c) = 0 := by
  simp [pi]

private lemma pi_single_negSucc {k : Type} [Field k] (m : ℕ) (c : k) :
    pi k (Finsupp.single (Int.negSucc m) c) =
      Finsupp.single m (c * (((-1 : k) ^ m) / (Nat.factorial m : k))) := by
  simp [pi]

private lemma poly_comm {k : Type} [Field k] (v : ℕ →₀ k) :
    polyD k (polyX k v) - polyX k (polyD k v) = v := by
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · simp
  · intro f g hf hg
    simp only [map_add]
    calc (polyD k (polyX k f) + polyD k (polyX k g)) -
          (polyX k (polyD k f) + polyX k (polyD k g))
        = (polyD k (polyX k f) - polyX k (polyD k f)) +
          (polyD k (polyX k g) - polyX k (polyD k g)) := by abel
      _ = f + g := by rw [hf, hg]
  · intro n c
    cases n with
    | zero =>
      simp [polyX_single, polyD_single_zero, polyD_single_succ]
    | succ m =>
      rw [polyX_single, polyD_single_succ, polyD_single_succ, polyX_single]
      rw [← Finsupp.single_sub]
      congr 1
      push_cast
      ring

private lemma laurent_comm {k : Type} [Field k] (v : ℤ →₀ k) :
    laurentD k (laurentX k v) - laurentX k (laurentD k v) = v := by
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · simp
  · intro f g hf hg
    simp only [map_add]
    calc (laurentD k (laurentX k f) + laurentD k (laurentX k g)) -
          (laurentX k (laurentD k f) + laurentX k (laurentD k g))
        = (laurentD k (laurentX k f) - laurentX k (laurentD k f)) +
          (laurentD k (laurentX k g) - laurentX k (laurentD k g)) := by abel
      _ = f + g := by rw [hf, hg]
  · intro n c
    rw [laurentX_single, laurentD_single, laurentD_single, laurentX_single]
    have h1 : n + 1 - 1 = n := by omega
    have h2 : n - 1 + 1 = n := by omega
    rw [h1, h2, ← Finsupp.single_sub]
    congr 1
    push_cast
    ring

private lemma delta_comm {k : Type} [Field k] (v : ℕ →₀ k) :
    deltaD k (deltaX k v) - deltaX k (deltaD k v) = v := by
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · simp
  · intro f g hf hg
    simp only [map_add]
    calc (deltaD k (deltaX k f) + deltaD k (deltaX k g)) -
          (deltaX k (deltaD k f) + deltaX k (deltaD k g))
        = (deltaD k (deltaX k f) - deltaX k (deltaD k f)) +
          (deltaD k (deltaX k g) - deltaX k (deltaD k g)) := by abel
      _ = f + g := by rw [hf, hg]
  · intro m c
    cases m with
    | zero =>
      simp [deltaX_single_zero, deltaD_single, deltaX_single_succ]
    | succ r =>
      rw [deltaX_single_succ, deltaD_single, deltaD_single, deltaX_single_succ]
      rw [← Finsupp.single_sub]
      congr 1
      push_cast
      ring

private lemma iota_comm_X {k : Type} [Field k] (v : ℕ →₀ k) :
    iota k (polyX k v) = laurentX k (iota k v) := by
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · simp
  · intro f g hf hg; simp [hf, hg]
  · intro n c
    rw [polyX_single, iota_single, iota_single, laurentX_single]
    push_cast
    rfl

private lemma iota_comm_D {k : Type} [Field k] (v : ℕ →₀ k) :
    iota k (polyD k v) = laurentD k (iota k v) := by
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · simp
  · intro f g hf hg; simp [hf, hg]
  · intro n c
    cases n with
    | zero =>
      simp [polyD_single_zero, iota_single, laurentD_single]
    | succ m =>
      rw [polyD_single_succ, iota_single, iota_single, laurentD_single]
      have h : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [h]
      push_cast
      rfl

private lemma pi_comm_X {k : Type} [Field k] [CharZero k] (v : ℤ →₀ k) :
    pi k (laurentX k v) = deltaX k (pi k v) := by
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · simp
  · intro f g hf hg; simp [hf, hg]
  · intro n c
    cases n with
    | ofNat m =>
      rw [laurentX_single, pi_single_ofNat, map_zero]
      have h : Int.ofNat m + 1 = Int.ofNat (m + 1) := rfl
      rw [h, pi_single_ofNat]
    | negSucc m =>
      cases m with
      | zero =>
        rw [laurentX_single, pi_single_negSucc, deltaX_single_zero]
        have h : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
        rw [h, pi_single_ofNat]
      | succ r =>
        rw [laurentX_single, pi_single_negSucc, deltaX_single_succ]
        have h : Int.negSucc (r + 1) + 1 = Int.negSucc r := by omega
        rw [h, pi_single_negSucc]
        congr 1
        have hfac : (Nat.factorial (r + 1) : k) = ((r + 1 : ℕ) : k) * (Nat.factorial r : k) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hne1 : ((r + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        have hne2 : (Nat.factorial r : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        rw [hfac, pow_succ]
        field_simp

private lemma pi_comm_D {k : Type} [Field k] [CharZero k] (v : ℤ →₀ k) :
    pi k (laurentD k v) = deltaD k (pi k v) := by
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · simp
  · intro f g hf hg; simp [hf, hg]
  · intro n c
    cases n with
    | ofNat m =>
      cases m with
      | zero =>
        rw [laurentD_single, pi_single_ofNat]
        simp
      | succ r =>
        rw [laurentD_single, pi_single_ofNat, map_zero]
        have h : Int.ofNat (r + 1) - 1 = Int.ofNat r := by
          change ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ)
          omega
        rw [h, pi_single_ofNat]
    | negSucc m =>
      rw [laurentD_single, pi_single_negSucc, deltaD_single]
      have h : Int.negSucc m - 1 = Int.negSucc (m + 1) := by omega
      rw [h, pi_single_negSucc]
      congr 1
      have hneg : ((Int.negSucc m : ℤ) : k) = -((m + 1 : ℕ) : k) := by
        rw [Int.negSucc_eq]
        push_cast
        ring
      have hfac : (Nat.factorial (m + 1) : k) = ((m + 1 : ℕ) : k) * (Nat.factorial m : k) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hne1 : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hne2 : (Nat.factorial m : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [hneg, hfac, pow_succ]
      field_simp

private lemma iota_apply_ofNat {k : Type} [Field k] (f : ℕ →₀ k) (n : ℕ) :
    iota k f (n : ℤ) = f n := by
  refine Finsupp.induction_linear f ?_ ?_ ?_
  · simp
  · intro a b ha hb; simp [ha, hb]
  · intro m c
    rw [iota_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : m = n
    · subst h; simp
    · have h' : (m : ℤ) ≠ (n : ℤ) := fun heq => h (Int.ofNat.inj heq)
      simp [h, h']

private lemma iota_injective {k : Type} [Field k] : Function.Injective (iota k) := by
  intro f g hfg
  ext n
  have h := congrArg (fun u : ℤ →₀ k => u (n : ℤ)) hfg
  simpa [iota_apply_ofNat] using h

private noncomputable def sec (k : Type) [Field k] : (ℕ →₀ k) →ₗ[k] (ℤ →₀ k) :=
  Finsupp.lsum k fun m =>
    LinearMap.toSpanSingleton k (ℤ →₀ k)
      (Finsupp.single (Int.negSucc m) (((-1 : k) ^ m) * (Nat.factorial m : k)))

private lemma pi_sec {k : Type} [Field k] [CharZero k] (v : ℕ →₀ k) :
    pi k (sec k v) = v := by
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · simp
  · intro f g hf hg; simp [hf, hg]
  · intro m c
    have hsec : sec k (Finsupp.single m c) =
        Finsupp.single (Int.negSucc m) (c * (((-1 : k) ^ m) * (Nat.factorial m : k))) := by
      simp only [sec, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Finsupp.smul_single,
        smul_eq_mul]
    rw [hsec, pi_single_negSucc]
    congr 1
    have hne : (Nat.factorial m : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
    rw [← pow_mul, mul_comm m 2, pow_mul]
    norm_num

private lemma pi_apply {k : Type} [Field k] (g : ℤ →₀ k) (m : ℕ) :
    pi k g m = g (Int.negSucc m) * (((-1 : k) ^ m) / (Nat.factorial m : k)) := by
  refine Finsupp.induction_linear g ?_ ?_ ?_
  · simp
  · intro a b ha hb; simp [ha, hb, add_mul]
  · intro z c
    cases z with
    | ofNat n =>
      rw [pi_single_ofNat]
      simp
    | negSucc r =>
      rw [pi_single_negSucc, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h : r = m
      · subst h; simp
      · have h' : Int.negSucc r ≠ Int.negSucc m := fun heq => h (Int.negSucc.inj heq)
        simp [h, h']

private noncomputable def proj (k : Type) [Field k] : (ℤ →₀ k) →ₗ[k] (ℕ →₀ k) :=
  Finsupp.lsum k fun z =>
    match z with
    | Int.ofNat n => LinearMap.toSpanSingleton k (ℕ →₀ k) (Finsupp.single n 1)
    | Int.negSucc _ => 0

private lemma iota_proj_apply {k : Type} [Field k] (g : ℤ →₀ k) (z : ℤ) :
    iota k (proj k g) z = match z with | Int.ofNat _ => g z | Int.negSucc _ => 0 := by
  refine Finsupp.induction_linear g ?_ ?_ ?_
  · cases z <;> simp
  · intro a b ha hb
    cases z with
    | ofNat n =>
      simp only [map_add, Finsupp.add_apply]
      rw [ha, hb]
    | negSucc m =>
      simp only [map_add, Finsupp.add_apply]
      rw [ha, hb, add_zero]
  · intro w c
    cases w with
    | ofNat n =>
      have hp : proj k (Finsupp.single (Int.ofNat n) c) = Finsupp.single n c := by
        simp [proj]
      rw [hp, iota_single]
      cases z with
      | ofNat m => rfl
      | negSucc m =>
        simp
    | negSucc r =>
      have hp : proj k (Finsupp.single (Int.negSucc r) c) = 0 := by
        simp [proj]
      rw [hp, map_zero]
      cases z with
      | ofNat m => simp
      | negSucc m => simp

private lemma pi_comp_iota {k : Type} [Field k] (f : ℕ →₀ k) :
    pi k (iota k f) = 0 := by
  refine Finsupp.induction_linear f ?_ ?_ ?_
  · simp
  · intro a b ha hb; simp [ha, hb]
  · intro n c
    rw [iota_single]
    exact pi_single_ofNat n c

end OMA.S_mo_93688

theorem OMA.solution : type_of% @OMA.S_mo_93688.main := by
  intro k _ _
  refine ⟨⟨OMA.S_mo_93688.polyX k, OMA.S_mo_93688.polyD k, OMA.S_mo_93688.poly_comm⟩,
    ⟨OMA.S_mo_93688.laurentX k, OMA.S_mo_93688.laurentD k, OMA.S_mo_93688.laurent_comm⟩,
    ⟨OMA.S_mo_93688.deltaX k, OMA.S_mo_93688.deltaD k, OMA.S_mo_93688.delta_comm⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨OMA.S_mo_93688.iota_comm_X, OMA.S_mo_93688.iota_comm_D⟩
  · exact ⟨OMA.S_mo_93688.pi_comm_X, OMA.S_mo_93688.pi_comm_D⟩
  · exact OMA.S_mo_93688.iota_injective
  · intro v
    exact ⟨OMA.S_mo_93688.sec k v, OMA.S_mo_93688.pi_sec v⟩
  · ext g
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hg
      refine ⟨OMA.S_mo_93688.proj k g, ?_⟩
      ext z
      rw [OMA.S_mo_93688.iota_proj_apply]
      cases z with
      | ofNat n => rfl
      | negSucc m =>
        have hm := congrArg (fun u : ℕ →₀ k => u m) hg
        rw [OMA.S_mo_93688.pi_apply] at hm
        simp only [Finsupp.coe_zero, Pi.zero_apply, mul_eq_zero] at hm
        have hne1 : (-1 : k) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        have hne2 : (Nat.factorial m : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hne : ((-1 : k) ^ m) / (Nat.factorial m : k) ≠ 0 := div_ne_zero hne1 hne2
        rcases hm with hzero | habs
        · exact hzero.symm
        · exact absurd habs hne
    · rintro ⟨f, rfl⟩
      exact OMA.S_mo_93688.pi_comp_iota f
