import OMAStatements.S_mo_200843

open OMA.S_mo_200843
open MvPowerSeries

private theorem linearCoeff_mul {k : Type*} [Field k]
    (a b : MvPowerSeries ℕ k) (t : ℕ) :
    coeff (Finsupp.single t 1) (a*b) =
      constantCoeff a * coeff (Finsupp.single t 1) b +
      coeff (Finsupp.single t 1) a * constantCoeff b := by
  classical
  have h : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1), (1,0)} := by
    ext ⟨i,j⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [coeff_mul, Finsupp.antidiagonal_single, h, Finset.sum_map]
  simp [coeff_zero_eq_constantCoeff_apply]

private noncomputable def tailIdeal (k : Type*) [Field k] (n : ℕ) :
    Ideal (MvPowerSeries ℕ k) where
  carrier := {f | constantCoeff f = 0 ∧ ∀ i < n, ∃ N : ℕ, ∀ j ≥ N,
      coeff (Finsupp.single (Nat.pair i j) 1) f = 0}
  zero_mem' := by
    simp
  add_mem' := by
    rintro a b ⟨ha, hA⟩ ⟨hb,hB⟩
    refine ⟨by simp [ha,hb], ?_⟩
    intro i hi
    obtain ⟨N,hN⟩ := hA i hi
    obtain ⟨M,hM⟩ := hB i hi
    exact ⟨max N M, fun j hj => by
      simp [hN j (le_trans (le_max_left _ _) hj), hM j (le_trans (le_max_right _ _) hj)]⟩
  smul_mem' := by
    rintro a b ⟨hb,hB⟩
    refine ⟨by change constantCoeff (a*b) = 0; simp [hb], ?_⟩
    intro i hi
    obtain ⟨N,hN⟩ := hB i hi
    exact ⟨N, fun j hj => by
      change coeff _ (a*b) = 0
      rw [linearCoeff_mul, hb, hN j hj]
      simp⟩

private theorem tail_contains (k : Type*) [Field k] (n : ℕ) :
    variableIdeal k ≤ tailIdeal k n := by
  classical
  apply Ideal.span_le.mpr
  rintro _ ⟨t,rfl⟩
  change constantCoeff (X t : MvPowerSeries ℕ k) = 0 ∧ _
  refine ⟨constantCoeff_X t, ?_⟩
  intro i hi
  refine ⟨(Nat.unpair t).2 + 1, fun j hj => ?_⟩
  rw [coeff_index_single_X, if_neg]
  intro he
  have hh := congrArg (fun x => (Nat.unpair x).2) he
  rw [Nat.unpair_pair] at hh
  simp at hh
  omega

private theorem tail_le {k : Type*} [Field k] {n m : ℕ} (h : n ≤ m) :
    tailIdeal k m ≤ tailIdeal k n := by
  rintro f ⟨hf,hF⟩
  exact ⟨hf, fun i hi => hF i (lt_of_lt_of_le hi h)⟩

private noncomputable def blockSeries (k : Type*) [Field k] (n : ℕ) : MvPowerSeries ℕ k :=
  by
    classical
    exact fun d => if (∃ j : ℕ, d = Finsupp.single (Nat.pair n j) 1) then 1 else 0

private theorem block_constant {k : Type*} [Field k] (n : ℕ) :
    constantCoeff (blockSeries k n) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_apply]
  simp [blockSeries, NeZero.ne, eq_comm]

private theorem block_coeff {k : Type*} [Field k] (n i j : ℕ) :
    coeff (Finsupp.single (Nat.pair i j) 1) (blockSeries k n) = if i = n then 1 else 0 := by
  classical
  rw [coeff_apply]
  unfold blockSeries
  congr 1
  apply propext
  constructor
  · rintro ⟨l,hl⟩
    have he := (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp hl
    have hh := congrArg Nat.unpair he
    simpa only [Nat.unpair_pair, Prod.mk.injEq] using congrArg Prod.fst hh
  · rintro rfl
    exact ⟨j,rfl⟩

private theorem tail_ne {k : Type*} [Field k] (n : ℕ) :
    tailIdeal k n ≠ tailIdeal k (n+1) := by
  intro h
  have hm : blockSeries k n ∈ tailIdeal k n := by
    refine ⟨block_constant n, fun i hi => ⟨0, fun j _ => ?_⟩⟩
    simp [block_coeff, hi.ne]
  rw [h] at hm
  obtain ⟨N,hN⟩ := hm.2 n (Nat.lt_succ_self n)
  simpa [block_coeff] using hN N le_rfl

theorem OMA.solution : type_of% @OMA.S_mo_200843.main := by
  intro k hk
  classical
  change ¬ IsArtinian (completionQuotient k)
    ((RingHom.ker (constantCoeff : MvPowerSeries ℕ k →+* k)).map (Ideal.Quotient.mk (variableIdeal k)))
  let q := Ideal.Quotient.mk (variableIdeal k)
  let K := (RingHom.ker (constantCoeff : MvPowerSeries ℕ k →+* k)).map q
  let J := fun n => (tailIdeal k n).map q
  have JL (n : ℕ) : J n ≤ K := Ideal.map_mono (fun _ h => h.1)
  let S : ℕ → Submodule (completionQuotient k) K := fun n => Submodule.comap (Submodule.subtype K) (J n)
  change ¬ IsArtinian (completionQuotient k) K
  intro h
  letI := h
  have anti : Antitone S := fun n m hnm =>
    Submodule.comap_mono (Ideal.map_mono (tail_le hnm))
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes
    (⟨S, anti⟩ : ℕ →o (Submodule (completionQuotient k) K)ᵒᵈ)
  have he : S n = S (n+1) := hn _ (Nat.le_succ n)
  have he' : J n = J (n+1) := by
    have hh := congrArg (Submodule.map (Submodule.subtype K)) he
    dsimp [S] at hh
    rw [Submodule.map_comap_subtype, Submodule.map_comap_subtype,
      inf_eq_right.mpr (JL n), inf_eq_right.mpr (JL (n+1))] at hh
    exact hh
  have hh := congrArg (Ideal.comap q) he'
  change Ideal.comap q ((tailIdeal k n).map q) =
    Ideal.comap q ((tailIdeal k (n+1)).map q) at hh
  dsimp [q] at hh
  rw [Ideal.comap_map_mk (tail_contains k n), Ideal.comap_map_mk (tail_contains k (n+1))] at hh
  exact tail_ne n hh
