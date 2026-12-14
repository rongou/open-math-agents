import FormalConjectures.GreensOpenProblems.«40»

/-! Upper bound on `f(2)` (Green's Open Problem 40) via a 50-column binary seed lifted over
`GF(2^(k-1))` and a radius-two Hamming ball count. -/

open Green40 Filter Finset
open scoped NNReal ENNReal

namespace OMA.G40

private def bits (i : Fin 51) : BitVec 10 :=
  #[0, 1, 2, 4, 15, 16, 32, 65, 86, 128, 173, 183, 202, 212, 247, 256, 297, 320, 329, 341, 366, 373, 381, 391, 403, 438, 460, 479, 491, 502, 559, 576, 608, 653, 734, 742, 754, 771, 777, 789, 821, 846, 855, 869, 881, 893, 897, 927, 981, 1003, 1004][i.val]!

private def decode (b : BitVec 10) : 𝔽₂ 10 := fun i => if b.getLsbD i.val then 1 else 0

private def seed (i : Fin 51) : 𝔽₂ 10 := decode (bits i)

private def unionMask {α : Type*} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: l => f a ||| unionMask f l

private lemma mask_spec {α : Type*} (f : α → ℕ) (l : List α) (t : ℕ) :
    (unionMask f l).testBit t = true ↔ ∃ a ∈ l, (f a).testBit t = true := by
  induction l with
  | nil => simp [unionMask]
  | cons a l ih => simp [unionMask, ih]

private def rowMask (i : Fin 51) : ℕ :=
  unionMask (fun j => 2 ^ (bits i ^^^ bits j).toNat) (List.finRange 51)

set_option maxRecDepth 10000 in
private lemma mask_complete : unionMask rowMask (List.finRange 51) = 2 ^ 1024 - 1 := by
  decide +kernel

private lemma seed_cover (a : 𝔽₂ 10) (ha : a ≠ 0) :
    ∃ i j : Fin 51, i ≠ j ∧ seed i + seed j = a := by
  have honto : Function.Surjective decode := by
    refine ((Fintype.bijective_iff_injective_and_card decode).2 ⟨fun x y h =>
      BitVec.eq_of_getLsbD_eq fun j hj => by
        have he := congrFun h ⟨j, hj⟩
        dsimp [decode] at he
        cases hx : x.getLsbD j <;> cases hy : y.getLsbD j <;> simp_all, ?_⟩).2
    let e : BitVec 10 ≃ Fin (2 ^ 10) :=
      ⟨BitVec.toFin, @BitVec.ofFin 10, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩
    simpa [𝔽₂, 𝔽, ZMod.card] using Fintype.card_congr e
  obtain ⟨x, rfl⟩ := honto a
  have hmem : (unionMask rowMask (List.finRange 51)).testBit x.toNat = true := by
    rw [mask_complete, Nat.testBit_two_pow_sub_one]; exact decide_eq_true x.isLt
  obtain ⟨i, _, hi⟩ := (mask_spec ..).1 hmem
  obtain ⟨j, _, hj⟩ := (mask_spec ..).1 (show (rowMask i).testBit x.toNat = true from hi)
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hj
  have h : bits i ^^^ bits j = x := BitVec.eq_of_toNat_eq hj
  have hadd : decode (bits i ^^^ bits j) = seed i + seed j := funext fun t => by
    simp only [decode, seed, BitVec.getLsbD_xor, Pi.add_apply]
    cases (bits i).getLsbD t.val <;> cases (bits j).getLsbD t.val <;> decide
  refine ⟨i, j, fun e => ?_, hadd.symm.trans (congrArg decode h)⟩
  rw [e, BitVec.xor_self] at h
  exact ha (by rw [← h]; funext t; simp [decode])

private def columns {K : Type*} [Field K] (slope : Fin 51 ↪ K) :
    (Fin 51 × K) ⊕ Kˣ → 𝔽₂ 10 × K × K
  | .inl (i, t) => (seed i, t, slope i * t)
  | .inr t => (0, 0, t.val)

private lemma columns_cover {K : Type*} [Field K] (slope : Fin 51 ↪ K) (s : 𝔽₂ 10 × K × K) :
    ∃ i j, columns slope i + columns slope j = s := by
  obtain ⟨a, x, y⟩ := s
  have h0 : seed 0 = 0 := by decide
  by_cases ha : a = 0
  · subst a
    by_cases hz : y - slope 0 * x = 0
    · exact ⟨.inl (0, x), .inl (0, 0), by simp [columns, h0, sub_eq_zero.1 hz]⟩
    · exact ⟨.inl (0, x), .inr (Units.mk0 _ hz), by simp [columns, h0]⟩
  · obtain ⟨i, j, hij, hsum⟩ := seed_cover a ha
    let u := (y - slope j * x) / (slope i - slope j)
    refine ⟨.inl (i, u), .inl (j, x - u), Prod.ext hsum (Prod.ext (by change u + (x - u) = x; ring) ?_)⟩
    have hne : slope i - slope j ≠ 0 := sub_ne_zero.2 (slope.injective.ne hij)
    change slope i * u + slope j * (x - u) = y
    dsimp [u]; field_simp; ring

private lemma code_of_columns {n : ℕ} {S : Type*} [AddCommGroup S] [Module (ZMod 2) S]
    [Finite S] (col : Fin n → S) (hcol : ∀ s, ∃ i j, col i + col j = s) :
    ∃ V : Submodule (ZMod 2) (𝔽₂ n), IsCoveringSubspace n 2 V ∧
      Nat.card V = 2 ^ (n - Module.finrank (ZMod 2) S) := by
  classical
  let L : 𝔽₂ n →ₗ[ZMod 2] S :=
    { toFun := fun x => ∑ i, x i • col i
      map_add' := fun _ _ => by simp [add_smul, sum_add_distrib]
      map_smul' := fun _ _ => by simp [smul_sum, mul_smul] }
  let e (i : Fin n) : 𝔽₂ n := Pi.single i 1
  have hL (i : Fin n) : L (e i) = col i := by
    change ∑ j, (Pi.single i 1 : 𝔽₂ n) j • col j = col i
    rw [sum_eq_single i] <;> simp_all [Pi.single_eq_of_ne]
  have rep (s : S) : ∃ z ∈ hammingBall n 2, L z = s := by
    obtain ⟨i, j, hij⟩ := hcol s
    refine ⟨e i + e j, ?_, by rw [map_add, hL, hL, hij]⟩
    change (univ.filter fun k => (e i + e j) k ≠ 0).card ≤ 2
    calc _ ≤ ({i, j} : Finset _).card := card_le_card fun k hk => by
          by_contra h
          simp only [mem_insert, mem_singleton, not_or] at h
          exact (mem_filter.1 hk).2 (by simp [e, Pi.single_eq_of_ne, h.1, h.2])
      _ ≤ 2 := by simpa using card_insert_le i {j}
  refine ⟨L.ker, Set.eq_univ_of_forall fun x => ?_, ?_⟩
  · obtain ⟨z, hz, h⟩ := rep (L x)
    exact ⟨x - z, LinearMap.mem_ker.2 (by rw [map_sub, h, sub_self]), z, hz, sub_add_cancel x z⟩
  · have hdim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun s => let ⟨z, _, h⟩ := rep s; ⟨z, h⟩, finrank_top,
      Module.finrank_fin_fun] at hdim
    have := Fintype.ofFinite L.ker
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      show Module.finrank (ZMod 2) L.ker = n - Module.finrank (ZMod 2) S by omega]

private lemma ball_bound (n : ℕ) : Nat.card (hammingBall n 2) ≤ 1 + n + n.choose 2 := by
  classical
  let U := (univ : Finset (Fin n))
  let S := (U.powersetCard 0 ∪ U.powersetCard 1) ∪ U.powersetCard 2
  let F (x : hammingBall n 2) : ↥S := ⟨U.filter fun i => x.1 i ≠ 0, by
    have h : (U.filter fun i => x.1 i ≠ 0).card ≤ 2 := x.2
    have hc : (U.filter fun i => x.1 i ≠ 0).card = 0 ∨
      (U.filter fun i => x.1 i ≠ 0).card = 1 ∨ (U.filter fun i => x.1 i ≠ 0).card = 2 := by omega
    simpa [S, U, mem_powersetCard, or_assoc] using hc⟩
  have hinj : Function.Injective F := fun x y h => Subtype.ext <| funext fun i => by
    have hm : x.1 i ≠ 0 ↔ y.1 i ≠ 0 := by
      simpa [F, U] using congrArg (i ∈ ·.1) h
    exact (by decide : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b) _ _ hm
  calc Nat.card (hammingBall n 2) ≤ S.card := by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective F hinj
    _ ≤ ((U.powersetCard 0).card + (U.powersetCard 1).card) + (U.powersetCard 2).card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ = _ := by simp [U, card_powersetCard]

end OMA.G40

open OMA.G40 in
theorem OMA.solution : type_of% @Green40.green_40.upper_bound_f_two := by
  classical
  unfold Green40.f
  refine liminf_le_of_frequently_le' (frequently_atTop.2 fun b => ?_)
  let k := b + 10
  let t := 2 ^ k
  let n := 26 * t - 1
  let r := 2 * (k + 4)
  have ht : k < t := Nat.lt_two_pow_self
  have hbn : b ≤ n := by dsimp [n, k] at ht ⊢; omega
  let K := GaloisField 2 (k - 1)
  have := Fintype.ofFinite K
  have hp : k - 1 ≠ 0 := by omega
  have hK : Fintype.card K = 2 ^ (k - 1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 _ hp
  have hpow : t = 2 ^ (k - 1) * 2 := by
    dsimp [t]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hlarge : 51 ≤ Fintype.card K := by
    rw [hK]; exact (by decide : 51 ≤ 2 ^ 9).trans (Nat.pow_le_pow_right (by decide) (by omega))
  let slope : Fin 51 ↪ K := (Fin.castLEEmb hlarge).trans (Fintype.equivFin K).symm.toEmbedding
  have hu : Fintype.card Kˣ = 2 ^ (k - 1) - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, hK]
  have hc : Fintype.card (Fin n) = Fintype.card ((Fin 51 × K) ⊕ Kˣ) := by
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, hu, hK, n]
    have : 0 < 2 ^ (k - 1) := pow_pos (by decide) _; omega
  let f := Fintype.equivOfCardEq hc
  obtain ⟨V, hV, hcV⟩ := code_of_columns (fun i => columns slope (f i)) fun s =>
    let ⟨u, v, huv⟩ := columns_cover slope s; ⟨f.symm u, f.symm v, by simpa using huv⟩
  have hdim : Module.finrank (ZMod 2) K = k - 1 := GaloisField.finrank 2 hp
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, hdim] at hcV
  have hcard : Nat.card V = 2 ^ (n - r) := by convert hcV using 2; dsimp [r]; omega
  refine ⟨n, hbn, (iInf₂_le V hV).trans ?_⟩
  rw [hcard]
  have hball := ball_bound n
  have hch : 2 * n.choose 2 ≤ n * n := by
    rw [Nat.choose_two_right]; have := Nat.mul_le_mul_left n (Nat.sub_le n 1); omega
  have hs : 2 * Nat.card (hammingBall n 2) ≤ (26 * t) ^ 2 + 1 := by
    have : n + 1 = 26 * t := by dsimp [n]; omega
    nlinarith
  have h2r : (2 : ℕ) ^ r = t ^ 2 * 256 := by
    dsimp [r, t]; rw [Nat.mul_comm 2 _, pow_mul, pow_add]; ring
  have hb : 5 * Nat.card (hammingBall n 2) ≤ 7 * 2 ^ r := by
    rw [h2r]; have : 0 < t := by dsimp [t]; positivity
    nlinarith [show 0 < t ^ 2 by positivity]
  have hnat : 5 * (2 ^ (n - r) * Nat.card (hammingBall n 2)) ≤ 7 * 2 ^ n := by
    have hsp : (2 : ℕ) ^ n = 2 ^ (n - r) * 2 ^ r := by
      rw [← pow_add, Nat.sub_add_cancel (by dsimp [n, r]; omega)]
    calc _ = 2 ^ (n - r) * (5 * Nat.card (hammingBall n 2)) := by ring
      _ ≤ 2 ^ (n - r) * (7 * 2 ^ r) := Nat.mul_le_mul_left _ hb
      _ = _ := by rw [hsp]; ring
  have hr : (5 : ℝ) * ((2 ^ (n - r) * Nat.card (hammingBall n 2) : ℕ) : ℝ) ≤ 7 * ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hd : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hle : (((2 ^ (n - r) * Nat.card (hammingBall n 2) : ℕ) : ℝ≥0∞)) / (((2 ^ n : ℕ) : ℝ≥0∞)) ≤ 1.4238 := by
    refine (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity))
      (show ((1.4238 : ℝ≥0) : ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top)).1 ?_
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_le_iff₀ hd]
    change _ ≤ (1.4238 : ℝ) * _; linarith
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hle
