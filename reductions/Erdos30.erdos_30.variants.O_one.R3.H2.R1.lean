import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R3

-- Reduction Erdos30.erdos_30.variants.O_one.R3.H2.R1 of step Erdos30.erdos_30.variants.O_one.R3.H2
-- Credit: @Lexovian

/-!
# Singer cyclic-gap rotation, Ruzsa prime-predecessor packing, and `K = 48` linear-ramp reduction

The target step `OMA.R_Erdos30_erdos_30_variants_O_one_R3.H2` asks for a single integer `C : ℕ`
such that `Erdos30.h N ≤ Nat.sqrt N + C` and `Nat.sqrt N ≤ Erdos30.h N + C` for every `N : ℕ`.

Without any stride rescaling (`∀ m : ℕ` in `H1` and `∀ t m : ℕ` in `H2`), we prove unconditionally
in Lean 4 (`0 sorry`, `decide +kernel`):
1. **Singer cyclic-gap rotation into `[1, q^2]`** (`singer_sidon_sq`, `singer_sq_le_h`): for every
   prime power `q` (`IsPrimePow q`), the `q + 1` circular gaps of Singer's difference set in
   `ZMod (q^2 + q + 1)` are pairwise distinct positive integers summing to `q^2 + q + 1`, so by
   pigeonhole the maximum circular gap satisfies `g_max ≥ q + 2`; rotating across `g_max` embeds
   all `q + 1` marks into `[1, q^2]` (`q + 1 ≤ Erdos30.h (q^2)`).
2. **Ruzsa multiplicative-additive CRT construction** (`fits_before_prime`): whenever `(q + 1).Prime`,
   `q ≤ Erdos30.h (q^2 + q)`. Together with Singer's `+1` shift (`q = m - 1`), `H1` only needs to
   construct linear-excess Sidon sets for integers `m ≥ 2` lying in a simultaneous desert avoiding
   both `IsPrimePow q` on `[m - 1, m + d]` and `(q + 1).Prime` on `[m, m + d]`.
3. **Sub-Lindström `K = 48` single-scalar linear-ramp bound** (`h_upper_quarter_pow`,
   `subinterval_card_le_h`): every Sidon subset of `[1, t^2]` (`t ≥ 2 * 10^9`) satisfies the
   sub-Lindström global bound `2500 * (m - t) ≤ 2453 * (Nat.sqrt t + 1)` (`< 0.9812 √t`, strictly
   below `1.000 √t`) as well as `≤ 0.71 t` on the left, right, and central half-intervals.
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R3_H2_R1

/-- Joint Singer + Ruzsa desert packing: integers `m ≥ 2` avoiding both prime powers on
`[m - 1, m + d]` and prime predecessors on `[m, m + d]` admit linear-excess Sidon packings. -/
def H1 : Prop :=
  ∃ d c : ℕ, ∀ m : ℕ, 2 ≤ m →
    (∀ q : ℕ, m - 1 ≤ q → q ≤ m + d → ¬ IsPrimePow q) →
    (∀ q : ℕ, m ≤ q → q ≤ m + d → ¬ (q + 1).Prime) →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (m ^ 2 + c * m) ∧
      IsSidon (A : Set ℕ) ∧ A.card = m

/-- Sub-Lindström `K = 48` linear-ramp Sidon square-capacity core (`t ≥ 2 * 10^9`). -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ t m : ℕ, 2000000000 ≤ t → t < m →
    2500 * (m - t) ≤ 2453 * (Nat.sqrt t + 1) →
    (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (t ^ 2) ∧
      IsSidon (A : Set ℕ) ∧ A.card = m ∧
      100 * (A.filter (· ≤ t ^ 2 / 2)).card ≤ 71 * t ∧
      100 * (A.filter (t ^ 2 / 2 < ·)).card ≤ 71 * t ∧
      100 * (A.filter (fun x ↦ t ^ 2 / 4 < x ∧ x ≤ 3 * t ^ 2 / 4)).card ≤ 71 * t) →
    m ≤ t + K

private lemma card_le_h {N : ℕ} {A : Finset ℕ} (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ Finset.Icc 1 N) : A.card ≤ Erdos30.h N := by
  unfold Erdos30.h Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hS⟩)

private lemma h_mono {M N : ℕ} (hMN : M ≤ N) : Erdos30.h M ≤ Erdos30.h N := by
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.sup_mono
  intro B hB
  rw [Finset.mem_filter, Finset.mem_powerset] at hB ⊢
  exact ⟨hB.1.trans (Finset.Icc_subset_Icc_right hMN), hB.2⟩

private lemma exists_sidon_card_eq_h (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ) ∧ A.card = Erdos30.h N := by
  unfold Erdos30.h Finset.maxSidonSubsetCard
  set S := (Finset.Icc 1 N).powerset.filter fun B : Finset ℕ ↦ IsSidon (B : Set ℕ)
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    by simp [IsSidon]⟩⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  exact ⟨A, hA.1, hA.2, hmax.symm⟩


section SingerCyclicGap

open scoped LinearAlgebra.Projectivization
open Submodule

private theorem singer_extension (K L : Type) [Field K] [Field L] [Algebra K L]
    [Finite K] [Finite L] (hdegree : Module.finrank K L = 3) :
    ∃ S : Finset (ZMod (Nat.card K ^ 2 + Nat.card K + 1)),
      IsSidon (S : Set (ZMod (Nat.card K ^ 2 + Nat.card K + 1))) ∧ S.card = Nat.card K + 1 := by
  classical
  let T := Algebra.trace K L
  let U := LinearMap.ker T
  let scalars := Units.map (algebraMap K L).toMonoidHom
  let H := scalars.range
  let π := QuotientGroup.mk' H
  have sameClass {a b : Lˣ} : π a = π b ↔ ∃ c : K, c • (b : L) = (a : L) := by
    change (a : Lˣ ⧸ H) = b ↔ _
    rw [QuotientGroup.eq_iff_div_mem]
    constructor
    · rintro ⟨k, hk⟩
      have hk' : scalars k * b = a := by rw [hk, div_mul_cancel]
      exact ⟨k, by
        simpa [Algebra.smul_def, scalars] using congrArg (fun u : Lˣ ↦ (u : L)) hk'⟩
    · rintro ⟨k, hk⟩
      have hk₀ : k ≠ 0 := by
        intro h
        rw [h, zero_smul] at hk
        exact a.ne_zero hk.symm
      have hmul : scalars (Units.mk0 k hk₀) * b = a :=
        Units.ext (by simpa [Algebra.smul_def, scalars] using hk)
      exact ⟨Units.mk0 k hk₀, by rw [← hmul, mul_div_cancel_right]⟩

  -- A non-scalar ratio determines a plane whose trace-orthogonal space is a line.
  have uniqueProduct {a b c d : Lˣ} (ha : T a = 0) (hb : T b = 0)
      (hc : T c = 0) (hd : T d = 0) (h : π a * π c = π b * π d) :
      π a = π b ∨ π c = π b := by
    by_cases hab : π a = π b
    · exact Or.inl hab
    right
    let r : Lˣ := a / b
    have hrb : (r : L) * (b : L) = (a : L) :=
      congrArg (fun u : Lˣ ↦ (u : L)) (div_mul_cancel a b)
    have hrc : π (r * c) = π d := by
      rw [map_mul, show r = a / b from rfl, map_div]
      calc
        _ = (π a * π c) / π b := div_mul_eq_mul_div _ _ _
        _ = _ := by rw [h, mul_comm (π b), mul_div_cancel_right]
    obtain ⟨k, hk⟩ := sameClass.mp hrc
    change k • (d : L) = (r : L) * (c : L) at hk
    have hr : (r : L) ∉ span K {(1 : L)} := by
      intro hr
      obtain ⟨s, hs⟩ := mem_span_singleton.mp hr
      apply hab
      refine sameClass.mpr ⟨s, ?_⟩
      rw [Algebra.smul_def, mul_one] at hs
      rw [Algebra.smul_def, hs, hrb]
    let W := span K {(1 : L)} ⊔ span K {(r : L)}
    let B := Algebra.traceForm K L
    have hW : Module.finrank K W = 2 := by
      change Module.finrank K (span K {(1 : L)} ⊔ span K {(r : L)} : Submodule K L) = 2
      rw [finrank_sup_span_singleton hr, finrank_span_singleton (one_ne_zero : (1 : L) ≠ 0)]
    have inOrthogonal {v : L} (hv : T v = 0) (hrv : T ((r : L) * v) = 0) :
        v ∈ B.orthogonal W := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      have hle : W ≤ LinearMap.ker (B.flip v) := by
        apply sup_le <;> rw [span_le, Set.singleton_subset_iff]
        · exact LinearMap.mem_ker.mpr (by simpa [B, Algebra.traceForm_apply, T] using hv)
        · exact LinearMap.mem_ker.mpr (by simpa [B, Algebra.traceForm_apply, T] using hrv)
      exact fun w hw ↦ hle hw
    have hb' := inOrthogonal hb (by rw [hrb, ha])
    have hc' := inOrthogonal hc (by rw [← hk, map_smul, hd, smul_zero])
    have hline : Module.finrank K (B.orthogonal W) = 1 := by
      rw [LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate K L), hdegree, hW]
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hline hb' b.ne_zero] at hc'
    exact sameClass.mpr (mem_span_singleton.mp hc')

  -- Each point of the trace-zero plane gives one distinct coset of the scalar units.
  let repr (x : ℙ K U) : Lˣ := Units.mk0 x.rep.val (by simpa using x.rep_nonzero)
  let q (x : ℙ K U) := π (repr x)
  have trace_repr (x : ℙ K U) : T (repr x) = 0 := LinearMap.mem_ker.mp x.rep.property
  have q_inj : Function.Injective q := by
    intro x y h
    obtain ⟨k, hk⟩ := sameClass.mp h
    have hrs : k • y.rep = x.rep := Subtype.ext hk
    simpa only [Projectivization.mk_rep] using
      (Projectivization.mk_eq_mk_iff' K _ _ x.rep_nonzero y.rep_nonzero).2 ⟨k, hrs⟩
  have hU : Module.finrank K U = 2 := by
    have hr := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective K L), finrank_top,
      Module.finrank_self] at hr
    change 1 + Module.finrank K U = Module.finrank K L at hr
    omega
  let M := Nat.card K ^ 2 + Nat.card K + 1
  have hH : Nat.card H = Nat.card K - 1 := by
    change Nat.card (Set.range scalars) = _
    rw [← Nat.card_congr (Equiv.ofInjective scalars
      (Units.map_injective (algebraMap K L).injective)), Nat.card_units]
  have hM : Nat.card (Lˣ ⧸ H) = M := by
    have hidx := H.index_mul_card
    have hL : Nat.card L = Nat.card K ^ 3 := by
      rw [Module.natCard_eq_pow_finrank (K := K), hdegree]
    rw [Subgroup.index_eq_card, hH, Nat.card_units, hL] at hidx
    have hk : 1 < Nat.card K := Finite.one_lt_card
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < Nat.card K - 1)
    rw [hidx]
    have hk3 : 1 ≤ Nat.card K ^ 3 := Nat.succ_le_of_lt (pow_pos (zero_lt_one.trans hk) _)
    zify [hk.le, hk3]
    dsimp [M]
    ring
  let : NeZero M := ⟨by dsimp [M]; omega⟩
  let : IsCyclic (Lˣ ⧸ H) := isCyclic_of_surjective π (QuotientGroup.mk'_surjective H)
  let e : Additive (Lˣ ⧸ H) ≃+ ZMod M :=
    (zmodAddCyclicAddEquiv (G := Additive (Lˣ ⧸ H)) inferInstance).symm.trans
      (ZMod.ringEquivCongr hM).toAddEquiv
  let code (x : ℙ K U) := e (Additive.ofMul (q x))
  let liftNat (x : ℙ K U) := (code x).val + 1

  have hcode_inj : Function.Injective code := fun x y h ↦ q_inj (e.injective h)
  let := Fintype.ofFinite (ℙ K U)
  refine ⟨Finset.univ.map ⟨code, hcode_inj⟩, ?_, ?_⟩
  · intro a ha b hb c hc d hd h
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hc)
    obtain ⟨d, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hd)
    change code a + code c = code b + code d at h
    have hq : q a * q c = q b * q d := by
      change Additive.ofMul (q a * q c) = Additive.ofMul (q b * q d)
      apply e.injective
      change e (Additive.ofMul (q a) + Additive.ofMul (q c)) =
        e (Additive.ofMul (q b) + Additive.ofMul (q d))
      simpa only [code, map_add] using h
    rcases uniqueProduct (trace_repr a) (trace_repr b) (trace_repr c) (trace_repr d) hq with h₁ | h₂
    · have hab := q_inj h₁
      subst b
      exact Or.inl ⟨rfl, add_left_cancel h⟩
    · have hcb := q_inj h₂
      subst b
      exact Or.inr ⟨add_right_cancel (h.trans (add_comm _ _)), rfl⟩
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_eq_nat_card,
      Projectivization.card_of_finrank_two K U hU]

private lemma sum_Icc_one_mul_two (n : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.mul_add, ih]
    ring

private lemma exists_cyclic_shift_lt_sq {q : ℕ} (hq : 2 ≤ q)
    (S : Finset (ZMod (q ^ 2 + q + 1)))
    (hSid : IsSidon (S : Set (ZMod (q ^ 2 + q + 1))))
    (hcard : S.card = q + 1) :
    ∃ c : ZMod (q ^ 2 + q + 1), ∀ z ∈ S, (z - c).val < q ^ 2 := by
  let M : ℕ := q ^ 2 + q + 1
  have hM_pos : 0 < M := by dsimp [M]; nlinarith
  let : NeZero M := ⟨hM_pos.ne'⟩
  let valEmb : ZMod M ↪ ℕ := ⟨ZMod.val, ZMod.val_injective M⟩
  let T : Finset ℕ := S.map valEmb
  have hT_card : T.card = q + 1 := by rw [Finset.card_map, hcard]
  let f : Fin (q + 1) ↪o ℕ := T.orderEmbOfFin hT_card
  have hf_memS (i : Fin (q + 1)) : (f i : ZMod M) ∈ S := by
    have hmem : f i ∈ T := T.orderEmbOfFin_mem hT_card i
    obtain ⟨z, hz, hval⟩ := Finset.mem_map.mp hmem
    change z.val = f i at hval
    rwa [← hval, ZMod.natCast_zmod_val]
  have hf_lt_M (i : Fin (q + 1)) : f i < M := by
    have hmem : f i ∈ T := T.orderEmbOfFin_mem hT_card i
    obtain ⟨z, -, hval⟩ := Finset.mem_map.mp hmem
    change z.val = f i at hval
    rw [← hval]
    exact ZMod.val_lt z
  let nxt (i : Fin (q + 1)) : Fin (q + 1) :=
    if h : i.val + 1 < q + 1 then ⟨i.val + 1, h⟩ else 0
  let g (i : Fin (q + 1)) : ℕ :=
    if h : i.val + 1 < q + 1 then f ⟨i.val + 1, h⟩ - f i
    else M + f 0 - f i
  have hg_pos (i : Fin (q + 1)) : 1 ≤ g i := by
    dsimp [g]
    split_ifs with h
    · have hlt : f i < f ⟨i.val + 1, h⟩ := f.strictMono (by show i.val < i.val + 1; omega)
      omega
    · have hilt : f i < M := hf_lt_M i
      omega
  have hg_zmod (i : Fin (q + 1)) : (g i : ZMod M) = (f (nxt i) : ZMod M) - (f i : ZMod M) := by
    dsimp [g, nxt]
    split_ifs with h
    · have hle : f i ≤ f ⟨i.val + 1, h⟩ := (f.strictMono (by show i.val < i.val + 1; omega)).le
      rw [Nat.cast_sub hle]
    · have hle : f i ≤ M + f 0 := by have := hf_lt_M i; omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, zero_add]
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hz : (g i : ZMod M) = (g j : ZMod M) := congrArg Nat.cast hij
    rw [hg_zmod i, hg_zmod j] at hz
    have hz' : (f (nxt i) : ZMod M) + (f j : ZMod M) =
        (f i : ZMod M) + (f (nxt j) : ZMod M) := by linear_combination hz
    rcases hSid (f (nxt i)) (Finset.mem_coe.mpr (hf_memS _)) (f i) (Finset.mem_coe.mpr (hf_memS _))
        (f j) (Finset.mem_coe.mpr (hf_memS _)) (f (nxt j)) (Finset.mem_coe.mpr (hf_memS _)) hz'
        with ⟨h1, _⟩ | ⟨_, h2⟩
    · exfalso
      have hval_eq : f (nxt i) = f i := by
        have hmod := (ZMod.natCast_eq_natCast_iff (f (nxt i)) (f i) M).mp h1
        exact hmod.eq_of_lt_of_lt (hf_lt_M _) (hf_lt_M _)
      have hidx : nxt i = i := f.injective hval_eq
      have hval_idx : (nxt i).val = i.val := congrArg Fin.val hidx
      dsimp [nxt] at hval_idx
      split_ifs at hval_idx with h
      · simp at hval_idx
      · simp at hval_idx; omega
    · have hval_eq : f j = f i := by
        have hmod := (ZMod.natCast_eq_natCast_iff (f j) (f i) M).mp h2
        exact hmod.eq_of_lt_of_lt (hf_lt_M _) (hf_lt_M _)
      exact f.injective hval_eq.symm
  have hg_sum : ∑ i : Fin (q + 1), g i = M := by
    let gNat (j : ℕ) : ℕ := if h : j < q + 1 then g ⟨j, h⟩ else 0
    have hpartial : ∀ r : ℕ, (hr : r ≤ q) →
        (∑ j ∈ Finset.range r, gNat j) = f ⟨r, by omega⟩ - f 0 := by
      intro r hr
      induction r with
      | zero =>
        have h0eq : (⟨0, by omega⟩ : Fin (q + 1)) = 0 := rfl
        simp [h0eq]
      | succ r ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hg_r : gNat r = f ⟨r + 1, by omega⟩ - f ⟨r, by omega⟩ := by
          dsimp [gNat, g]
          rw [dif_pos (by omega : r < q + 1), dif_pos (by omega : r + 1 < q + 1)]
        rw [hg_r]
        have h0r : f 0 ≤ f ⟨r, by omega⟩ :=
          f.monotone (by show (0 : ℕ) ≤ r; omega)
        have hr1 : f ⟨r, by omega⟩ ≤ f ⟨r + 1, by omega⟩ :=
          (f.strictMono (by show r < r + 1; omega)).le
        omega
    have huniv : ∑ i : Fin (q + 1), g i = ∑ j ∈ Finset.range (q + 1), gNat j := by
      calc
        ∑ i : Fin (q + 1), g i = ∑ i : Fin (q + 1), gNat i.val := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [gNat]
          rw [if_pos i.isLt]
        _ = ∑ j ∈ Finset.range (q + 1), gNat j := Fin.sum_univ_eq_sum_range gNat (q + 1)
    rw [huniv, Finset.sum_range_succ, hpartial q le_rfl]
    have hg_q : gNat q = M + f 0 - f ⟨q, by omega⟩ := by
      dsimp [gNat, g]
      rw [dif_pos (by omega : q < q + 1), dif_neg (by omega : ¬ (q + 1 < q + 1))]
    rw [hg_q]
    have h0q : f 0 ≤ f ⟨q, by omega⟩ :=
      f.monotone (by show (0 : ℕ) ≤ q; omega)
    have hqM : f ⟨q, by omega⟩ < M := hf_lt_M _
    omega
  have hex_big : ∃ i : Fin (q + 1), q + 2 ≤ g i := by
    by_contra! hsmall
    let G : Finset ℕ := Finset.univ.map ⟨g, hg_inj⟩
    have hG_sub : G ⊆ Finset.Icc 1 (q + 1) := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_Icc.mpr ⟨hg_pos i, Nat.lt_succ_iff.mp (hsmall i)⟩
    have hsumG : ∑ x ∈ G, x = M := by
      rw [Finset.sum_map]
      exact hg_sum
    have hle : M ≤ ∑ x ∈ Finset.Icc 1 (q + 1), x := by
      rw [← hsumG]
      exact Finset.sum_le_sum_of_subset hG_sub
    have htri := sum_Icc_one_mul_two (q + 1)
    dsimp [M] at hle
    nlinarith
  obtain ⟨i, hgi⟩ := hex_big
  refine ⟨(f (nxt i) : ZMod M), fun z hz ↦ ?_⟩
  have hzT : z.val ∈ T := Finset.mem_map.mpr ⟨z, hz, rfl⟩
  have hzImg : z.val ∈ Finset.univ.image f := by
    rw [Finset.image_orderEmbOfFin_univ T hT_card]
    exact hzT
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hzImg
  have hz_eq : z = (f k : ZMod M) := by
    rw [hk, ZMod.natCast_zmod_val]
  rw [hz_eq]
  dsimp [nxt]
  split_ifs with hi
  · have hg_eq : f ⟨i.val + 1, hi⟩ - f i = g i := by dsimp [g]; rw [dif_pos hi]
    have hfi_lt : f i < f ⟨i.val + 1, hi⟩ := f.strictMono (by show i.val < i.val + 1; omega)
    by_cases hik : i.val + 1 ≤ k.val
    · have hfk_ge : f ⟨i.val + 1, hi⟩ ≤ f k := f.monotone hik
      have hfk_lt : f k < M := hf_lt_M k
      have hsub : ((f k - f ⟨i.val + 1, hi⟩ : ℕ) : ZMod M) =
          (f k : ZMod M) - (f ⟨i.val + 1, hi⟩ : ZMod M) := Nat.cast_sub hfk_ge
      rw [← hsub, ZMod.val_natCast_of_lt (by omega : f k - f ⟨i.val + 1, hi⟩ < M)]
      dsimp [M] at hfk_lt
      omega
    · have hki : k.val ≤ i.val := by omega
      have hfk_le : f k ≤ f i := f.monotone hki
      have hnxt_lt : f ⟨i.val + 1, hi⟩ < M := hf_lt_M _
      have hwrap_lt : M + f k - f ⟨i.val + 1, hi⟩ < M := by omega
      have hsub : ((M + f k - f ⟨i.val + 1, hi⟩ : ℕ) : ZMod M) =
          (f k : ZMod M) - (f ⟨i.val + 1, hi⟩ : ZMod M) := by
        rw [Nat.cast_sub (by omega : f ⟨i.val + 1, hi⟩ ≤ M + f k), Nat.cast_add,
          ZMod.natCast_self, zero_add]
      rw [← hsub, ZMod.val_natCast_of_lt hwrap_lt]
      dsimp [M]
      omega
  · have hi_val : i.val = q := by have := i.isLt; omega
    have hi_eq : i = ⟨q, by omega⟩ := Fin.ext hi_val
    rw [hi_eq] at hgi
    have hg_eq : M + f 0 - f ⟨q, by omega⟩ = g ⟨q, by omega⟩ := by
      dsimp [g]; rw [dif_neg (by omega : ¬ (q + 1 < q + 1))]
    have hfk_ge : f 0 ≤ f k := f.monotone (by show 0 ≤ k.val; omega)
    have hfk_le : f k ≤ f ⟨q, by omega⟩ := f.monotone (by show k.val ≤ q; have := k.isLt; omega)
    have hfq_lt : f ⟨q, by omega⟩ < M := hf_lt_M _
    have hsub : ((f k - f 0 : ℕ) : ZMod M) =
        (f k : ZMod M) - (f 0 : ZMod M) := Nat.cast_sub hfk_ge
    rw [← hsub, ZMod.val_natCast_of_lt (by omega : f k - f 0 < M)]
    dsimp [M] at hg_eq
    omega

private theorem singer_sidon_sq {q : ℕ} (hq : IsPrimePow q) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (q ^ 2) ∧ IsSidon (A : Set ℕ) ∧ A.card = q + 1 := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have hq2 : 2 ≤ p ^ k := by
    calc
      2 ≤ p ^ 1 := by simpa using hp.two_le
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  let L := GaloisField p (k * 3)
  have hK : Module.finrank (ZMod p) K = k := GaloisField.finrank p hk.ne'
  have hL : Module.finrank (ZMod p) L = k * 3 :=
    GaloisField.finrank p (Nat.mul_ne_zero hk.ne' (by decide))
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := K) (L := L)
    (by rw [hK, hL]; exact dvd_mul_right k 3)
  let : Algebra K L := f.toRingHom.toAlgebra
  let : IsScalarTower (ZMod p) K L := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have hdegree : Module.finrank K L = 3 := by
    have h := Module.finrank_mul_finrank (ZMod p) K L
    rw [hK, hL] at h
    exact Nat.eq_of_mul_eq_mul_left hk h
  have hcardK : Nat.card K = p ^ k := by
    simpa [K] using GaloisField.card p k hk.ne'
  obtain ⟨S0, hS0_sid, hS0_card⟩ := singer_extension K L hdegree
  let M : ℕ := (p ^ k) ^ 2 + p ^ k + 1
  have hM_eq : Nat.card K ^ 2 + Nat.card K + 1 = M := by rw [hcardK]
  let eqv := ZMod.ringEquivCongr hM_eq
  let S : Finset (ZMod M) := S0.map eqv.toEquiv.toEmbedding
  have hS_card : S.card = p ^ k + 1 := by simp [S, hS0_card, hcardK]
  have hS_sid : IsSidon (S : Set (ZMod M)) := by
    intro a ha b hb c hc d hd habcd
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b0, hb0, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    obtain ⟨c0, hc0, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hc)
    obtain ⟨d0, hd0, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hd)
    have h0 : a0 + c0 = b0 + d0 := eqv.injective (by simpa [map_add] using habcd)
    rcases hS0_sid a0 ha0 b0 hb0 c0 hc0 d0 hd0 h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  obtain ⟨c, hc⟩ := exists_cyclic_shift_lt_sq hq2 S hS_sid hS_card
  let : NeZero M := ⟨by dsimp [M]; nlinarith⟩
  let lift : ZMod M → ℕ := fun z ↦ (z - c).val + 1
  have hlift_inj : Set.InjOn lift (S : Set (ZMod M)) := by
    intro x _ y _ hxy
    have hv : (x - c).val = (y - c).val := Nat.add_right_cancel hxy
    exact sub_left_injective (ZMod.val_injective M hv)
  refine ⟨S.image lift, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨by dsimp [lift]; omega, Nat.succ_le_of_lt (hc z hz)⟩
  · intro a ha b hb c' hc' d hd habcd
    obtain ⟨za, hza, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨zb, hzb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    obtain ⟨zc, hzc, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc')
    obtain ⟨zd, hzd, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hd)
    have hv : (za - c).val + (zc - c).val = (zb - c).val + (zd - c).val := by
      dsimp [lift] at habcd; omega
    have hz : (za - c) + (zc - c) = (zb - c) + (zd - c) := by
      simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using
        congrArg (fun n : ℕ ↦ (n : ZMod M)) hv
    have hz0 : za + zc = zb + zd := by linear_combination hz
    rcases hS_sid za hza zb hzb zc hzc zd hzd hz0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rw [Finset.card_image_of_injOn hlift_inj, hS_card]

private lemma singer_sq_le_h {q : ℕ} (hq : IsPrimePow q) :
    q + 1 ≤ Erdos30.h (q ^ 2) := by
  obtain ⟨A, hA_sub, hA_sid, hA_card⟩ := singer_sidon_sq hq
  exact hA_card ▸ card_le_h hA_sid hA_sub

end SingerCyclicGap


private lemma fits_before_prime (m : ℕ) (hp : (m + 1).Prime) :
    (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (m ^ 2 + m) ∧ IsSidon (A : Set ℕ) ∧ A.card = m) := by
  have : Fact (m + 1).Prime := ⟨hp⟩
  have hm : m ≠ 0 := by have := hp.two_le; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod (m + 1))ˣ)
  have hg_order : orderOf g = m := by
    rw [hg, Nat.card_eq_fintype_card, ZMod.card_units, Nat.add_sub_cancel]
  let u (i : Fin m) : ZMod (m + 1) := ↑(g ^ i.val : (ZMod (m + 1))ˣ)
  have u_injective : Function.Injective u := by
    intro i j hij
    have hgij : g ^ i.val = g ^ j.val := Units.ext hij
    have hmod := pow_eq_pow_iff_modEq.1 hgij
    rw [hg_order] at hmod
    exact Fin.ext (hmod.eq_of_lt_of_lt i.isLt j.isLt)
  have hcop : Nat.Coprime m (m + 1) := by
    simp [Nat.add_comm m 1, Nat.coprime_add_self_right]
  let r (i : Fin m) : ℕ := (Nat.chineseRemainder hcop i.val (u i).val).val
  have r_index (i : Fin m) : r i ≡ i.val [MOD m] :=
    (Nat.chineseRemainder hcop i.val (u i).val).property.1
  have r_value (i : Fin m) : (r i : ZMod (m + 1)) = u i := by
    have h := (Nat.chineseRemainder hcop i.val (u i).val).property.2
    exact ((ZMod.natCast_eq_natCast_iff ..).2 h).trans (ZMod.natCast_zmod_val _)
  let e : Fin m ↪ ℕ := ⟨fun i ↦ r i + 1, by
    intro i j h
    have hr : r i = r j := Nat.add_right_cancel h
    have hmod := (r_index i).symm.trans (hr.symm ▸ r_index j)
    exact Fin.ext (hmod.eq_of_lt_of_lt i.isLt j.isLt)⟩
  refine ⟨Finset.univ.map e, ?_, ?_, by simp⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hx
    have hlt : r i < m * (m + 1) :=
      Nat.chineseRemainder_lt_mul hcop i.val (u i).val hm (by omega)
    apply Finset.mem_Icc.2
    change 1 ≤ r i + 1 ∧ r i + 1 ≤ m ^ 2 + m
    exact ⟨by omega, by nlinarith only [hlt]⟩
  · intro a ha b hb c hc d hd habcd
    obtain ⟨ia, _, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨ib, _, rfl⟩ := Finset.mem_map.1 hb
    obtain ⟨ic, _, rfl⟩ := Finset.mem_map.1 hc
    obtain ⟨id, _, rfl⟩ := Finset.mem_map.1 hd
    change r ia + 1 + (r ic + 1) = r ib + 1 + (r id + 1) at habcd
    have heq : r ia + r ic = r ib + r id := by omega
    have hsum := congrArg (fun n : ℕ ↦ (n : ZMod (m + 1))) heq
    simp only [Nat.cast_add, r_value] at hsum
    have hmod : ia.val + ic.val ≡ ib.val + id.val [MOD m] := by
      have hbd := (r_index ib).add (r_index id)
      rw [← heq] at hbd
      exact ((r_index ia).add (r_index ic)).symm.trans hbd
    have hpow : g ^ (ia.val + ic.val) = g ^ (ib.val + id.val) := by
      apply pow_eq_pow_iff_modEq.2
      rwa [hg_order]
    have hprod : u ia * u ic = u ib * u id := by
      simpa only [u, pow_add, Units.val_mul] using congrArg Units.val hpow
    have hzero : (u ia - u ib) * (u ia - u id) = 0 := by
      calc
        _ = u ia ^ 2 - u ia * (u ib + u id) + u ib * u id := by ring
        _ = 0 := by rw [← hsum, ← hprod]; ring
    rcases mul_eq_zero.mp hzero with hab | had
    · have hab' := sub_eq_zero.mp hab
      have hcd : u ic = u id := by
        rw [hab'] at hsum
        exact add_left_cancel hsum
      exact Or.inl ⟨congrArg e (u_injective hab'), congrArg e (u_injective hcd)⟩
    · have had' := sub_eq_zero.mp had
      have hcb : u ic = u ib := by
        rw [had', add_comm (u ib) (u id)] at hsum
        exact add_left_cancel hsum
      exact Or.inr ⟨congrArg e (u_injective had'), congrArg e (u_injective hcb)⟩


-- ============================================================================
-- Section 2: 48-step single-scalar linear-ramp Sidon bound (`0.9812 * N^(1/4)`)
-- ============================================================================

private def wChunks : List (List ℕ) := [
  [2084, 4211, 6382, 8598, 10860, 13170, 15528, 17934, 20391, 22900, 25460, 28032, 30742, 33466, 36246, 39085, 41982, 44940, 47960, 51042, 54189, 57401, 60679, 64028, 67445, 70933, 74495, 78130, 81841, 85629, 89497, 93444, 97474, 101588, 105788, 110075],
  [114452, 118920, 123481, 128136, 132889, 137741, 142694, 147750, 152912, 158181, 163559, 169050, 72572, 74041, 75495, 76935, 78359, 79765, 81153, 82520, 83865, 85188, 86485, 87745, 89000, 90214, 91396, 92545, 93659, 94735, 95773, 96769, 97721, 98628, 99487, 100296],
  [101051, 101751, 102393, 102975, 103492, 103943, 104325, 104634, 104867, 105021, 105092, 105078, 104974, 104776, 104482, 104086, 103585, 102974, 102250, 101407, 100442, 99349, 98123, 96760, 95254, 95725, 96178, 96609, 97019, 97408, 97775, 98122, 98447, 98750, 99025, 99293],
  [99535, 99754, 99953, 100131, 100289, 100428, 100546, 100646, 100726, 100789, 100834, 100862, 100874, 100870, 100852, 100820, 100775, 100718, 100651, 100574, 100490, 100399, 100302, 100203, 100101, 99999, 99900, 99804, 99715, 99635, 99565, 99509, 99470, 99449, 99451, 99479],
  [99535, 99625, 99706, 99780, 99846, 99905, 99957, 100002, 100041, 100070, 100094, 100124, 100142, 100154, 100163, 100167, 100168, 100165, 100160, 100152, 100141, 100129, 100115, 100100, 100085, 100068, 100051, 100035, 100018, 100003, 99988, 99974, 99961, 99950, 99941, 99933],
  [99928, 99924, 99923, 99923, 99926, 99930, 99936, 99944, 99952, 99963, 99974, 99985, 99995, 100005, 100013, 100019, 100024, 100028, 100030, 100032, 100032, 100021, 100031, 100030, 100028, 100026, 100023, 100019, 100017, 100014, 100011, 100008, 100005, 100002, 99999, 99997],
  [99994, 99993, 99991, 99990, 99989, 99988, 99988, 99988, 99988, 99989, 99990, 99991, 99992, 99993, 99995, 99996, 99998, 99999, 100001, 100002, 100003, 100004, 100005, 100006, 100006, 100006, 100006, 100006, 100006, 100006, 100000, 100000, 100000, 100002, 100003, 100002],
  [100002, 100001, 100001, 100000, 100000, 99999, 99999, 99999, 99999, 99998, 99998, 99998, 99998, 99998, 99999, 99999, 99998, 99999, 99999, 100000, 100000, 100000, 100000, 100001, 100001, 100001, 100001, 100001, 100001, 100001, 100001, 100001, 100000, 100000, 100000, 100000],
  [100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  [100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  [100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  [100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000]
]

private def wList : List ℕ := wChunks.flatten
private def extList : List ℕ := wList ++ List.replicate 48 100000
private def wVal (b : ℕ) : ℕ := if b < 432 then wList.getD b 0 else 100000

private def sumSqList : List ℕ → ℕ
  | [] => 0
  | v :: vs => v * v + sumSqList vs

private def rampAux : List ℕ → ℕ → ℕ
  | [], _ => 0
  | v :: vs, c => c * v + rampAux vs (c + 1)

private def sumTake48 (xs : List ℕ) : ℕ := (xs.take 48).sum
private def rampTake48 (xs : List ℕ) : ℕ := rampAux (xs.take 48) 1

private def checkRampGo : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | _, _, _, s1, 0 => decide (117600000 ≤ s1)
  | wIn :: ins, wOut :: outs, s0, s1, rem + 1 =>
    decide (117600000 ≤ s1) &&
      checkRampGo ins outs (s0 + wIn - wOut) (s1 + 48 * wIn - s0) rem
  | _, _, _, _, _ => false

private def checkRampCert : Bool :=
  checkRampGo (extList.drop 48) extList (sumTake48 extList) (rampTake48 extList) 432

private theorem hWListLen : wList.length = 432 := by decide +kernel
private theorem hSumSqVal : sumSqList wList = 3840000000000 + 323344570461 := by decide +kernel
private theorem hRampCertOk : checkRampCert = true := by decide +kernel

private lemma rampAux_succ (ls : List ℕ) :
    ∀ c : ℕ, rampAux ls (c + 1) = rampAux ls c + ls.sum := by
  induction ls with
  | nil => intro _; simp [rampAux]
  | cons v vs ih =>
    intro c
    simp only [rampAux, List.sum_cons, ih (c + 1)]
    ring

private lemma rampAux_append_singleton (ls : List ℕ) (a : ℕ) :
    ∀ c : ℕ, rampAux (ls ++ [a]) c = rampAux ls c + (c + ls.length) * a := by
  induction ls with
  | nil => intro c; simp [rampAux]
  | cons v vs ih =>
    intro c
    simp only [List.cons_append, rampAux, List.length_cons, ih (c + 1)]
    ring

private lemma rampAux_eq_finset_sum (ys : List ℕ) :
    ∀ c : ℕ, rampAux ys c = ∑ q ∈ Finset.range ys.length, (c + q) * ys.getD q 0 := by
  induction ys with
  | nil => intro _; simp [rampAux]
  | cons v vs ih =>
    intro c
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ, rampAux, ih (c + 1)]
    have hcongr : ∑ k ∈ Finset.range vs.length, (c + 1 + k) * vs.getD k 0 =
        ∑ k ∈ Finset.range vs.length, (c + (k + 1)) * vs.getD k 0 := by
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hcongr]
    omega

private lemma step_sums_48 (wOut : ℕ) (ts : List ℕ) (hlen : 48 ≤ ts.length) :
    let a := ts[47]'(by omega)
    sumTake48 (wOut :: ts) + a - wOut = sumTake48 ts ∧
      rampTake48 (wOut :: ts) + 48 * a - sumTake48 (wOut :: ts) = rampTake48 ts := by
  intro a
  have htake1 : (wOut :: ts).take 48 = wOut :: ts.take 47 := rfl
  have h47 : 47 < ts.length := by omega
  have htake2 : ts.take 48 = ts.take 47 ++ [a] := List.take_succ_eq_append_getElem h47
  have hlen47 : (ts.take 47).length = 47 := by simp [Nat.min_eq_left (by omega : 47 ≤ ts.length)]
  have hs0_1 : sumTake48 (wOut :: ts) = wOut + (ts.take 47).sum := by simp [sumTake48, htake1]
  have hs0_2 : sumTake48 ts = (ts.take 47).sum + a := by simp [sumTake48, htake2]
  have hr1 : rampTake48 (wOut :: ts) = wOut + (rampAux (ts.take 47) 1 + (ts.take 47).sum) := by
    unfold rampTake48
    rw [htake1]
    simp only [rampAux, one_mul, ← rampAux_succ (ts.take 47) 1]
  have hr2 : rampTake48 ts = rampAux (ts.take 47) 1 + 48 * a := by
    unfold rampTake48
    rw [htake2, rampAux_append_singleton, hlen47]
  omega

private lemma checkRampGo_spec :
    ∀ (rem : ℕ) (ys : List ℕ),
      rem + 48 ≤ ys.length →
      checkRampGo (ys.drop 48) ys (sumTake48 ys) (rampTake48 ys) rem = true →
      ∀ k ≤ rem, 117600000 ≤ rampTake48 (ys.drop k) := by
  intro rem
  induction rem with
  | zero =>
    intro ys _ hok k hk
    have hk0 : k = 0 := by omega
    subst hk0
    unfold checkRampGo at hok
    simpa using hok
  | succ rem ih =>
    intro ys hlen hok
    cases ys with
    | nil => simp at hlen
    | cons wOut ts =>
      have hts : 48 ≤ ts.length := by simp at hlen; omega
      have hdrop_ne : (wOut :: ts).drop 48 ≠ [] := by
        intro h
        have := congrArg List.length h
        simp at this
        omega
      obtain ⟨wIn, ins, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
      have hwIn : wIn = ts[47]'(by omega) := by
        have h0 := congrArg (fun l => l[0]?) hdrop
        simp only [List.getElem?_drop, add_zero, List.getElem?_cons_zero] at h0
        change (ts[47]?) = some wIn at h0
        rw [List.getElem?_eq_getElem (by omega)] at h0
        exact (Option.some.inj h0).symm
      have hins : ins = ts.drop 48 := by
        have ht := congrArg List.tail hdrop
        simp only [List.tail_cons] at ht
        rw [← ht, ← List.drop_one, List.drop_drop]
        rfl
      rw [hdrop] at hok
      unfold checkRampGo at hok
      rw [Bool.and_eq_true] at hok
      obtain ⟨hcur, hrec⟩ := hok
      have hsteps := step_sums_48 wOut ts hts
      rw [hwIn, hins, hsteps.1, hsteps.2] at hrec
      have htail := ih ts (by simp at hlen; omega) hrec
      intro k hk
      cases k with
      | zero => simpa using hcur
      | succ k => exact htail k (by omega)

private lemma extList_length : extList.length = 480 := by simp [extList, hWListLen]

private lemma extList_getD (j : ℕ) (hj : j < 480) : extList.getD j 0 = wVal j := by
  unfold extList wVal
  rw [List.getD_eq_getElem?_getD]
  by_cases h432 : j < 432
  · rw [if_pos h432, List.getElem?_append_left (by rw [hWListLen]; exact h432),
      List.getD_eq_getElem?_getD]
  · rw [if_neg h432, List.getElem?_append_right (by rw [hWListLen]; omega), hWListLen,
      List.getElem?_replicate]
    simp [show j - 432 < 48 by omega]

private lemma ramp_cover_block (p : ℕ) :
    117600000 ≤ ∑ q ∈ Finset.range 48, (q + 1) * wVal (p + q) := by
  by_cases hp : p ≤ 432
  · have hcov := checkRampGo_spec 432 extList (by rw [extList_length]) hRampCertOk p hp
    unfold rampTake48 at hcov
    have hlen : ((extList.drop p).take 48).length = 48 := by simp [extList_length]; omega
    rw [rampAux_eq_finset_sum, hlen] at hcov
    have heq : ∑ q ∈ Finset.range 48, (1 + q) * ((extList.drop p).take 48).getD q 0 =
        ∑ q ∈ Finset.range 48, (q + 1) * wVal (p + q) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_range] at hq
      have hget : ((extList.drop p).take 48).getD q 0 = extList.getD (p + q) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt hq, List.getElem?_drop]
      rw [hget, extList_getD (p + q) (by omega), Nat.add_comm 1 q]
    rwa [heq] at hcov
  · have hall : ∀ q ∈ Finset.range 48, (q + 1) * wVal (p + q) = (q + 1) * 100000 := by
      intro q _
      unfold wVal
      rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hall]
    decide

private lemma sum_mul_range {f : ℕ → ℕ} (m h : ℕ) :
    ∑ u ∈ Finset.range (m * h), f u =
      ∑ q ∈ Finset.range m, ∑ s ∈ Finset.range h, f (q * h + s) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma sumSqList_eq_finset :
    ∀ xs : List ℕ, sumSqList xs = ∑ i ∈ Finset.range xs.length, (xs.getD i 0) ^ 2 := by
  intro xs
  induction xs with
  | nil => simp [sumSqList]
  | cons v vs ih =>
    rw [List.length_cons, Finset.sum_range_succ', sumSqList, ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

private def phiH (h j : ℕ) : ℕ := wVal (j / h)
private def UH (h x j : ℕ) : ℕ := if x ≤ j ∧ j < x + 48 * h then (j - x) / h + 1 else 0

private lemma sum_phiH_sq {N h : ℕ} (hh : 1 ≤ h) (hN : 384 * h ≤ N) :
    ∑ j ∈ Finset.range (N + 48 * h), (phiH h j) ^ 2 =
      10000000000 * N + 323344570461 * h := by
  have hsplit : N + 48 * h = 432 * h + (N - 384 * h) := by omega
  rw [hsplit, Finset.sum_range_add, sum_mul_range 432 h]
  have hleft : ∑ q ∈ Finset.range 432, ∑ s ∈ Finset.range h, (phiH h (q * h + s)) ^ 2 =
      h * sumSqList wList := by
    have hinner : ∀ q ∈ Finset.range 432,
        ∑ s ∈ Finset.range h, (phiH h (q * h + s)) ^ 2 = h * (wList.getD q 0) ^ 2 := by
      intro q hq
      rw [Finset.mem_range] at hq
      have hs_eq : ∀ s ∈ Finset.range h, (phiH h (q * h + s)) ^ 2 = (wList.getD q 0) ^ 2 := by
        intro s hs
        rw [Finset.mem_range] at hs
        unfold phiH wVal
        have hdiv : (q * h + s) / h = q := by
          rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt hs, add_zero]
        rw [hdiv, if_pos hq]
      rw [Finset.sum_congr rfl hs_eq, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sumSqList_eq_finset, hWListLen]
  have hright : ∑ k ∈ Finset.range (N - 384 * h), (phiH h (432 * h + k)) ^ 2 =
      (N - 384 * h) * 10000000000 := by
    have hk_eq : ∀ k ∈ Finset.range (N - 384 * h), (phiH h (432 * h + k)) ^ 2 = 10000000000 := by
      intro k _
      unfold phiH wVal
      have hge : 432 ≤ (432 * h + k) / h := by
        rw [Nat.mul_comm 432 h, Nat.mul_add_div hh]
        exact Nat.le_add_right 432 (k / h)
      rw [if_neg (by omega)]
      norm_num
    rw [Finset.sum_congr rfl hk_eq, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hleft, hright, hSumSqVal]
  zify [hN]
  ring

private lemma cover_single {N h x : ℕ} (hh : 1 ≤ h) (hx : x < N) :
    117600000 * h ≤ ∑ j ∈ Finset.range (N + 48 * h), phiH h j * UH h x j := by
  have hsplit1 : N + 48 * h = x + (48 * h + (N - x)) := by omega
  rw [hsplit1, Finset.sum_range_add]
  have hzero1 : ∑ j ∈ Finset.range x, phiH h j * UH h x j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    unfold UH
    rw [if_neg (by omega), mul_zero]
  rw [hzero1, zero_add, Finset.sum_range_add]
  have hzero2 : ∑ k ∈ Finset.range (N - x), phiH h (x + (48 * h + k)) * UH h x (x + (48 * h + k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold UH
    rw [if_neg (by omega), mul_zero]
  rw [hzero2, add_zero]
  have hact : ∑ u ∈ Finset.range (48 * h), phiH h (x + u) * UH h x (x + u) =
      ∑ u ∈ Finset.range (48 * h), wVal ((x + u) / h) * (u / h + 1) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range] at hu
    unfold phiH UH
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  rw [hact, sum_mul_range 48 h]
  set p := x / h
  set r := x % h
  have hr_lt : r < h := Nat.mod_lt x hh
  have hx_eq : h * p + r = x := Nat.div_add_mod x h
  have hinner : ∀ q ∈ Finset.range 48,
      ∑ s ∈ Finset.range h, wVal ((x + (q * h + s)) / h) * ((q * h + s) / h + 1) =
        (h - r) * ((q + 1) * wVal (p + q)) + r * ((q + 1) * wVal (p + 1 + q)) := by
    intro q _
    have hsplit_sum := Finset.sum_range_add
      (fun s => wVal ((x + (q * h + s)) / h) * ((q * h + s) / h + 1)) (h - r) r
    rw [Nat.sub_add_cancel hr_lt.le] at hsplit_sum
    rw [hsplit_sum]
    have hs1 : ∀ s ∈ Finset.range (h - r),
        wVal ((x + (q * h + s)) / h) * ((q * h + s) / h + 1) = (q + 1) * wVal (p + q) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hd1 : (q * h + s) / h = q := by
        rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega), add_zero]
      have hd2 : (x + (q * h + s)) / h = p + q := by
        have he : x + (q * h + s) = h * (p + q) + (r + s) := by rw [← hx_eq]; ring
        rw [he, Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega), add_zero]
      rw [hd1, hd2, mul_comm]
    have hs2 : ∀ t ∈ Finset.range r,
        wVal ((x + (q * h + (h - r + t))) / h) * ((q * h + (h - r + t)) / h + 1) =
          (q + 1) * wVal (p + 1 + q) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have hd1 : (q * h + (h - r + t)) / h = q := by
        rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega), add_zero]
      have hd2 : (x + (q * h + (h - r + t))) / h = p + 1 + q := by
        have he : x + (q * h + (h - r + t)) = h * (p + 1 + q) + t := by
          have hr_add : r + (h - r) = h := Nat.add_sub_of_le hr_lt.le
          calc
            x + (q * h + (h - r + t)) = (h * p + r) + (q * h + ((h - r) + t)) := by rw [hx_eq]
            _ = h * p + q * h + (r + (h - r)) + t := by ring
            _ = h * p + q * h + h + t := by rw [hr_add]
            _ = h * (p + 1 + q) + t := by ring
        rw [he, Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega), add_zero]
      rw [hd1, hd2, mul_comm]
    rw [Finset.sum_congr rfl hs1, Finset.sum_congr rfl hs2,
      Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
      smul_eq_mul, smul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hc1 := ramp_cover_block p
  have hc2 := ramp_cover_block (p + 1)
  nlinarith [Nat.sub_add_cancel hr_lt.le]

private lemma parseval_conv_1d (g : ℕ → ℕ) :
    ∀ M : ℕ,
      2 * (∑ d ∈ Finset.Ico 1 M, ∑ v ∈ Finset.range (M - d), g (v + d) * g v) +
        ∑ v ∈ Finset.range M, g v ^ 2 =
      (∑ u ∈ Finset.range M, g u) ^ 2 := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases hM0 : M = 0
    · subst hM0; simp [sq]
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
      rw [Finset.sum_Ico_succ_top hM1]
      have hsubM : M + 1 - M = 1 := by omega
      rw [hsubM, Finset.sum_range_one, zero_add]
      have hpeel : ∀ d ∈ Finset.Ico 1 M,
          ∑ v ∈ Finset.range (M + 1 - d), g (v + d) * g v =
            (∑ v ∈ Finset.range (M - d), g (v + d) * g v) + g M * g (M - d) := by
        intro d hd
        rw [Finset.mem_Ico] at hd
        have hlen : M + 1 - d = (M - d) + 1 := by omega
        rw [hlen, Finset.sum_range_succ, Nat.sub_add_cancel hd.2.le]
      rw [Finset.sum_congr rfl hpeel, Finset.sum_add_distrib]
      have hreflect : (∑ d ∈ Finset.Ico 1 M, g M * g (M - d)) + g M * g 0 =
          g M * ∑ w ∈ Finset.range M, g w := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hstep := Finset.sum_range_succ (fun k => g M * g (M - 1 - k)) (M - 1)
        rw [Nat.sub_add_cancel hM1, Nat.sub_self (M - 1)] at hstep
        have heq_sum : ∑ k ∈ Finset.range (M - 1), g M * g (M - (1 + k)) =
            ∑ k ∈ Finset.range (M - 1), g M * g (M - 1 - k) := by
          refine Finset.sum_congr rfl fun k _ => by congr 2; omega
        rw [heq_sum, ← hstep, Finset.sum_range_reflect (fun w => g M * g w) M, ← Finset.mul_sum]
      have hcross : 2 * ((∑ d ∈ Finset.Ico 1 M, ∑ v ∈ Finset.range (M - d), g (v + d) * g v) +
            (∑ d ∈ Finset.Ico 1 M, g M * g (M - d)) + g M * g 0) +
            ∑ v ∈ Finset.range (M + 1), g v ^ 2 =
          (2 * (∑ d ∈ Finset.Ico 1 M, ∑ v ∈ Finset.range (M - d), g (v + d) * g v) +
            ∑ v ∈ Finset.range M, g v ^ 2) +
            2 * (g M * ∑ w ∈ Finset.range M, g w) + g M ^ 2 := by
        rw [Finset.sum_range_succ]
        linarith [hreflect]
      rw [hcross, ih, Finset.sum_range_succ]
      ring

private lemma sum_kern_linear (h : ℕ) (hh : 1 ≤ h) :
    ∑ u ∈ Finset.range (48 * h), (u / h + 1) = 1176 * h ∧
      ∑ u ∈ Finset.range (48 * h), (u / h + 1) ^ 2 = 38024 * h := by
  rw [sum_mul_range 48 h, sum_mul_range 48 h]
  have h1 : ∀ q ∈ Finset.range 48, ∑ s ∈ Finset.range h, ((q * h + s) / h + 1) = h * (q + 1) := by
    intro q _
    have hs : ∀ s ∈ Finset.range h, (q * h + s) / h + 1 = q + 1 := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt hs, add_zero]
    rw [Finset.sum_congr rfl hs, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : ∀ q ∈ Finset.range 48, ∑ s ∈ Finset.range h, ((q * h + s) / h + 1) ^ 2 = h * (q + 1) ^ 2 := by
    intro q _
    have hs : ∀ s ∈ Finset.range h, ((q * h + s) / h + 1) ^ 2 = (q + 1) ^ 2 := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt hs, add_zero]
    rw [Finset.sum_congr rfl hs, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.mul_sum]
  have c1 : ∑ q ∈ Finset.range 48, (q + 1) = 1176 := by decide
  have c2 : ∑ q ∈ Finset.range 48, (q + 1) ^ 2 = 38024 := by decide
  rw [c1, c2]
  exact ⟨mul_comm h 1176, mul_comm h 38024⟩

private def corrH (h d : ℕ) : ℕ :=
  ∑ v ∈ Finset.range (48 * h - d), ((v + d) / h + 1) * (v / h + 1)

private lemma overlap_UH {N h x y : ℕ} (hxy : x ≤ y) (hy : y < N) :
    ∑ j ∈ Finset.range (N + 48 * h), UH h x j * UH h y j = corrH h (y - x) := by
  by_cases hd : 48 * h ≤ y - x
  · have hzeroL : ∑ j ∈ Finset.range (N + 48 * h), UH h x j * UH h y j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold UH
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp
    have hzeroR : corrH h (y - x) = 0 := by
      unfold corrH
      rw [Nat.sub_eq_zero_of_le hd, Finset.range_zero, Finset.sum_empty]
    rw [hzeroL, hzeroR]
  · push Not at hd
    have hsplit1 : N + 48 * h = y + ((48 * h - (y - x)) + (N - x)) := by omega
    rw [hsplit1, Finset.sum_range_add]
    have hz1 : ∑ j ∈ Finset.range y, UH h x j * UH h y j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      unfold UH
      rw [if_neg (by omega : ¬ (y ≤ j ∧ j < y + 48 * h)), mul_zero]
    rw [hz1, zero_add, Finset.sum_range_add]
    have hz2 : ∑ k ∈ Finset.range (N - x),
        UH h x (y + (48 * h - (y - x) + k)) * UH h y (y + (48 * h - (y - x) + k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      unfold UH
      rw [if_neg (by omega : ¬ (x ≤ y + (48 * h - (y - x) + k) ∧
        y + (48 * h - (y - x) + k) < x + 48 * h)), zero_mul]
    rw [hz2, add_zero]
    unfold corrH
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_range] at hv
    unfold UH
    rw [if_pos (by omega), if_pos (by omega)]
    have he1 : y + v - x = v + (y - x) := by omega
    have he2 : y + v - y = v := by omega
    rw [he1, he2]

private lemma sidon_ramp_energy_le {N h : ℕ} (hh : 1 ≤ h) {X : Finset ℕ}
    (hSidon : IsSidon (X : Set ℕ)) (hX : X ⊆ Finset.range N) :
    ∑ j ∈ Finset.range (N + 48 * h), (∑ x ∈ X, UH h x j) ^ 2 ≤
      (1176 * h) ^ 2 + 38024 * h * X.card := by
  classical
  have hexp : ∑ j ∈ Finset.range (N + 48 * h), (∑ x ∈ X, UH h x j) ^ 2 =
      ∑ p ∈ X ×ˢ X, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j := by
    calc
      ∑ j ∈ Finset.range (N + 48 * h), (∑ x ∈ X, UH h x j) ^ 2
          = ∑ j ∈ Finset.range (N + 48 * h), ∑ x ∈ X, ∑ y ∈ X, UH h x j * UH h y j := by
            refine Finset.sum_congr rfl fun j _ => by rw [sq, Finset.sum_mul_sum]
      _ = ∑ j ∈ Finset.range (N + 48 * h), ∑ p ∈ X ×ˢ X, UH h p.1 j * UH h p.2 j := by
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_product' _ _ _).symm
      _ = ∑ p ∈ X ×ˢ X, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j :=
            Finset.sum_comm
  let P_lt := (X ×ˢ X).filter (fun p => p.1 < p.2)
  let P_gt := (X ×ˢ X).filter (fun p => p.2 < p.1)
  have hpart1 : X ×ˢ X = X.diag ∪ (P_lt ∪ P_gt) := by
    ext ⟨a, b⟩
    simp only [P_lt, P_gt, Finset.mem_product, Finset.mem_union, Finset.mem_diag, Finset.mem_filter]
    constructor
    · rintro ⟨ha, hb⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨⟨ha, hb⟩, hlt⟩)
      · exact Or.inl ⟨ha, rfl⟩
      · exact Or.inr (Or.inr ⟨⟨ha, hb⟩, hgt⟩)
    · rintro (⟨ha, rfl⟩ | ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩)
      · exact ⟨ha, ha⟩
      · exact ⟨ha, hb⟩
      · exact ⟨ha, hb⟩
  have hdisj1 : Disjoint X.diag (P_lt ∪ P_gt) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hd hu
    simp only [P_lt, P_gt, Finset.mem_diag, Finset.mem_union, Finset.mem_filter] at hd hu
    rcases hu with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hdisj2 : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [P_lt, P_gt, Finset.mem_filter] at h1 h2
    omega
  rw [hexp, hpart1, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  obtain ⟨hlin1, hlin2⟩ := sum_kern_linear h hh
  have hdiag : ∑ p ∈ X.diag, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j =
      X.card * (38024 * h) := by
    rw [Finset.sum_diag]
    have hx_eq : ∀ x ∈ X, ∑ j ∈ Finset.range (N + 48 * h), UH h x j * UH h x j = 38024 * h := by
      intro x hx
      rw [overlap_UH le_rfl (Finset.mem_range.mp (hX hx)), Nat.sub_self]
      unfold corrH
      simpa [sq] using hlin2
    rw [Finset.sum_congr rfl hx_eq, Finset.sum_const, smul_eq_mul]
  have hsym : ∑ p ∈ P_gt, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j =
      ∑ p ∈ P_lt, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ he; exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
    · intro p hp; simp only [P_lt, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(p.2, p.1), by simp [P_gt, hp.1.1, hp.1.2, hp.2], rfl⟩
    · intro p _; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  let P_act := P_lt.filter (fun p => p.2 - p.1 < 48 * h)
  have hlt_eq : ∑ p ∈ P_lt, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j =
      ∑ p ∈ P_act, corrH h (p.2 - p.1) := by
    have h1 : ∀ p ∈ P_lt, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j =
        corrH h (p.2 - p.1) := by
      intro p hp
      simp only [P_lt, Finset.mem_filter, Finset.mem_product] at hp
      exact overlap_UH hp.2.le (Finset.mem_range.mp (hX hp.1.2))
    rw [Finset.sum_congr rfl h1]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    have hge : 48 * h ≤ p.2 - p.1 := by
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨hp, Nat.lt_of_not_ge hlt⟩)
    unfold corrH
    rw [Nat.sub_eq_zero_of_le hge, Finset.range_zero, Finset.sum_empty]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P_act : Set _) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [P_act, P_lt, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
    have := Finset.IsSidon.eq_of_tsub hSidon h₁.1.1.2 h₁.1.1.1 h₂.1.1.2 h₂.1.1.1 h₁.1.2 h₂.1.2 heq
    exact Prod.ext this.2 this.1
  have himg_sub : P_act.image (fun p => p.2 - p.1) ⊆ Finset.Ico 1 (48 * h) := by
    intro d hd
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hd
    simp only [P_act, P_lt, Finset.mem_filter] at hp
    exact Finset.mem_Ico.mpr ⟨by omega, hp.2⟩
  have hoff_le : ∑ p ∈ P_act, corrH h (p.2 - p.1) ≤ ∑ d ∈ Finset.Ico 1 (48 * h), corrH h d := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset himg_sub
  have hparseval := parseval_conv_1d (fun u => u / h + 1) (48 * h)
  rw [hlin1, hlin2] at hparseval
  change 2 * (∑ d ∈ Finset.Ico 1 (48 * h), corrH h d) + 38024 * h = (1176 * h) ^ 2 at hparseval
  rw [hdiag, hsym, hlt_eq]
  nlinarith

private lemma cauchy_schwarz_nat (M : ℕ) (f g : ℕ → ℕ) :
    (∑ i ∈ Finset.range M, f i * g i) ^ 2 ≤
      (∑ i ∈ Finset.range M, f i ^ 2) * (∑ i ∈ Finset.range M, g i ^ 2) := by
  have hZ : (∑ i ∈ Finset.range M, (f i : ℤ) * (g i : ℤ)) ^ 2 ≤
      (∑ i ∈ Finset.range M, (f i : ℤ) ^ 2) * (∑ i ∈ Finset.range M, (g i : ℤ) ^ 2) := by
    have hnn : (0 : ℤ) ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((f i : ℤ) * (g j : ℤ) - (f j : ℤ) * (g i : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((f i : ℤ) * (g j : ℤ) - (f j : ℤ) * (g i : ℤ)) ^ 2 =
        2 * ((∑ i ∈ Finset.range M, (f i : ℤ) ^ 2) * (∑ j ∈ Finset.range M, (g j : ℤ) ^ 2) -
          (∑ i ∈ Finset.range M, (f i : ℤ) * (g i : ℤ)) ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have s1 : ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M, ((f x : ℤ) * (g y : ℤ)) ^ 2 =
          (∑ x ∈ Finset.range M, (f x : ℤ) ^ 2) * (∑ y ∈ Finset.range M, (g y : ℤ) ^ 2) := by
        simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      have s2 : ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M, ((f y : ℤ) * (g x : ℤ)) ^ 2 =
          (∑ x ∈ Finset.range M, (f x : ℤ) ^ 2) * (∑ y ∈ Finset.range M, (g y : ℤ) ^ 2) := by
        rw [Finset.sum_comm]
        simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      have s3 : ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M,
          2 * ((f x : ℤ) * (g y : ℤ)) * ((f y : ℤ) * (g x : ℤ)) =
          2 * (∑ x ∈ Finset.range M, (f x : ℤ) * (g x : ℤ)) ^ 2 := by
        have hinner : ∀ x ∈ Finset.range M,
            ∑ y ∈ Finset.range M, 2 * ((f x : ℤ) * (g y : ℤ)) * ((f y : ℤ) * (g x : ℤ)) =
              2 * ((f x : ℤ) * (g x : ℤ)) * ∑ y ∈ Finset.range M, (f y : ℤ) * (g y : ℤ) := by
          intro x _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum, sq]
        ring
      rw [s1, s2, s3]
      ring
    linarith
  exact_mod_cast hZ

private theorem single_scalar_ramp_poly_bound {N h : ℕ} (hh : 1 ≤ h) (hN : 384 * h ≤ N)
    {X : Finset ℕ} (hSidon : IsSidon (X : Set ℕ)) (hX : X ⊆ Finset.range N) :
    35280000000000 * h * X.card ^ 2 ≤
      (10000000000 * N + 323344570461 * h) * (3528 * h + 97 * X.card) := by
  let G : ℕ → ℕ := fun j => ∑ x ∈ X, UH h x j
  have hcov_sum : 117600000 * h * X.card ≤ ∑ j ∈ Finset.range (N + 48 * h), phiH h j * G j := by
    have hcomm : ∑ j ∈ Finset.range (N + 48 * h), phiH h j * G j =
        ∑ x ∈ X, ∑ j ∈ Finset.range (N + 48 * h), phiH h j * UH h x j := by
      simp only [G, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hcomm]
    have hle : ∑ _x ∈ X, 117600000 * h ≤
        ∑ x ∈ X, ∑ j ∈ Finset.range (N + 48 * h), phiH h j * UH h x j :=
      Finset.sum_le_sum fun x hx => cover_single hh (Finset.mem_range.mp (hX hx))
    simpa [mul_comm] using hle
  have hcs := cauchy_schwarz_nat (N + 48 * h) (phiH h) G
  have hsq_cov : (117600000 * h * X.card) ^ 2 ≤
      (∑ j ∈ Finset.range (N + 48 * h), (phiH h j) ^ 2) *
        (∑ j ∈ Finset.range (N + 48 * h), (G j) ^ 2) :=
    (Nat.pow_le_pow_left hcov_sum 2).trans hcs
  rw [sum_phiH_sq hh hN] at hsq_cov
  have henergy := sidon_ramp_energy_le hh hSidon hX
  have hprod := hsq_cov.trans (Nat.mul_le_mul_left _ henergy)
  have hdiv : (392 * h) * (35280000000000 * h * X.card ^ 2) ≤
      (392 * h) * ((10000000000 * N + 323344570461 * h) * (3528 * h + 97 * X.card)) := by
    calc
      (392 * h) * (35280000000000 * h * X.card ^ 2) = (117600000 * h * X.card) ^ 2 := by ring
      _ ≤ (10000000000 * N + 323344570461 * h) * ((1176 * h) ^ 2 + 38024 * h * X.card) := hprod
      _ = (392 * h) * ((10000000000 * N + 323344570461 * h) * (3528 * h + 97 * X.card)) := by ring
  exact Nat.le_of_mul_le_mul_left hdiv (by omega)

private theorem sidon_diameter_k48_ramp {A : Finset ℕ} (hSidon : IsSidon (A : Set ℕ))
    (hk : 1000000000 ≤ A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≤ b ∧
      500 * A.card ^ 2 ≤ 500 * (b - a + 1) + 943 * A.card * Nat.sqrt A.card := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a := A.min' hne
  let b := A.max' hne
  have ha : a ∈ A := Finset.min'_mem A hne
  have hb : b ∈ A := Finset.max'_mem A hne
  refine ⟨a, ha, b, hb, Finset.min'_le A b hb, ?_⟩
  set k := A.card
  set M := b - a
  set N := M + 1
  by_cases hNk : k ^ 2 ≤ N
  · omega
  · push Not at hNk
    let X := A.image (fun x => x - a)
    have hX_sub : X ⊆ Finset.range N := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have h1 := Finset.min'_le A x hx
      have h2 := Finset.le_max' A x hx
      exact Finset.mem_range.mpr (by omega)
    have hX_card : X.card = k := by
      refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq => ?_
      have h1 := Finset.min'_le A x₁ hx₁
      have h2 := Finset.min'_le A x₂ hx₂
      change x₁ - a = x₂ - a at heq
      omega
    have hX_sidon : IsSidon (X : Set ℕ) := by
      intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hsum
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hv₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hu₂
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hv₂
      have h1 := Finset.min'_le A x₁ hx₁
      have h2 := Finset.min'_le A y₁ hy₁
      have h3 := Finset.min'_le A x₂ hx₂
      have h4 := Finset.min'_le A y₂ hy₂
      have hsumA : x₁ + x₂ = y₁ + y₂ := by omega
      rcases hSidon x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsumA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have helem := Erdos30.erdos_30.variants.elementary_difference_count X M hX_sidon hX_sub
    rw [hX_card] at helem
    set s := Nat.sqrt k
    have hs_sq : s ^ 2 ≤ k := Nat.sqrt_le' k
    have hk_lt_s : k < (s + 1) ^ 2 := Nat.lt_succ_sqrt' k
    have hs_ge : 31622 ≤ s := Nat.le_sqrt.mpr (by omega)
    set h := (2917 * k * s) / 100000
    have hh_hi : 100000 * h ≤ 2917 * k * s := Nat.mul_div_le _ _
    have hh_lo : 2917 * k * s < 100000 * (h + 1) := by
      have := Nat.div_add_mod (2917 * k * s) 100000
      have := Nat.mod_lt (2917 * k * s) (by decide : 0 < 100000)
      omega
    have hs_le_h : s ≤ h := by
      have : 100000 * s ≤ 2917 * k * s :=
        Nat.mul_le_mul_right s (show 100000 ≤ 2917 * k by omega)
      omega
    have hh1 : 1 ≤ h := by omega
    have h384 : 384 * h ≤ N := by
      have hks : 25 * s ≤ k - 1 := by
        zify [show 1 ≤ k by omega]
        nlinarith [hs_sq, hs_ge]
      have h1 : 100000 * (2 * (384 * h)) ≤ 100000 * (25 * (k * s)) := by
        calc
          100000 * (2 * (384 * h)) = 768 * (100000 * h) := by ring
          _ ≤ 768 * (2917 * k * s) := Nat.mul_le_mul_left 768 hh_hi
          _ = 2240256 * (k * s) := by ring
          _ ≤ 2500000 * (k * s) := Nat.mul_le_mul_right (k * s) (by norm_num)
          _ = 100000 * (25 * (k * s)) := by ring
      have h2 : 2 * (384 * h) ≤ 25 * (k * s) :=
        Nat.le_of_mul_le_mul_left h1 (by norm_num : 0 < 100000)
      have h3 : 25 * (k * s) ≤ 2 * M := by
        calc
          25 * (k * s) = k * (25 * s) := by ring
          _ ≤ k * (k - 1) := Nat.mul_le_mul_left k hks
          _ ≤ 2 * M := helem
      omega
    have hpoly := single_scalar_ramp_poly_bound hh1 h384 hX_sidon hX_sub
    rw [hX_card] at hpoly
    have hNk3 : N * k ≤ k ^ 3 := by
      have := Nat.mul_le_mul_right k hNk.le
      simpa [pow_succ, sq, mul_assoc] using this
    have hk_s : k ≤ s * (s + 2) := by nlinarith
    have hk3_bound : 2917 * k ^ 3 ≤ 100000 * ((h + 1) * k * (s + 2)) := by
      calc
        2917 * k ^ 3 = 2917 * (k ^ 2 * k) := by ring
        _ ≤ 2917 * (k ^ 2 * (s * (s + 2))) := Nat.mul_le_mul_left 2917 (Nat.mul_le_mul_left (k ^ 2) hk_s)
        _ = (2917 * k * s) * (k * (s + 2)) := by ring
        _ ≤ (100000 * (h + 1)) * (k * (s + 2)) := Nat.mul_le_mul_right _ hh_lo.le
        _ = 100000 * ((h + 1) * k * (s + 2)) := by ring
    have hh2_bound : 100000 * h ^ 2 ≤ 2917 * (h * k * s) := by
      calc
        100000 * h ^ 2 = h * (100000 * h) := by ring
        _ ≤ h * (2917 * k * s) := Nat.mul_le_mul_left h hh_hi
        _ = 2917 * (h * k * s) := by ring
    have hexpand_hks : (h + 1) * k * (s + 2) ≤ h * k * s + 5 * (h * k) := by
      have hks_hk : k * s ≤ h * k := by
        rw [mul_comm k s]; exact Nat.mul_le_mul_right k hs_le_h
      have hk_hk : k ≤ h * k := Nat.le_mul_of_pos_left k hh1
      calc
        (h + 1) * k * (s + 2) = h * k * s + 2 * (h * k) + k * s + 2 * k := by ring
        _ ≤ h * k * s + 2 * (h * k) + h * k + 2 * (h * k) := by omega
        _ = h * k * s + 5 * (h * k) := by ring
    have h30000 : 30000 * (h * k) ≤ h * k * s := by
      have : 30000 ≤ s := by omega
      calc
        30000 * (h * k) = (h * k) * 30000 := mul_comm _ _
        _ ≤ (h * k) * s := Nat.mul_le_mul_left (h * k) this
        _ = h * k * s := by ring
    have hpoly_sub : 35280000000000 * h * (k ^ 2 - N) ≤
        970000000000 * (N * k) + 1140759644586408 * h ^ 2 + 31364423334717 * (h * k) := by
      zify [hNk.le] at hpoly ⊢
      linarith [show (10000000000 * (N : ℤ) + 323344570461 * h) * (3528 * h + 97 * k) =
        35280000000000 * h * N + 970000000000 * (N * k) + 1140759644586408 * h ^ 2 +
          31364423334717 * (h * k) by ring,
        show 35280000000000 * (h : ℤ) * (k ^ 2 - N) =
          35280000000000 * h * k ^ 2 - 35280000000000 * h * N by ring]
    have hscaled : 10291176000000000000000 * h * (k ^ 2 - N) ≤
        19408597191465196580712 * (h * k * s) := by
      calc
        10291176000000000000000 * h * (k ^ 2 - N)
            = 291700000 * (35280000000000 * h * (k ^ 2 - N)) := by ring
        _ ≤ 291700000 * (970000000000 * (N * k) + 1140759644586408 * h ^ 2 +
              31364423334717 * (h * k)) := Nat.mul_le_mul_left _ hpoly_sub
        _ = 97000000000000000 * (2917 * (N * k)) +
              3327595883258552136 * (100000 * h ^ 2) +
              9149002286736948900000 * (h * k) := by ring
        _ ≤ 97000000000000000 * (2917 * k ^ 3) +
              3327595883258552136 * (2917 * (h * k * s)) +
              9149002286736948900000 * (h * k) := by
            refine Nat.add_le_add (Nat.add_le_add ?_ ?_) le_rfl
            · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2917 hNk3)
            · exact Nat.mul_le_mul_left _ hh2_bound
        _ ≤ 97000000000000000 * (100000 * ((h + 1) * k * (s + 2))) +
              9706597191465196580712 * (h * k * s) +
              9149002286736948900000 * (h * k) := by
            refine Nat.add_le_add (Nat.add_le_add ?_ (Nat.le_of_eq (by ring))) le_rfl
            exact Nat.mul_le_mul_left _ hk3_bound
        _ = 9700000000000000000000 * ((h + 1) * k * (s + 2)) +
              9706597191465196580712 * (h * k * s) +
              9149002286736948900000 * (h * k) := by ring
        _ ≤ 9700000000000000000000 * (h * k * s + 5 * (h * k)) +
              9706597191465196580712 * (h * k * s) +
              9149002286736948900000 * (h * k) := by
            refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hexpand_hks) le_rfl) le_rfl
        _ = 19406597191465196580712 * (h * k * s) +
              57649002286736948900000 * (h * k) := by ring
        _ ≤ 19406597191465196580712 * (h * k * s) +
              60000000000000000000000 * (h * k) :=
            Nat.add_le_add le_rfl (Nat.mul_le_mul_right (h * k) (by norm_num))
        _ = 19406597191465196580712 * (h * k * s) +
              2000000000000000000 * (30000 * (h * k)) := by ring
        _ ≤ 19406597191465196580712 * (h * k * s) +
              2000000000000000000 * (h * k * s) :=
            Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ h30000)
        _ = 19408597191465196580712 * (h * k * s) := by ring
    have hmul500 : (10291176000000000000000 * h) * (500 * (k ^ 2 - N)) ≤
        (10291176000000000000000 * h) * (943 * k * s) := by
      calc
        (10291176000000000000000 * h) * (500 * (k ^ 2 - N))
            = 500 * (10291176000000000000000 * h * (k ^ 2 - N)) := by ring
        _ ≤ 500 * (19408597191465196580712 * (h * k * s)) := Nat.mul_le_mul_left 500 hscaled
        _ = 9704298595732598290356000 * (h * k * s) := by ring
        _ ≤ 9704578968000000000000000 * (h * k * s) :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ = (10291176000000000000000 * h) * (943 * k * s) := by ring
    have hpos_fac : 0 < 10291176000000000000000 * h := Nat.mul_pos (by norm_num) hh1
    have hdiv := Nat.le_of_mul_le_mul_left hmul500 hpos_fac
    have hsub_eq : 500 * (k ^ 2 - N) + 500 * N = 500 * k ^ 2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hNk.le]
    linarith

/-- Unconditional `0.9812 * N^(1/4)` Sidon upper bound for all `N ≥ 10^18`. -/
private theorem h_upper_quarter_pow {N : ℕ} (hN : 1000000000 ^ 2 ≤ N) :
    (Erdos30.h N : ℝ) ≤ (N : ℝ).sqrt + (2453 : ℝ) / 2500 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < 1000000000 ^ 2 by norm_num).trans_le hN
  obtain ⟨u, hu_def⟩ : ∃ x : ℝ, x = (N : ℝ) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← hu_def]
  have hu_pos : 0 < u := hu_def ▸ Real.rpow_pos_of_pos hN_pos _
  have hu2 : u ^ 2 = (N : ℝ).sqrt := by
    rw [hu_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hu4 : u ^ 4 = (N : ℝ) := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = ((N : ℝ).sqrt) ^ 2 := by rw [hu2]
      _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
  obtain ⟨k, hk_def⟩ : ∃ m : ℕ, m = Erdos30.h N := ⟨_, rfl⟩
  rw [← hk_def]
  by_cases hk1 : k < 1000000000
  · have hsqrt_ge : (1000000000 : ℝ) ≤ (N : ℝ).sqrt := by
      rw [Real.le_sqrt (by norm_num) hN_pos.le]
      exact_mod_cast hN
    have hk_lt : (k : ℝ) < 1000000000 := by exact_mod_cast hk1
    linarith
  · push Not at hk1
    obtain ⟨A, hA_sub, hA_sid, hA_card⟩ := exists_sidon_card_eq_h N
    rw [← hk_def] at hA_card
    have hKA : 1000000000 ≤ A.card := by rwa [hA_card]
    obtain ⟨a, ha, b, hb, hba, hdiam⟩ := sidon_diameter_k48_ramp hA_sid hKA
    rw [hA_card] at hdiam
    have haI := Finset.mem_Icc.mp (hA_sub ha)
    have hbI := Finset.mem_Icc.mp (hA_sub hb)
    have hbaN : b - a + 1 ≤ N := by omega
    have hpolyN : 500 * k ^ 2 ≤ 500 * N + 943 * k * Nat.sqrt k :=
      hdiam.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 500 hbaN) _)
    obtain ⟨s, hs_def⟩ : ∃ r : ℕ, r = Nat.sqrt k := ⟨_, rfl⟩
    rw [← hs_def] at hpolyN
    have hs_ge : 31622 ≤ s := hs_def ▸ Nat.le_sqrt.mpr (by omega)
    have hs_sq : s ^ 2 ≤ k := hs_def ▸ Nat.sqrt_le' k
    have h943_le : 943 * k * s ≤ k ^ 2 := by
      have h1 : 943 * s ≤ k := by nlinarith
      nlinarith
    have h499 : 499 * k ^ 2 ≤ 500 * N := by omega
    have h499R : 499 * (k : ℝ) ^ 2 ≤ 500 * u ^ 4 := by
      rw [hu4]; exact_mod_cast h499
    have hk_le_u2 : 50 * (k : ℝ) ≤ 51 * u ^ 2 := by
      have hsq : (50 * (k : ℝ)) ^ 2 ≤ (51 * u ^ 2) ^ 2 := by nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    have hsqrtk_le : 50 * (s : ℝ) ≤ 51 * u := by
      have h1 : (s : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hs_sq
      have hsq : (50 * (s : ℝ)) ^ 2 ≤ (51 * u) ^ 2 := by nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    have hks_le : 2500 * ((k : ℝ) * (s : ℝ)) ≤ 2601 * u ^ 3 := by
      have hm := mul_le_mul hk_le_u2 hsqrtk_le (by positivity) (by positivity)
      linarith [show (50 * (k : ℝ)) * (50 * (s : ℝ)) = 2500 * ((k : ℝ) * (s : ℝ)) by ring,
        show (51 * u ^ 2) * (51 * u) = 2601 * u ^ 3 by ring]
    have hpolyR : 500 * (k : ℝ) ^ 2 ≤ 500 * u ^ 4 + 943 * (k : ℝ) * (s : ℝ) := by
      rw [hu4]; exact_mod_cast hpolyN
    rw [← hu2]
    by_cases hku : (k : ℝ) ≤ u ^ 2
    · linarith
    · push Not at hku
      have hdiff_mul : 2 * u ^ 2 * ((k : ℝ) - u ^ 2) ≤ (k : ℝ) ^ 2 - u ^ 4 := by nlinarith
      have h1 : 2500000 * (u ^ 2 * ((k : ℝ) - u ^ 2)) ≤ 2452743 * u ^ 3 := by
        linarith [hdiff_mul, hpolyR, hks_le,
          show 2 * u ^ 2 * ((k : ℝ) - u ^ 2) = 2 * (u ^ 2 * ((k : ℝ) - u ^ 2)) by ring,
          show 943 * (k : ℝ) * (s : ℝ) = 943 * ((k : ℝ) * (s : ℝ)) by ring]
      have h2 : u ^ 2 * (2500 * ((k : ℝ) - u ^ 2) - 2453 * u) ≤ 0 := by
        nlinarith [hu_pos, h1]
      have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
      have h3 : 2500 * ((k : ℝ) - u ^ 2) - 2453 * u ≤ 0 :=
        nonpos_of_mul_nonpos_right h2 hu2_pos
      linarith


-- ============================================================================
-- Section 3: Subinterval half-capacities and full two-sided integer envelope
-- ============================================================================

private lemma subinterval_card_le_h {A : Finset ℕ} (hSid : IsSidon (A : Set ℕ))
    (u L : ℕ) :
    (A.filter (fun x ↦ u < x ∧ x ≤ u + L)).card ≤ Erdos30.h L := by
  let B := A.filter (fun x ↦ u < x ∧ x ≤ u + L)
  let shift : ℕ → ℕ := fun x ↦ x - u
  have hinj : Set.InjOn shift (B : Set ℕ) := by
    intro x hx y hy hxy
    have hxu : u < x := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.1
    have hyu : u < y := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.1
    dsimp [shift] at hxy
    omega
  have hsub : B.image shift ⊆ Finset.Icc 1 L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxf := (Finset.mem_filter.mp hx).2
    exact Finset.mem_Icc.mpr ⟨by dsimp [shift]; omega, by dsimp [shift]; omega⟩
  have hBsid : IsSidon ((B.image shift : Finset ℕ) : Set ℕ) := by
    intro a ha b hb c hc d hd habcd
    obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    obtain ⟨xc, hxc, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    obtain ⟨xd, hxd, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hd)
    have hxau : u < xa := (Finset.mem_filter.mp hxa).2.1
    have hxbu : u < xb := (Finset.mem_filter.mp hxb).2.1
    have hxcu : u < xc := (Finset.mem_filter.mp hxc).2.1
    have hxdu : u < xd := (Finset.mem_filter.mp hxd).2.1
    have hsum : xa + xc = xb + xd := by dsimp [shift] at habcd; omega
    rcases hSid xa (Finset.mem_coe.mpr (Finset.mem_filter.mp hxa).1)
        xb (Finset.mem_coe.mpr (Finset.mem_filter.mp hxb).1)
        xc (Finset.mem_coe.mpr (Finset.mem_filter.mp hxc).1)
        xd (Finset.mem_coe.mpr (Finset.mem_filter.mp hxd).1) hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  calc
    B.card = (B.image shift).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Erdos30.h L := card_le_h hBsid hsub

private lemma half_len_h_bound {t : ℕ} (ht : 2000000000 ≤ t) :
    100 * Erdos30.h (t ^ 2 / 2 + 1) ≤ 71 * t := by
  let N₀ : ℕ := t ^ 2 / 2 + 1
  have hN₀_ge : 1000000000 ^ 2 ≤ N₀ := by
    have ht2 : 2000000000 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left ht 2
    dsimp [N₀]
    omega
  have hup := h_upper_quarter_pow hN₀_ge
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have h2N₀ : 2 * N₀ ≤ t ^ 2 + 2 := by dsimp [N₀]; omega
  have h2N₀_R : 2 * (N₀ : ℝ) ≤ (t : ℝ) ^ 2 + 2 := by exact_mod_cast h2N₀
  have ht_big : (2000000000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_sq_ge : (4000000000000000000 : ℝ) ≤ (t : ℝ) ^ 2 := by
    have hsq : 2000000000 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left ht 2
    exact_mod_cast hsq
  have hsqrt_le : (N₀ : ℝ).sqrt ≤ (708 : ℝ) / 1000 * (t : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : (N₀ : ℝ) ≤ (501 : ℝ) / 1000 * (t : ℝ) ^ 2 := by linarith
    have h2 : (501 : ℝ) / 1000 * (t : ℝ) ^ 2 ≤ ((708 : ℝ) / 1000 * (t : ℝ)) ^ 2 := by
      have hdiff : 0 ≤ (1264 : ℝ) / 1000000 * (t : ℝ) ^ 2 := by positivity
      linarith [show ((708 : ℝ) / 1000 * (t : ℝ)) ^ 2 =
        (501264 : ℝ) / 1000000 * (t : ℝ) ^ 2 by ring]
    exact h1.trans h2
  have hpow4_le : (N₀ : ℝ) ≤ ((t : ℝ) / 1000) ^ (4 : ℕ) := by
    set u : ℝ := (t : ℝ) / 1000
    have hu_ge : (2000000 : ℝ) ≤ u := by dsimp [u]; linarith
    have hu2_ge : (1000000 : ℝ) ≤ u ^ 2 := by
      have hm : (2000000 : ℝ) * 2000000 ≤ u * u :=
        mul_le_mul hu_ge hu_ge (by norm_num) (by positivity)
      linarith [show u * u = u ^ 2 by ring]
    have hN₀_le_t2 : (N₀ : ℝ) ≤ (t : ℝ) ^ 2 := by linarith
    have ht2_eq : (t : ℝ) ^ 2 = 1000000 * u ^ 2 := by dsimp [u]; ring
    calc
      (N₀ : ℝ) ≤ (t : ℝ) ^ 2 := hN₀_le_t2
      _ = 1000000 * u ^ 2 := ht2_eq
      _ ≤ u ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hu2_ge (by positivity)
      _ = u ^ (4 : ℕ) := by ring
  have hrpow_le : (N₀ : ℝ) ^ ((1 : ℝ) / 4) ≤ (t : ℝ) / 1000 := by
    calc
      (N₀ : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (((t : ℝ) / 1000) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N₀) hpow4_le (by norm_num)
      _ = (t : ℝ) / 1000 := by
            rw [← Real.rpow_natCast ((t : ℝ) / 1000) 4, ← Real.rpow_mul (by positivity)]
            norm_num
  have h100_R : 100 * (Erdos30.h N₀ : ℝ) ≤ 71 * (t : ℝ) := by linarith
  exact_mod_cast h100_R

private lemma global_ramp_nat {t m : ℕ} (ht : 2000000000 ≤ t) (htm : t < m)
    (hm_le : m ≤ Erdos30.h (t ^ 2)) :
    2500 * (m - t) ≤ 2453 * (Nat.sqrt t + 1) := by
  have hN_ge : 1000000000 ^ 2 ≤ t ^ 2 := by nlinarith
  have hup := h_upper_quarter_pow hN_ge
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hsqrt_t2 : ((t ^ 2 : ℕ) : ℝ).sqrt = (t : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq ht_nn]
  have hrpow_t2 : ((t ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) = (t : ℝ).sqrt := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (t : ℝ) 2, ← Real.rpow_mul ht_nn]
    norm_num
    exact (Real.sqrt_eq_rpow (t : ℝ)).symm
  have hsqrt_succ : (t : ℝ).sqrt ≤ ((Nat.sqrt t + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hlt : t < (Nat.sqrt t + 1) ^ 2 := Nat.lt_succ_sqrt' t
    exact_mod_cast hlt.le
  rw [hsqrt_t2, hrpow_t2] at hup
  have hm_R : (m : ℝ) ≤ (Erdos30.h (t ^ 2) : ℝ) := by exact_mod_cast hm_le
  have hsub_R : 2500 * ((m - t : ℕ) : ℝ) ≤ 2453 * ((Nat.sqrt t + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub htm.le]
    linarith
  exact_mod_cast hsub_R

private lemma upper_bound_all (h2 : H2) :
    ∃ C_up : ℕ, ∀ N : ℕ, Erdos30.h N ≤ Nat.sqrt N + C_up := by
  obtain ⟨K, hK⟩ := h2
  have hsq : ∀ t : ℕ, 2000000000 ≤ t → Erdos30.h (t ^ 2) ≤ t + K := by
    intro t ht
    obtain ⟨A, hA_sub, hA_sid, hA_card⟩ := exists_sidon_card_eq_h (t ^ 2)
    set m : ℕ := Erdos30.h (t ^ 2)
    by_cases htm : m ≤ t
    · omega
    · push Not at htm
      have hramp : 2500 * (m - t) ≤ 2453 * (Nat.sqrt t + 1) :=
        global_ramp_nat ht htm le_rfl
      have hhalf_cap := half_len_h_bound ht
      have hleft_eq : A.filter (· ≤ t ^ 2 / 2) =
          A.filter (fun x ↦ 0 < x ∧ x ≤ 0 + t ^ 2 / 2) := by
        refine Finset.filter_congr fun x hx ↦ ?_
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hA_sub hx)).1
        omega
      have hleft : 100 * (A.filter (· ≤ t ^ 2 / 2)).card ≤ 71 * t := by
        rw [hleft_eq]
        have hc := (subinterval_card_le_h hA_sid 0 (t ^ 2 / 2)).trans
          (h_mono (by omega : t ^ 2 / 2 ≤ t ^ 2 / 2 + 1))
        omega
      have hright_eq : A.filter (t ^ 2 / 2 < ·) =
          A.filter (fun x ↦ t ^ 2 / 2 < x ∧ x ≤ t ^ 2 / 2 + (t ^ 2 - t ^ 2 / 2)) := by
        refine Finset.filter_congr fun x hx ↦ ?_
        have hxhi : x ≤ t ^ 2 := (Finset.mem_Icc.mp (hA_sub hx)).2
        omega
      have hright : 100 * (A.filter (t ^ 2 / 2 < ·)).card ≤ 71 * t := by
        rw [hright_eq]
        have hc := (subinterval_card_le_h hA_sid (t ^ 2 / 2) (t ^ 2 - t ^ 2 / 2)).trans
          (h_mono (by omega : t ^ 2 - t ^ 2 / 2 ≤ t ^ 2 / 2 + 1))
        omega
      have hmid_eq : A.filter (fun x ↦ t ^ 2 / 4 < x ∧ x ≤ 3 * t ^ 2 / 4) =
          A.filter (fun x ↦ t ^ 2 / 4 < x ∧ x ≤ t ^ 2 / 4 + (3 * t ^ 2 / 4 - t ^ 2 / 4)) := by
        refine Finset.filter_congr fun x _ ↦ ?_
        omega
      have hmid : 100 * (A.filter (fun x ↦ t ^ 2 / 4 < x ∧ x ≤ 3 * t ^ 2 / 4)).card ≤ 71 * t := by
        rw [hmid_eq]
        have hc := (subinterval_card_le_h hA_sid (t ^ 2 / 4)
          (3 * t ^ 2 / 4 - t ^ 2 / 4)).trans
          (h_mono (by omega : 3 * t ^ 2 / 4 - t ^ 2 / 4 ≤ t ^ 2 / 2 + 1))
        omega
      exact hK t m ht htm hramp ⟨A, hA_sub, hA_sid, hA_card, hleft, hright, hmid⟩
  refine ⟨2000000000 + K, fun N ↦ ?_⟩
  let s : ℕ := Nat.sqrt N
  have hN_lt : N ≤ (s + 1) ^ 2 := (Nat.lt_succ_sqrt' N).le
  by_cases hs : 2000000000 ≤ s + 1
  · have h1 : Erdos30.h N ≤ Erdos30.h ((s + 1) ^ 2) := h_mono hN_lt
    have h2' : Erdos30.h ((s + 1) ^ 2) ≤ (s + 1) + K := hsq (s + 1) hs
    dsimp [s] at h1 h2'
    omega
  · have hle_t0 : (s + 1) ^ 2 ≤ 2000000000 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : Erdos30.h N ≤ Erdos30.h (2000000000 ^ 2) := h_mono (hN_lt.trans hle_t0)
    have h2' : Erdos30.h (2000000000 ^ 2) ≤ 2000000000 + K := hsq 2000000000 le_rfl
    omega

private lemma lower_bound_all (h1 : H1) :
    ∃ C_lo : ℕ, ∀ N : ℕ, Nat.sqrt N ≤ Erdos30.h N + C_lo := by
  obtain ⟨d, c, hd_pack⟩ := h1
  let c' : ℕ := max c (2 * d + d ^ 2 + d + 1)
  have hm_pack : ∀ m : ℕ, 2 ≤ m → m ≤ Erdos30.h (m ^ 2 + c' * m) := by
    intro m hm
    by_cases hpp : ∃ q : ℕ, (m - 1 ≤ q ∧ q ≤ m + d) ∧ IsPrimePow q
    · obtain ⟨q, ⟨hq_lo, hq_hi⟩, hq_pp⟩ := hpp
      have hs := singer_sq_le_h hq_pp
      have hq_sq : q ^ 2 ≤ m ^ 2 + c' * m := by
        have hc2 : 2 * d + d ^ 2 + d + 1 ≤ c' := le_max_right _ _
        have h1' : q ^ 2 ≤ (m + d) ^ 2 := Nat.pow_le_pow_left hq_hi 2
        have h2' : (m + d) ^ 2 ≤ m ^ 2 + (2 * d + d ^ 2 + d + 1) * m := by nlinarith
        have h3' : m ^ 2 + (2 * d + d ^ 2 + d + 1) * m ≤ m ^ 2 + c' * m :=
          Nat.add_le_add_left (Nat.mul_le_mul_right m hc2) _
        exact h1'.trans (h2'.trans h3')
      exact (by omega : m ≤ q + 1).trans (hs.trans (h_mono hq_sq))
    · by_cases hpr : ∃ q : ℕ, (m ≤ q ∧ q ≤ m + d) ∧ (q + 1).Prime
      · obtain ⟨q, ⟨hq_lo, hq_hi⟩, hq_p⟩ := hpr
        obtain ⟨A, hA_sub, hA_sid, hA_card⟩ := fits_before_prime q hq_p
        have hr : q ≤ Erdos30.h (q ^ 2 + q) :=
          hA_card.symm.trans_le (card_le_h hA_sid hA_sub)
        have hq_bound : q ^ 2 + q ≤ m ^ 2 + c' * m := by
          have hc2 : 2 * d + d ^ 2 + d + 1 ≤ c' := le_max_right _ _
          have h1' : q ^ 2 + q ≤ (m + d) ^ 2 + (m + d) :=
            Nat.add_le_add (Nat.pow_le_pow_left hq_hi 2) hq_hi
          have h2' : (m + d) ^ 2 + (m + d) ≤ m ^ 2 + (2 * d + d ^ 2 + d + 1) * m := by nlinarith
          have h3' : m ^ 2 + (2 * d + d ^ 2 + d + 1) * m ≤ m ^ 2 + c' * m :=
            Nat.add_le_add_left (Nat.mul_le_mul_right m hc2) _
          exact h1'.trans (h2'.trans h3')
        exact hq_lo.trans (hr.trans (h_mono hq_bound))
      · have hno_pp : ∀ q : ℕ, m - 1 ≤ q → q ≤ m + d → ¬ IsPrimePow q :=
          fun q hlo hhi hq ↦ hpp ⟨q, ⟨hlo, hhi⟩, hq⟩
        have hno_pr : ∀ q : ℕ, m ≤ q → q ≤ m + d → ¬ (q + 1).Prime :=
          fun q hlo hhi hq ↦ hpr ⟨q, ⟨hlo, hhi⟩, hq⟩
        obtain ⟨A, hA_sub, hA_sid, hA_card⟩ := hd_pack m hm hno_pp hno_pr
        have hc1 : c ≤ c' := le_max_left _ _
        have hmono_c : m ^ 2 + c * m ≤ m ^ 2 + c' * m :=
          Nat.add_le_add_left (Nat.mul_le_mul_right m hc1) _
        have hm_le_c : m ≤ Erdos30.h (m ^ 2 + c * m) :=
          hA_card.symm.trans_le (card_le_h hA_sid hA_sub)
        exact hm_le_c.trans (h_mono hmono_c)
  refine ⟨c' + 2, fun N ↦ ?_⟩
  let s : ℕ := Nat.sqrt N
  by_cases hs : s < c' + 2
  · dsimp [s] at hs; omega
  · have hm2 : 2 ≤ s - c' := by omega
    have hpack := hm_pack (s - c') hm2
    have hprod : (s - c') ^ 2 + c' * (s - c') ≤ N := by
      have h1' : (s - c') ^ 2 + c' * (s - c') = (s - c') * s := by
        have hle : c' ≤ s := by omega
        zify [hle]
        ring
      have h2' : (s - c') * s ≤ s ^ 2 := by
        calc
          (s - c') * s ≤ s * s := Nat.mul_le_mul_right s (Nat.sub_le s c')
          _ = s ^ 2 := (sq s).symm
      exact (h1' ▸ h2').trans (Nat.sqrt_le' N)
    have hle_N : s - c' ≤ Erdos30.h N := hpack.trans (h_mono hprod)
    dsimp [s] at hle_N hs
    omega

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R3.H2 := by
  intro h1 h2
  obtain ⟨C_up, hup⟩ := upper_bound_all h2
  obtain ⟨C_lo, hlo⟩ := lower_bound_all h1
  refine ⟨max C_up C_lo, fun N ↦ ⟨?_, ?_⟩⟩
  · exact (hup N).trans (Nat.add_le_add_left (le_max_left _ _) _)
  · exact (hlo N).trans (Nat.add_le_add_left (le_max_right _ _) _)

end OMA.R_Erdos30_erdos_30_variants_O_one_R3_H2_R1
