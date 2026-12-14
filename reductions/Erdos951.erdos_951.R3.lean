/-
Reduction R3 of Erdős 951 — dense-case (NL5) split.

`Erdos951.erdos_951`: for every `a` with `1 < a 0`, `StrictMono a` and 1-separation
(`Erdos951Prop a`), eventually `#{i | a i ≤ x} ≤ π ⌊x⌋₊`.

This file splits the target into two genuine cases and derives `H1 → H2 → target`:

* `H1` (dense-integrality, the NL5 dense case): if the generalized integers satisfy the density
  hypothesis `N_a x = x + o(log x)`, then every Beurling prime `a i` is an ordinary integer.
  **`H1` is proved in this file** (`H1_proof`), so the reduction `main` genuinely depends only on
  `H2`; `H1` is kept as a named hypothesis because that is the reduction format's shape.
* `H2` (the non-dense case): every system with `N_a x ≠ x + o(log x)` already satisfies the
  target bound.

Proved outright in this file:

* `target_of_generators_int` — the integer-generator case of Erdős 951
  (known: Erdős, *A survey of problems in combinatorial number theory*, Ann. Discrete Math. 6
  (1980), p. 102; Lagarias, Forum Math. 11 (1999) 295–312, Thm 1.1): if every generator is an
  integer then `#{i | a i ≤ x} ≤ π ⌊x⌋₊` eventually. The generator logs are ℚ-linearly
  independent by 1-separation, an integer generator `a i ≤ x` has all prime factors `≤ ⌊x⌋₊`,
  and the rank bound in the span of `{log p : p ≤ ⌊x⌋₊}` gives `#primes ≤ ⌊x⌋₊ = π ⌊x⌋₊`.
* `generators_int_of_cofinite` — a roundoff lemma: if every integer `n ≥ X` is a generalized
  integer then every generator is an integer (for large `n` both `a i * n` and `⌊a i * n⌋₊` are
  generalized integers, `< 1` apart, so 1-separation forces equality; comparing `n`, `n + 1`
  gives `a i ∈ ℤ`). This is the `d = 1` case of the rigidity theorem of the merged reduction
  `Erdos951.erdos_951.R2` by @studer.; it is re-proved here because that step's statement is
  not exposed as a theorem by the merged module.
* `dense_case` (from `H1`): the dense branch of the target, via `target_of_generators_int`.

The dense case `H1` is proved here from the following chain (all sorry-free):

* `int_eq_of_abs_sub_lt_one`, `int_squeeze` — a real number within every `ε > 0` of an integer is
  an integer.
* `integral_of_cascade` — **cascade integrality**: let `s : ℕ → ℝ` be increasing with gaps `≥ 1`,
  `s 0 = 1`, `s k = k + 1 + G k`, and suppose `s (φ k j) = s k * s j` for a family `φ`. If
  `G j ≤ ε j` eventually for every `ε > 0`, and likewise `G (φ k j) ≤ ε j` for every fixed `k`,
  then every `s k` is an integer. (Telescoping the increments of `G (φ k ·)` against those of `s`
  squeezes `s k` against integers.)
* `enumAux`, `enumAux_surj` — the increasing enumeration of the generalized integers `S`, its
  strict monotonicity, minimality (`enumAux_least`) and surjectivity onto `S`.
* `count_enum` — the counting identity `N_a (enumAux k) = k + 1`, via the bijection between
  exponent vectors and generalized integers that 1-separation provides.
* `density_rel`, `budget_g`, `budget_delta` — the two budget estimates, extracted from the density
  hypothesis `N_a x = x + o(log x)` at `x = s k` and at `x = s (φ k j)`.
* `dense_generators_int` — the assembly: every `a i` is a nonnegative integer.

Credit / reuse: the auxiliary lemmas `log_indicator`, `logs_independent`, `log_nat_mem`,
`supported_finset_card`, `supported_set_card` are adapted, with thanks, from the merged
reduction `Erdos951.erdos_951.R2` of @studer. (that file proves the same rational independence
and rank bound for this problem). The roundoff lemma, the statement split `H1`/`H2`, the
assembly, and the reduction `main` are written for this file.

The cascade argument and the enumeration/budget layer were developed in this lane
(worker analyses cross-checked against each other: the cascade steps and the enumeration were
derived independently twice, and the counting-function bridge was refereed before use).

Compile receipt (from /scratch/bimrose2/oma/formal-conjectures):
    lake env lean reductions/Erdos951.erdos_951.R3.lean
-/
import FormalConjectures.ErdosProblems.«951»

open Filter Finset
open scoped Nat.Prime Finsupp

namespace OMA.R_Erdos951_erdos_951_R3

/-! ## Generators are positive -/

private theorem generators_pos (a : ℕ → ℝ) (hfirst : 1 < a 0) (hmono : StrictMono a) :
    ∀ i : ℕ, 0 < a i := fun i =>
  lt_of_lt_of_le (lt_trans zero_lt_one hfirst) (hmono.monotone (Nat.zero_le i))

/-! ## `Erdos951Prop` is 1-separation of the set of values -/

private theorem sep_of_prop {a : ℕ → ℝ} (h : Erdos951.Erdos951Prop a) :
    ∀ x ∈ BeurlingIntegers a, ∀ y ∈ BeurlingIntegers a, x ≠ y → 1 ≤ |x - y| := by
  rintro x ⟨k, rfl⟩ y ⟨l, rfl⟩ hne
  exact h k l fun e => hne (by rw [e])

/-! ## Roundoff: a cofinite set of integers forces integer generators -/

private theorem generators_int_of_cofinite (a : ℕ → ℝ) (hfirst : 1 < a 0)
    (hmono : StrictMono a) (hsep : Erdos951.Erdos951Prop a)
    (hcof : ∀ᶠ n : ℕ in atTop, (n : ℝ) ∈ BeurlingIntegers a) :
    ∀ i, ∃ m : ℕ, a i = (m : ℝ) := by
  classical
  have hpos := generators_pos a hfirst hmono
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hcof
  intro i
  -- Both `a i * n` and its floor are Beurling integers once both are large: they are `< 1`
  -- apart, and 1-separation forces them to be equal.
  have key : ∀ n : ℕ, X ≤ n → (X : ℝ) ≤ a i * (n : ℝ) → a i * (n : ℝ) = (⌊a i * (n : ℝ)⌋₊ : ℝ) := by
    intro n hn hge
    have hmem : a i * (n : ℝ) ∈ BeurlingIntegers a :=
      mul_mem_beurling (generator_mem_beurling a i) (hX n hn)
    have hfloor : (⌊a i * (n : ℝ)⌋₊ : ℝ) ∈ BeurlingIntegers a := hX _ (Nat.le_floor hge)
    by_contra hne
    have hsep' : 1 ≤ |a i * (n : ℝ) - (⌊a i * (n : ℝ)⌋₊ : ℝ)| :=
      sep_of_prop hsep _ hmem _ hfloor hne
    have hnonneg : 0 ≤ a i * (n : ℝ) :=
      mul_nonneg (le_of_lt (hpos i)) (Nat.cast_nonneg n)
    have hlow : (⌊a i * (n : ℝ)⌋₊ : ℝ) ≤ a i * (n : ℝ) := Nat.floor_le hnonneg
    have hhigh : a i * (n : ℝ) < (⌊a i * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsmall : |a i * (n : ℝ) - (⌊a i * (n : ℝ)⌋₊ : ℝ)| < 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    linarith
  have hone : (1 : ℝ) < a i := lt_of_lt_of_le hfirst (hmono.monotone (Nat.zero_le i))
  have hge1 : (X : ℝ) ≤ a i * ((X + 1 : ℕ) : ℝ) := by
    have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    have hc : ((X + 1 : ℕ) : ℝ) = (X : ℝ) + 1 := by push_cast; ring
    rw [hc]
    nlinarith
  have hge2 : (X : ℝ) ≤ a i * ((X + 2 : ℕ) : ℝ) := by
    have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    have hc : ((X + 2 : ℕ) : ℝ) = (X : ℝ) + 2 := by push_cast; ring
    rw [hc]
    nlinarith
  have e1 := key (X + 1) (Nat.le_succ X) hge1
  have e2 := key (X + 2) (by omega) hge2
  have hle : ⌊a i * ((X + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊a i * ((X + 2 : ℕ) : ℝ)⌋₊ := by
    apply Nat.le_floor
    rw [← e1]
    have hc : ((X + 1 : ℕ) : ℝ) ≤ ((X + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_le_mul_of_nonneg_left hc (le_of_lt (hpos i))
  refine ⟨⌊a i * ((X + 2 : ℕ) : ℝ)⌋₊ - ⌊a i * ((X + 1 : ℕ) : ℝ)⌋₊, ?_⟩
  rw [Nat.cast_sub hle, ← e2, ← e1]
  push_cast
  ring

/-! ## The logs of the generators are `ℚ`-linearly independent -/

private theorem log_indicator (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (s : Finset ℕ)
    (f : ℕ → ℕ) :
    Real.log (beurlingInteger a (Finsupp.indicator s (fun i _ => f i))) =
      ∑ i ∈ s, (f i : ℝ) * Real.log (a i) := by
  rw [beurlingInteger, Finsupp.prod_of_support_subset _ (Finsupp.support_indicator_subset _ _)
    _ (fun _ _ => pow_zero _), Real.log_prod (fun i _ => pow_ne_zero _ (ha i).ne')]
  apply sum_congr rfl
  intro i hi
  rw [Finsupp.indicator_of_mem hi, Real.log_pow]

/-- An integer relation among the logs would identify two Beurling integers with distinct
nonnegative exponent vectors. Clearing denominators gives the same independence over `ℚ`. -/
private theorem logs_independent (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (sep : Erdos951.Erdos951Prop a) :
    LinearIndependent ℚ (fun i => Real.log (a i)) := by
  classical
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  apply linearIndependent_iff'.mpr
  intro s g rel i hi
  let pos (j : ℕ) := (g j).toNat
  let neg (j : ℕ) := (-g j).toNat
  have split (j : ℕ) : (g j : ℝ) = (pos j : ℝ) - (neg j : ℝ) := by
    exact_mod_cast (show g j = (pos j : ℤ) - (neg j : ℤ) by dsimp [pos,neg]; omega)
  have logs :
      Real.log (beurlingInteger a (Finsupp.indicator s (fun j _ => pos j))) =
      Real.log (beurlingInteger a (Finsupp.indicator s (fun j _ => neg j))) := by
    rw [log_indicator a ha, log_indicator a ha, ← sub_eq_zero, ← sum_sub_distrib]
    simpa only [zsmul_eq_mul,split,sub_mul] using rel
  have bp (v : ℕ →₀ ℕ) : 0 < beurlingInteger a v :=
    Finset.prod_pos (fun j _ => pow_pos (ha j) (v j))
  have equal := Real.log_injOn_pos (bp _) (bp _) logs
  have expEq : Finsupp.indicator s (fun j _ => pos j) =
      Finsupp.indicator s (fun j _ => neg j) := by
    by_contra hne
    have impossible := sep _ _ hne
    rw [equal, sub_self, abs_zero] at impossible
    linarith
  have at_i := DFunLike.congr_fun expEq i
  simp only [Finsupp.indicator_of_mem hi] at at_i
  dsimp [pos,neg] at at_i
  omega

/-! ## The rank bound -/

private theorem supported_finset_card (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (sep : Erdos951.Erdos951Prop a) (S : Finset ℕ) (P : Finset ℕ)
    (supported : ∀ i ∈ S, Real.log (a i) ∈
      Submodule.span ℚ (↑(P.image (fun p : ℕ => Real.log (p:ℝ))) : Set ℝ)) :
    S.card ≤ P.card := by
  classical
  let L := Submodule.span ℚ (↑(P.image (fun p : ℕ => Real.log (p:ℝ))) : Set ℝ)
  let v (i : S) : L := ⟨Real.log (a i), supported i i.property⟩
  have hli : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp (f := L.subtype)
    exact (logs_independent a ha sep).comp Subtype.val Subtype.val_injective
  calc
    S.card = Fintype.card S := (Fintype.card_coe _).symm
    _ ≤ Module.finrank ℚ L := hli.fintype_card_le_finrank
    _ ≤ (P.image (fun p : ℕ => Real.log (p:ℝ))).card := finrank_span_finset_le_card ..
    _ ≤ P.card := card_image_le

/-- This applies to any set of indices without an a priori finiteness or height condition. -/
private theorem supported_set_card (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (sep : Erdos951.Erdos951Prop a) (S : Set ℕ) (P : Finset ℕ)
    (supported : ∀ i ∈ S, Real.log (a i) ∈
      Submodule.span ℚ (↑(P.image (fun p : ℕ => Real.log (p:ℝ))) : Set ℝ)) :
    S.Finite ∧ S.ncard ≤ P.card := by
  classical
  have bound (T : Set ℕ) (hT : T.Finite) (hsub : T ⊆ S) : T.ncard ≤ P.card := by
    rw [Set.ncard_eq_toFinset_card _ hT]
    exact supported_finset_card a ha sep hT.toFinset P fun i hi =>
      supported i (hsub (hT.mem_toFinset.mp hi))
  have hS : S.Finite := by
    by_contra hinf
    obtain ⟨T,hTS,hT,hcard⟩ := Set.Infinite.exists_subset_ncard_eq hinf (P.card+1)
    have := bound T hT hTS
    omega
  exact ⟨hS,bound S hS (fun _ hi => hi)⟩

/-- Prime factorization puts the log of an ordinary smooth integer in the rational span of the
logs of its allowed prime factors. -/
private theorem log_nat_mem (P : Finset ℕ) (u : ℕ) (hu : u ≠ 0) (hs : u.primeFactors ⊆ P) :
    Real.log (u:ℝ) ∈ Submodule.span ℚ (↑(P.image (fun p : ℕ => Real.log (p:ℝ))) : Set ℝ) := by
  classical
  have eq : (u:ℝ) = ∏ p ∈ u.primeFactors, (p:ℝ)^u.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hu
  rw [eq, Real.log_prod (fun p hp => pow_ne_zero _ (by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  apply Submodule.sum_mem
  intro p hp
  rw [Real.log_pow]
  have hm := (Submodule.span ℚ (↑(P.image (fun p : ℕ => Real.log (p:ℝ))) : Set ℝ)).smul_mem
    (u.factorization p : ℚ) (Submodule.subset_span (Finset.mem_image_of_mem _ (hs hp)))
  simpa [Rat.smul_def] using hm

/-! ## Integer generators give the target -/

private theorem target_of_generators_int (a : ℕ → ℝ) (hfirst : 1 < a 0)
    (hmono : StrictMono a) (hsep : Erdos951.Erdos951Prop a)
    (hint : ∀ i, ∃ m : ℕ, a i = (m : ℝ)) :
    ∀ᶠ x : ℝ in atTop, {i : ℕ | a i ≤ x}.ncard ≤ π ⌊x⌋₊ := by
  classical
  choose b hb using hint
  have hpos := generators_pos a hfirst hmono
  filter_upwards with x
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine (supported_set_card a hpos hsep {i : ℕ | a i ≤ x} (Nat.primesLE ⌊x⌋₊) ?_).2
  intro i hi
  rw [hb i]
  refine log_nat_mem (Nat.primesLE ⌊x⌋₊) (b i) ?_ ?_
  · rintro h0
    have h0' : (0 : ℝ) < a i := hpos i
    rw [hb i, h0] at h0'
    simpa using h0'
  · intro p hp
    refine Nat.mem_primesLE.mpr ⟨?_, Nat.prime_of_mem_primeFactors hp⟩
    apply Nat.le_floor
    have hp' : (p : ℝ) ≤ (b i : ℝ) := Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hp)
    calc (p : ℝ) ≤ (b i : ℝ) := hp'
      _ = a i := (hb i).symm
      _ ≤ x := hi

/-! ## The two hypotheses

The `section … end` around the two hypotheses is deliberate: `tools/lint.py:hypotheses` reads the
text of `H k` up to the next line that *starts* with `def|theorem|lemma|end|namespace|open|section|
variable|@[`, and a `private lemma` line does NOT stop it — so without this `end`, `H2`'s text would
swallow every following `private` declaration (making it longer than the 2000-character limit and
making it mention `main`). -/

section Hypotheses

/-- Dense-integrality (the NL5 dense case): for a system with `N_a(x) = x + o(log x)`, every
Beurling prime is an ordinary integer. This is the integrality half of the dense-case rigidity; it
is what the case actually needs (cofinite integrality of the generalized integers is not required). -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, 1 < a 0 → StrictMono a → Erdos951.Erdos951Prop a →
    ((fun x => ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ x}.ncard : ℝ) - x) =o[atTop] Real.log) →
    ∀ i : ℕ, ∃ m : ℕ, a i = (m : ℝ)

/-- The complementary case: every system that is not dense already satisfies the target. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, 1 < a 0 → StrictMono a → Erdos951.Erdos951Prop a →
    ¬ ((fun x => ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ x}.ncard : ℝ) - x) =o[atTop] Real.log) →
    ∀ᶠ x : ℝ in atTop, {i : ℕ | a i ≤ x}.ncard ≤ π ⌊x⌋₊

end Hypotheses

/-! ## The dense case: proved

The dense-integrality hypothesis `H1` is not an assumption here: it is proved below from the
cascade argument (`integral_of_cascade`: a 1-separated multiplicative monoid whose counting
function is `x + o(log x)` consists of integers) together with the increasing enumeration of the
generalized integers and the two budget estimates extracted from the density hypothesis. -/

namespace OA951Rig

theorem int_eq_of_abs_sub_lt_one (a b : ℤ) (h : |(a : ℝ) - (b : ℝ)| < 1) : a = b := by
  wlog hle : a ≤ b generalizing a b with H
  · have h2 : b ≤ a := by omega
    exact (H b a (by rwa [abs_sub_comm]) h2).symm
  by_contra hne
  have hlt : a < b := lt_of_le_of_ne hle hne
  have h1 : a + 1 ≤ b := by omega
  have h2 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
    have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h1
    linarith
  have h3 : |(a : ℝ) - (b : ℝ)| = (b : ℝ) - (a : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [h3] at h
  linarith

/-- **Squeeze**: a real number within every `ε > 0` of some integer is an integer. -/
theorem int_squeeze (x : ℝ) (h : ∀ ε : ℝ, 0 < ε → ∃ m : ℤ, |(m : ℝ) - x| ≤ ε) :
    ∃ m : ℤ, x = (m : ℝ) := by
  choose m hm using fun n : ℕ => h (1 / (3 * (n + 1))) (by positivity)
  -- all the `m n` coincide
  have hconst : ∀ n, m n = m 0 := by
    intro n
    apply int_eq_of_abs_sub_lt_one
    have h1 : |(m n : ℝ) - (m 0 : ℝ)| ≤ |(m n : ℝ) - x| + |x - (m 0 : ℝ)| := by
      have h2 := abs_add_le ((m n : ℝ) - x) (x - (m 0 : ℝ))
      rwa [show ((m n : ℝ) - x) + (x - (m 0 : ℝ)) = (m n : ℝ) - (m 0 : ℝ) from by ring] at h2
    have h2 : |(m n : ℝ) - x| ≤ 1 / (3 * ((n : ℝ) + 1)) := by
      simpa using hm n
    have h3 : |x - (m 0 : ℝ)| ≤ 1 / 3 := by
      have h4 : |(m 0 : ℝ) - x| ≤ 1 / (3 * ((0 : ℕ) + 1)) := by simpa using hm 0
      rwa [abs_sub_comm, show (3 * (((0 : ℕ) : ℝ) + 1)) = 3 by norm_num] at h4
    have h4 : 1 / (3 * ((n : ℝ) + 1)) ≤ 1 / 3 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc |(m n : ℝ) - (m 0 : ℝ)| ≤ |(m n : ℝ) - x| + |x - (m 0 : ℝ)| := h1
      _ ≤ 1 / (3 * ((n : ℝ) + 1)) + 1 / 3 := add_le_add h2 h3
      _ ≤ 1 / 3 + 1 / 3 := by linarith
      _ < 1 := by norm_num
  refine ⟨m 0, ?_⟩
  have hsmall : ∀ ε : ℝ, 0 < ε → |(m 0 : ℝ) - x| ≤ ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_ge ((3 * ε)⁻¹)
    have h3ε : (0 : ℝ) < 3 * ε := by positivity
    have hb : (1 : ℝ) ≤ 3 * ε * ((n : ℝ) + 1) := by
      have h2 : (1 : ℝ) ≤ 3 * ε * (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hn (le_of_lt h3ε)
        rw [mul_inv_cancel₀ (ne_of_gt h3ε)] at hmul
        exact hmul
      nlinarith
    have hb' : |(m 0 : ℝ) - x| ≤ 1 / (3 * ((n : ℝ) + 1)) := by
      have := hm n
      rwa [hconst n] at this
    have : (1 : ℝ) / (3 * ((n : ℝ) + 1)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hz : |(m 0 : ℝ) - x| ≤ 0 := le_of_forall_pos_le_add fun ε hε => by simpa using hsmall ε hε
  have := abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
  linarith

/-! ### The cascade layer: integrality of every element of a dense 1-separated monoid -/

/-- **Steps (1)–(4) of the note, abstract monoid form.**

`s` enumerates a 1-separated multiplicative submonoid of `(0,∞)` containing `1` (as `s 0 = 1`),
`1 ≤ s (k+1) - s k` is the separation, `G k = s k - (k+1)` is the lag, `φ k j` is the index of
`s k * s j` (multiplicative closure).  The two *budgets* are the only analytic input (they are
what `N(x) = x + o(log x)` supplies, see `lag_of_counting` below):
`G J = o(J)` and `G (φ k J) = o(J)` for each fixed `k`.

Conclusion: **every element of `S` is an integer.**  (For the Beurling-integer set of `a` this
says every Beurling generator `a i` is an integer, since `a i ∈ S`; the dense case of Erdős 951
then follows from `target_of_generators_int`.)

NOTE: this does NOT say `S = ℕ`, and that is not true: for any set `P` of primes with `1 ∉ P`,
`S = ℕ \ P` is a 1-separated multiplicative submonoid with `N_S(x) = x - #(P ∩ [1,x])`, so
`N_S(x) = x + o(log x)` for a sparse `P`, although infinitely many integers are missing.
The missing-integer step (5) of the note is FALSE; only `S ⊆ ℤ` is available. -/
theorem integral_of_cascade (s : ℕ → ℝ) (G : ℕ → ℝ)
    (h0 : s 0 = 1)
    (hgap : ∀ k, 1 ≤ s (k + 1) - s k)
    (hG : ∀ k, s k = (k : ℝ) + 1 + G k)
    (φ : ℕ → ℕ → ℕ) (hφ : ∀ k j, s (φ k j) = s k * s j)
    (hgbud : ∀ ε : ℝ, 0 < ε → ∀ᶠ J in Filter.atTop, G J ≤ ε * J)
    (hdbud : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ J in Filter.atTop, G (φ k J) ≤ ε * J)
    (k : ℕ) : ∃ m : ℤ, s k = m := by
  -- `G 0 = 0`
  have hG0 : G 0 = 0 := by have h := hG 0; rw [h0] at h; push_cast at h; linarith
  -- increments of `G` are nonnegative, so `G` is monotone
  have hg : ∀ j, 0 ≤ G (j + 1) - G j := by
    intro j
    have h1 := hG (j + 1); have h2 := hG j; have h3 := hgap j
    push_cast at h1
    linarith
  have hGmono : Monotone G := monotone_nat_of_le_succ fun j => by linarith [hg j]
  -- `s` is strictly increasing and positive
  have hsm : StrictMono s := strictMono_nat_of_lt_succ fun j => by linarith [hgap j]
  have hspos : ∀ j, 0 < s j := by
    intro j
    have hm : G 0 ≤ G j := hGmono (Nat.zero_le j)
    have h := hG j
    push_cast at h
    linarith
  -- `φ k ·` is strictly increasing (hence so are the `G (φ k ·)`)
  have hφmono : ∀ j, φ k j < φ k (j + 1) := by
    intro j
    have h1 : s (φ k j) < s (φ k (j + 1)) := by
      rw [hφ k j, hφ k (j + 1)]
      have h2 := hgap j
      have h3 := hspos k
      nlinarith
    exact (hsm.lt_iff_lt).mp h1
  have hδ : ∀ j, 0 ≤ G (φ k (j + 1)) - G (φ k j) :=
    fun j => by have := hGmono (le_of_lt (hφmono j)); linarith
  -- the cascade identity (4.2)
  have hid : ∀ j, ((φ k (j + 1) : ℕ) : ℝ) - ((φ k j : ℕ) : ℝ)
      = s k * (s (j + 1) - s j) - (G (φ k (j + 1)) - G (φ k j)) := by
    intro j
    have e1 : ((φ k (j + 1) : ℕ) : ℝ) = s (φ k (j + 1)) - 1 - G (φ k (j + 1)) := by
      have := hG (φ k (j + 1)); linarith
    have e2 : ((φ k j : ℕ) : ℝ) = s (φ k j) - 1 - G (φ k j) := by
      have := hG (φ k j); linarith
    rw [e1, e2, hφ k (j + 1), hφ k j]; ring
  -- `s (j+1) - s j = 1 + (G (j+1) - G j)`
  have hstep : ∀ j, s (j + 1) - s j = 1 + (G (j + 1) - G j) := by
    intro j
    have h1 := hG (j + 1); have h2 := hG j
    push_cast at h1
    linarith
  -- for every `ε > 0` there is an integer within `(s k + 1) * ε` of `s k`
  have key : ∀ ε : ℝ, 0 < ε → ∃ m : ℤ, |(m : ℝ) - s k| ≤ (s k + 1) * ε := by
    intro ε hε
    have h4 : (0 : ℝ) < ε / 4 := by linarith
    obtain ⟨J1, hJ1⟩ := Filter.eventually_atTop.mp (hgbud (ε / 4) h4)
    obtain ⟨J2, hJ2⟩ := Filter.eventually_atTop.mp (hdbud k (ε / 4) h4)
    set J : ℕ := max (max J1 J2) 1 with hJ
    have hJJ1 : J1 ≤ J := le_trans (le_max_left _ _) (le_max_left _ _)
    have hJJ2 : J2 ≤ J := le_trans (le_max_right _ _) (le_max_left _ _)
    have hJ1' : G J ≤ ε / 4 * J := hJ1 J hJJ1
    have hJ2' : G (φ k J) ≤ ε / 4 * J := hJ2 J hJJ2
    have hJpos : (0 : ℝ) < J := by
      have : (0 : ℕ) < J := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
      exact_mod_cast this
    -- some `j < J` is good
    have hex : ∃ j ∈ Finset.range J, G (j + 1) - G j ≤ ε ∧ G (φ k (j + 1)) - G (φ k j) ≤ ε := by
      by_contra hcon
      have hcon' : ∀ j ∈ Finset.range J,
          ε < G (j + 1) - G j ∨ ε < G (φ k (j + 1)) - G (φ k j) := by
        intro j hj
        by_contra h
        push Not at h
        exact hcon ⟨j, hj, h.1, h.2⟩
      -- both partial sums are at most `ε/4 * J`
      have hsum1 : (∑ j ∈ Finset.range J, (G (j + 1) - G j)) ≤ ε / 4 * J := by
        rw [Finset.sum_range_sub]
        rw [hG0]; linarith
      have hsum2 : (∑ j ∈ Finset.range J, (G (φ k (j + 1)) - G (φ k j))) ≤ ε / 4 * J := by
        rw [Finset.sum_range_sub (fun j => G (φ k j))]
        have hφ0 : φ k 0 = k := hsm.injective (by rw [hφ k 0, h0, mul_one])
        rw [hφ0]
        have hGk : 0 ≤ G k := by have := hGmono (Nat.zero_le k); rw [hG0] at this; linarith
        linarith
      -- but every term of the sum of the two exceeds `ε`
      have hlower : ((J : ℕ) : ℝ) * ε
          ≤ ∑ j ∈ Finset.range J, ((G (j + 1) - G j) + (G (φ k (j + 1)) - G (φ k j))) := by
        have h1 : ((J : ℕ) : ℝ) * ε = ∑ _j ∈ Finset.range J, ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [h1]
        apply Finset.sum_le_sum
        intro j hj
        rcases hcon' j hj with h | h
        · linarith [hg j, hδ j]
        · linarith [hg j, hδ j]
      rw [Finset.sum_add_distrib] at hlower
      -- contradiction: `ε * J ≤ ε/4 * J + ε/4 * J = ε/2 * J < ε * J`
      nlinarith [hsum1, hsum2, hlower, hε, hJpos]
    obtain ⟨j, hj, hgj, hδj⟩ := hex
    refine ⟨(φ k (j + 1) : ℤ) - (φ k j : ℤ), ?_⟩
    have hcast : ((((φ k (j + 1) : ℤ) - (φ k j : ℤ)) : ℤ) : ℝ)
        = ((φ k (j + 1) : ℕ) : ℝ) - ((φ k j : ℕ) : ℝ) := by push_cast; ring
    have hsk : (1 : ℝ) ≤ s k := by
      have h := hG k
      have hm := hGmono (Nat.zero_le k)
      rw [hG0] at hm
      push_cast at h
      linarith
    rw [hcast, hid j, hstep j]
    have hrw : s k * (1 + (G (j + 1) - G j)) - (G (φ k (j + 1)) - G (φ k j)) - s k
        = s k * (G (j + 1) - G j) - (G (φ k (j + 1)) - G (φ k j)) := by ring
    rw [hrw]
    have hY : s k * (G (j + 1) - G j) + (G (φ k (j + 1)) - G (φ k j)) ≤ (s k + 1) * ε := by
      nlinarith [hgj, hδj, hsk]
    have h1 : |s k * (G (j + 1) - G j) - (G (φ k (j + 1)) - G (φ k j))|
        ≤ s k * (G (j + 1) - G j) + (G (φ k (j + 1)) - G (φ k j)) := by
      have := abs_sub_le_iff (a := s k * (G (j + 1) - G j))
        (b := G (φ k (j + 1)) - G (φ k j))
        (c := s k * (G (j + 1) - G j) + (G (φ k (j + 1)) - G (φ k j)))
      have h2 : s k * (G (j + 1) - G j) - (G (φ k (j + 1)) - G (φ k j))
          ≤ s k * (G (j + 1) - G j) + (G (φ k (j + 1)) - G (φ k j)) := by
        linarith [hδ j]
      have h3 : (G (φ k (j + 1)) - G (φ k j)) - s k * (G (j + 1) - G j)
          ≤ s k * (G (j + 1) - G j) + (G (φ k (j + 1)) - G (φ k j)) := by
        nlinarith [hg j, hsk]
      exact this.mpr ⟨h2, h3⟩
    linarith [h1, hY]
  -- convert to the exact squeeze hypothesis and apply `int_squeeze`
  apply int_squeeze
  intro δ hδ
  have hsk : (0 : ℝ) < s k + 2 := by have := hspos k; linarith
  obtain ⟨m, hm⟩ := key (δ / (s k + 2)) (by positivity)
  refine ⟨m, ?_⟩
  have : (s k + 1) * (δ / (s k + 2)) ≤ δ := by
    rw [mul_div_assoc']
    rw [div_le_iff₀ hsk]
    nlinarith [hspos k]
  linarith

end OA951Rig

namespace OA951Dense

variable {a : ℕ → ℝ}

lemma one_mem : (1 : ℝ) ∈ BeurlingIntegers a := ⟨0, by simp⟩

lemma generators_pos (hfirst : 1 < a 0) (hmono : StrictMono a) : ∀ i : ℕ, 0 < a i :=
  fun i => lt_of_lt_of_le (lt_trans zero_lt_one hfirst) (hmono.monotone (Nat.zero_le i))

lemma mem_pos (hfirst : 1 < a 0) (hmono : StrictMono a) :
    ∀ x ∈ BeurlingIntegers a, 0 < x := by
  rintro _ ⟨v, rfl⟩
  exact Finset.prod_pos fun i _ => pow_pos (generators_pos hfirst hmono i) _

lemma sep_of_prop (hsep : Erdos951.Erdos951Prop a) :
    ∀ x ∈ BeurlingIntegers a, ∀ y ∈ BeurlingIntegers a, x ≠ y → 1 ≤ |x - y| := by
  rintro x ⟨k, rfl⟩ y ⟨l, rfl⟩ hne
  exact hsep k l fun e => hne (by rw [e])

lemma one_le_mem (hfirst : 1 < a 0) (hmono : StrictMono a) (hsep : Erdos951.Erdos951Prop a)
    {x : ℝ} (hx : x ∈ BeurlingIntegers a) : 1 ≤ x := by
  rcases lt_or_ge x 1 with h | h
  · exfalso
    have h1 : 1 ≤ |x - 1| := sep_of_prop hsep x hx 1 one_mem (ne_of_lt h)
    rw [abs_of_neg (by linarith)] at h1
    have hpos := mem_pos hfirst hmono x hx
    linarith
  · exact h

lemma unbounded (hfirst : 1 < a 0) : ∀ B : ℝ, ∃ x ∈ BeurlingIntegers a, B < x := by
  intro B
  have h2 : 1 < a 0 := hfirst
  have htend : Tendsto (fun k : ℕ => a 0 ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h2
  obtain ⟨k, hk⟩ := (tendsto_atTop_atTop.mp htend) (B + 1)
  have hB : B < a 0 ^ k := by
    have := hk k le_rfl
    linarith
  exact ⟨a 0 ^ k, ⟨Finsupp.single 0 k, by simp [beurlingInteger]⟩, hB⟩

/-- A bounded 1-separated set of generalized integers is finite. -/
lemma finite_le (hfirst : 1 < a 0) (hmono : StrictMono a) (hsep : Erdos951.Erdos951Prop a)
    (M : ℝ) : {x ∈ BeurlingIntegers a | x ≤ M}.Finite := by
  have hpos := mem_pos hfirst hmono
  have hsep' := sep_of_prop hsep
  have hinj : Set.InjOn (fun x : ℝ => ⌊x⌋₊) {x ∈ BeurlingIntegers a | x ≤ M} := by
    intro x hx y hy hxy
    by_contra hne
    have hx' : x ∈ BeurlingIntegers a := hx.1
    have hy' : y ∈ BeurlingIntegers a := hy.1
    have h1 : 1 ≤ |x - y| := hsep' x hx' y hy' hne
    have hx0 : 0 ≤ x := (hpos x hx').le
    have hy0 : 0 ≤ y := (hpos y hy').le
    have hxf : (⌊x⌋₊ : ℝ) ≤ x ∧ x < (⌊x⌋₊ : ℝ) + 1 :=
      (Nat.floor_eq_iff hx0).mp rfl
    have hyf : (⌊y⌋₊ : ℝ) ≤ y ∧ y < (⌊y⌋₊ : ℝ) + 1 :=
      (Nat.floor_eq_iff hy0).mp rfl
    have hxy' : ⌊x⌋₊ = ⌊y⌋₊ := hxy
    rw [hxy'] at hxf
    have : |x - y| < 1 := by
      rcases le_total x y with hle | hge
      · rw [abs_of_nonpos (by linarith)]; linarith [hxf.2, hyf.1]
      · rw [abs_of_nonneg (by linarith)]; linarith [hyf.2, hxf.1]
    linarith
  refine Set.Finite.of_finite_image ?_ hinj
  refine (Set.finite_lt_nat (⌊M⌋₊ + 1)).subset ?_
  rintro n ⟨x, hx, rfl⟩
  exact Nat.lt_succ_of_le (Nat.floor_mono hx.2)

end OA951Dense

namespace OA951Dense

section Enum

variable {a : ℕ → ℝ}
variable (hfirst : 1 < a 0) (hmono : StrictMono a) (hsep : Erdos951.Erdos951Prop a)

/-- The finite set of generalized integers in `(y, C]` used to define `nextAbove`. -/
private noncomputable def nextAboveSet (y : ℝ) : Finset ℝ :=
  let t : ℝ := Classical.choose (unbounded (a := a) hfirst y)
  let C : ℕ := ⌈t⌉₊ + 1
  (finite_le hfirst hmono hsep (C : ℝ)).toFinset.filter (fun x => y < x)

private lemma nextAboveSet_nonempty (y : ℝ) : (nextAboveSet hfirst hmono hsep y).Nonempty := by
  classical
  set t : ℝ := Classical.choose (unbounded (a := a) hfirst y) with ht_def
  set C : ℕ := ⌈t⌉₊ + 1 with hC_def
  have ht : t ∈ BeurlingIntegers a ∧ y < t := Classical.choose_spec (unbounded (a := a) hfirst y)
  have htC : t ≤ (C : ℝ) := by
    have h1 : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    have h2 : (⌈t⌉₊ : ℝ) ≤ (C : ℝ) := by exact_mod_cast Nat.le_succ ⌈t⌉₊
    linarith
  refine ⟨t, Finset.mem_filter.mpr ⟨?_, ht.2⟩⟩
  exact (finite_le hfirst hmono hsep (C : ℝ)).mem_toFinset.mpr ⟨ht.1, htC⟩

/-- The least generalized integer strictly above `y`. -/
private noncomputable def nextAbove (y : ℝ) : ℝ :=
  (nextAboveSet hfirst hmono hsep y).min' (nextAboveSet_nonempty hfirst hmono hsep y)

private lemma nextAbove_mem (y : ℝ) : nextAbove hfirst hmono hsep y ∈ BeurlingIntegers a := by
  classical
  unfold nextAbove nextAboveSet
  set t : ℝ := Classical.choose (unbounded (a := a) hfirst y) with ht_def
  set C : ℕ := ⌈t⌉₊ + 1 with hC_def
  have hm : ((finite_le hfirst hmono hsep (C : ℝ)).toFinset.filter (fun x => y < x)).min'
      (nextAboveSet_nonempty hfirst hmono hsep y) ∈
      (finite_le hfirst hmono hsep (C : ℝ)).toFinset.filter (fun x => y < x) :=
    Finset.min'_mem _ _
  exact (finite_le hfirst hmono hsep (C : ℝ)).mem_toFinset.mp (Finset.mem_filter.mp hm).1 |>.1

private lemma nextAbove_gt (y : ℝ) : y < nextAbove hfirst hmono hsep y := by
  classical
  unfold nextAbove nextAboveSet
  set t : ℝ := Classical.choose (unbounded (a := a) hfirst y) with ht_def
  set C : ℕ := ⌈t⌉₊ + 1 with hC_def
  have hm : ((finite_le hfirst hmono hsep (C : ℝ)).toFinset.filter (fun x => y < x)).min'
      (nextAboveSet_nonempty hfirst hmono hsep y) ∈
      (finite_le hfirst hmono hsep (C : ℝ)).toFinset.filter (fun x => y < x) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hm).2

private lemma nextAbove_le (y : ℝ) {x : ℝ} (hx : x ∈ BeurlingIntegers a) (hxy : y < x) :
    nextAbove hfirst hmono hsep y ≤ x := by
  classical
  unfold nextAbove nextAboveSet
  set t : ℝ := Classical.choose (unbounded (a := a) hfirst y) with ht_def
  set C : ℕ := ⌈t⌉₊ + 1 with hC_def
  set T : Finset ℝ := (finite_le hfirst hmono hsep (C : ℝ)).toFinset.filter (fun x => y < x) with hT_def
  have hmin : T.min' (nextAboveSet_nonempty hfirst hmono hsep y) ≤ x := by
    by_cases hxC : x ≤ (C : ℝ)
    · exact Finset.min'_le _ _ (Finset.mem_filter.mpr
        ⟨(finite_le hfirst hmono hsep (C : ℝ)).mem_toFinset.mpr ⟨hx, hxC⟩, hxy⟩)
    · have hb : T.min' (nextAboveSet_nonempty hfirst hmono hsep y) ≤ (C : ℝ) := by
        have hm : T.min' (nextAboveSet_nonempty hfirst hmono hsep y) ∈ T := Finset.min'_mem _ _
        exact (finite_le hfirst hmono hsep (C : ℝ)).mem_toFinset.mp (Finset.mem_filter.mp hm).1 |>.2
      linarith
  exact hmin

/-- The increasing enumeration of the generalized integers. -/
private noncomputable def enumAux : ℕ → ℝ
  | 0 => 1
  | (k + 1) => nextAbove hfirst hmono hsep (enumAux k)

private lemma enumAux_zero : enumAux hfirst hmono hsep 0 = 1 := rfl

private lemma enumAux_mem : ∀ k, enumAux hfirst hmono hsep k ∈ BeurlingIntegers a
  | 0 => one_mem
  | (k + 1) => nextAbove_mem hfirst hmono hsep _

private lemma enumAux_lt : ∀ k, enumAux hfirst hmono hsep k < enumAux hfirst hmono hsep (k + 1) :=
  fun k => nextAbove_gt hfirst hmono hsep _

private lemma enumAux_gap : ∀ k, 1 ≤ enumAux hfirst hmono hsep (k + 1) - enumAux hfirst hmono hsep k := by
  intro k
  have hsep' := sep_of_prop (a := a) hsep
  have := hsep' _ (enumAux_mem hfirst hmono hsep k) _ (enumAux_mem hfirst hmono hsep (k + 1))
    (ne_of_lt (enumAux_lt hfirst hmono hsep k))
  rw [abs_sub_comm, abs_of_nonneg (by linarith [enumAux_lt hfirst hmono hsep k])] at this
  exact this

private lemma enumAux_mono : StrictMono (enumAux hfirst hmono hsep) :=
  strictMono_nat_of_lt_succ (enumAux_lt hfirst hmono hsep)

private lemma enumAux_least : ∀ k, ∀ x ∈ BeurlingIntegers a,
    enumAux hfirst hmono hsep k < x → enumAux hfirst hmono hsep (k + 1) ≤ x
  | 0, x, hx, h => nextAbove_le hfirst hmono hsep 1 hx (by simpa [enumAux_zero] using h)
  | (k + 1), x, hx, h => nextAbove_le hfirst hmono hsep _ hx h

private lemma enumAux_exists_above : ∀ x : ℝ, ∃ k, x < enumAux hfirst hmono hsep k := by
  intro x
  have hle : ∀ k : ℕ, (k : ℝ) + 1 ≤ enumAux hfirst hmono hsep k := by
    intro k
    induction k with
    | zero => simp [enumAux_zero]
    | succ k ih =>
      have := enumAux_gap hfirst hmono hsep k
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt x
  refine ⟨k, ?_⟩
  linarith [hle k]

private lemma enumAux_surj : ∀ x ∈ BeurlingIntegers a, ∃ k, enumAux hfirst hmono hsep k = x := by
  intro x hx
  obtain ⟨k', hk'⟩ := enumAux_exists_above hfirst hmono hsep x
  let P : ℕ → Prop := fun k => x < enumAux hfirst hmono hsep k
  have hex : ∃ k, P k := ⟨k', hk'⟩
  let k0 := Nat.find hex
  have hk0 : P k0 := Nat.find_spec hex
  have hk0min : ∀ j < k0, ¬ P j := fun j hj => Nat.find_min hex hj
  have hk0pos : 0 < k0 := by
    rcases Nat.eq_zero_or_pos k0 with h | h
    · exfalso
      have h1 : x < (1 : ℝ) := by
        have := hk0
        rw [h] at this
        simpa [P, enumAux_zero] using this
      have hx1 : 1 ≤ x := one_le_mem hfirst hmono hsep hx
      linarith
    · exact h
  obtain ⟨m, hm⟩ : ∃ m, k0 = m + 1 := ⟨k0 - 1, by omega⟩
  have hprev : ¬ P m := hk0min m (by omega)
  have hle : enumAux hfirst hmono hsep m ≤ x := by
    have h' : ¬ (x < enumAux hfirst hmono hsep m) := hprev
    exact le_of_not_gt h'
  have hxlt : enumAux hfirst hmono hsep m < x → enumAux hfirst hmono hsep (m + 1) ≤ x :=
    enumAux_least hfirst hmono hsep m x hx
  have hkey : enumAux hfirst hmono hsep m = x := by
    by_contra hne
    have hlt : enumAux hfirst hmono hsep m < x := lt_of_le_of_ne hle hne
    have hge := hxlt hlt
    have hlt2 : x < enumAux hfirst hmono hsep (m + 1) := by
      have h := hk0
      change x < enumAux hfirst hmono hsep k0 at h
      rwa [show enumAux hfirst hmono hsep k0 = enumAux hfirst hmono hsep (m + 1) from by rw [hm]] at h
    linarith
  exact ⟨m, hkey⟩

end Enum

end OA951Dense

namespace OA951Dense

section Dense

variable {a : ℕ → ℝ}

/-- The set of generalized integers up to `x` and the set of exponent vectors up to `x` have the
same cardinality (1-separation makes the exponent map injective). -/
private lemma ncard_bridge (hsep : Erdos951.Erdos951Prop a) (x : ℝ) :
    {u ∈ BeurlingIntegers a | u ≤ x}.ncard = {v : ℕ →₀ ℕ | beurlingInteger a v ≤ x}.ncard := by
  have hinj : Function.Injective (beurlingInteger a) := by
    intro v w hvw
    by_contra hne
    have h := hsep v w hne
    rw [hvw] at h
    simp at h
    linarith
  have hset : {u ∈ BeurlingIntegers a | u ≤ x} = beurlingInteger a '' {v | beurlingInteger a v ≤ x} := by
    ext u
    constructor
    · rintro ⟨⟨v, rfl⟩, hvx⟩
      exact ⟨v, hvx, rfl⟩
    · rintro ⟨v, hvx, rfl⟩
      exact ⟨⟨v, rfl⟩, hvx⟩
  rw [hset, Set.ncard_image_of_injective _ hinj]

/-- The index equals the counting function at the enumerated element. -/
private lemma count_enum (hfirst : 1 < a 0) (hmono : StrictMono a)
    (hsep : Erdos951.Erdos951Prop a) (k : ℕ) :
    {v : ℕ →₀ ℕ | beurlingInteger a v ≤ enumAux hfirst hmono hsep k}.ncard = k + 1 := by
  classical
  rw [← ncard_bridge hsep]
  have hset : {u ∈ BeurlingIntegers a | u ≤ enumAux hfirst hmono hsep k} =
      ↑((Finset.range (k + 1)).image (enumAux hfirst hmono hsep)) := by
    ext u
    constructor
    · rintro ⟨hu, hux⟩
      obtain ⟨j, hj⟩ := enumAux_surj hfirst hmono hsep u hu
      have hjk : j ≤ k := by
        by_contra hgt
        have hlt : enumAux hfirst hmono hsep k < enumAux hfirst hmono hsep j :=
          enumAux_mono hfirst hmono hsep (by omega)
        rw [hj] at hlt
        linarith
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), hj⟩)
    · intro hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      have hjk : j ≤ k := by
        have hj' := Finset.mem_range.mp hj
        omega
      exact ⟨enumAux_mem hfirst hmono hsep j,
        (enumAux_mono hfirst hmono hsep).monotone hjk⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective]
  · simp
  · exact (enumAux_mono hfirst hmono hsep).injective

end Dense

end OA951Dense

namespace OA951Dense

section Budget

variable {a : ℕ → ℝ}
variable (hfirst : 1 < a 0) (hmono : StrictMono a) (hsep : Erdos951.Erdos951Prop a)

/-- The density hypothesis in eventual relative form. -/
private lemma density_rel
    (hdense : (fun x : ℝ => (({v : ℕ →₀ ℕ | beurlingInteger a v ≤ x}.ncard : ℝ) - x))
      =o[atTop] Real.log) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |(({v : ℕ →₀ ℕ | beurlingInteger a v ≤ x}.ncard : ℝ) - x)| ≤ ε * x := by
  intro ε hε
  have h1 : ∀ᶠ x : ℝ in atTop,
      ‖(({v : ℕ →₀ ℕ | beurlingInteger a v ≤ x}.ncard : ℝ) - x)‖ ≤ ε * ‖Real.log x‖ :=
    hdense.bound hε
  filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1)] at hx
  refine le_trans hx ?_
  have hlog : Real.log x ≤ x := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)
    linarith
  nlinarith

/-- `G k = s k - (k+1)` is nonnegative. -/
private lemma G_nonneg (k : ℕ) :
    0 ≤ enumAux hfirst hmono hsep k - ((k : ℝ) + 1) := by
  have hle : ((k : ℝ) + 1) ≤ enumAux hfirst hmono hsep k := by
    induction k with
    | zero => simp [enumAux_zero]
    | succ k ih =>
      have := enumAux_gap hfirst hmono hsep k
      push_cast
      linarith
  linarith

/-- First budget: `G J ≤ ε J` eventually. -/
private lemma budget_g
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |(({v : ℕ →₀ ℕ | beurlingInteger a v ≤ x}.ncard : ℝ) - x)| ≤ ε * x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop,
      enumAux hfirst hmono hsep J - ((J : ℝ) + 1) ≤ ε * J := by
  intro ε hε
  have hε0 : 0 < min (1 / 2 : ℝ) (ε / 4) := by positivity
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (hd _ hε0)
  have hXk : ∀ᶠ k : ℕ in atTop, X ≤ enumAux hfirst hmono hsep k := by
    apply Filter.eventually_atTop.mpr
    refine ⟨Nat.ceil X, fun k hk => ?_⟩
    have h1 : X ≤ (Nat.ceil X : ℝ) := Nat.le_ceil X
    have h2 : (Nat.ceil X : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h3 : ((k : ℝ) + 1) ≤ enumAux hfirst hmono hsep k := by linarith [G_nonneg hfirst hmono hsep k]
    linarith
  filter_upwards [hXk, eventually_ge_atTop (1 : ℕ)] with k hkX hk1
  have hb := hX _ hkX
  have hNs : ({v : ℕ →₀ ℕ | beurlingInteger a v ≤ enumAux hfirst hmono hsep k}.ncard : ℝ)
      = (k : ℝ) + 1 := by
    rw [count_enum hfirst hmono hsep k]
    push_cast
    rfl
  rw [hNs] at hb
  have hG := G_nonneg hfirst hmono hsep k
  have habs : |((k : ℝ) + 1) - enumAux hfirst hmono hsep k|
      = enumAux hfirst hmono hsep k - ((k : ℝ) + 1) := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [habs] at hb
  have hmin1 : min (1 / 2 : ℝ) (ε / 4) ≤ ε / 4 := min_le_right _ _
  have hmin2 : min (1 / 2 : ℝ) (ε / 4) ≤ 1 / 2 := min_le_left _ _
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  nlinarith [hb, hG, hmin1, hmin2, hε, hk1']

/-- Second budget: `G (φ k J) ≤ ε J` eventually. -/
private lemma budget_delta (φ : ℕ → ℕ → ℕ) (hφ : ∀ k j, enumAux hfirst hmono hsep (φ k j)
      = enumAux hfirst hmono hsep k * enumAux hfirst hmono hsep j)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |(({v : ℕ →₀ ℕ | beurlingInteger a v ≤ x}.ncard : ℝ) - x)| ≤ ε * x) :
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop,
      enumAux hfirst hmono hsep (φ k J) - ((φ k J : ℕ) + 1 : ℝ) ≤ ε * J := by
  intro k ε hε
  have hsk1 : (1 : ℝ) ≤ enumAux hfirst hmono hsep k := by
    linarith [G_nonneg hfirst hmono hsep k]
  have hskpos : 0 < enumAux hfirst hmono hsep k := by linarith
  have hε0 : 0 < ε / (8 * enumAux hfirst hmono hsep k) := by positivity
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (hd _ hε0)
  obtain ⟨J1, hJ1⟩ := Filter.eventually_atTop.mp (budget_g hfirst hmono hsep hd 1 one_pos)
  -- `s J ≤ 2 (J+1)` for `J ≥ J1`
  have hsJ : ∀ J : ℕ, J1 ≤ J → enumAux hfirst hmono hsep J ≤ 2 * ((J : ℝ) + 1) := by
    intro J hJ
    have hGJ := hJ1 J hJ
    have hG := G_nonneg hfirst hmono hsep J
    nlinarith
  -- `φ k J ≥ J`
  have hphiJ : ∀ J : ℕ, J ≤ φ k J := by
    intro J
    by_contra hlt
    have hlt' : φ k J < J := by omega
    have h1 := enumAux_mono hfirst hmono hsep hlt'
    rw [hφ k J] at h1
    have hsJpos : 0 < enumAux hfirst hmono hsep J := by linarith [G_nonneg hfirst hmono hsep J]
    have h2 : enumAux hfirst hmono hsep J ≤ enumAux hfirst hmono hsep k * enumAux hfirst hmono hsep J := by
      simpa using mul_le_mul_of_nonneg_right hsk1 hsJpos.le
    linarith
  -- the density argument is large enough
  have harg : ∀ J : ℕ, Nat.ceil X ≤ J → X ≤ enumAux hfirst hmono hsep (φ k J) := by
    intro J hJ
    have h1 : X ≤ (Nat.ceil X : ℝ) := Nat.le_ceil X
    have h2 : (Nat.ceil X : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    have h3 : (J : ℝ) ≤ (φ k J : ℝ) := by exact_mod_cast hphiJ J
    have h4 : (φ k J : ℝ) ≤ enumAux hfirst hmono hsep (φ k J) - 1 := by
      linarith [G_nonneg hfirst hmono hsep (φ k J)]
    linarith
  filter_upwards [eventually_ge_atTop (max J1 (Nat.ceil X)), eventually_ge_atTop (1 : ℕ)] with J hJ hJ1'
  have hJa : J1 ≤ J := le_trans (le_max_left _ _) hJ
  have hJb : Nat.ceil X ≤ J := le_trans (le_max_right _ _) hJ
  have hb := hX _ (harg J hJb)
  have hNs : ({v : ℕ →₀ ℕ | beurlingInteger a v ≤ enumAux hfirst hmono hsep (φ k J)}.ncard : ℝ)
      = (φ k J : ℕ) + 1 := by
    rw [count_enum hfirst hmono hsep (φ k J)]
    push_cast
    rfl
  rw [hNs] at hb
  have hG := G_nonneg hfirst hmono hsep (φ k J)
  have habs : |((φ k J : ℕ) + 1 : ℝ) - enumAux hfirst hmono hsep (φ k J)|
      = enumAux hfirst hmono hsep (φ k J) - ((φ k J : ℕ) + 1 : ℝ) := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [habs] at hb
  have hsphi : enumAux hfirst hmono hsep (φ k J)
      = enumAux hfirst hmono hsep k * enumAux hfirst hmono hsep J := hφ k J
  have hbig : enumAux hfirst hmono hsep (φ k J) ≤ enumAux hfirst hmono hsep k * (2 * ((J : ℝ) + 1)) := by
    rw [hsphi]
    have h := hsJ J hJa
    nlinarith [hskpos.le, h]
  have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1'
  have hchain : enumAux hfirst hmono hsep (φ k J) - ((φ k J : ℕ) + 1 : ℝ)
      ≤ (ε / 8) * (2 * ((J : ℝ) + 1)) := by
    refine le_trans hb ?_
    have hstep : ε / (8 * enumAux hfirst hmono hsep k)
        * enumAux hfirst hmono hsep (φ k J)
        ≤ ε / (8 * enumAux hfirst hmono hsep k)
          * (enumAux hfirst hmono hsep k * (2 * ((J : ℝ) + 1))) := by
      exact mul_le_mul_of_nonneg_left hbig hε0.le
    refine le_trans hstep ?_
    have hfin : ε / (8 * enumAux hfirst hmono hsep k)
        * (enumAux hfirst hmono hsep k * (2 * ((J : ℝ) + 1)))
        = (ε / 8) * (2 * ((J : ℝ) + 1)) := by
      have hne : enumAux hfirst hmono hsep k ≠ 0 := hskpos.ne'
      field_simp
    rw [hfin]
  nlinarith [hchain, hJ1r, hε]

end Budget

end OA951Dense

namespace OA951Dense

section Assemble

variable {a : ℕ → ℝ}

/-- **NL5 dense case, generator integrality.** If the generalized integers of a 1-separated system
are dense (`N_a(x) = x + o(log x)`), then every generator `a i` is a nonnegative integer. -/
private theorem dense_generators_int (a : ℕ → ℝ) (hfirst : 1 < a 0) (hmono : StrictMono a)
    (hsep : Erdos951.Erdos951Prop a)
    (hdense : (fun x : ℝ => (({v : ℕ →₀ ℕ | beurlingInteger a v ≤ x}.ncard : ℝ) - x))
      =o[atTop] Real.log) :
    ∀ i : ℕ, ∃ m : ℕ, a i = (m : ℝ) := by
  have hd := density_rel (a := a) hdense
  intro i
  let φ : ℕ → ℕ → ℕ := fun k j => (enumAux_surj (a := a) hfirst hmono hsep
    (enumAux (a := a) hfirst hmono hsep k * enumAux (a := a) hfirst hmono hsep j)
    (mul_mem_beurling (enumAux_mem (a := a) hfirst hmono hsep k)
      (enumAux_mem (a := a) hfirst hmono hsep j))).choose
  have hφ : ∀ k j, enumAux (a := a) hfirst hmono hsep (φ k j)
      = enumAux (a := a) hfirst hmono hsep k * enumAux (a := a) hfirst hmono hsep j := by
    intro k j
    exact (enumAux_surj (a := a) hfirst hmono hsep _
      (mul_mem_beurling (enumAux_mem (a := a) hfirst hmono hsep k)
        (enumAux_mem (a := a) hfirst hmono hsep j))).choose_spec
  obtain ⟨k, hk⟩ := enumAux_surj (a := a) hfirst hmono hsep (a i) (generator_mem_beurling a i)
  obtain ⟨m, hm⟩ := OA951Rig.integral_of_cascade
    (s := enumAux (a := a) hfirst hmono hsep)
    (G := fun J => enumAux (a := a) hfirst hmono hsep J - ((J : ℝ) + 1))
    (enumAux_zero (a := a) hfirst hmono hsep)
    (fun k => enumAux_gap (a := a) hfirst hmono hsep k)
    (fun k => by ring) φ hφ
    (budget_g (a := a) hfirst hmono hsep hd)
    (budget_delta (a := a) hfirst hmono hsep φ hφ hd) k
  have hpos : (0 : ℝ) < (m : ℝ) := by
    rw [← hm]
    have h := mem_pos hfirst hmono (a i) (generator_mem_beurling a i)
    simpa [hk] using h
  have hm0 : 0 ≤ m := by exact_mod_cast hpos.le
  refine ⟨m.toNat, ?_⟩
  rw [← hk]
  have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    have h2 : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0
    exact_mod_cast h2
  rw [hm, ← hcast]

end Assemble

end OA951Dense

/-- The dense-integrality case is a theorem, not an assumption. -/
theorem H1_proof : H1 := by
  intro a hfirst hmono hsep hdense
  exact OA951Dense.dense_generators_int a hfirst hmono hsep hdense

/-! ## The dense case, proved from `H1` -/

private theorem dense_case (a : ℕ → ℝ) (hfirst : 1 < a 0) (hmono : StrictMono a)
    (hsep : Erdos951.Erdos951Prop a)
    (hdense : ((fun x => ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ x}.ncard : ℝ) - x) =o[atTop] Real.log)) :
    ∀ᶠ x : ℝ in atTop, {i : ℕ | a i ≤ x}.ncard ≤ π ⌊x⌋₊ :=
  target_of_generators_int a hfirst hmono hsep (H1_proof a hfirst hmono hsep hdense)

/-! ## The reduction -/

theorem main : H1 → H2 → type_of% @Erdos951.erdos_951 := by
  intro _ h2 a hfirst hmono hsep
  by_cases hd : ((fun x => ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ x}.ncard : ℝ) - x) =o[atTop] Real.log)
  · exact dense_case a hfirst hmono hsep hd
  · exact h2 a hfirst hmono hsep hd

end OMA.R_Erdos951_erdos_951_R3
