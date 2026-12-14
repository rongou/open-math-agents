import FormalConjectures.GreensOpenProblems.«31»
import Mathlib

/-!
# Green's problem 31 (abelian): rank split of the Babai–Sós Sidon question

Target (open): every finite abelian group `G` of order `n` has a group-Sidon (Babai–Sós) subset
`S ⊆ G` with `|S| ≥ 0.01 * √n`.

The structure theorem writes `G ≃ ∏_{i : Fin r} ZMod (d i)` with `d i ≥ 2`. Put
`L = ∏_{i} ((d i + 1) / 2)` (natural division, i.e. `⌈d i / 2⌉`). The *digit projection*
`digit_reflection` (below, from the merged reduction `Green31.green_31.variants.abelian.R1`)
pushes an integer Sidon set in `[0, L)` into the product `∏ ZMod (d i)`, and `digit_witness`
turns an integer Sidon set `A ⊆ [0, L)` with `L ≤ 4 |A|²` (Erdős–Turán, proved below) into a
group-Sidon `S ⊆ G` with `0.01 * √|G| ≤ |S|` **provided** `|G| ≤ 2500 L`.

`H1` is exactly that low-rank case. It is **proved in this file** (`case_low_rank`), so it is not
an extra hypothesis. Since `L ≥ |G| / 2^r` for `r` factors, `H1` covers, unconditionally:

* every cyclic group (`r = 1`, `L ≥ n/2`), in particular `ZMod p` for every prime `p`;
* every finite abelian group possessing a decomposition with `r ≤ 11` invariant factors
  (`|G| ≤ 2^11 L = 2048 L < 2500 L`), e.g. all groups of rank at most 11.

`H2` is the remaining high-rank case `2500 L < |G|`. It is strictly weaker than the target (it
only speaks about groups that admit such a decomposition) and its hypothesis is non-vacuous:
for `G = (ZMod 3)^20` one has `n = 3^20 = 3486784401`, `L = 2^20 = 1048576` and
`2500 L = 2621440000 < n`.

Credit: `digit_reflection`, `size_of_square` and the shape of `digit_witness` are the merged
reduction `reductions/Green31.green_31.variants.abelian.R1.lean`; the Erdős–Turán construction is
the step proof `proofs/Green31.green_31.variants.abelian.R1.H1.lean` (Erdős–Turán 1941). Both are re-proved here so that this file is
self-contained (join.txt: only Mathlib imports after the target module). This file isolates the
rank split.
-/

-- Reduction Green31.green_31.variants.abelian.R2 of Ben Green's Open Problem 31 — abelian
-- Credit: @MBimrose

namespace Lead7ET

namespace ET

/-- The Erdős–Turán map. -/

theorem et_sidon (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (a b c d : ℕ) (ha : a < p)
    (hc : c < p) (hd : d < p) (h : 2 * p * a + a ^ 2 % p + (2 * p * b + b ^ 2 % p) =
      2 * p * c + c ^ 2 % p + (2 * p * d + d ^ 2 % p)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hra : a ^ 2 % p < p := Nat.mod_lt _ hp.pos
  have hrb : b ^ 2 % p < p := Nat.mod_lt _ hp.pos
  have hrc : c ^ 2 % p < p := Nat.mod_lt _ hp.pos
  have hrd : d ^ 2 % p < p := Nat.mod_lt _ hp.pos
  have hsum : a + b = c + d := by
    rcases lt_trichotomy (a + b) (c + d) with hlt | heq | hgt
    · have h1 : 2 * p * (a + b + 1) ≤ 2 * p * (c + d) := Nat.mul_le_mul_left _ hlt
      linarith [Nat.zero_le (c ^ 2 % p), Nat.zero_le (d ^ 2 % p)]
    · exact heq
    · have h1 : 2 * p * (c + d + 1) ≤ 2 * p * (a + b) := Nat.mul_le_mul_left _ hgt
      linarith [Nat.zero_le (a ^ 2 % p), Nat.zero_le (b ^ 2 % p)]
  have hrem : a ^ 2 % p + b ^ 2 % p = c ^ 2 % p + d ^ 2 % p := by
    have h1 : 2 * p * (a + b) = 2 * p * (c + d) := by rw [hsum]
    linarith
  have hs : (a : ZMod p) + b = c + d := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hsum
  have hq : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = (c : ZMod p) ^ 2 + (d : ZMod p) ^ 2 := by
    have h1 := congrArg (Nat.cast : ℕ → ZMod p) hrem
    simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] at h1
    exact h1
  have hfact : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    have h3 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h1
    have h4 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h3
    have h5 : 2 ≤ p := hp.two_le
    omega
  have hz : ((a : ZMod p) - c) * ((a : ZMod p) - d) = 0 := by
    have h1 : (2 : ZMod p) * (((a : ZMod p) - c) * ((a : ZMod p) - d)) = 0 := by
      linear_combination ((a : ZMod p) - b - c - d) * hs + hq
    exact (mul_eq_zero.mp h1).resolve_left h2
  rcases mul_eq_zero.mp hz with h0 | h0
  · have h1 : a = c :=
      ((ZMod.natCast_eq_natCast_iff a c p).mp (sub_eq_zero.mp h0)).eq_of_lt_of_lt ha hc
    left
    exact ⟨h1, by omega⟩
  · have h1 : a = d :=
      ((ZMod.natCast_eq_natCast_iff a d p).mp (sub_eq_zero.mp h0)).eq_of_lt_of_lt ha hd
    right
    exact ⟨h1, by omega⟩

theorem small_one : IsSidon ((({0} : Finset ℕ)) : Set ℕ) := by
  intro i₁ h1 j₁ h2 i₂ h3 j₂ h4 _
  rw [Finset.mem_coe, Finset.mem_singleton] at h1 h2 h3 h4
  omega

theorem small_two : IsSidon ((({0, 1} : Finset ℕ)) : Set ℕ) := by
  intro i₁ h1 j₁ h2 i₂ h3 j₂ h4 h
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
  omega

theorem sidon_exists : ∀ L : ℕ, 0 < L → ∃ A : Finset ℕ,
    A ⊆ Finset.range L ∧ IsSidon (A : Set ℕ) ∧ L ≤ 4 * A.card ^ 2 := by
  intro L hL
  by_cases hsmall : L ≤ 16
  · by_cases hone : L = 1
    · refine ⟨{0}, ?_, small_one, ?_⟩
      · intro x hx
        rw [Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        omega
      · rw [Finset.card_singleton]
        omega
    · refine ⟨{0, 1}, ?_, small_two, ?_⟩
      · intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        omega
      · rw [Finset.card_pair (by norm_num)]
        omega
  · obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    have hs1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hs2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hs4 : 4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    obtain ⟨m, hm⟩ : ∃ m, m = Nat.sqrt n / 2 := ⟨_, rfl⟩
    have hm1 : 2 * m ≤ Nat.sqrt n := by omega
    have hm2 : Nat.sqrt n + 1 ≤ 2 * m + 2 := by omega
    have hm3 : 2 ≤ m := by omega
    have h4m : 4 * m * m ≤ n := by
      have h1 : 2 * m * (2 * m) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hm1 hm1
      nlinarith
    have hbig : n + 1 ≤ (2 * m + 2) * (2 * m + 2) := by
      have h1 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ (2 * m + 2) * (2 * m + 2) :=
        Nat.mul_le_mul hm2 hm2
      omega
    obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    have hodd : p ≠ 2 := by omega
    have hne : p ≠ 2 * m := by
      intro h0
      have h1 : 2 ∣ p := by
        rw [h0]
        exact dvd_mul_right 2 m
      exact hodd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h1).symm
    have hp3 : p ≤ 2 * m - 1 := by omega
    have hcard : ((Finset.range (m + 1)).image (fun k => 2 * p * k + k ^ 2 % p)).card = m + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      have ha' : a < p := by
        have := Finset.mem_range.mp (Finset.mem_coe.mp ha)
        omega
      have hb' : b < p := by
        have := Finset.mem_range.mp (Finset.mem_coe.mp hb)
        omega
      have hab' : 2 * p * a + a ^ 2 % p + (2 * p * a + a ^ 2 % p) =
          2 * p * b + b ^ 2 % p + (2 * p * b + b ^ 2 % p) :=
        congrArg (fun t => t + t) (by simpa only [] using hab)
      rcases et_sidon p hp hodd a a b b ha' hb' hb' hab' with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact h0
      · exact h0
    refine ⟨(Finset.range (m + 1)).image (fun k => 2 * p * k + k ^ 2 % p), ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      rw [Finset.mem_range] at hk ⊢
      have hr : k ^ 2 % p < p := Nat.mod_lt _ hp.pos
      have h1 : 2 * p * k ≤ 2 * p * m := Nat.mul_le_mul_left _ (by omega)
      have h2 : p * (2 * m + 1) ≤ (2 * m - 1) * (2 * m + 1) := Nat.mul_le_mul_right _ hp3
      have h3 : (2 * m - 1) * (2 * m + 1) + 1 = 4 * m * m := by
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        have h4 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        rw [h4]
        ring
      nlinarith
    · intro i₁ h1 j₁ h2 i₂ h3 j₂ h4 h
      rw [Finset.mem_coe, Finset.mem_image] at h1 h2 h3 h4
      obtain ⟨a, ha, rfl⟩ := h1
      obtain ⟨c, hc, rfl⟩ := h2
      obtain ⟨b, hb, rfl⟩ := h3
      obtain ⟨d, hd, rfl⟩ := h4
      rw [Finset.mem_range] at ha hb hc hd
      have h' : 2 * p * a + a ^ 2 % p + (2 * p * b + b ^ 2 % p) =
          2 * p * c + c ^ 2 % p + (2 * p * d + d ^ 2 % p) := by simpa only [] using h
      rcases et_sidon p hp hodd a b c d (by omega) (by omega) (by omega) h' with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rw [hcard]
      nlinarith

end ET

/-- Erdős–Turán: for every `L ≥ 1` there is a Sidon set `A ⊆ {0, …, L - 1}` with
`L ≤ 4 * |A| ^ 2`. -/
lemma et_sidon_exists (L : ℕ) (hL : 0 < L) :
    ∃ A : Finset ℕ, A ⊆ Finset.range L ∧ IsSidon (A : Set ℕ) ∧ L ≤ 4 * A.card ^ 2 :=
  ET.sidon_exists L hL

end Lead7ET

theorem digit_reflection (r : ℕ) (d : Fin r → ℕ) (hd : ∀ i, 2 ≤ d i) :
    ∃ e : Fin (∏ i, ((d i + 1) / 2)) → ((i : Fin r) → ZMod (d i)),
      ∀ a b c z, e a + e b = e c + e z →
        a.val + b.val = c.val + z.val := by
  induction r with
  | zero =>
    simp only [Fin.prod_univ_zero]
    refine ⟨fun _ i ↦ Fin.elim0 i, ?_⟩
    intro a b c z _
    have := a.isLt
    have := b.isLt
    have := c.isLt
    have := z.isLt
    omega
  | succ r ih =>
    obtain ⟨t, ht⟩ := ih (fun i ↦ d i.succ) (fun i ↦ hd i.succ)
    rw [Fin.prod_univ_succ]
    let B := (d 0 + 1) / 2
    let V := ∏ i : Fin r, ((d i.succ + 1) / 2)
    let de : Fin (B * V) → Fin B × Fin V := finProdFinEquiv.symm
    let e (a : Fin (B * V)) : (i : Fin (r + 1)) → ZMod (d i) :=
      Fin.cons (((de a).1.val : ℕ) : ZMod (d 0)) (t (de a).2)
    refine ⟨e, ?_⟩
    intro a b c z h
    have hhead := congrFun h 0
    change ((de a).1.val : ZMod (d 0)) + (de b).1.val =
      ((de c).1.val : ZMod (d 0)) + (de z).1.val at hhead
    rw [← Nat.cast_add, ← Nat.cast_add] at hhead
    have hb (i j : Fin (B * V)) : (de i).1.val + (de j).1.val < d 0 := by
      have hi := (de i).1.isLt
      have hj := (de j).1.isLt
      dsimp [B] at hi hj
      omega
    have hh := congrArg ZMod.val hhead
    rw [ZMod.val_natCast_of_lt (hb a b), ZMod.val_natCast_of_lt (hb c z)] at hh
    have heq : t (de a).2 + t (de b).2 = t (de c).2 + t (de z).2 :=
      funext fun i ↦ congrFun h i.succ
    have htail := ht _ _ _ _ heq
    have rep (i : Fin (B * V)) : (de i).2.val + V * (de i).1.val = i.val :=
      congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
    rw [← rep a, ← rep b, ← rep c, ← rep z]
    linear_combination htail + V * hh

theorem small_estimate {M : ℝ} (hpos : 0 < M) (hcap : M ≤ 80 ^ 3) :
    M / 100 ≤ M^2 / (80*M) - (M^2)^2 / (2*(80*M)^3) -
      (M^2)^3 / (8*(80*M)^4) := by
  field_simp [ne_of_gt hpos]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hcap) (pow_nonneg hpos.le 6),
    pow_pos hpos 6, mul_nonneg (sub_nonneg.mpr hcap) (pow_nonneg hpos.le 5),
    pow_pos hpos 5, mul_nonneg (sub_nonneg.mpr hcap) (pow_nonneg hpos.le 4),
    pow_pos hpos 4]

lemma size_of_square {n k : ℕ} (h : n ≤ 10000 * k^2) :
    0.01 * Real.sqrt n ≤ (k : ℝ) := by
  have h' : (n : ℝ) ≤ 10000 * (k : ℝ)^2 := by exact_mod_cast h
  have hs : Real.sqrt n ≤ 100 * (k : ℝ) := (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  linarith

namespace Lead7Plumb

/-- The structure theorem for finite abelian groups, in the normal form needed downstream:
a finite abelian group is a product of `Fin r` copies of `ZMod (d i)` with all `d i ≥ 2`. -/
lemma exists_fin_prod_zmod (G : Type) [AddCommGroup G] [Fintype G] :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, 2 ≤ d i) ∧
      Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) := by
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  classical
  let φ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let d : Fin (Fintype.card ι) → ℕ := fun j => n (φ.symm j)
  refine ⟨Fintype.card ι, d, fun j => ?_, ?_⟩
  · have h := hn (φ.symm j)
    show 2 ≤ d j
    dsimp only [d]
    omega
  · refine ⟨e.trans ((DirectSum.addEquivProd (fun i => ZMod (n i))).trans ?_)⟩
    exact { toEquiv := Equiv.piCongrLeft' (fun i => ZMod (n i)) φ, map_add' := fun _ _ => rfl }

end Lead7Plumb


namespace OMA.R_Green31_green_31_variants_abelian_R2

open Finset

/-- Low-rank case: whenever the digit construction with a decomposition `G ≃ ∏ ZMod (d i)`,
`d i ≥ 2`, already reaches `0.01 * √|G|`, such a group-Sidon set exists. -/
def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (r : ℕ) (d : Fin r → ℕ),
    (∀ i, 2 ≤ d i) → Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) →
      Fintype.card G ≤ 2500 * (∏ i, (d i + 1) / 2) →
        ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
          0.01 * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ)

/-- High-rank case: the same conclusion when the digit construction falls short,
`2500 * ∏ ⌈d i / 2⌉ < |G|`. -/
def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (r : ℕ) (d : Fin r → ℕ),
    (∀ i, 2 ≤ d i) → Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) →
      2500 * (∏ i, (d i + 1) / 2) < Fintype.card G →
        ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
          0.01 * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ)

/-- The Erdős–Turán step: there is an integer Sidon set `A ⊆ [0, L)` with `L ≤ 4 |A|²`. -/
theorem et_sidon (L : ℕ) (hL : 0 < L) :
    ∃ A : Finset ℕ, A ⊆ Finset.range L ∧ IsSidon (A : Set ℕ) ∧ L ≤ 4 * A.card ^ 2 :=
  Lead7ET.et_sidon_exists L hL

/-- Structure theorem of finite abelian groups in the normal form used by the reduction:
`G ≃ ∏_{i : Fin r} ZMod (d i)` with all `d i ≥ 2`. -/
theorem exists_fin_prod_zmod (G : Type) [AddCommGroup G] [Fintype G] :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, 2 ≤ d i) ∧
      Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) :=
  Lead7Plumb.exists_fin_prod_zmod G

/-- The digit projection of an Erdős–Turán set is group-Sidon and meets `0.01 √|G|`
whenever `|G| ≤ 2500 L`. -/
lemma digit_witness {G : Type} [AddCommGroup G] [Fintype G]
    (r : ℕ) (d : Fin r → ℕ) (hd : ∀ i, 2 ≤ d i) (iso : G ≃+ ((i : Fin r) → ZMod (d i)))
    (hc : Fintype.card G ≤ 2500 * (∏ i, (d i + 1) / 2)) :
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
      0.01 * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ) := by
  classical
  let L := ∏ i, (d i + 1) / 2
  have hl : 0 < L := Finset.prod_pos fun i _ => by have := hd i; omega
  obtain ⟨A, hA, hSid, hsize⟩ := et_sidon L hl
  obtain ⟨digits, href⟩ := digit_reflection r d hd
  let idx (x : ↥A) : Fin L := ⟨x.val, Finset.mem_range.mp (hA x.property)⟩
  let f (x : ↥A) := iso.symm (digits (idx x))
  have reflect (a b c z : ↥A) (h : f a + f b = f c + f z) :
      a.val + b.val = c.val + z.val :=
    href _ _ _ _ (by simpa [f] using congrArg iso h)
  have hf : Function.Injective f := by
    intro a b hab
    have hh := reflect a a b a (by rw [hab])
    exact Subtype.ext (Nat.add_right_cancel hh)
  refine ⟨A.attach.image f, ?_, ?_⟩
  · intro a b c z ha hb hc' hz he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hz
    rcases hSid _ a.property _ c.property _ b.property _ z.property (reflect a b c z he) with h | h
    · exact .inl ⟨congrArg f (Subtype.ext h.1), congrArg f (Subtype.ext h.2)⟩
    · exact .inr (.inl ⟨congrArg f (Subtype.ext h.1), congrArg f (Subtype.ext h.2)⟩)
  · rw [Finset.card_image_of_injective _ hf, Finset.card_attach]
    apply size_of_square
    change Fintype.card G ≤ 2500 * L at hc
    omega

/-- `H1` holds unconditionally. -/
theorem case_low_rank : H1 := by
  intro G _ _ r d hd hiso hc
  exact digit_witness r d hd hiso.some hc

theorem main : H1 → H2 → type_of% @Green31.green_31.variants.abelian := by
  intro h1 h2 G _ _
  obtain ⟨r, d, hd, hiso⟩ := exists_fin_prod_zmod G
  by_cases h : Fintype.card G ≤ 2500 * (∏ i, (d i + 1) / 2)
  · exact h1 G r d hd hiso h
  · exact h2 G r d hd hiso (Nat.lt_of_not_le h)

end OMA.R_Green31_green_31_variants_abelian_R2
