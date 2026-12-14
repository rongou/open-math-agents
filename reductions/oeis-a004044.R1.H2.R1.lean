import OMAReductions.R_oeis_a004044_R1
import Mathlib

/-!
Reduction `oeis-a004044.R1.H2.R1` of step `H2` of `oeis-a004044.R1`:
ternary radius-1 covering codes of length `n = (3^m + 1) / 2` with `0 < inside < 2 * C.card`.

1. Proves exact Hamming ball size `|B_1(c)| = 1 + 2 * n = 3^m + 2`, yielding the exact excess
   identity `C.card * (3^m + 2) = 3^n + (inside + outside)`.
2. Proves `Even inside` via the fixed-point-free symmetry `(c₁, c₂) ↦ (c₂, c₁)` on adjacent
   codeword pairs, upgrading `0 < inside` to `2 ≤ inside`.
3. Eliminates `m = 1` (`n = 2`, `C.card = 2`) directly by constructing an uncovered word.
4. Splits `m ≥ 2` under contradiction of `2 * C.card - inside ≤ outside` into:
   * `H1`: `m = 2` (`n = 5`, `23 ≤ C.card ≤ 26`, `2 ≤ inside`, `Even inside`, mod 3)
   * `H2`: `m = 3` (`n = 14`, `164931 ≤ C.card ≤ 177146`, `2 ≤ inside`, `Even inside`, mod 3)
   * `H3`: `4 ≤ m` with `Even m`, tight card window `3^n + 2 ≤ C.card * (3^m + 2)` and `C.card < 3^(n - m)`
   * `H4`: `5 ≤ m` with `Odd m`, same tight invariants.
-/

namespace OMA.R_oeis_a004044_R1_H2_R1

open OMA.S_oeis_a004044 OMA.R_oeis_a004044_R1

/-- Finite Kamps–van Lint case `m = 2` (`n = 5`): `23 ≤ C.card ≤ 26` with even positive `inside`. -/
def H1 : Prop :=
  ∀ C : Finset (Fin 5 → Fin 3), IsCoveringCode 5 C →
    let e := fun x => (C.filter (fun c => hammingDist x c ≤ 1)).card - 1
    let inside := ∑ x ∈ C, e x
    2 ≤ inside → Even inside → 23 ≤ C.card → C.card ≤ 26 →
    C.card * 11 = 243 + (inside + ∑ x ∈ Cᶜ, e x) →
    (inside + ∑ x ∈ Cᶜ, e x) % 3 = (2 * C.card) % 3 →
    2 * C.card - inside ≤ ∑ x ∈ Cᶜ, e x

/-- Football pool case `m = 3` (`n = 14`): `164931 ≤ C.card ≤ 177146` with even positive `inside`. -/
def H2 : Prop :=
  ∀ C : Finset (Fin 14 → Fin 3), IsCoveringCode 14 C →
    let e := fun x => (C.filter (fun c => hammingDist x c ≤ 1)).card - 1
    let inside := ∑ x ∈ C, e x
    2 ≤ inside → Even inside → 164931 ≤ C.card → C.card ≤ 177146 →
    C.card * 29 = 3 ^ 14 + (inside + ∑ x ∈ Cᶜ, e x) →
    (inside + ∑ x ∈ Cᶜ, e x) % 3 = (2 * C.card) % 3 →
    2 * C.card - inside ≤ ∑ x ∈ Cᶜ, e x

/-- Even `m ≥ 4` with even positive `inside` and tight cardinality window. -/
def H3 : Prop :=
  ∀ m : ℕ, 4 ≤ m → Even m → let n := (3 ^ m + 1) / 2
    ∀ C : Finset (Fin n → Fin 3), IsCoveringCode n C →
      let e := fun x => (C.filter (fun c => hammingDist x c ≤ 1)).card - 1
      let inside := ∑ x ∈ C, e x
      2 ≤ inside → Even inside →
      3 ^ n + 2 ≤ C.card * (3 ^ m + 2) → C.card < 3 ^ (n - m) →
      C.card * (3 ^ m + 2) = 3 ^ n + (inside + ∑ x ∈ Cᶜ, e x) →
      (inside + ∑ x ∈ Cᶜ, e x) % 3 = (2 * C.card) % 3 →
      2 * C.card - inside ≤ ∑ x ∈ Cᶜ, e x

/-- Odd `m ≥ 5` with even positive `inside` and tight cardinality window. -/
def H4 : Prop :=
  ∀ m : ℕ, 5 ≤ m → Odd m → let n := (3 ^ m + 1) / 2
    ∀ C : Finset (Fin n → Fin 3), IsCoveringCode n C →
      let e := fun x => (C.filter (fun c => hammingDist x c ≤ 1)).card - 1
      let inside := ∑ x ∈ C, e x
      2 ≤ inside → Even inside →
      3 ^ n + 2 ≤ C.card * (3 ^ m + 2) → C.card < 3 ^ (n - m) →
      C.card * (3 ^ m + 2) = 3 ^ n + (inside + ∑ x ∈ Cᶜ, e x) →
      (inside + ∑ x ∈ Cᶜ, e x) % 3 = (2 * C.card) % 3 →
      2 * C.card - inside ≤ ∑ x ∈ Cᶜ, e x

section Helpers

private lemma ball_card {n : ℕ} (c : Fin n → Fin 3) :
    (Finset.univ.filter (fun x => hammingDist x c ≤ 1)).card = 1 + 2 * n := by
  classical
  let sides (i : Fin n) : Finset (Fin n → Fin 3) :=
    (Finset.univ.erase (c i)).image (Function.update c i)
  let near : Finset (Fin n → Fin 3) := Finset.univ.biUnion sides
  have heq : Finset.univ.filter (fun x => hammingDist x c ≤ 1) = insert c near := by
    ext x
    rw [Finset.mem_filter, Finset.mem_insert]
    constructor
    · intro hdist
      have hdist1 : hammingDist x c ≤ 1 := hdist.2
      by_cases hx : x = c
      · exact Or.inl hx
      · right
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        have hone := Finset.card_le_one.mp hdist1
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr
          ⟨x i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, ?_⟩⟩
        funext j
        by_cases hji : j = i
        · simp [hji]
        · rw [Function.update_of_ne hji]
          by_contra hd
          exact hji (hone j (by simp [Ne.symm hd]) i (by simp [hi]))
    · rintro (rfl | hx_near)
      · exact ⟨Finset.mem_univ _, by simp⟩
      · obtain ⟨i, _, hi_sides⟩ := Finset.mem_biUnion.mp hx_near
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi_sides
        refine ⟨Finset.mem_univ _, ?_⟩
        change (Finset.univ.filter (fun j => Function.update c i b j ≠ c j)).card ≤ 1
        calc (Finset.univ.filter (fun j => Function.update c i b j ≠ c j)).card
            ≤ ({i} : Finset (Fin n)).card := Finset.card_le_card (by
              intro j hj
              by_contra hji
              have hne : j ≠ i := by simpa using hji
              exact (Finset.mem_filter.mp hj).2 (Function.update_of_ne hne b c))
          _ = 1 := Finset.card_singleton i
  have hc_not : c ∉ near := by
    intro hc_near
    obtain ⟨i, _, hi_sides⟩ := Finset.mem_biUnion.mp hc_near
    obtain ⟨b, hb_er, heq'⟩ := Finset.mem_image.mp hi_sides
    exact (Finset.mem_erase.mp hb_er).1 (by simpa using congrFun heq' i)
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      i ≠ j → Disjoint (sides i) (sides j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rcases Finset.mem_image.mp hxi with ⟨bi, hbi_er, rfl⟩
    rcases Finset.mem_image.mp hxj with ⟨bj, _, heq'⟩
    have hci := congrFun heq' i
    rw [Function.update_self, Function.update_of_ne hij] at hci
    exact (Finset.mem_erase.mp hbi_er).1 hci.symm
  have hside_card : ∀ i : Fin n, (sides i).card = 2 := by
    intro i
    have hinj : Function.Injective (Function.update c i) := by
      intro a b hab
      simpa using congrFun hab i
    rw [Finset.card_image_of_injective _ hinj,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hnear_card : near.card = 2 * n := by
    rw [Finset.card_biUnion hdisj]
    simp [hside_card, mul_comm]
  rw [heq, Finset.card_insert_of_notMem hc_not, hnear_card, add_comm]

private lemma m1_absurd (C : Finset (Fin 2 → Fin 3)) (hc : IsCoveringCode 2 C)
    (hcard : C.card = 2) : False := by
  obtain ⟨c₁, c₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  have hex : ∀ i : Fin 2, ∃ a : Fin 3, a ≠ c₁ i ∧ a ≠ c₂ i := by
    intro i
    have hsub : ({c₁ i, c₂ i} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
      have hle := Finset.card_insert_le (c₁ i) {c₂ i}
      simp only [Finset.card_singleton] at hle
      have hu : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
      omega
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha.1, ha.2⟩
  obtain ⟨a₀, ha01, ha02⟩ := hex 0
  obtain ⟨a₁, ha11, ha12⟩ := hex 1
  let x : Fin 2 → Fin 3 := fun i => if i = 0 then a₀ else a₁
  obtain ⟨c, hcC, hdist⟩ := hc x
  have hdist_eq : ∀ y : Fin 2 → Fin 3, x 0 ≠ y 0 → x 1 ≠ y 1 → hammingDist x y = 2 := by
    intro y h0 h1
    have hall : Finset.univ.filter (fun i : Fin 2 => x i ≠ y i) = Finset.univ := by
      ext i
      fin_cases i <;> simp [h0, h1]
    change (Finset.univ.filter (fun i : Fin 2 => x i ≠ y i)).card = 2
    rw [hall]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcC
  rcases hcC with hcc₁ | hcc₂
  · have := hdist_eq c (by rw [hcc₁]; simp [x, ha01]) (by rw [hcc₁]; simp [x, ha11])
    omega
  · have := hdist_eq c (by rw [hcc₂]; simp [x, ha02]) (by rw [hcc₂]; simp [x, ha12])
    omega

private lemma even_card_of_involution {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α) (hf_inv : ∀ x, f (f x) = x)
    (hf_mem : ∀ x ∈ S, f x ∈ S) (hf_ne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  classical
  suffices h : ∀ k : ℕ, ∀ T : Finset α, T.card = k →
      (∀ x ∈ T, f x ∈ T) → (∀ x ∈ T, f x ≠ x) → Even T.card from
    h S.card S rfl hf_mem hf_ne
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T hk hmem hne
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp⟩
    · let T' := (T.erase (f x)).erase x
      have hfx_mem : f x ∈ T := hmem x hx
      have hfx_ne : f x ≠ x := hne x hx
      have hx_mem' : x ∈ T.erase (f x) := Finset.mem_erase.mpr ⟨hfx_ne.symm, hx⟩
      have hcard1 : (T.erase (f x)).card + 1 = T.card := Finset.card_erase_add_one hfx_mem
      have hcard2 : T'.card + 1 = (T.erase (f x)).card := Finset.card_erase_add_one hx_mem'
      have hlt : T'.card < k := by omega
      have hmem' : ∀ y ∈ T', f y ∈ T' := by
        intro y hy
        have hy1 : y ≠ x := (Finset.mem_erase.mp hy).1
        have hy_er : y ∈ T.erase (f x) := (Finset.mem_erase.mp hy).2
        have hy2 : y ≠ f x := (Finset.mem_erase.mp hy_er).1
        have hyT : y ∈ T := (Finset.mem_erase.mp hy_er).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hyT⟩⟩
        · intro hfy
          apply hy2
          calc y = f (f y) := (hf_inv y).symm
            _ = f x := by rw [hfy]
        · intro hfy
          exact hy1 (by
            calc y = f (f y) := (hf_inv y).symm
              _ = f (f x) := by rw [hfy]
              _ = x := hf_inv x)
      have hne' : ∀ y ∈ T', f y ≠ y :=
        fun y hy => hne y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      obtain ⟨m, hm⟩ := ih T'.card hlt T' rfl hmem' hne'
      exact ⟨m + 1, by omega⟩

private lemma even_inside {n : ℕ} (C : Finset (Fin n → Fin 3)) :
    Even (∑ x ∈ C, ((C.filter (fun c => hammingDist x c ≤ 1)).card - 1)) := by
  classical
  have hpoint : ∀ x ∈ C,
      (C.filter (fun c => hammingDist x c ≤ 1)).card - 1 =
      (C.filter (fun c => c ≠ x ∧ hammingDist x c ≤ 1)).card := by
    intro x hx
    have hsplit : C.filter (fun c => hammingDist x c ≤ 1) =
        insert x (C.filter (fun c => c ≠ x ∧ hammingDist x c ≤ 1)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro ⟨hc, hd⟩
        by_cases hcx : c = x
        · exact Or.inl hcx
        · exact Or.inr ⟨hc, hcx, hd⟩
      · rintro (rfl | ⟨hc, _, hd⟩)
        · exact ⟨hx, by simp⟩
        · exact ⟨hc, hd⟩
    have hnot : x ∉ C.filter (fun c => c ≠ x ∧ hammingDist x c ≤ 1) := by simp
    rw [hsplit, Finset.card_insert_of_notMem hnot]
    omega
  rw [Finset.sum_congr rfl hpoint]
  let S := (C ×ˢ C).filter (fun p => p.2 ≠ p.1 ∧ hammingDist p.1 p.2 ≤ 1)
  have hcard_eq : (∑ x ∈ C, (C.filter (fun c => c ≠ x ∧ hammingDist x c ≤ 1)).card) = S.card := by
    simp only [S, Finset.card_filter, Finset.sum_product]
  rw [hcard_eq]
  apply even_card_of_involution S Prod.swap (fun p => Prod.swap_swap p)
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, ?_⟩
    simpa [hammingDist_comm] using hp.2.2
  · intro p hp
    simp only [S, Finset.mem_filter] at hp
    intro hsw
    exact hp.2.1 (congrArg Prod.fst hsw)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a004044_R1.H2 := by
  intro h1 h2 h3 h4 m hm n C hc e inside hpos hlt_in
  classical
  have hlen : 2 * n = 3 ^ m + 1 := by
    have hodd : Odd (3 ^ m : ℕ) := Odd.pow (by decide : Odd (3 : ℕ))
    obtain ⟨k, hk⟩ := hodd
    dsimp [n]
    omega
  have hmn : m ≤ n := length_bound m
  have heven : Even inside := even_inside C
  have h2le : 2 ≤ inside := by
    obtain ⟨k, hk⟩ := heven
    omega
  let f : (Fin n → Fin 3) → ℕ := fun x => (C.filter (fun c => hammingDist x c ≤ 1)).card
  have hf_pos : ∀ x, 0 < f x := by
    intro x
    obtain ⟨c, hcC, hd⟩ := hc x
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC, hd⟩⟩
  have htotals : (∑ x, f x) = inside + (∑ x ∈ Cᶜ, e x) + 3 ^ n := by
    have hsplit : inside + (∑ x ∈ Cᶜ, e x) = ∑ x, e x := Finset.sum_add_sum_compl C e
    calc ∑ x, f x = ∑ x, (e x + 1) :=
          Finset.sum_congr rfl (fun x _ => by
            have hfx : 0 < (C.filter (fun c => hammingDist x c ≤ 1)).card := hf_pos x
            dsimp [f, e]
            omega)
      _ = (∑ x, e x) + ∑ _x : Fin n → Fin 3, 1 := Finset.sum_add_distrib
      _ = inside + (∑ x ∈ Cᶜ, e x) + 3 ^ n := by
          rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, smul_eq_mul, mul_one]
  have hball_sum : (∑ x, f x) = C.card * (3 ^ m + 2) := by
    calc ∑ x, f x = ∑ c ∈ C, (Finset.univ.filter (fun x => hammingDist x c ≤ 1)).card := by
          simp only [f, Finset.card_filter]
          exact Finset.sum_comm
      _ = ∑ _c ∈ C, (1 + 2 * n) := Finset.sum_congr rfl (fun c _ => ball_card c)
      _ = C.card * (1 + 2 * n) := by simp
      _ = C.card * (3 ^ m + 2) := by rw [hlen]; ring
  have hexcess_eq : C.card * (3 ^ m + 2) = 3 ^ n + (inside + ∑ x ∈ Cᶜ, e x) := by
    rw [← hball_sum, htotals]
    ring
  have hexcess_ge : 3 ^ n + 2 ≤ C.card * (3 ^ m + 2) := by omega
  have hexcess_gt : 3 ^ n < C.card * (3 ^ m + 2) := by omega
  by_contra hnot
  have hlt_tot : inside + ∑ x ∈ Cᶜ, e x < 2 * C.card := by omega
  have hcard_lt : C.card < 3 ^ (n - m) := by
    have hmul : C.card * 3 ^ m < 3 ^ n := by
      have hexp : C.card * (3 ^ m + 2) = C.card * 3 ^ m + 2 * C.card := by ring
      omega
    have hpow : 3 ^ (n - m) * 3 ^ m = 3 ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hmn]
    rw [← hpow] at hmul
    exact Nat.lt_of_mul_lt_mul_right hmul
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    have hn_val : n = 2 := by dsimp [n]
    have hC_ge : 2 ≤ C.card := by
      have : 3 ^ 2 < C.card * 5 := by simpa [hn_val] using hexcess_gt
      omega
    have hC_le : C.card ≤ 2 := by
      have : C.card < 3 ^ 1 := by simpa [hn_val] using hcard_lt
      omega
    have hC_eq : C.card = 2 := by omega
    exact m1_absurd C hc hC_eq
  · have hmod3 : (inside + ∑ x ∈ Cᶜ, e x) % 3 = (2 * C.card) % 3 := by
      have hn1 : 1 ≤ n := by omega
      obtain ⟨a, ha⟩ := dvd_pow_self 3 (by omega : m ≠ 0)
      obtain ⟨b, hb⟩ := dvd_pow_self 3 (by omega : n ≠ 0)
      have hlin := hexcess_eq
      rw [ha, hb, show C.card * (3 * a + 2) = 3 * (C.card * a) + 2 * C.card by ring] at hlin
      omega
    by_cases hm_eq2 : m = 2
    · subst hm_eq2
      have hn_val : n = 5 := by dsimp [n]
      have hC_ge : 23 ≤ C.card := by
        have : 3 ^ 5 < C.card * 11 := by simpa [hn_val] using hexcess_gt
        omega
      have hC_le : C.card ≤ 26 := by
        have : C.card < 3 ^ 3 := by simpa [hn_val] using hcard_lt
        omega
      exact hnot (h1 C hc h2le heven hC_ge hC_le hexcess_eq hmod3)
    · by_cases hm_eq3 : m = 3
      · subst hm_eq3
        have h3n_val : 3 ^ n = 4782969 := by dsimp [n]
        have h3nm_val : 3 ^ (n - 3) = 177147 := by dsimp [n]
        have hC_ge : 164931 ≤ C.card := by
          have : 4782969 + 2 ≤ C.card * 29 := by simpa [h3n_val] using hexcess_ge
          omega
        have hC_le : C.card ≤ 177146 := by
          have : C.card < 177147 := by simpa [h3nm_val] using hcard_lt
          omega
        exact hnot (h2 C hc h2le heven hC_ge hC_le hexcess_eq hmod3)
      · have hm4 : 4 ≤ m := by omega
        rcases Nat.even_or_odd m with hm_ev | hm_odd
        · exact hnot (h3 m hm4 hm_ev C hc h2le heven hexcess_ge hcard_lt hexcess_eq hmod3)
        · obtain ⟨k, hk⟩ := hm_odd
          exact hnot (h4 m (by omega) ⟨k, hk⟩ C hc h2le heven hexcess_ge hcard_lt hexcess_eq hmod3)

end OMA.R_oeis_a004044_R1_H2_R1
