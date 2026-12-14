import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3

-- Reduction Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R3.H1.R2 of step Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R3.H1
-- Credit: @kokspudding

/-!
Induction on `n` for the weighted inequality on prime configurations
(S. Hiseman, "Erdős #504, second band", Prop. 4.3 and Prop. 4.4).

The model is that of the parent step: a configuration of `D(K)` on `P` is a direction map `d` with
values in `[0, 2K)`, `d y x = d x y ± K`, and every triangle has its three turns all in `[2, K]` or
all in `[K, 2K-2]`. Its weight is `Σ_v 2^r(v)`, `r(v)` the largest number of line classes pairwise at
cyclic distance `≥ 2` and at distance `≥ 2` from every class used at `v`.

* `H1` (base case `n = 4`, `K = 7`): every configuration of `D(7)` with at least two centers has
  weight at most `10`. (By the exact capacity theorem this is equivalent to `L(7) = 10`.)
* `H2` (module contraction, every `K ≥ 3`): contracting a module to one of its points does not
  decrease the weight. (Same statement as the sibling step `...H2.R1.H2`.)
* `H3` (gap contraction, every `K ≥ 7`): if three consecutive line classes are unused, there is a
  configuration of `D(K-2)` on the same centers with at least half the weight. (Rotate the empty run
  to the top, delete two of its ticks and their antipodes; `r` drops by at most one at every center.)
* `H4` (core): for `n ≥ 5`, a prime configuration of `D(2n-1)` in which every three consecutive line
  classes contain a used one has weight at most `2^(n-1) + 2^(n-3)`.
* `main`: induction on `n` (the bound doubles from `n-1` to `n`) and on the number of centers.
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2

def H1 : Prop :=
  ∀ {N : ℕ} (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 2 ≤ P.card →
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * 7) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + 7 = d x y ∨ d x y + 7 = d y x) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d y z + 2 * 7 - d x y) % (2 * 7); let b := (d z x + 2 * 7 - d y z) % (2 * 7); let c := (d x y + 2 * 7 - d z x) % (2 * 7);
  (2 ≤ a ∧ a ≤ 7 ∧ 2 ≤ b ∧ b ≤ 7 ∧ 2 ≤ c ∧ c ≤ 7) ∨
  (7 ≤ a ∧ a + 2 ≤ 2 * 7 ∧ 7 ≤ b ∧ b + 2 ≤ 2 * 7 ∧ 7 ≤ c ∧ c + 2 ≤ 2 * 7)) →
  (∑ v ∈ P, 2 ^ ((((Finset.range 7).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + 7 - d v w % 7) % 7) ((d v w % 7 + 7 - i) % 7))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + 7 - j) % 7) ((j + 7 - i) % 7))).sup
  Finset.card)) ≤ 10
  
def H2 : Prop :=
  ∀ {K N : ℕ}, 3 ≤ K → ∀ (d : Fin N → Fin N → ℕ) (P T : Finset (Fin N)) (t₀ : Fin N),
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d y z + 2 * K - d x y) % (2 * K); let b := (d z x + 2 * K - d y z) % (2 * K); let c := (d x y + 2 * K - d z x) % (2 * K);
  (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
  (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)) →
  T ⊆ P → t₀ ∈ T → T.card < P.card →
  (∀ z ∈ P, z ∉ T → ∀ t ∈ T, d t z = d t₀ z) →
  (∑ v ∈ P, 2 ^ ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
  Finset.card)) ≤
  (∑ v ∈ (insert t₀ (P \ T)), 2 ^ ((((Finset.range K).filter (fun i => ∀ w ∈ (insert t₀ (P \ T)), w ≠ v →
  2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
  Finset.card))
  
def H3 : Prop :=
  ∀ {K M N : ℕ}, M = K - 2 → 7 ≤ K → ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 2 ≤ P.card →
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d y z + 2 * K - d x y) % (2 * K); let b := (d z x + 2 * K - d y z) % (2 * K); let c := (d x y + 2 * K - d z x) % (2 * K);
  (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
  (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)) →
  (∃ c < K, ∀ v ∈ P, ∀ w ∈ P, v ≠ w →
  d v w % K ≠ c ∧ d v w % K ≠ (c + 1) % K ∧ d v w % K ≠ (c + 2) % K) →
  ∃ d' : Fin N → Fin N → ℕ,
  (∀ x ∈ P, ∀ y ∈ P, d' x y < 2 * M) ∧
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d' y x + M = d' x y ∨ d' x y + M = d' y x) ∧
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d' y z + 2 * M - d' x y) % (2 * M); let b := (d' z x + 2 * M - d' y z) % (2 * M); let c := (d' x y + 2 * M - d' z x) % (2 * M);
  (2 ≤ a ∧ a ≤ M ∧ 2 ≤ b ∧ b ≤ M ∧ 2 ≤ c ∧ c ≤ M) ∨
  (M ≤ a ∧ a + 2 ≤ 2 * M ∧ M ≤ b ∧ b + 2 ≤ 2 * M ∧ M ≤ c ∧ c + 2 ≤ 2 * M)) ∧
  (∑ v ∈ P, 2 ^ ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
  Finset.card)) ≤ 2 * (∑ v ∈ P, 2 ^ ((((Finset.range M).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + M - d' v w % M) % M) ((d' v w % M + M - i) % M))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + M - j) % M) ((j + M - i) % M))).sup
  Finset.card))
  
def H4 : Prop :=
  ∀ {n N K : ℕ}, K = 2 * n - 1 → 5 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 2 ≤ P.card →
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d y z + 2 * K - d x y) % (2 * K); let b := (d z x + 2 * K - d y z) % (2 * K); let c := (d x y + 2 * K - d z x) % (2 * K);
  (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
  (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)) →
  (∀ T ⊆ P, 2 ≤ T.card → T.card < P.card →
  ∃ z ∈ P, z ∉ T ∧ ∃ t ∈ T, ∃ t' ∈ T, d t z ≠ d t' z) →
  ¬ (∃ c < K, ∀ v ∈ P, ∀ w ∈ P, v ≠ w →
  d v w % K ≠ c ∧ d v w % K ≠ (c + 1) % K ∧ d v w % K ≠ (c + 2) % K) →
  (∑ v ∈ P, 2 ^ ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
  Finset.card)) ≤ 2 ^ (n - 1) + 2 ^ (n - 3)
  
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3.H1 := by
  intro hA hB hC hD
  have claim : ∀ n, 4 ≤ n → ∀ (N : ℕ) (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 2 ≤ P.card →
      (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * (2 * n - 1)) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x) →
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      (2 ≤ (d y z + 2 * (2 * n - 1) - d x y) % (2 * (2 * n - 1)) ∧ (d y z + 2 * (2 * n - 1) - d x y) % (2 * (2 * n - 1)) ≤ (2 * n - 1) ∧
       2 ≤ (d z x + 2 * (2 * n - 1) - d y z) % (2 * (2 * n - 1)) ∧ (d z x + 2 * (2 * n - 1) - d y z) % (2 * (2 * n - 1)) ≤ (2 * n - 1) ∧
       2 ≤ (d x y + 2 * (2 * n - 1) - d z x) % (2 * (2 * n - 1)) ∧ (d x y + 2 * (2 * n - 1) - d z x) % (2 * (2 * n - 1)) ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ (d y z + 2 * (2 * n - 1) - d x y) % (2 * (2 * n - 1)) ∧ (d y z + 2 * (2 * n - 1) - d x y) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1) ∧
       (2 * n - 1) ≤ (d z x + 2 * (2 * n - 1) - d y z) % (2 * (2 * n - 1)) ∧ (d z x + 2 * (2 * n - 1) - d y z) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1) ∧
       (2 * n - 1) ≤ (d x y + 2 * (2 * n - 1) - d z x) % (2 * (2 * n - 1)) ∧ (d x y + 2 * (2 * n - 1) - d z x) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1))) →
      (∑ v ∈ P, 2 ^ ((((Finset.range (2 * n - 1)).filter (fun i => ∀ w ∈ P, w ≠ v →
        2 ≤ min ((i + (2 * n - 1) - d v w % (2 * n - 1)) % (2 * n - 1)) ((d v w % (2 * n - 1) + (2 * n - 1) - i) % (2 * n - 1)))).powerset.filter
        (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + (2 * n - 1) - j) % (2 * n - 1)) ((j + (2 * n - 1) - i) % (2 * n - 1)))).sup
        Finset.card)) ≤ 2 ^ (n - 1) + 2 ^ (n - 3) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro N d P hP hlt hsw htri
      exact hA d P hP hlt hsw htri
    | succ n hn ih =>
      intro N d₀ P₀ hP₀ hlt₀ hsw₀ htri₀
      have key : ∀ m (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), P.card ≤ m → 2 ≤ P.card →
          (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * (2 * (n + 1) - 1)) →
          (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + (2 * (n + 1) - 1) = d x y ∨ d x y + (2 * (n + 1) - 1) = d y x) →
          (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      (2 ≤ (d y z + 2 * (2 * (n + 1) - 1) - d x y) % (2 * (2 * (n + 1) - 1)) ∧ (d y z + 2 * (2 * (n + 1) - 1) - d x y) % (2 * (2 * (n + 1) - 1)) ≤ (2 * (n + 1) - 1) ∧
       2 ≤ (d z x + 2 * (2 * (n + 1) - 1) - d y z) % (2 * (2 * (n + 1) - 1)) ∧ (d z x + 2 * (2 * (n + 1) - 1) - d y z) % (2 * (2 * (n + 1) - 1)) ≤ (2 * (n + 1) - 1) ∧
       2 ≤ (d x y + 2 * (2 * (n + 1) - 1) - d z x) % (2 * (2 * (n + 1) - 1)) ∧ (d x y + 2 * (2 * (n + 1) - 1) - d z x) % (2 * (2 * (n + 1) - 1)) ≤ (2 * (n + 1) - 1)) ∨
      ((2 * (n + 1) - 1) ≤ (d y z + 2 * (2 * (n + 1) - 1) - d x y) % (2 * (2 * (n + 1) - 1)) ∧ (d y z + 2 * (2 * (n + 1) - 1) - d x y) % (2 * (2 * (n + 1) - 1)) + 2 ≤ 2 * (2 * (n + 1) - 1) ∧
       (2 * (n + 1) - 1) ≤ (d z x + 2 * (2 * (n + 1) - 1) - d y z) % (2 * (2 * (n + 1) - 1)) ∧ (d z x + 2 * (2 * (n + 1) - 1) - d y z) % (2 * (2 * (n + 1) - 1)) + 2 ≤ 2 * (2 * (n + 1) - 1) ∧
       (2 * (n + 1) - 1) ≤ (d x y + 2 * (2 * (n + 1) - 1) - d z x) % (2 * (2 * (n + 1) - 1)) ∧ (d x y + 2 * (2 * (n + 1) - 1) - d z x) % (2 * (2 * (n + 1) - 1)) + 2 ≤ 2 * (2 * (n + 1) - 1))) →
          (∑ v ∈ P, 2 ^ ((((Finset.range (2 * (n + 1) - 1)).filter (fun i => ∀ w ∈ P, w ≠ v →
        2 ≤ min ((i + (2 * (n + 1) - 1) - d v w % (2 * (n + 1) - 1)) % (2 * (n + 1) - 1)) ((d v w % (2 * (n + 1) - 1) + (2 * (n + 1) - 1) - i) % (2 * (n + 1) - 1)))).powerset.filter
        (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + (2 * (n + 1) - 1) - j) % (2 * (n + 1) - 1)) ((j + (2 * (n + 1) - 1) - i) % (2 * (n + 1) - 1)))).sup
        Finset.card)) ≤ 2 ^ (n + 1 - 1) + 2 ^ (n + 1 - 3) := by
        intro m
        induction m with
        | zero => intro d P h1 h2; omega
        | succ m ihm =>
          intro d P hm hP hlt hsw htri
          by_cases hpr : (∀ T ⊆ P, 2 ≤ T.card → T.card < P.card →
      ∃ z ∈ P, z ∉ T ∧ ∃ t ∈ T, ∃ t' ∈ T, d t z ≠ d t' z)
          · by_cases hrun : (∃ c < (2 * (n + 1) - 1), ∀ v ∈ P, ∀ w ∈ P, v ≠ w →
      d v w % (2 * (n + 1) - 1) ≠ c ∧ d v w % (2 * (n + 1) - 1) ≠ (c + 1) % (2 * (n + 1) - 1) ∧ d v w % (2 * (n + 1) - 1) ≠ (c + 2) % (2 * (n + 1) - 1))
            · obtain ⟨d', h1, h2, h3, h4⟩ := hC (K := 2 * (n + 1) - 1) (M := 2 * (n + 1) - 1 - 2) rfl (by omega) d P hP hlt hsw htri hrun
              have e : 2 * (n + 1) - 1 - 2 = 2 * n - 1 := by omega
              rw [e] at h1 h2 h3 h4
              have := ih N d' P hP h1 h2 h3
              have p1 : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
                rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]; ring
              have p2 : 2 ^ (n + 1 - 3) = 2 * 2 ^ (n - 3) := by
                rw [show n + 1 - 3 = (n - 3) + 1 by omega, pow_succ]; ring
              omega
            · exact hD (n := n + 1) (K := 2 * (n + 1) - 1) rfl (by omega) d P hP hlt hsw htri hpr hrun
          · push Not at hpr
            obtain ⟨T, hTP, hT2, hTlt, hmod⟩ := hpr
            obtain ⟨t₀, ht₀⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
            have step := hB (K := 2 * (n + 1) - 1) (by omega) d P T t₀ hlt hsw htri
              hTP ht₀ hTlt (fun z hz hzT t ht => hmod z hz hzT t ht t₀ ht₀)
            have hsub : insert t₀ (P \ T) ⊆ P := Finset.insert_subset (hTP ht₀) Finset.sdiff_subset
            have hsd : (P \ T).card = P.card - T.card := Finset.card_sdiff_of_subset hTP
            have hnot : t₀ ∉ P \ T := fun h => (Finset.mem_sdiff.mp h).2 ht₀
            have hc : (insert t₀ (P \ T)).card = P.card - T.card + 1 := by
              rw [Finset.card_insert_of_notMem hnot, hsd]
            exact step.trans (ihm d (insert t₀ (P \ T)) (by omega) (by omega)
              (fun x hx y hy => hlt x (hsub hx) y (hsub hy))
              (fun x hx y hy h => hsw x (hsub hx) y (hsub hy) h)
              (fun x hx y hy z hz => htri x (hsub hx) y (hsub hy) z (hsub hz)))
      exact key P₀.card d₀ P₀ le_rfl hP₀ hlt₀ hsw₀ htri₀
  intro n N hn d P hP hlt hsw htri _
  exact claim n hn N d P hP hlt hsw htri

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2
