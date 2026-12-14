import OMAReductions.R_Erdos881_erdos_881_R1_H2_R1

/-! Proof of step Erdos881.erdos_881.R1.H2.R1.H1: order two of Erdos problem 881.

For every set A of naturals with every large n a sum of two elements of A there is an infinite
B inside A with every large n a sum of three elements of A minus B. Minimality is not used.

Fix N₀ with every n at least N₀ in A + A, and a₀ in A. Take B = range b with b strictly
increasing in A and a₀ < b 0. Call n blocked if every triple from A with sum n has a member in B.
If n is at least N₀ + a₀ and blocked, then by claim1 applied to a₀ some term of b is at most n, so
b L ≤ n < b (L + 1) for some L, and D = {b 0, ..., b L} is the part of B up to n.

Case R (stageR, thmR): some u at least 1 has infinitely many a in A with a + u in A; p enumerates
them. B is chosen among them with b i + u < b (i + 1) and p (mR L) + u + N₀ ≤ b L. For each of the
mR L + 1 values a = p k with k at most mR L, either a + u is in D, or a is in D, or
a = n - u - d - d' with d, d' in D. That is at most 2 j + j * j values with j = card D at most
L + 1, fewer than mR L + 1.

Case G (stageG, thmG): no u at least 1 does. Then there is X with: two distinct elements of A at
distance at most Y have the smaller one below X Y. With e the increasing enumeration of A, the
pigeonhole step pigBlock is used twice, first on e 0, ..., e (2 L + 2) with partners in D, which
gives n < b L + Z, then on 2 L + 2 terms of e above Z with partners among b 0, ..., b (L - 1),
which contradicts the growth of b. -/

open Filter Set
open scoped Pointwise

namespace Erdos881Order2

/-- A sequence in an infinite set with a prescribed lower bound at each step. -/
lemma exists_seq (S : Set ℕ) (hS : S.Infinite) (c : ℕ) (f : ℕ → ℕ → ℕ) :
    ∃ b : ℕ → ℕ, (∀ i, b i ∈ S) ∧ c ≤ b 0 ∧ ∀ i, f i (b i) ≤ b (i + 1) := by
  have key : ∀ m, ∃ x, x ∈ S ∧ m ≤ x := fun m => by
    obtain ⟨x, hx, hmx⟩ := hS.exists_gt m
    exact ⟨x, hx, hmx.le⟩
  choose g hgS hg using key
  refine ⟨fun i => Nat.rec (motive := fun _ => ℕ) (g c) (fun i x => g (f i x)) i, ?_, hg c,
    fun i => hg _⟩
  intro i
  cases i with
  | zero => exact hgS c
  | succ i => exact hgS _

/-- Claim 1: if n is blocked, every s in A outside B with s + N₀ ≤ n has a partner t in B with
n - t - s in A. -/
lemma claim1 {A B : Set ℕ} {N₀ n : ℕ}
    (hN : ∀ m, N₀ ≤ m → ∃ x ∈ A, ∃ y ∈ A, x + y = m)
    (hbl : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = n → x ∈ B ∨ y ∈ B ∨ z ∈ B)
    {s : ℕ} (hsA : s ∈ A) (hsB : s ∉ B) (hs : s + N₀ ≤ n) :
    ∃ t ∈ B, t + s ≤ n ∧ n - t - s ∈ A := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hN (n - s) (by omega)
  rcases hbl s hsA x hx y hy (by omega) with h | h | h
  · exact absurd h hsB
  · refine ⟨x, h, by omega, ?_⟩
    have e : n - x - s = y := by omega
    rw [e]; exact hy
  · refine ⟨y, h, by omega, ?_⟩
    have e : n - y - s = x := by omega
    rw [e]; exact hx

/-- The index of the last term of a strictly increasing sequence that is at most n. -/
lemma exists_last {b : ℕ → ℕ} (hb : StrictMono b) {n : ℕ} (h0 : b 0 ≤ n) :
    ∃ L, b L ≤ n ∧ n < b (L + 1) := by
  have aux : ∀ k, n < b k → ∃ L, b L ≤ n ∧ n < b (L + 1) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro h
      rcases Nat.lt_or_ge n (b k) with h' | h'
      · exact ih h'
      · exact ⟨k, h', h⟩
  exact aux (n + 1) (lt_of_lt_of_le (Nat.lt_succ_self n) (hb.le_apply))

/-- From a strictly increasing b in A, with every large n not blocked, to the conclusion. -/
lemma finish {A : Set ℕ} {N₀ a₀ : ℕ} {b : ℕ → ℕ}
    (hN : ∀ m, N₀ ≤ m → ∃ x ∈ A, ∃ y ∈ A, x + y = m)
    (ha₀ : a₀ ∈ A) (hb : StrictMono b) (hbA : ∀ i, b i ∈ A) (hb0 : a₀ < b 0)
    (hstage : ∀ L n, b L ≤ n → n < b (L + 1) →
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = n →
        x ∈ range b ∨ y ∈ range b ∨ z ∈ range b) → False) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧
      ∀ n, N₀ + a₀ ≤ n → ∃ x ∈ A \ B, ∃ y ∈ A \ B, ∃ z ∈ A \ B, x + y + z = n := by
  refine ⟨range b, ?_, Set.infinite_range_of_injective hb.injective, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hbA i
  · intro n hn
    by_contra hcon
    have hbl : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = n →
        x ∈ range b ∨ y ∈ range b ∨ z ∈ range b := by
      intro x hx y hy z hz hxyz
      by_contra h
      exact hcon ⟨x, ⟨hx, fun hx' => h (Or.inl hx')⟩, y, ⟨hy, fun hy' => h (Or.inr (Or.inl hy'))⟩,
        z, ⟨hz, fun hz' => h (Or.inr (Or.inr hz'))⟩, hxyz⟩
    have ha₀B : a₀ ∉ range b := by
      rintro ⟨i, hi⟩
      have : b 0 ≤ b i := hb.monotone (Nat.zero_le i)
      omega
    obtain ⟨t, ⟨i, rfl⟩, h1, -⟩ := claim1 hN hbl ha₀ ha₀B (by omega)
    have hb0n : b 0 ≤ n := le_trans (hb.monotone (Nat.zero_le i)) (by omega)
    obtain ⟨L, hL1, hL2⟩ := exists_last hb hb0n
    exact hstage L n hL1 hL2 hbl

/- Theorem G: no difference recurs. -/

/-- Pigeonhole step. Among the terms e k₀, ..., e (k₀ + m - 1) of an increasing enumeration of
elements of A, more than card T lie outside D. If each of those has a partner t in T with
n - t - e k in A, two share a partner, which forces n - t to be small. -/
lemma pigBlock {A : Set ℕ} {X e : ℕ → ℕ}
    (hX : ∀ Y a a', a ∈ A → a' ∈ A → a < a' → a' ≤ a + Y → a < X Y)
    (he : StrictMono e) {D T : Finset ℕ} {k₀ m Y n : ℕ}
    (hcard : D.card + T.card < m)
    (hY : ∀ k, k < k₀ + m → e k ≤ Y)
    (h : ∀ k, k₀ ≤ k → k < k₀ + m → e k ∉ D → ∃ t ∈ T, t + e k ≤ n ∧ n - t - e k ∈ A) :
    ∃ t ∈ T, n < t + X Y + Y := by
  have hS : ∀ s ∈ ((Finset.Ico k₀ (k₀ + m)).image e) \ D,
      s ≤ Y ∧ ∃ t ∈ T, t + s ≤ n ∧ n - t - s ∈ A := by
    intro s hs
    rw [Finset.mem_sdiff, Finset.mem_image] at hs
    obtain ⟨⟨k, hk, rfl⟩, hsD⟩ := hs
    rw [Finset.mem_Ico] at hk
    exact ⟨hY k hk.2, h k hk.1 hk.2 hsD⟩
  have hc : T.card < (((Finset.Ico k₀ (k₀ + m)).image e) \ D).card := by
    have h1 : ((Finset.Ico k₀ (k₀ + m)).image e).card = m := by
      rw [Finset.card_image_of_injective _ he.injective]
      simp
    have h2 := Finset.le_card_sdiff D ((Finset.Ico k₀ (k₀ + m)).image e)
    omega
  choose! hfY f hfT hfle hfA using hS
  obtain ⟨s, hs, s', hs', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hfT
  wlog hlt : s < s' generalizing s s'
  · exact this s' hs' s hs hne.symm heq.symm (by omega)
  refine ⟨f s, hfT s hs, ?_⟩
  have h1 := hfle s' hs'
  have hA1 := hfA s hs
  have hA2 := hfA s' hs'
  have h3 := hfle s hs
  have h4 := hfY s' hs'
  rw [← heq] at h1 hA2
  have := hX Y _ _ hA2 hA1 (by omega) (by omega)
  omega

/-- One stage of Theorem G: no n with b L ≤ n < b (L + 1) is blocked. -/
lemma stageG {A : Set ℕ} {N₀ : ℕ} {X e b : ℕ → ℕ}
    (hN : ∀ m, N₀ ≤ m → ∃ x ∈ A, ∃ y ∈ A, x + y = m)
    (hX : ∀ Y a a', a ∈ A → a' ∈ A → a < a' → a' ≤ a + Y → a < X Y)
    (he : StrictMono e) (heA : ∀ k, e k ∈ A) (hb : StrictMono b)
    {L n Y1 Z Y2 W : ℕ}
    (hn1 : b L ≤ n) (hn2 : n < b (L + 1))
    (hY1 : e (2 * L + 2) ≤ Y1) (hZ : X Y1 + Y1 ≤ Z)
    (hY2 : e (Z + 2 * L + 2) ≤ Y2) (hZW : Z ≤ W) (hW : X Y2 + Y2 ≤ W)
    (hbL : Y2 + N₀ ≤ b L) (hgap : ∀ i, i < L → b i + W ≤ b L)
    (hbl : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = n →
      x ∈ range b ∨ y ∈ range b ∨ z ∈ range b) :
    False := by
  have hidx : ∀ i, b i ≤ n → i ≤ L := fun i hi => by
    by_contra h
    have : b (L + 1) ≤ b i := hb.monotone (by omega)
    omega
  have hDcard : ((Finset.range (L + 1)).image b).card ≤ L + 1 := by
    simpa using Finset.card_image_le (s := Finset.range (L + 1)) (f := b)
  have hTcard : ((Finset.range L).image b).card ≤ L := by
    simpa using Finset.card_image_le (s := Finset.range L) (f := b)
  have hcl : ∀ k, e k ≤ Y2 → e k ∉ (Finset.range (L + 1)).image b →
      ∃ i, i ≤ L ∧ b i + e k ≤ n ∧ n - b i - e k ∈ A := by
    intro k hk hkD
    have hnB : e k ∉ range b := by
      rintro ⟨i, hi⟩
      apply hkD
      rw [Finset.mem_image]
      exact ⟨i, Finset.mem_range.mpr (by have := hidx i (by omega); omega), hi⟩
    obtain ⟨t, ⟨i, rfl⟩, h1, h2⟩ := claim1 hN hbl (heA k) hnB (by omega)
    exact ⟨i, hidx i (by omega), h1, h2⟩
  have step1 : n < b L + Z := by
    obtain ⟨t, ht, hlt⟩ := pigBlock hX he (D := (Finset.range (L + 1)).image b)
      (T := (Finset.range (L + 1)).image b) (k₀ := 0) (m := 2 * L + 3) (Y := Y1) (n := n)
      (by omega) (fun k hk => le_trans (he.monotone (by omega)) hY1) (by
        intro k _ hk hkD
        obtain ⟨i, hi, h1, h2⟩ := hcl k (le_trans (he.monotone (by omega)) hY2) hkD
        exact ⟨b i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩, h1, h2⟩)
    rw [Finset.mem_image] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    rw [Finset.mem_range] at hi
    rcases Nat.lt_or_ge i L with h | h
    · have := hgap i h
      omega
    · have hiL : i = L := by omega
      subst hiL
      omega
  obtain ⟨t, ht, hlt⟩ := pigBlock hX he (D := (Finset.range (L + 1)).image b)
    (T := (Finset.range L).image b) (k₀ := Z + 1) (m := 2 * L + 2) (Y := Y2) (n := n)
    (by omega) (fun k hk => le_trans (he.monotone (by omega)) hY2) (by
      intro k hk0 hk hkD
      obtain ⟨i, hi, h1, h2⟩ := hcl k (le_trans (he.monotone (by omega)) hY2) hkD
      have hke : k ≤ e k := he.le_apply
      refine ⟨b i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ?_, rfl⟩, h1, h2⟩
      by_contra hcon
      have hiL : i = L := by omega
      subst hiL
      omega)
  rw [Finset.mem_image] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  rw [Finset.mem_range] at hi
  have := hgap i hi
  omega

/-- The gap function: two elements of A at distance at most Y start below X Y. -/
lemma exists_X {A : Set ℕ} (hfin : ∀ u, 1 ≤ u → {a | a ∈ A ∧ a + u ∈ A}.Finite) :
    ∀ Y, ∃ X, ∀ a a', a ∈ A → a' ∈ A → a < a' → a' ≤ a + Y → a < X := by
  intro Y
  induction Y with
  | zero => exact ⟨0, fun a a' _ _ h1 h2 => by omega⟩
  | succ Y ih =>
    obtain ⟨X, hX⟩ := ih
    obtain ⟨M, hM⟩ := (hfin (Y + 1) (by omega)).bddAbove
    refine ⟨max X (M + 1), fun a a' ha ha' h1 h2 => ?_⟩
    rcases Nat.lt_or_ge a' (a + Y + 1) with h | h
    · exact lt_of_lt_of_le (hX a a' ha ha' h1 (by omega)) (le_max_left _ _)
    · have e : a' = a + (Y + 1) := by omega
      have hmem : a ∈ {a | a ∈ A ∧ a + (Y + 1) ∈ A} := ⟨ha, e ▸ ha'⟩
      have hle : a ≤ M := hM hmem
      exact lt_of_lt_of_le (by omega) (le_max_right _ _)

/-- Thresholds of Theorem G at stage L. -/
def zG (X e : ℕ → ℕ) (L : ℕ) : ℕ := X (e (2 * L + 2)) + e (2 * L + 2)

def yG (X e : ℕ → ℕ) (L : ℕ) : ℕ := e (zG X e L + 2 * L + 2)

def wG (X e : ℕ → ℕ) (L : ℕ) : ℕ := zG X e L + (X (yG X e L) + yG X e L)

theorem thmG {A : Set ℕ} {N₀ a₀ : ℕ}
    (hN : ∀ m, N₀ ≤ m → ∃ x ∈ A, ∃ y ∈ A, x + y = m) (ha₀ : a₀ ∈ A)
    (hfin : ∀ u, 1 ≤ u → {a | a ∈ A ∧ a + u ∈ A}.Finite) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧
      ∀ n, N₀ + a₀ ≤ n → ∃ x ∈ A \ B, ∃ y ∈ A \ B, ∃ z ∈ A \ B, x + y + z = n := by
  have hAinf : A.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨M, hM⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hN (N₀ + 2 * M + 1) (by omega)
    have h1 : x ≤ M := hM hx
    have h2 : y ≤ M := hM hy
    omega
  choose X hX using exists_X hfin
  have he : StrictMono (Nat.nth (fun a => a ∈ A)) := Nat.nth_strictMono hAinf
  have heA : ∀ k, Nat.nth (fun a => a ∈ A) k ∈ A := Nat.nth_mem_of_infinite hAinf
  generalize Nat.nth (fun a => a ∈ A) = e at he heA
  obtain ⟨b, hbA, hb0, hbf⟩ := exists_seq A hAinf (yG X e 0 + N₀ + a₀ + 1)
    (fun i x => x + wG X e (i + 1) + yG X e (i + 1) + N₀ + 1)
  have hbf' : ∀ i, b i + wG X e (i + 1) + yG X e (i + 1) + N₀ + 1 ≤ b (i + 1) := hbf
  have hb : StrictMono b := strictMono_nat_of_lt_succ (fun i => by have := hbf' i; omega)
  have hbL : ∀ L, yG X e L + N₀ ≤ b L := by
    intro L
    cases L with
    | zero => omega
    | succ m => have := hbf' m; omega
  have hgap : ∀ L i, i < L → b i + wG X e L ≤ b L := by
    intro L i hi
    cases L with
    | zero => omega
    | succ m =>
      have h1 := hbf' m
      have h2 : b i ≤ b m := hb.monotone (by omega)
      omega
  exact finish hN ha₀ hb hbA (by omega) (fun L n h1 h2 hbl =>
    stageG hN hX he heA hb (Y1 := e (2 * L + 2)) (Z := zG X e L) (Y2 := yG X e L)
      (W := wG X e L) h1 h2 le_rfl le_rfl le_rfl (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      (hbL L) (hgap L) hbl)

/- Theorem R: some difference recurs. -/

/-- Number of elements of the recurring set needed at stage L. -/
def mR (L : ℕ) : ℕ := 2 * (L + 1) + (L + 1) * (L + 1)

/-- One stage of Theorem R: no n with b L ≤ n < b (L + 1) is blocked. -/
lemma stageR {A : Set ℕ} {N₀ u : ℕ} {p b : ℕ → ℕ}
    (hN : ∀ m, N₀ ≤ m → ∃ x ∈ A, ∃ y ∈ A, x + y = m) (hu : 1 ≤ u)
    (hp : StrictMono p) (hpA : ∀ k, p k ∈ A) (hpu : ∀ k, p k + u ∈ A)
    (hb : StrictMono b) (hbu : ∀ i, b i + u ∈ A) (hsp : ∀ i, b i + u < b (i + 1))
    {L n : ℕ} (hn1 : b L ≤ n) (hn2 : n < b (L + 1))
    (hbL : p (mR L) + u + N₀ ≤ b L)
    (hbl : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = n →
      x ∈ range b ∨ y ∈ range b ∨ z ∈ range b) :
    False := by
  have hidx : ∀ i, b i ≤ n → i ≤ L := fun i hi => by
    by_contra h
    have : b (L + 1) ≤ b i := hb.monotone (by omega)
    omega
  obtain ⟨D, hD⟩ : ∃ D : Finset ℕ, D = (Finset.range (L + 1)).image b := ⟨_, rfl⟩
  have hDcard : D.card ≤ L + 1 := by
    rw [hD]
    simpa using Finset.card_image_le (s := Finset.range (L + 1)) (f := b)
  have hBD : ∀ t ∈ range b, t ≤ n → t ∈ D := by
    rintro _ ⟨i, rfl⟩ hi
    rw [hD, Finset.mem_image]
    exact ⟨i, Finset.mem_range.mpr (by have := hidx i hi; omega), rfl⟩
  have hSU : (Finset.range (mR L + 1)).image p ⊆
      (D.image (fun t => t - u) ∪ D) ∪ (D ×ˢ D).image (fun q => n - u - q.1 - q.2) := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_range] at hk
    have hle : p k ≤ p (mR L) := hp.monotone (by omega)
    by_cases htB : p k + u ∈ range b
    · have hmem := hBD _ htB (by omega)
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨p k + u, hmem, by omega⟩
    · obtain ⟨t, ⟨i, rfl⟩, h1, h2⟩ := claim1 hN hbl (hpu k) htB (by omega)
      have hsum : p k + (b i + u) + (n - b i - (p k + u)) = n := by omega
      rcases hbl _ (hpA k) _ (hbu i) _ h2 hsum with h | h | h
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact hBD _ h (by omega)
      · obtain ⟨i', hi'⟩ := h
        exfalso
        have hlt : b i < b i' := by omega
        have hii : i < i' := hb.lt_iff_lt.mp hlt
        have hmono : b (i + 1) ≤ b i' := hb.monotone (by omega)
        have := hsp i
        omega
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(b i, n - b i - (p k + u)),
          Finset.mem_product.mpr ⟨hBD _ ⟨i, rfl⟩ (by omega), hBD _ h (by omega)⟩, ?_⟩
        show n - u - b i - (n - b i - (p k + u)) = p k
        omega
  have hScard : ((Finset.range (mR L + 1)).image p).card = mR L + 1 := by
    rw [Finset.card_image_of_injective _ hp.injective, Finset.card_range]
  have hUcard : ((D.image (fun t => t - u) ∪ D) ∪
      (D ×ˢ D).image (fun q => n - u - q.1 - q.2)).card ≤ D.card + D.card + D.card * D.card := by
    refine le_trans (Finset.card_union_le _ _) ?_
    have h1 := Finset.card_union_le (D.image (fun t => t - u)) D
    have h2 := Finset.card_image_le (s := D) (f := fun t => t - u)
    have h3 := Finset.card_image_le (s := D ×ˢ D) (f := fun q : ℕ × ℕ => n - u - q.1 - q.2)
    rw [Finset.card_product] at h3
    omega
  have hle := Finset.card_le_card hSU
  have hsq : D.card * D.card ≤ (L + 1) * (L + 1) := Nat.mul_le_mul hDcard hDcard
  have hm : mR L = 2 * (L + 1) + (L + 1) * (L + 1) := rfl
  omega

theorem thmR {A : Set ℕ} {N₀ a₀ u : ℕ}
    (hN : ∀ m, N₀ ≤ m → ∃ x ∈ A, ∃ y ∈ A, x + y = m) (ha₀ : a₀ ∈ A) (hu : 1 ≤ u)
    (hinf : {a | a ∈ A ∧ a + u ∈ A}.Infinite) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧
      ∀ n, N₀ + a₀ ≤ n → ∃ x ∈ A \ B, ∃ y ∈ A \ B, ∃ z ∈ A \ B, x + y + z = n := by
  have hp : StrictMono (Nat.nth (fun a => a ∈ A ∧ a + u ∈ A)) := Nat.nth_strictMono hinf
  have hpP : ∀ k, Nat.nth (fun a => a ∈ A ∧ a + u ∈ A) k ∈ A ∧
      Nat.nth (fun a => a ∈ A ∧ a + u ∈ A) k + u ∈ A := Nat.nth_mem_of_infinite hinf
  generalize Nat.nth (fun a => a ∈ A ∧ a + u ∈ A) = p at hp hpP
  obtain ⟨b, hbP, hb0, hbf⟩ := exists_seq _ hinf (p (mR 0) + u + N₀ + a₀ + 1)
    (fun i x => x + u + p (mR (i + 1)) + N₀ + 1)
  have hbf' : ∀ i, b i + u + p (mR (i + 1)) + N₀ + 1 ≤ b (i + 1) := hbf
  have hb : StrictMono b := strictMono_nat_of_lt_succ (fun i => by have := hbf' i; omega)
  have hbL : ∀ L, p (mR L) + u + N₀ ≤ b L := by
    intro L
    cases L with
    | zero => omega
    | succ m => have := hbf' m; omega
  exact finish hN ha₀ hb (fun i => (hbP i).1) (by omega) (fun L n h1 h2 hbl =>
    stageR hN hu hp (fun k => (hpP k).1) (fun k => (hpP k).2) hb (fun i => (hbP i).2)
      (fun i => by have := hbf' i; omega) h1 h2 (hbL L) hbl)

/-- Order 2, in elementary form. -/
theorem order2_core {A : Set ℕ} {N₀ : ℕ}
    (hN : ∀ m, N₀ ≤ m → ∃ x ∈ A, ∃ y ∈ A, x + y = m) :
    ∃ (B : Set ℕ) (N₁ : ℕ), B ⊆ A ∧ B.Infinite ∧
      ∀ n, N₁ ≤ n → ∃ x ∈ A \ B, ∃ y ∈ A \ B, ∃ z ∈ A \ B, x + y + z = n := by
  obtain ⟨a₀, ha₀, -⟩ := hN N₀ le_rfl
  by_cases h : ∃ u, 1 ≤ u ∧ {a | a ∈ A ∧ a + u ∈ A}.Infinite
  · obtain ⟨u, hu, hinf⟩ := h
    obtain ⟨B, h1, h2, h3⟩ := thmR hN ha₀ hu hinf
    exact ⟨B, _, h1, h2, h3⟩
  · have hfin : ∀ u, 1 ≤ u → {a | a ∈ A ∧ a + u ∈ A}.Finite := by
      intro u hu
      by_contra hcon
      exact h ⟨u, hu, hcon⟩
    obtain ⟨B, h1, h2, h3⟩ := thmG hN ha₀ hfin
    exact ⟨B, _, h1, h2, h3⟩

/-- Order 2 of Erdos problem 881, with no minimality hypothesis. -/
theorem order2 (A : Set ℕ) (hA : A.IsAsymptoticAddBasisOfOrder 2) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ (A \ B).IsAsymptoticAddBasisOfOrder 3 := by
  obtain ⟨N₀, hN⟩ : ∃ N₀, ∀ m, N₀ ≤ m → ∃ x ∈ A, ∃ y ∈ A, x + y = m := by
    have h := hA
    rw [Set.isAsymptoticAddBasisOfOrder_two_iff, Nat.cofinite_eq_atTop,
      Filter.eventually_atTop] at h
    obtain ⟨N₀, h⟩ := h
    exact ⟨N₀, fun m hm => Set.mem_add.mp (h m hm)⟩
  obtain ⟨B, N₁, hBA, hBinf, hB⟩ := order2_core hN
  refine ⟨B, hBA, hBinf, ?_⟩
  change ∀ᶠ n in Filter.cofinite, n ∈ (3 : ℕ) • (A \ B)
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨N₁, fun n hn => ?_⟩
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := hB n hn
  rw [succ_nsmul, two_nsmul]
  exact Set.add_mem_add (Set.add_mem_add hx hy) hz

end Erdos881Order2

theorem OMA.solution : OMA.R_Erdos881_erdos_881_R1_H2_R1.H1 :=
  fun A hA => Erdos881Order2.order2 A hA.1
