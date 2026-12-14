import OMAReductions.R_arxiv_2008_13232_R1

/-!
# Step H1 of arxiv-2008.13232.R1: the fence `[k,1,1,1,1,1,k]` has centered chains

The fence has `2k+6` vertices: a left arm `0..k`, four middle vertices `k+1..k+4` and a
right arm `k+5..2k+5`. The interior composition `[1,1,1,1,1]` has symmetric ranks
(reversal followed by complement is a rank-reversing bijection on its ideals), so the
prescribed shift is `0` and every chain must have end ranks adding up to `2k+6`.

An ideal is coded by `(a, m, b)`: `a` and `b` count the chosen vertices of the two arms and
`m < 8` codes the chosen middle vertices. The coded poset is split into shells
`a = s` or `b = k+1-s`; each shell is a product of a chain with the 8-element middle
lattice, minus six corner points, and is cut into explicit saturated symmetric chains
(8 chains for a long shell, 6 for the shell of length 5, 5 for the core). The
decomposition is assembled by induction on `k`.
-/

open OMA.S_arxiv_2008_13232

namespace OMA.F7


theorem sum7 (k : ℕ) : [k,1,1,1,1,1,k].sum + 1 = 2*k+6 := by
  simp only [List.sum_cons, List.sum_nil]; omega

theorem ideal7_iff (k : ℕ) (A : Finset (Vertex [k,1,1,1,1,1,k])) :
    IsFenceIdeal [k,1,1,1,1,1,k] A ↔
      ∀ x y : Vertex [k,1,1,1,1,1,k], y.val = x.val + 1 →
        ((x.val < k ∨ x.val = k+1 ∨ x.val = k+3 ∨ k+5 ≤ x.val) → y ∈ A → x ∈ A) ∧
        ((x.val = k ∨ x.val = k+2 ∨ x.val = k+4) → x ∈ A → y ∈ A) := by
  constructor
  · intro h x y hxy
    have h0 := h ⟨0, by simp⟩ x y
    have h1 := h ⟨1, by simp⟩ x y
    have h2 := h ⟨2, by simp⟩ x y
    have h3 := h ⟨3, by simp⟩ x y
    have h4 := h ⟨4, by simp⟩ x y
    have h5 := h ⟨5, by simp⟩ x y
    have h6 := h ⟨6, by simp⟩ x y
    simp at h0 h1 h2 h3 h4 h5 h6
    have hy : y.val < 2*k+6 := (sum7 k) ▸ y.isLt
    constructor
    · rintro (hx | hx | hx | hx) hyA
      · exact h0 (by omega) hxy hyA
      · exact h2 (by omega) (by omega) hxy hyA
      · exact h4 (by omega) (by omega) hxy hyA
      · exact h6 (by omega) (by omega) hxy hyA
    · rintro (hx | hx | hx) hxA
      · exact h1 (by omega) (by omega) hxy hxA
      · exact h3 (by omega) (by omega) hxy hxA
      · exact h5 (by omega) (by omega) hxy hxA
  · intro h j x y
    obtain ⟨j, hj⟩ := j
    have hj' : j < 7 := hj
    have hy : y.val < 2*k+6 := (sum7 k) ▸ y.isLt
    interval_cases j <;> simp <;> intros <;>
      first
        | exact (h x y (by assumption)).1 (by omega) (by assumption)
        | exact (h x y (by assumption)).2 (by omega) (by assumption)

/-- reversal-complement of a subset of `Fin n` -/
def rc {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n) := (Aᶜ).image Fin.rev

theorem mem_rc {n : ℕ} (A : Finset (Fin n)) (x : Fin n) : x ∈ rc A ↔ Fin.rev x ∉ A := by
  unfold rc
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    rw [Fin.rev_rev]
    exact Finset.mem_compl.mp hy
  · intro h
    exact Finset.mem_image.mpr ⟨Fin.rev x, Finset.mem_compl.mpr h, Fin.rev_rev x⟩

theorem rc_rc {n : ℕ} (A : Finset (Fin n)) : rc (rc A) = A := by
  ext x
  rw [mem_rc, mem_rc, Fin.rev_rev, not_not]

theorem card_rc {n : ℕ} (A : Finset (Fin n)) : (rc A).card = n - A.card := by
  unfold rc
  rw [Finset.card_image_of_injective _ Fin.rev_injective, Finset.card_compl, Fintype.card_fin]

theorem ideal5_iff (A : Finset (Vertex [1,1,1,1,1])) :
    IsFenceIdeal [1,1,1,1,1] A ↔
      ∀ x y : Vertex [1,1,1,1,1], y.val = x.val + 1 →
        (x.val % 2 = 0 → y ∈ A → x ∈ A) ∧ (x.val % 2 = 1 → x ∈ A → y ∈ A) := by
  constructor
  · intro h x y hxy
    have h0 := h ⟨0, by simp⟩ x y
    have h1 := h ⟨1, by simp⟩ x y
    have h2 := h ⟨2, by simp⟩ x y
    have h3 := h ⟨3, by simp⟩ x y
    have h4 := h ⟨4, by simp⟩ x y
    simp at h0 h1 h2 h3 h4
    have hy : y.val < 6 := y.isLt
    constructor
    · intro hx hyA
      rcases (by omega : x.val = 0 ∨ x.val = 2 ∨ x.val = 4) with e | e | e
      · exact h0 (by omega) hxy hyA
      · exact h2 (by omega) (by omega) hxy hyA
      · exact h4 (by omega) (by omega) hxy hyA
    · intro hx hxA
      rcases (by omega : x.val = 1 ∨ x.val = 3) with e | e
      · exact h1 (by omega) (by omega) hxy hxA
      · exact h3 (by omega) (by omega) hxy hxA
  · intro h j x y
    obtain ⟨j, hj⟩ := j
    have hj' : j < 5 := hj
    have hy : y.val < 6 := y.isLt
    interval_cases j <;> simp <;> intros <;>
      first
        | exact (h x y (by assumption)).1 (by omega) (by assumption)
        | exact (h x y (by assumption)).2 (by omega) (by assumption)

theorem ideal5_rc (A : Finset (Vertex [1,1,1,1,1])) (h : IsFenceIdeal [1,1,1,1,1] A) :
    IsFenceIdeal [1,1,1,1,1] (rc A) := by
  rw [ideal5_iff] at h ⊢
  intro x y hxy
  have hx6 : x.val < 6 := x.isLt
  have hy6 : y.val < 6 := y.isLt
  have e1 : (Fin.rev y).val = 6 - (y.val + 1) := Fin.val_rev y
  have e2 : (Fin.rev x).val = 6 - (x.val + 1) := Fin.val_rev x
  have key := h (Fin.rev y) (Fin.rev x) (by omega)
  rw [mem_rc, mem_rc]
  constructor
  · intro hx hy hxA
    exact hy (key.1 (by omega) hxA)
  · intro hx hxA hyA
    exact hxA (key.2 (by omega) hyA)

theorem sym5 : SymmetricRanks [1,1,1,1,1] := by
  intro k hk
  have hk6 : k ≤ 6 := hk
  show rankCount [1,1,1,1,1] k = rankCount [1,1,1,1,1] (6 - k)
  unfold rankCount
  let f : FenceIdeal [1,1,1,1,1] → FenceIdeal [1,1,1,1,1] :=
    fun A => ⟨rc A.val, ideal5_rc A.val A.property⟩
  have hf : ∀ A, f (f A) = A := fun A => Subtype.ext (rc_rc A.val)
  have hinj : Function.Injective f := fun A B hAB => by
    have := congrArg f hAB
    rwa [hf, hf] at this
  have hcard : ∀ A : FenceIdeal [1,1,1,1,1], (f A).val.card = 6 - A.val.card := fun A => by
    show (rc A.val).card = 6 - A.val.card
    rw [card_rc]
    rfl
  have himg : f '' {A : FenceIdeal [1,1,1,1,1] | A.val.card = k} =
      {A : FenceIdeal [1,1,1,1,1] | A.val.card = 6 - k} := by
    ext B
    constructor
    · rintro ⟨A, hA, rfl⟩
      have hA' : A.val.card = k := hA
      show (f A).val.card = 6 - k
      rw [hcard, hA']
    · intro hB
      have hB' : B.val.card = 6 - k := hB
      refine ⟨f B, ?_, hf B⟩
      show (f B).val.card = k
      rw [hcard, hB']
      omega
  rw [← himg, Set.ncard_image_of_injective _ hinj]

theorem shift0 (k : ℕ) : PrescribedShift [k,1,1,1,1,1,k] 0 := by
  unfold PrescribedShift
  rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp)]
  exact Or.inl ⟨sym5, rfl⟩

/-! ## Coordinates

An ideal of the fence `[k,1,1,1,1,1,k]` is coded by `(a, m, b)`:
`a` = number of chosen vertices of the left arm `0..k`, `b` = number of chosen
vertices of the right arm `k+5..2k+5`, and `m < 8` codes the chosen subset of the
four middle vertices `k+1..k+4`:
`0 ↦ ∅, 1 ↦ {1}, 2 ↦ {3}, 3 ↦ {1,3}, 4 ↦ {3,4}, 5 ↦ {1,2,3}, 6 ↦ {1,3,4}, 7 ↦ {1,2,3,4}`.
The rank is `a + (m+1)/2 + b`.
-/

abbrev In1 (m : ℕ) : Prop := m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 6 ∨ m = 7
abbrev In2 (m : ℕ) : Prop := m = 5 ∨ m = 7
abbrev In3 (m : ℕ) : Prop := 2 ≤ m
abbrev In4 (m : ℕ) : Prop := m = 4 ∨ m = 6 ∨ m = 7

abbrev Valid (k a m b : ℕ) : Prop :=
  a ≤ k+1 ∧ b ≤ k+1 ∧ m < 8 ∧ (a = k+1 → In1 m) ∧ (In4 m → 1 ≤ b)

abbrev Msub (m m' : ℕ) : Prop :=
  (In1 m → In1 m') ∧ (In2 m → In2 m') ∧ (In3 m → In3 m') ∧ (In4 m → In4 m')

abbrev Le (a m b a' m' b' : ℕ) : Prop := a ≤ a' ∧ b ≤ b' ∧ Msub m m'

/-- A partition of the points satisfying `V` into saturated chains whose end ranks add up to `N`. -/
def SCD (V : ℕ → ℕ → ℕ → Prop) (N : ℕ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (lab : ℕ → ℕ → ℕ → T) (lo hi : T → ℕ),
    (∀ a m b a' m' b', V a m b → V a' m' b' → lab a m b = lab a' m' b' →
        a + (m+1)/2 + b ≤ a' + (m'+1)/2 + b' → Le a m b a' m' b') ∧
    ∀ t : T, lo t ≤ hi t ∧ lo t + hi t = N ∧
      ∀ r : ℕ, (lo t ≤ r ∧ r ≤ hi t) ↔
        ∃ a m b, V a m b ∧ lab a m b = t ∧ a + (m+1)/2 + b = r

theorem scd_single (C : ℕ → ℕ → ℕ → Prop) (N lo hi : ℕ) (h1 : lo ≤ hi) (h2 : lo + hi = N)
    (hord : ∀ a m b a' m' b', C a m b → C a' m' b' →
      a + (m+1)/2 + b ≤ a' + (m'+1)/2 + b' → Le a m b a' m' b')
    (hr1 : ∀ a m b, C a m b → lo ≤ a + (m+1)/2 + b ∧ a + (m+1)/2 + b ≤ hi)
    (hr2 : ∀ r, lo ≤ r → r ≤ hi → ∃ a m b, C a m b ∧ a + (m+1)/2 + b = r) : SCD C N := by
  refine ⟨Unit, inferInstance, fun _ _ _ => (), fun _ => lo, fun _ => hi, ?_, ?_⟩
  · intro a m b a' m' b' h h' _ hr
    exact hord a m b a' m' b' h h' hr
  · intro t
    refine ⟨h1, h2, fun r => ⟨fun ⟨hl, hh⟩ => ?_, ?_⟩⟩
    · obtain ⟨a, m, b, hc, hr⟩ := hr2 r hl hh
      exact ⟨a, m, b, hc, rfl, hr⟩
    · rintro ⟨a, m, b, hc, _, rfl⟩
      exact hr1 a m b hc

theorem scd_union {V1 V2 : ℕ → ℕ → ℕ → Prop} {N : ℕ} (h1 : SCD V1 N) (h2 : SCD V2 N)
    (hd : ∀ a m b, V1 a m b → V2 a m b → False) :
    SCD (fun a m b => V1 a m b ∨ V2 a m b) N := by
  classical
  obtain ⟨T1, hT1, lab1, lo1, hi1, ho1, hr1⟩ := h1
  obtain ⟨T2, hT2, lab2, lo2, hi2, ho2, hr2⟩ := h2
  refine ⟨T1 ⊕ T2, inferInstance,
    fun a m b => if V1 a m b then Sum.inl (lab1 a m b) else Sum.inr (lab2 a m b),
    Sum.elim lo1 lo2, Sum.elim hi1 hi2, ?_, ?_⟩
  · intro a m b a' m' b' h h' hl hr
    dsimp only at hl
    by_cases c : V1 a m b
    · by_cases c' : V1 a' m' b'
      · rw [if_pos c, if_pos c'] at hl
        exact ho1 a m b a' m' b' c c' (Sum.inl.inj hl) hr
      · rw [if_pos c, if_neg c'] at hl
        cases hl
    · by_cases c' : V1 a' m' b'
      · rw [if_neg c, if_pos c'] at hl
        cases hl
      · rw [if_neg c, if_neg c'] at hl
        exact ho2 a m b a' m' b' (h.resolve_left c) (h'.resolve_left c') (Sum.inr.inj hl) hr
  · rintro (t | t)
    · obtain ⟨hlo, hsum, hr⟩ := hr1 t
      refine ⟨hlo, hsum, fun r => ?_⟩
      show (lo1 t ≤ r ∧ r ≤ hi1 t) ↔ _
      rw [hr r]
      constructor
      · rintro ⟨a, m, b, hv, hl, hrk⟩
        exact ⟨a, m, b, Or.inl hv, by dsimp only; rw [if_pos hv, hl], hrk⟩
      · rintro ⟨a, m, b, _, hl, hrk⟩
        dsimp only at hl
        by_cases c : V1 a m b
        · rw [if_pos c] at hl
          exact ⟨a, m, b, c, Sum.inl.inj hl, hrk⟩
        · rw [if_neg c] at hl
          cases hl
    · obtain ⟨hlo, hsum, hr⟩ := hr2 t
      refine ⟨hlo, hsum, fun r => ?_⟩
      show (lo2 t ≤ r ∧ r ≤ hi2 t) ↔ _
      rw [hr r]
      constructor
      · rintro ⟨a, m, b, hv, hl, hrk⟩
        exact ⟨a, m, b, Or.inr hv, by dsimp only; rw [if_neg (fun c => hd a m b c hv), hl], hrk⟩
      · rintro ⟨a, m, b, hv, hl, hrk⟩
        dsimp only at hl
        by_cases c : V1 a m b
        · rw [if_pos c] at hl
          cases hl
        · rw [if_neg c] at hl
          exact ⟨a, m, b, hv.resolve_left c, Sum.inr.inj hl, hrk⟩

theorem scd_congr {V W : ℕ → ℕ → ℕ → Prop} {N : ℕ} (hV : SCD V N)
    (h : ∀ a m b, V a m b ↔ W a m b) : SCD W N := by
  have e : V = W := by
    funext a m b
    exact propext (h a m b)
  rw [← e]
  exact hV

theorem scd_shift {V : ℕ → ℕ → ℕ → Prop} {N N' : ℕ} (hN : N' = N + 2) (h : SCD V N) :
    SCD (fun a m b => 1 ≤ a ∧ V (a-1) m b) N' := by
  obtain ⟨T, hT, lab, lo, hi, ho, hr⟩ := h
  refine ⟨T, hT, fun a m b => lab (a-1) m b, fun t => lo t + 1, fun t => hi t + 1, ?_, ?_⟩
  · intro a m b a' m' b' h h' hl hrk
    have h0 := h.1
    have h0' := h'.1
    have key := ho (a-1) m b (a'-1) m' b' h.2 h'.2 hl (by omega)
    exact ⟨by omega, key.2.1, key.2.2⟩
  · intro t
    obtain ⟨h1, h2, h3⟩ := hr t
    show lo t + 1 ≤ hi t + 1 ∧ lo t + 1 + (hi t + 1) = N' ∧
      ∀ r : ℕ, (lo t + 1 ≤ r ∧ r ≤ hi t + 1) ↔
        ∃ a m b, (1 ≤ a ∧ V (a-1) m b) ∧ lab (a-1) m b = t ∧ a + (m+1)/2 + b = r
    refine ⟨by omega, by omega, fun r => ⟨fun ⟨hl, hh⟩ => ?_, ?_⟩⟩
    · obtain ⟨a, m, b, hv, hlab, hrk⟩ := (h3 (r-1)).mp ⟨by omega, by omega⟩
      refine ⟨a+1, m, b, ⟨by omega, ?_⟩, ?_, by omega⟩
      · rw [Nat.add_sub_cancel]
        exact hv
      · rw [Nat.add_sub_cancel]
        exact hlab
    · rintro ⟨a, m, b, ⟨ha, hv⟩, hlab, hrk⟩
      have key := (h3 (a - 1 + (m+1)/2 + b)).mpr ⟨a-1, m, b, hv, hlab, rfl⟩
      omega

/-! ## Chains

The outer shell of `Valid K` is `a = 0 ∨ b = K+1`; on it `a + b` runs over `0..2K+2`.
-/

abbrev Sg (K a b : ℕ) : Prop := a ≤ K+1 ∧ b ≤ K+1 ∧ (a = 0 ∨ b = K+1)

abbrev Sh (K a m b : ℕ) : Prop := Valid K a m b ∧ (a = 0 ∨ b = K+1)

theorem shell_pt (K i : ℕ) (hi : i ≤ 2*K+2) : ∃ a b, Sg K a b ∧ a + b = i :=
  ⟨i - (K+1), min i (K+1), by omega, by omega⟩

theorem le_chA {a m b a' m' b' : ℕ}
    (h : a ≤ a' ∧ b ≤ b' ∧ m ≤ m' ∧ (m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7) ∧
      (m' = 0 ∨ m' = 1 ∨ m' = 3 ∨ m' = 5 ∨ m' = 7)) : Le a m b a' m' b' := by
  omega

theorem le_chB {a m b a' m' b' : ℕ}
    (h : a ≤ a' ∧ b ≤ b' ∧ m ≤ m' ∧ (m = 2 ∨ m = 4 ∨ m = 6) ∧
      (m' = 2 ∨ m' = 4 ∨ m' = 6)) : Le a m b a' m' b' := by
  omega

abbrev C0 (K a m b : ℕ) : Prop := Sg K a b ∧
  ((m = 0 ∧ a + b ≤ 2*K+1) ∨ (m = 1 ∧ 2*K+1 ≤ a + b) ∨ (m = 3 ∧ a + b = 2*K+2) ∨
   (m = 5 ∧ a + b = 2*K+2) ∨ (m = 7 ∧ a + b = 2*K+2))

abbrev C1 (K a m b : ℕ) : Prop := Sg K a b ∧
  ((m = 1 ∧ a + b ≤ 2*K) ∨ (m = 3 ∧ 2*K ≤ a + b ∧ a + b ≤ 2*K+1) ∨
   (m = 5 ∧ a + b = 2*K+1) ∨ (m = 7 ∧ a + b = 2*K+1))

abbrev C2 (K a m b : ℕ) : Prop := Sg K a b ∧
  ((m = 3 ∧ a + b + 1 ≤ 2*K) ∨ (m = 5 ∧ 2*K ≤ a + b + 1 ∧ a + b ≤ 2*K) ∨
   (m = 7 ∧ a + b = 2*K))

abbrev C3 (K a m b : ℕ) : Prop := Sg K a b ∧
  ((m = 5 ∧ a + b + 2 ≤ 2*K) ∨ (m = 7 ∧ 2*K ≤ a + b + 2 ∧ a + b + 1 ≤ 2*K))

abbrev C4 (K a m b : ℕ) : Prop := Sg K a b ∧ (m = 7 ∧ 1 ≤ a + b ∧ a + b + 3 ≤ 2*K)

abbrev S1 (K a m b : ℕ) : Prop := Sg K a b ∧
  ((m = 2 ∧ a + b ≤ 2*K+1) ∨ (m = 4 ∧ a + b = 2*K+1) ∨ (m = 6 ∧ 2*K+1 ≤ a + b))

abbrev S2 (K a m b : ℕ) : Prop := Sg K a b ∧
  ((m = 4 ∧ 1 ≤ a + b ∧ a + b ≤ 2*K) ∨ (m = 6 ∧ a + b = 2*K))

abbrev S3 (K a m b : ℕ) : Prop := Sg K a b ∧ (m = 6 ∧ 1 ≤ a + b ∧ a + b + 1 ≤ 2*K)

theorem scd_C0 (K : ℕ) : SCD (C0 K) (2*K+6) := by
  refine scd_single _ _ 0 (2*K+6) (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    exact le_chA (by omega)
  · intro a m b h
    omega
  · intro r _ hr
    rcases (by omega : r ≤ 2*K+1 ∨ r = 2*K+2 ∨ r = 2*K+3 ∨ r = 2*K+4 ∨ r = 2*K+5 ∨ r = 2*K+6)
      with c | c | c | c | c | c
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K r (by omega)
      exact ⟨a, 0, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K+1) (by omega)
      exact ⟨a, 1, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K+2) (by omega)
      exact ⟨a, 1, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K+2) (by omega)
      exact ⟨a, 3, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K+2) (by omega)
      exact ⟨a, 5, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K+2) (by omega)
      exact ⟨a, 7, b, by omega, by omega⟩

theorem scd_C1 (K : ℕ) : SCD (C1 K) (2*K+6) := by
  refine scd_single _ _ 1 (2*K+5) (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    exact le_chA (by omega)
  · intro a m b h
    omega
  · intro r hl hr
    rcases (by omega : r ≤ 2*K+1 ∨ r = 2*K+2 ∨ r = 2*K+3 ∨ r = 2*K+4 ∨ r = 2*K+5)
      with c | c | c | c | c
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (r-1) (by omega)
      exact ⟨a, 1, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K) (by omega)
      exact ⟨a, 3, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K+1) (by omega)
      exact ⟨a, 3, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K+1) (by omega)
      exact ⟨a, 5, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K+1) (by omega)
      exact ⟨a, 7, b, by omega, by omega⟩

theorem scd_C2 (K : ℕ) (hK : 1 ≤ K) : SCD (C2 K) (2*K+6) := by
  refine scd_single _ _ 2 (2*K+4) (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    exact le_chA (by omega)
  · intro a m b h
    omega
  · intro r hl hr
    rcases (by omega : r ≤ 2*K+1 ∨ r = 2*K+2 ∨ r = 2*K+3 ∨ r = 2*K+4) with c | c | c | c
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (r-2) (by omega)
      exact ⟨a, 3, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K-1) (by omega)
      exact ⟨a, 5, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K) (by omega)
      exact ⟨a, 5, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K) (by omega)
      exact ⟨a, 7, b, by omega, by omega⟩

theorem scd_C3 (K : ℕ) (hK : 1 ≤ K) : SCD (C3 K) (2*K+6) := by
  refine scd_single _ _ 3 (2*K+3) (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    exact le_chA (by omega)
  · intro a m b h
    omega
  · intro r hl hr
    rcases (by omega : r ≤ 2*K+1 ∨ r = 2*K+2 ∨ r = 2*K+3) with c | c | c
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (r-3) (by omega)
      exact ⟨a, 5, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K-2) (by omega)
      exact ⟨a, 7, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K-1) (by omega)
      exact ⟨a, 7, b, by omega, by omega⟩

theorem scd_C4 (K : ℕ) (hK : 2 ≤ K) : SCD (C4 K) (2*K+6) := by
  refine scd_single _ _ 5 (2*K+1) (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    exact le_chA (by omega)
  · intro a m b h
    omega
  · intro r hl hr
    obtain ⟨a, b, hs, hab⟩ := shell_pt K (r-4) (by omega)
    exact ⟨a, 7, b, by omega, by omega⟩

theorem scd_S1 (K : ℕ) : SCD (S1 K) (2*K+6) := by
  refine scd_single _ _ 1 (2*K+5) (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    exact le_chB (by omega)
  · intro a m b h
    omega
  · intro r hl hr
    rcases (by omega : r ≤ 2*K+2 ∨ r = 2*K+3 ∨ r = 2*K+4 ∨ r = 2*K+5) with c | c | c | c
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (r-1) (by omega)
      exact ⟨a, 2, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K+1) (by omega)
      exact ⟨a, 4, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K+1) (by omega)
      exact ⟨a, 6, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K+2) (by omega)
      exact ⟨a, 6, b, by omega, by omega⟩

theorem scd_S2 (K : ℕ) (hK : 1 ≤ K) : SCD (S2 K) (2*K+6) := by
  refine scd_single _ _ 3 (2*K+3) (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    exact le_chB (by omega)
  · intro a m b h
    omega
  · intro r hl hr
    rcases (by omega : r ≤ 2*K+2 ∨ r = 2*K+3) with c | c
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (r-2) (by omega)
      exact ⟨a, 4, b, by omega, by omega⟩
    · obtain ⟨a, b, hs, hab⟩ := shell_pt K (2*K) (by omega)
      exact ⟨a, 6, b, by omega, by omega⟩

theorem scd_S3 (K : ℕ) (hK : 1 ≤ K) : SCD (S3 K) (2*K+6) := by
  refine scd_single _ _ 4 (2*K+2) (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    exact le_chB (by omega)
  · intro a m b h
    omega
  · intro r hl hr
    obtain ⟨a, b, hs, hab⟩ := shell_pt K (r-3) (by omega)
    exact ⟨a, 6, b, by omega, by omega⟩

/-! ### The shell for `K ≥ 2` -/

theorem cover_gen (K : ℕ) (hK : 2 ≤ K) (a m b : ℕ) :
    (C0 K a m b ∨ C1 K a m b ∨ C2 K a m b ∨ C3 K a m b ∨ C4 K a m b ∨
      S1 K a m b ∨ S2 K a m b ∨ S3 K a m b) ↔ Sh K a m b := by
  constructor
  · rintro (h | h | h | h | h | h | h | h) <;> omega
  · rintro ⟨⟨ha, hb, hm, h1, h4⟩, hs⟩
    interval_cases m
    · left; omega
    · rcases (by omega : a + b ≤ 2*K ∨ 2*K+1 ≤ a + b) with c | c
      · right; left; omega
      · left; omega
    · right; right; right; right; right; left; omega
    · rcases (by omega : a + b + 1 ≤ 2*K ∨ (2*K ≤ a + b ∧ a + b ≤ 2*K+1) ∨ a + b = 2*K+2)
        with c | c | c
      · right; right; left; omega
      · right; left; omega
      · left; omega
    · rcases (by omega : a + b ≤ 2*K ∨ a + b = 2*K+1) with c | c
      · right; right; right; right; right; right; left; omega
      · right; right; right; right; right; left; omega
    · rcases (by omega : a + b + 2 ≤ 2*K ∨ (2*K ≤ a + b + 1 ∧ a + b ≤ 2*K) ∨
        a + b = 2*K+1 ∨ a + b = 2*K+2) with c | c | c | c
      · right; right; right; left; omega
      · right; right; left; omega
      · right; left; omega
      · left; omega
    · rcases (by omega : a + b + 1 ≤ 2*K ∨ a + b = 2*K ∨ 2*K+1 ≤ a + b) with c | c | c
      · right; right; right; right; right; right; right; omega
      · right; right; right; right; right; right; left; omega
      · right; right; right; right; right; left; omega
    · rcases (by omega : a + b + 3 ≤ 2*K ∨ (2*K ≤ a + b + 2 ∧ a + b + 1 ≤ 2*K) ∨
        a + b = 2*K ∨ a + b = 2*K+1 ∨ a + b = 2*K+2) with c | c | c | c | c
      · right; right; right; right; left; omega
      · right; right; right; left; omega
      · right; right; left; omega
      · right; left; omega
      · left; omega

theorem dj0 (K a m b : ℕ) : C0 K a m b →
    (C1 K a m b ∨ C2 K a m b ∨ C3 K a m b ∨ C4 K a m b ∨ S1 K a m b ∨ S2 K a m b ∨ S3 K a m b) →
    False := by
  intro h h'
  omega

theorem dj1 (K a m b : ℕ) : C1 K a m b →
    (C2 K a m b ∨ C3 K a m b ∨ C4 K a m b ∨ S1 K a m b ∨ S2 K a m b ∨ S3 K a m b) → False := by
  intro h h'
  omega

theorem dj2 (K a m b : ℕ) : C2 K a m b →
    (C3 K a m b ∨ C4 K a m b ∨ S1 K a m b ∨ S2 K a m b ∨ S3 K a m b) → False := by
  intro h h'
  omega

theorem dj3 (K a m b : ℕ) : C3 K a m b →
    (C4 K a m b ∨ S1 K a m b ∨ S2 K a m b ∨ S3 K a m b) → False := by
  intro h h'
  omega

theorem dj4 (K a m b : ℕ) : C4 K a m b → (S1 K a m b ∨ S2 K a m b ∨ S3 K a m b) → False := by
  intro h h'
  omega

theorem dj5 (K a m b : ℕ) : S1 K a m b → (S2 K a m b ∨ S3 K a m b) → False := by
  intro h h'
  omega

theorem dj6 (K a m b : ℕ) : S2 K a m b → S3 K a m b → False := by
  intro h h'
  omega

theorem shell_gen (K : ℕ) (hK : 2 ≤ K) : SCD (Sh K) (2*K+6) :=
  scd_congr
    (scd_union (scd_C0 K) (scd_union (scd_C1 K) (scd_union (scd_C2 K (by omega))
      (scd_union (scd_C3 K (by omega)) (scd_union (scd_C4 K hK) (scd_union (scd_S1 K)
        (scd_union (scd_S2 K (by omega)) (scd_S3 K (by omega)) (dj6 K)) (dj5 K)) (dj4 K))
        (dj3 K)) (dj2 K)) (dj1 K)) (dj0 K))
    (cover_gen K hK)

/-! ### The shell for `K = 1` -/

abbrev X2 (a m b : ℕ) : Prop := Sg 1 a b ∧
  ((m = 3 ∧ a + b ≤ 1) ∨ (m = 6 ∧ a + b = 1) ∨ (m = 7 ∧ 1 ≤ a + b ∧ a + b ≤ 2))

abbrev X3 (a m b : ℕ) : Prop := Sg 1 a b ∧ (m = 5 ∧ a + b ≤ 2)

theorem scd_X2 : SCD X2 (2*1+6) := by
  refine scd_single _ _ 2 6 (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    omega
  · intro a m b h
    omega
  · intro r hl hr
    interval_cases r
    · exact ⟨0, 3, 0, by omega, by omega⟩
    · exact ⟨0, 3, 1, by omega, by omega⟩
    · exact ⟨0, 6, 1, by omega, by omega⟩
    · exact ⟨0, 7, 1, by omega, by omega⟩
    · exact ⟨0, 7, 2, by omega, by omega⟩

theorem scd_X3 : SCD X3 (2*1+6) := by
  refine scd_single _ _ 3 5 (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    exact le_chA (by omega)
  · intro a m b h
    omega
  · intro r hl hr
    interval_cases r
    · exact ⟨0, 5, 0, by omega, by omega⟩
    · exact ⟨0, 5, 1, by omega, by omega⟩
    · exact ⟨0, 5, 2, by omega, by omega⟩

theorem cover_one (a m b : ℕ) :
    (C0 1 a m b ∨ C1 1 a m b ∨ S1 1 a m b ∨ S2 1 a m b ∨ X2 a m b ∨ X3 a m b) ↔ Sh 1 a m b := by
  constructor
  · rintro (h | h | h | h | h | h) <;> omega
  · rintro ⟨⟨ha, hb, hm, h1, h4⟩, hs⟩
    interval_cases m
    · left; omega
    · rcases (by omega : a + b ≤ 2 ∨ 3 ≤ a + b) with c | c
      · right; left; omega
      · left; omega
    · right; right; left; omega
    · rcases (by omega : a + b ≤ 1 ∨ (2 ≤ a + b ∧ a + b ≤ 3) ∨ a + b = 4) with c | c | c
      · right; right; right; right; left; omega
      · right; left; omega
      · left; omega
    · rcases (by omega : a + b ≤ 2 ∨ a + b = 3) with c | c
      · right; right; right; left; omega
      · right; right; left; omega
    · rcases (by omega : a + b ≤ 2 ∨ a + b = 3 ∨ a + b = 4) with c | c | c
      · right; right; right; right; right; omega
      · right; left; omega
      · left; omega
    · rcases (by omega : a + b = 1 ∨ a + b = 2 ∨ 3 ≤ a + b) with c | c | c
      · right; right; right; right; left; omega
      · right; right; right; left; omega
      · right; right; left; omega
    · rcases (by omega : a + b ≤ 2 ∨ a + b = 3 ∨ a + b = 4) with c | c | c
      · right; right; right; right; left; omega
      · right; left; omega
      · left; omega

theorem dk0 (a m b : ℕ) : C0 1 a m b →
    (C1 1 a m b ∨ S1 1 a m b ∨ S2 1 a m b ∨ X2 a m b ∨ X3 a m b) → False := by
  intro h h'
  omega

theorem dk1 (a m b : ℕ) : C1 1 a m b →
    (S1 1 a m b ∨ S2 1 a m b ∨ X2 a m b ∨ X3 a m b) → False := by
  intro h h'
  omega

theorem dk2 (a m b : ℕ) : S1 1 a m b → (S2 1 a m b ∨ X2 a m b ∨ X3 a m b) → False := by
  intro h h'
  omega

theorem dk3 (a m b : ℕ) : S2 1 a m b → (X2 a m b ∨ X3 a m b) → False := by
  intro h h'
  omega

theorem dk4 (a m b : ℕ) : X2 a m b → X3 a m b → False := by
  intro h h'
  omega

theorem shell_one : SCD (Sh 1) (2*1+6) :=
  scd_congr
    (scd_union (scd_C0 1) (scd_union (scd_C1 1) (scd_union (scd_S1 1)
      (scd_union (scd_S2 1 (by omega)) (scd_union scd_X2 scd_X3 dk4) dk3) dk2) dk1) dk0)
    cover_one

/-! ### The base `k = 0` -/

abbrev B1 (a m b : ℕ) : Prop :=
  (a = 0 ∧ b = 0 ∧ (m = 0 ∨ m = 1)) ∨ (a = 1 ∧ b = 0 ∧ (m = 1 ∨ m = 3 ∨ m = 5)) ∨
    (a = 1 ∧ b = 1 ∧ (m = 5 ∨ m = 7))

abbrev B2 (a m b : ℕ) : Prop :=
  (a = 0 ∧ b = 0 ∧ (m = 2 ∨ m = 3 ∨ m = 5)) ∨ (a = 0 ∧ b = 1 ∧ (m = 5 ∨ m = 7))

abbrev B3 (a m b : ℕ) : Prop :=
  (a = 0 ∧ b = 1 ∧ (m = 0 ∨ m = 1 ∨ m = 3)) ∨ (a = 1 ∧ b = 1 ∧ (m = 3 ∨ m = 6))

abbrev B4 (a m b : ℕ) : Prop := a = 0 ∧ b = 1 ∧ (m = 2 ∨ m = 4 ∨ m = 6)

abbrev B5 (a m b : ℕ) : Prop := a = 1 ∧ b = 1 ∧ m = 1

theorem scd_B1 : SCD B1 (2*0+6) := by
  refine scd_single _ _ 0 6 (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    exact le_chA (by omega)
  · intro a m b h
    omega
  · intro r _ hr
    interval_cases r
    · exact ⟨0, 0, 0, by omega, by omega⟩
    · exact ⟨0, 1, 0, by omega, by omega⟩
    · exact ⟨1, 1, 0, by omega, by omega⟩
    · exact ⟨1, 3, 0, by omega, by omega⟩
    · exact ⟨1, 5, 0, by omega, by omega⟩
    · exact ⟨1, 5, 1, by omega, by omega⟩
    · exact ⟨1, 7, 1, by omega, by omega⟩

theorem scd_B2 : SCD B2 (2*0+6) := by
  refine scd_single _ _ 1 5 (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    omega
  · intro a m b h
    omega
  · intro r hl hr
    interval_cases r
    · exact ⟨0, 2, 0, by omega, by omega⟩
    · exact ⟨0, 3, 0, by omega, by omega⟩
    · exact ⟨0, 5, 0, by omega, by omega⟩
    · exact ⟨0, 5, 1, by omega, by omega⟩
    · exact ⟨0, 7, 1, by omega, by omega⟩

theorem scd_B3 : SCD B3 (2*0+6) := by
  refine scd_single _ _ 1 5 (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    omega
  · intro a m b h
    omega
  · intro r hl hr
    interval_cases r
    · exact ⟨0, 0, 1, by omega, by omega⟩
    · exact ⟨0, 1, 1, by omega, by omega⟩
    · exact ⟨0, 3, 1, by omega, by omega⟩
    · exact ⟨1, 3, 1, by omega, by omega⟩
    · exact ⟨1, 6, 1, by omega, by omega⟩

theorem scd_B4 : SCD B4 (2*0+6) := by
  refine scd_single _ _ 2 4 (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    exact le_chB (by omega)
  · intro a m b h
    omega
  · intro r hl hr
    interval_cases r
    · exact ⟨0, 2, 1, by omega, by omega⟩
    · exact ⟨0, 4, 1, by omega, by omega⟩
    · exact ⟨0, 6, 1, by omega, by omega⟩

theorem scd_B5 : SCD B5 (2*0+6) := by
  refine scd_single _ _ 3 3 (by omega) (by omega) ?_ ?_ ?_
  · intro a m b a' m' b' h h' hr
    exact le_chA (by omega)
  · intro a m b h
    omega
  · intro r hl hr
    exact ⟨1, 1, 1, by omega, by omega⟩

theorem cover_zero (a m b : ℕ) :
    (B1 a m b ∨ B2 a m b ∨ B3 a m b ∨ B4 a m b ∨ B5 a m b) ↔ Valid 0 a m b := by
  constructor
  · rintro (h | h | h | h | h) <;> omega
  · rintro ⟨ha, hb, hm, h1, h4⟩
    interval_cases m <;> interval_cases a <;> interval_cases b <;> first | decide | omega

theorem db1 (a m b : ℕ) : B1 a m b → (B2 a m b ∨ B3 a m b ∨ B4 a m b ∨ B5 a m b) → False := by
  intro h h'
  omega

theorem db2 (a m b : ℕ) : B2 a m b → (B3 a m b ∨ B4 a m b ∨ B5 a m b) → False := by
  intro h h'
  omega

theorem db3 (a m b : ℕ) : B3 a m b → (B4 a m b ∨ B5 a m b) → False := by
  intro h h'
  omega

theorem db4 (a m b : ℕ) : B4 a m b → B5 a m b → False := by
  intro h h'
  omega

theorem base_zero : SCD (Valid 0) (2*0+6) :=
  scd_congr
    (scd_union scd_B1 (scd_union scd_B2 (scd_union scd_B3 (scd_union scd_B4 scd_B5 db4) db3)
      db2) db1)
    cover_zero

/-! ### Induction on `k` -/

theorem decomp (k a m b : ℕ) :
    (Sh (k+1) a m b ∨ (1 ≤ a ∧ Valid k (a-1) m b)) ↔ Valid (k+1) a m b := by
  omega

theorem decomp_disj (k a m b : ℕ) : Sh (k+1) a m b → (1 ≤ a ∧ Valid k (a-1) m b) → False := by
  intro h h'
  omega

theorem shell_all (k : ℕ) : SCD (Sh (k+1)) (2*(k+1)+6) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    exact shell_one
  · exact shell_gen (k+1) (by omega)

theorem scd_all : ∀ k : ℕ, SCD (Valid k) (2*k+6) := by
  intro k
  induction k with
  | zero => exact base_zero
  | succ k ih =>
    exact scd_congr (scd_union (shell_all k) (scd_shift (by omega) ih) (decomp_disj k)) (decomp k)

/-! ## From fence ideals to coordinates -/

/-- Membership of the vertex with index `x` in the ideal coded by `(a, m, b)`. -/
abbrev Mem (k a m b x : ℕ) : Prop :=
  x < a ∨ (x = k+1 ∧ In1 m) ∨ (x = k+2 ∧ In2 m) ∨ (x = k+3 ∧ In3 m) ∨ (x = k+4 ∧ In4 m) ∨
    (k+5 ≤ x ∧ x < k+5+b)

theorem mem_mono {k a m b a' m' b' x : ℕ} (h : Le a m b a' m' b') (hx : Mem k a m b x) :
    Mem k a' m' b' x := by
  omega

theorem mem_at1 {k a m b : ℕ} (ha : a ≤ k+1) : Mem k a m b (k+1) ↔ In1 m := by
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · omega
    · exact h
    · omega
    · omega
    · omega
    · omega
  · intro h
    exact Or.inr (Or.inl ⟨rfl, h⟩)

theorem mem_at2 {k a m b : ℕ} (ha : a ≤ k+1) : Mem k a m b (k+2) ↔ In2 m := by
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · omega
    · omega
    · exact h
    · omega
    · omega
    · omega
  · intro h
    exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))

theorem mem_at3 {k a m b : ℕ} (ha : a ≤ k+1) : Mem k a m b (k+3) ↔ In3 m := by
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · omega
    · omega
    · omega
    · exact h
    · omega
    · omega
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))

theorem mem_at4 {k a m b : ℕ} (ha : a ≤ k+1) : Mem k a m b (k+4) ↔ In4 m := by
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
    · omega
    · omega
    · omega
    · omega
    · exact h
    · omega
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))

theorem init_seg (P : ℕ → Prop) (n : ℕ) (hd : ∀ x, x < n → P (x+1) → P x) :
    ∃ a, a ≤ n+1 ∧ ∀ x, x ≤ n → (P x ↔ x < a) := by
  induction n with
  | zero =>
    by_cases h : P 0
    · refine ⟨1, by omega, fun x hx => ?_⟩
      have e : x = 0 := by omega
      subst e
      exact ⟨fun _ => by omega, fun _ => h⟩
    · refine ⟨0, by omega, fun x hx => ?_⟩
      have e : x = 0 := by omega
      subst e
      exact ⟨fun hp => absurd hp h, fun hlt => by omega⟩
  | succ n ih =>
    obtain ⟨a, ha, hax⟩ := ih (fun x hx => hd x (by omega))
    by_cases h : P (n+1)
    · have hn : P n := hd n (by omega) h
      have han : n < a := (hax n (le_refl n)).mp hn
      refine ⟨n+2, by omega, fun x hx => ?_⟩
      by_cases hxn : x ≤ n
      · have key := hax x hxn
        exact ⟨fun _ => by omega, fun _ => key.mpr (by omega)⟩
      · have e : x = n+1 := by omega
        subst e
        exact ⟨fun _ => by omega, fun _ => h⟩
    · refine ⟨a, by omega, fun x hx => ?_⟩
      by_cases hxn : x ≤ n
      · exact hax x hxn
      · have e : x = n+1 := by omega
        subst e
        exact ⟨fun hp => absurd hp h, fun hlt => by omega⟩

theorem code_exists (p1 p2 p3 p4 : Prop) (h21 : p2 → p1) (h23 : p2 → p3) (h43 : p4 → p3) :
    ∃ m, m < 8 ∧ (p1 ↔ In1 m) ∧ (p2 ↔ In2 m) ∧ (p3 ↔ In3 m) ∧ (p4 ↔ In4 m) := by
  by_cases c1 : p1
  · by_cases c2 : p2
    · by_cases c4 : p4
      · exact ⟨7, by decide, iff_of_true c1 (by decide), iff_of_true c2 (by decide),
          iff_of_true (h23 c2) (by decide), iff_of_true c4 (by decide)⟩
      · exact ⟨5, by decide, iff_of_true c1 (by decide), iff_of_true c2 (by decide),
          iff_of_true (h23 c2) (by decide), iff_of_false c4 (by decide)⟩
    · by_cases c3 : p3
      · by_cases c4 : p4
        · exact ⟨6, by decide, iff_of_true c1 (by decide), iff_of_false c2 (by decide),
            iff_of_true c3 (by decide), iff_of_true c4 (by decide)⟩
        · exact ⟨3, by decide, iff_of_true c1 (by decide), iff_of_false c2 (by decide),
            iff_of_true c3 (by decide), iff_of_false c4 (by decide)⟩
      · exact ⟨1, by decide, iff_of_true c1 (by decide), iff_of_false c2 (by decide),
          iff_of_false c3 (by decide), iff_of_false (fun c4 => c3 (h43 c4)) (by decide)⟩
  · have c2 : ¬ p2 := fun c2 => c1 (h21 c2)
    by_cases c3 : p3
    · by_cases c4 : p4
      · exact ⟨4, by decide, iff_of_false c1 (by decide), iff_of_false c2 (by decide),
          iff_of_true c3 (by decide), iff_of_true c4 (by decide)⟩
      · exact ⟨2, by decide, iff_of_false c1 (by decide), iff_of_false c2 (by decide),
          iff_of_true c3 (by decide), iff_of_false c4 (by decide)⟩
    · exact ⟨0, by decide, iff_of_false c1 (by decide), iff_of_false c2 (by decide),
        iff_of_false c3 (by decide), iff_of_false (fun c4 => c3 (h43 c4)) (by decide)⟩

/-- Membership in a subset of `Fin N`, as a predicate on `ℕ`. -/
abbrev MemN {N : ℕ} (A : Finset (Fin N)) (x : ℕ) : Prop := ∃ hx : x < N, (⟨x, hx⟩ : Fin N) ∈ A

/-- The seven-segment ideal condition, on `Fin N` with `N = 2k+6`. -/
abbrev Ideal7 (k N : ℕ) (A : Finset (Fin N)) : Prop :=
  ∀ x y : Fin N, y.val = x.val + 1 →
    ((x.val < k ∨ x.val = k+1 ∨ x.val = k+3 ∨ k+5 ≤ x.val) → y ∈ A → x ∈ A) ∧
    ((x.val = k ∨ x.val = k+2 ∨ x.val = k+4) → x ∈ A → y ∈ A)

theorem coords_of_ideal (k N : ℕ) (hN : N = 2*k+6) (A : Finset (Fin N)) (hA : Ideal7 k N A) :
    ∃ a m b, Valid k a m b ∧
      ∀ (x : ℕ) (hx : x < N), (⟨x, hx⟩ : Fin N) ∈ A ↔ Mem k a m b x := by
  have hP : ∀ (x : ℕ) (hx : x < N), (⟨x, hx⟩ : Fin N) ∈ A ↔ MemN A x :=
    fun x hx => ⟨fun h => ⟨hx, h⟩, fun ⟨_, h⟩ => h⟩
  have up : ∀ x, x + 1 < N → (x < k ∨ x = k+1 ∨ x = k+3 ∨ k+5 ≤ x) →
      MemN A (x+1) → MemN A x := by
    rintro x hx hc ⟨h1, h2⟩
    exact ⟨by omega, (hA ⟨x, by omega⟩ ⟨x+1, h1⟩ rfl).1 hc h2⟩
  have dn : ∀ x, x + 1 < N → (x = k ∨ x = k+2 ∨ x = k+4) → MemN A x → MemN A (x+1) := by
    rintro x hx hc ⟨h1, h2⟩
    exact ⟨hx, (hA ⟨x, h1⟩ ⟨x+1, hx⟩ rfl).2 hc h2⟩
  obtain ⟨a, ha, hax⟩ := init_seg (MemN A) k (fun x hx => up x (by omega) (Or.inl hx))
  obtain ⟨b, hb, hbx⟩ := init_seg (fun x => MemN A (k+5+x)) k
    (fun x hx => up (k+5+x) (by omega) (by omega))
  obtain ⟨m, hm, h1, h2, h3, h4⟩ :=
    code_exists (MemN A (k+1)) (MemN A (k+2)) (MemN A (k+3)) (MemN A (k+4))
      (up (k+1) (by omega) (by omega)) (dn (k+2) (by omega) (by omega))
      (up (k+3) (by omega) (by omega))
  refine ⟨a, m, b, ⟨ha, hb, hm, ?_, ?_⟩, ?_⟩
  · intro hak
    have hk : MemN A k := (hax k (le_refl k)).mpr (by omega)
    exact h1.mp (dn k (by omega) (Or.inl rfl) hk)
  · intro h4m
    have h5 : MemN A (k+5+0) := dn (k+4) (by omega) (by omega) (h4.mpr h4m)
    have h6 := (hbx 0 (by omega)).mp h5
    omega
  · intro x hx
    rw [hP x hx]
    rcases (by omega : x ≤ k ∨ x = k+1 ∨ x = k+2 ∨ x = k+3 ∨ x = k+4 ∨ k+5 ≤ x)
      with c | c | c | c | c | c
    · rw [hax x c]
      omega
    · subst c
      rw [h1]
      exact (mem_at1 ha).symm
    · subst c
      rw [h2]
      exact (mem_at2 ha).symm
    · subst c
      rw [h3]
      exact (mem_at3 ha).symm
    · subst c
      rw [h4]
      exact (mem_at4 ha).symm
    · have key := hbx (x - (k+5)) (by omega)
      have e : k+5+(x-(k+5)) = x := by omega
      rw [e] at key
      rw [key]
      omega

theorem ideal_of_coords (k N : ℕ) (a m b : ℕ) (hv : Valid k a m b)
    (S : Finset (Fin N))
    (hS : ∀ (x : ℕ) (hx : x < N), (⟨x, hx⟩ : Fin N) ∈ S ↔ Mem k a m b x) : Ideal7 k N S := by
  intro x y hxy
  have hx : x ∈ S ↔ Mem k a m b x.val := hS x.val x.isLt
  have hy : y ∈ S ↔ Mem k a m b y.val := hS y.val y.isLt
  have hyN := y.isLt
  rw [hx, hy]
  constructor
  · intro hc hm
    omega
  · intro hc hm
    omega

theorem code_inj (m m' : ℕ) (hm : m < 8) (hm' : m' < 8) (e1 : In1 m ↔ In1 m')
    (e2 : In2 m ↔ In2 m') (e3 : In3 m ↔ In3 m') (e4 : In4 m ↔ In4 m') : m = m' := by
  interval_cases m <;> interval_cases m' <;> omega

theorem coords_unique (k N : ℕ) (hN : N = 2*k+6) {a m b a' m' b' : ℕ} (hv : Valid k a m b)
    (hv' : Valid k a' m' b') (h : ∀ x, x < N → (Mem k a m b x ↔ Mem k a' m' b' x)) :
    a = a' ∧ m = m' ∧ b = b' := by
  obtain ⟨ha1, hb1, hm1, -, -⟩ := hv
  obtain ⟨ha2, hb2, hm2, -, -⟩ := hv'
  have ha : a = a' := by
    rcases Nat.lt_trichotomy a a' with c | c | c
    · have h1 : Mem k a m b a := (h a (by omega)).mpr (Or.inl c)
      omega
    · exact c
    · have h1 : Mem k a' m' b' a' := (h a' (by omega)).mp (Or.inl c)
      omega
  have hb : b = b' := by
    rcases Nat.lt_trichotomy b b' with c | c | c
    · have h1 : Mem k a m b (k+5+b) := (h (k+5+b) (by omega)).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))
      omega
    · exact c
    · have h1 : Mem k a' m' b' (k+5+b') := (h (k+5+b') (by omega)).mp
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))
      omega
  have e1 : In1 m ↔ In1 m' :=
    (mem_at1 ha1).symm.trans ((h (k+1) (by omega)).trans (mem_at1 ha2))
  have e2 : In2 m ↔ In2 m' :=
    (mem_at2 ha1).symm.trans ((h (k+2) (by omega)).trans (mem_at2 ha2))
  have e3 : In3 m ↔ In3 m' :=
    (mem_at3 ha1).symm.trans ((h (k+3) (by omega)).trans (mem_at3 ha2))
  have e4 : In4 m ↔ In4 m' :=
    (mem_at4 ha1).symm.trans ((h (k+4) (by omega)).trans (mem_at4 ha2))
  exact ⟨ha, code_inj m m' hm1 hm2 e1 e2 e3 e4, hb⟩

/-! ### Cardinality -/

abbrev MemF (k a p1 p2 p3 p4 b x : ℕ) : Prop :=
  x < a ∨ (x = k+1 ∧ 1 ≤ p1) ∨ (x = k+2 ∧ 1 ≤ p2) ∨ (x = k+3 ∧ 1 ≤ p3) ∨ (x = k+4 ∧ 1 ≤ p4) ∨
    (k+5 ≤ x ∧ x < k+5+b)

theorem peel_step {N : ℕ} (S : Finset (Fin N)) (v : ℕ) (hv : v < N) (P Q : ℕ → Prop)
    (hS : ∀ (x : ℕ) (hx : x < N), (⟨x, hx⟩ : Fin N) ∈ S ↔ P x) (hPv : P v)
    (hQ : ∀ x, x < N → (Q x ↔ (x ≠ v ∧ P x))) (n : ℕ)
    (ih : ∀ S' : Finset (Fin N),
      (∀ (x : ℕ) (hx : x < N), (⟨x, hx⟩ : Fin N) ∈ S' ↔ Q x) → S'.card = n) :
    S.card = n + 1 := by
  have hmem : (⟨v, hv⟩ : Fin N) ∈ S := (hS v hv).mpr hPv
  rw [← Finset.card_erase_add_one hmem]
  congr 1
  apply ih
  intro x hx
  rw [Finset.mem_erase, hS x hx, hQ x hx]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => h1 (Fin.ext e), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => h1 (congrArg Fin.val e), h2⟩

theorem card_flags (k N : ℕ) (hN : N = 2*k+6) :
    ∀ (n a p1 p2 p3 p4 b : ℕ) (S : Finset (Fin N)), a + p1 + p2 + p3 + p4 + b = n →
      a ≤ k+1 → b ≤ k+1 → p1 ≤ 1 → p2 ≤ 1 → p3 ≤ 1 → p4 ≤ 1 →
      (∀ (x : ℕ) (hx : x < N), (⟨x, hx⟩ : Fin N) ∈ S ↔ MemF k a p1 p2 p3 p4 b x) →
      S.card = n := by
  intro n
  induction n with
  | zero =>
    intro a p1 p2 p3 p4 b S hn ha hb h1 h2 h3 h4 hS
    rw [Finset.card_eq_zero]
    ext ⟨x, hx⟩
    rw [hS x hx]
    constructor
    · intro hm
      omega
    · intro hm
      exact absurd hm (Finset.notMem_empty _)
  | succ n ih =>
    intro a p1 p2 p3 p4 b S hn ha hb h1 h2 h3 h4 hS
    by_cases ca : 1 ≤ a
    · exact peel_step S (a-1) (by omega) _ (MemF k (a-1) p1 p2 p3 p4 b) hS (by omega)
        (fun x hx => by omega) n
        (fun S' hS' => ih (a-1) p1 p2 p3 p4 b S' (by omega) (by omega) hb h1 h2 h3 h4 hS')
    by_cases cb : 1 ≤ b
    · exact peel_step S (k+5+(b-1)) (by omega) _ (MemF k a p1 p2 p3 p4 (b-1)) hS (by omega)
        (fun x hx => by omega) n
        (fun S' hS' => ih a p1 p2 p3 p4 (b-1) S' (by omega) ha (by omega) h1 h2 h3 h4 hS')
    by_cases c1 : 1 ≤ p1
    · exact peel_step S (k+1) (by omega) _ (MemF k a 0 p2 p3 p4 b) hS (by omega)
        (fun x hx => by omega) n
        (fun S' hS' => ih a 0 p2 p3 p4 b S' (by omega) ha hb (by omega) h2 h3 h4 hS')
    by_cases c2 : 1 ≤ p2
    · exact peel_step S (k+2) (by omega) _ (MemF k a p1 0 p3 p4 b) hS (by omega)
        (fun x hx => by omega) n
        (fun S' hS' => ih a p1 0 p3 p4 b S' (by omega) ha hb h1 (by omega) h3 h4 hS')
    by_cases c3 : 1 ≤ p3
    · exact peel_step S (k+3) (by omega) _ (MemF k a p1 p2 0 p4 b) hS (by omega)
        (fun x hx => by omega) n
        (fun S' hS' => ih a p1 p2 0 p4 b S' (by omega) ha hb h1 h2 (by omega) h4 hS')
    by_cases c4 : 1 ≤ p4
    · exact peel_step S (k+4) (by omega) _ (MemF k a p1 p2 p3 0 b) hS (by omega)
        (fun x hx => by omega) n
        (fun S' hS' => ih a p1 p2 p3 0 b S' (by omega) ha hb h1 h2 h3 (by omega) hS')
    exfalso
    omega

theorem card_of_mem (k N : ℕ) (hN : N = 2*k+6) (a m b : ℕ) (hv : Valid k a m b)
    (S : Finset (Fin N))
    (hS : ∀ (x : ℕ) (hx : x < N), (⟨x, hx⟩ : Fin N) ∈ S ↔ Mem k a m b x) :
    S.card = a + (m+1)/2 + b := by
  obtain ⟨ha, hb, hm, -, -⟩ := hv
  interval_cases m
  · exact card_flags k N hN _ a 0 0 0 0 b S (by omega) ha hb (by omega) (by omega) (by omega)
      (by omega) (fun x hx => (hS x hx).trans (by omega))
  · exact card_flags k N hN _ a 1 0 0 0 b S (by omega) ha hb (by omega) (by omega) (by omega)
      (by omega) (fun x hx => (hS x hx).trans (by omega))
  · exact card_flags k N hN _ a 0 0 1 0 b S (by omega) ha hb (by omega) (by omega) (by omega)
      (by omega) (fun x hx => (hS x hx).trans (by omega))
  · exact card_flags k N hN _ a 1 0 1 0 b S (by omega) ha hb (by omega) (by omega) (by omega)
      (by omega) (fun x hx => (hS x hx).trans (by omega))
  · exact card_flags k N hN _ a 0 0 1 1 b S (by omega) ha hb (by omega) (by omega) (by omega)
      (by omega) (fun x hx => (hS x hx).trans (by omega))
  · exact card_flags k N hN _ a 1 1 1 0 b S (by omega) ha hb (by omega) (by omega) (by omega)
      (by omega) (fun x hx => (hS x hx).trans (by omega))
  · exact card_flags k N hN _ a 1 0 1 1 b S (by omega) ha hb (by omega) (by omega) (by omega)
      (by omega) (fun x hx => (hS x hx).trans (by omega))
  · exact card_flags k N hN _ a 1 1 1 1 b S (by omega) ha hb (by omega) (by omega) (by omega)
      (by omega) (fun x hx => (hS x hx).trans (by omega))

/-! ## The seven-segment fence has centered chains -/

theorem hcc (k : ℕ) : HasCenteredChains [k,1,1,1,1,1,k] := by
  classical
  have hN := sum7 k
  obtain ⟨T, hT, lab, lo, hi, hord, hrange⟩ := scd_all k
  have hco : ∀ A : FenceIdeal [k,1,1,1,1,1,k], ∃ a m b, Valid k a m b ∧
      ∀ (x : ℕ) (hx : x < [k,1,1,1,1,1,k].sum + 1),
        (⟨x, hx⟩ : Vertex [k,1,1,1,1,1,k]) ∈ A.val ↔ Mem k a m b x :=
    fun A => coords_of_ideal k _ hN A.val ((ideal7_iff k A.val).mp A.property)
  choose ca cm cb hval hmem using hco
  have hcard : ∀ A : FenceIdeal [k,1,1,1,1,1,k], A.val.card = ca A + (cm A + 1)/2 + cb A :=
    fun A => card_of_mem k _ hN _ _ _ (hval A) A.val (hmem A)
  let e := Fintype.equivFin T
  refine ⟨0, Fintype.card T, fun A => e (lab (ca A) (cm A) (cb A)), fun i => lo (e.symm i),
    fun i => hi (e.symm i), shift0 k, ?_, ?_⟩
  · intro A B hl hc
    have hl' : lab (ca A) (cm A) (cb A) = lab (ca B) (cm B) (cb B) := e.injective hl
    rw [hcard A, hcard B] at hc
    have hle := hord _ _ _ _ _ _ (hval A) (hval B) hl' hc
    intro x hxA
    exact (hmem B x.val x.isLt).mpr (mem_mono hle ((hmem A x.val x.isLt).mp hxA))
  · intro i
    obtain ⟨h1, h2, h3⟩ := hrange (e.symm i)
    refine ⟨h1, Or.inl ?_, fun r => ?_⟩
    · have hs : lo (e.symm i) + hi (e.symm i) = [k,1,1,1,1,1,k].sum + 1 := by
        rw [h2, hN]
      exact_mod_cast hs
    · rw [h3 r]
      constructor
      · rintro ⟨a, m, b, hv, hl, hr⟩
        obtain ⟨A, hA⟩ : ∃ A : FenceIdeal [k,1,1,1,1,1,k],
            ∀ (x : ℕ) (hx : x < [k,1,1,1,1,1,k].sum + 1),
              (⟨x, hx⟩ : Vertex [k,1,1,1,1,1,k]) ∈ A.val ↔ Mem k a m b x := by
          have hS : ∀ (x : ℕ) (hx : x < [k,1,1,1,1,1,k].sum + 1),
              (⟨x, hx⟩ : Vertex [k,1,1,1,1,1,k]) ∈
                (Finset.univ.filter (fun y : Vertex [k,1,1,1,1,1,k] => Mem k a m b y.val)) ↔
                Mem k a m b x :=
            fun x hx => by
              rw [Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
          exact ⟨⟨_, (ideal7_iff k _).mpr (ideal_of_coords k _ a m b hv _ hS)⟩, hS⟩
        obtain ⟨e1, e2, e3⟩ := coords_unique k _ hN (hval A) hv
          (fun x hx => (hmem A x hx).symm.trans (hA x hx))
        refine ⟨A, ?_, ?_⟩
        · show e (lab (ca A) (cm A) (cb A)) = i
          rw [e1, e2, e3, hl]
          exact e.apply_symm_apply i
        · rw [hcard A, e1, e2, e3]
          exact hr
      · rintro ⟨A, hl, hr⟩
        refine ⟨ca A, cm A, cb A, hval A, ?_, ?_⟩
        · rw [← hl]
          exact (e.symm_apply_apply _).symm
        · rw [← hcard A]
          exact hr

end OMA.F7

theorem OMA.solution : OMA.R_arxiv_2008_13232_R1.H1 := by
  intro k _
  exact OMA.F7.hcc k
