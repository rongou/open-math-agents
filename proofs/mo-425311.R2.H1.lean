import OMAReductions.R_mo_425311_R2
import Mathlib

/-!
# Common domino tiling for three pairwise non-parallel vectors

Credit: @bigdegenenergy

Proves `OMA.R_mo_425311_R2.H1`: any three pairwise non-parallel vectors `v₁, v₂, v₃ ∈ ℤ²`
admit a finite nonempty figure `B ⊂ ℤ²` tiled by translates of `{0, v₁}`, `{0, v₂}`, and `{0, v₃}`.

The construction extracts a primitive positive integer relation `b₁ w₁ + b₂ w₂ = b₃ w₃` with
`wᵢ = ±vᵢ` and `gcd(b₁, b₂, b₃) = 1` via Cramer's rule, then expands an explicit 16-point
universal template `B₀` (tiled by `(1, 0)`, `(0, 1)`, `(1, 1)`) by the product box
`Fin b₁ × Fin b₂ × Fin b₃`. Disjointness follows from Bézout's identity.
-/

namespace OMA.P_mo_425311_R2_H1

open OMA.S_mo_425311

private def sc (k : ℤ) (v : Lattice) : Lattice :=
  (k * v.1, k * v.2)

private lemma sc_one (v : Lattice) : sc 1 v = v := by
  ext <;> simp [sc]

private lemma sc_add (a b : ℤ) (v : Lattice) : sc (a + b) v = sc a v + sc b v := by
  ext <;> simp [sc] <;> ring

private lemma tiles_neg {v : Lattice} {B : Finset Lattice}
    (h : TilesByTranslation {0, -v} B) :
    TilesByTranslation {0, v} B := by
  rw [Finset.pair_comm]
  exact OMA.R_mo_425311_R2.tiles_pair_of_sub (by simpa using h)

private lemma tiles_of_finset {D B shifts : Finset Lattice}
    (hdisj : ∀ t₁ ∈ shifts, ∀ t₂ ∈ shifts, t₁ ≠ t₂ →
      Disjoint (D.image (fun x => t₁ + x)) (D.image (fun x => t₂ + x)))
    (hcov : shifts.biUnion (fun t => D.image (fun x => t + x)) = B) :
    TilesByTranslation D B := by
  refine ⟨shifts, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    have hd := hdisj t₁ ht₁ t₂ ht₂ hne
    change Disjoint ((fun x => t₁ + x) '' (D : Set Lattice))
      ((fun x => t₂ + x) '' (D : Set Lattice))
    rw [← Finset.coe_image, ← Finset.coe_image]
    exact Finset.disjoint_coe.mpr hd
  · change (B : Set Lattice) =
      ⋃ t ∈ (shifts : Set Lattice), (fun x => t + x) '' (D : Set Lattice)
    rw [← hcov, Finset.coe_biUnion]
    ext z
    simp

private def templateB0 : Finset Lattice :=
  {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2),
   (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3)}

private def shifts1 : Finset Lattice :=
  {(0, 0), (0, 1), (1, 2), (1, 3), (2, 1), (2, 4), (3, 2), (3, 3)}

private def shifts2 : Finset Lattice :=
  {(0, 0), (1, 0), (1, 2), (2, 1), (2, 3), (3, 1), (3, 3), (4, 2)}

private def shifts3 : Finset Lattice :=
  {(0, 0), (0, 1), (1, 0), (1, 3), (2, 2), (2, 3), (3, 1), (3, 2)}

private lemma templateB0_mem_zero : (0, 0) ∈ templateB0 := by decide

private lemma templateB0_tiles_10 : TilesByTranslation {0, (1, 0)} templateB0 :=
  tiles_of_finset (shifts := shifts1) (by decide) (by decide)

private lemma templateB0_tiles_01 : TilesByTranslation {0, (0, 1)} templateB0 :=
  tiles_of_finset (shifts := shifts2) (by decide) (by decide)

private lemma templateB0_tiles_11 : TilesByTranslation {0, (1, 1)} templateB0 :=
  tiles_of_finset (shifts := shifts3) (by decide) (by decide)

private lemma dvd_of_gcd3_eq_one {b₁ b₂ b₃ : ℕ}
    (hg : Nat.gcd (Nat.gcd b₁ b₂) b₃ = 1) {z : ℤ}
    (h1 : (b₃ : ℤ) ∣ (b₁ : ℤ) * z) (h2 : (b₃ : ℤ) ∣ (b₂ : ℤ) * z) :
    (b₃ : ℤ) ∣ z := by
  let d := Nat.gcd b₁ b₂
  have hd : (d : ℤ) = (b₁ : ℤ) * Nat.gcdA b₁ b₂ + (b₂ : ℤ) * Nat.gcdB b₁ b₂ :=
    Nat.gcd_eq_gcd_ab b₁ b₂
  have hg1 : (1 : ℤ) = (d : ℤ) * Nat.gcdA d b₃ + (b₃ : ℤ) * Nat.gcdB d b₃ := by
    have h := Nat.gcd_eq_gcd_ab d b₃
    change (Nat.gcd (Nat.gcd b₁ b₂) b₃ : ℤ) = _ at h
    rw [hg] at h
    simpa using h
  have hz : z = (b₁ : ℤ) * z * (Nat.gcdA b₁ b₂ * Nat.gcdA d b₃) +
      (b₂ : ℤ) * z * (Nat.gcdB b₁ b₂ * Nat.gcdA d b₃) +
      (b₃ : ℤ) * (z * Nat.gcdB d b₃) := by
    linear_combination z * hg1 + z * Nat.gcdA d b₃ * hd
  rw [hz]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _))
    (dvd_mul_right (b₃ : ℤ) _)

private lemma eq_zero_of_dvd_and_lt {b : ℕ} {z : ℤ}
    (hdvd : (b : ℤ) ∣ z) (hlo : -(b : ℤ) < z) (hhi : z < (b : ℤ)) :
    z = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : k = 0 := by nlinarith
  simp [hk]

private lemma tiles_expand {α : Type*} [DecidableEq α]
    {B₀ : Finset Lattice} {A : Finset α} {d w : Lattice} {b : ℕ}
    (hd : d ≠ 0) (hb : 0 < b)
    (htile : TilesByTranslation {0, d} B₀)
    (ψ : Lattice × α → Lattice)
    (hstep : ∀ p a, ψ (p + d, a) = ψ (p, a) + sc (b : ℤ) w)
    (hinj : Function.Injective (fun x : Lattice × α × Fin b => ψ (x.1, x.2.1) + sc (x.2.2 : ℤ) w)) :
    TilesByTranslation {0, w}
      ((B₀ ×ˢ A ×ˢ (Finset.univ : Finset (Fin b))).image
        (fun x : Lattice × α × Fin b => ψ (x.1, x.2.1) + sc (x.2.2 : ℤ) w)) := by
  rcases htile with ⟨S, hSdisj, hScov⟩
  let F : Lattice × α × Fin b → Lattice :=
    fun x => ψ (x.1, x.2.1) + sc (x.2.2 : ℤ) w
  let toTriple : Lattice × α × Fin (2 * b) → Lattice × α × Fin b := fun ⟨s, a, k⟩ =>
    if h : k.1 < b then (s, a, ⟨k.1, h⟩) else (s + d, a, ⟨k.1 - b, by omega⟩)
  have hF_toTriple : ∀ (s : Lattice) (a : α) (k : Fin (2 * b)),
      F (toTriple (s, a, k)) = ψ (s, a) + sc (k.1 : ℤ) w := by
    intro s a k
    dsimp only [toTriple, F]
    split_ifs with hk
    · rfl
    · rw [hstep, add_assoc, ← sc_add]
      congr 2
      have hsub : ((k.1 - b : ℕ) : ℤ) = (k.1 : ℤ) - (b : ℤ) := Int.ofNat_sub (by omega)
      rw [hsub]
      ring
  let shifts : Finset Lattice :=
    (S ×ˢ A ×ˢ (Finset.univ : Finset (Fin b))).image
      (fun x : Lattice × α × Fin b => ψ (x.1, x.2.1) + sc (2 * (x.2.2 : ℤ)) w)
  refine ⟨shifts, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ht₁) with ⟨⟨s₁, a₁, j₁⟩, hm₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ht₂) with ⟨⟨s₂, a₂, j₂⟩, hm₂, rfl⟩
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hm₁ hm₂
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, add_zero] at hz₁ hz₂
    have hmem_k : ∀ (s : Lattice) (a : α) (j : Fin b),
        (z = ψ (s, a) + sc (2 * (j : ℤ)) w ∨ z = ψ (s, a) + sc (2 * (j : ℤ)) w + w) →
        ∃ k : Fin (2 * b), k.1 / 2 = j.1 ∧ z = F (toTriple (s, a, k)) := by
      intro s a j hz
      rcases hz with h0 | h1
      · refine ⟨⟨2 * j.1, by omega⟩, by dsimp; omega, ?_⟩
        rw [hF_toTriple]
        simpa using h0
      · refine ⟨⟨2 * j.1 + 1, by omega⟩, by dsimp; omega, ?_⟩
        rw [hF_toTriple]
        rw [h1, add_assoc]
        congr 1
        have : ((2 * j.1 + 1 : ℕ) : ℤ) = 2 * (j : ℤ) + 1 := by push_cast; ring
        rw [this, sc_add, sc_one]
    rcases hmem_k s₁ a₁ j₁ hz₁ with ⟨k₁, hk₁, hz1eq⟩
    rcases hmem_k s₂ a₂ j₂ hz₂ with ⟨k₂, hk₂, hz2eq⟩
    have htr : toTriple (s₁, a₁, k₁) = toTriple (s₂, a₂, k₂) :=
      hinj (hz1eq.symm.trans hz2eq)
    have hs_eq : s₁ = s₂ := by
      by_contra hsne
      have hdisj : Disjoint ((fun x => s₁ + x) '' (({0, d} : Finset Lattice) : Set Lattice))
          ((fun x => s₂ + x) '' (({0, d} : Finset Lattice) : Set Lattice)) :=
        hSdisj (Finset.mem_coe.mpr hm₁.1) (Finset.mem_coe.mpr hm₂.1) hsne
      rw [Set.disjoint_left] at hdisj
      have hp1 : (toTriple (s₁, a₁, k₁)).1 ∈ (fun x => s₁ + x) '' (({0, d} : Finset Lattice) : Set Lattice) := by
        dsimp only [toTriple]
        split_ifs
        · exact ⟨0, by simp, by simp⟩
        · exact ⟨d, by simp, rfl⟩
      have hp2 : (toTriple (s₂, a₂, k₂)).1 ∈ (fun x => s₂ + x) '' (({0, d} : Finset Lattice) : Set Lattice) := by
        dsimp only [toTriple]
        split_ifs
        · exact ⟨0, by simp, by simp⟩
        · exact ⟨d, by simp, rfl⟩
      rw [htr] at hp1
      exact hdisj hp1 hp2
    subst hs_eq
    have ha_eq : a₁ = a₂ := by
      have h2 := congrArg (fun u => u.2.1) htr
      dsimp only [toTriple] at h2
      split_ifs at h2 <;> exact h2
    subst ha_eq
    have hk_eq : k₁.1 = k₂.1 := by
      dsimp only [toTriple] at htr
      split_ifs at htr with hlt₁ hlt₂ hlt₂
      · exact congrArg (fun u => u.2.2.1) htr
      · exfalso
        have hp := congrArg Prod.fst htr
        have : s₁ + 0 = s₁ + d := by simpa using hp
        exact hd (add_left_cancel this).symm
      · exfalso
        have hp := congrArg Prod.fst htr
        have : s₁ + d = s₁ + 0 := by simpa using hp
        exact hd (add_left_cancel this)
      · have h3 : k₁.1 - b = k₂.1 - b := congrArg (fun u => u.2.2.1) htr
        omega
    have hj_eq : j₁ = j₂ := Fin.ext (by omega)
    subst hj_eq
    rfl
  · ext z
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_univ, and_true, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨p, a, r⟩, ⟨hp, ha⟩, rfl⟩
      have hp' : p ∈ (B₀ : Set Lattice) := Finset.mem_coe.mpr hp
      rw [hScov] at hp'
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_image, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp'
      rcases hp' with ⟨s, hs, x, rfl | rfl, hps⟩
      · let k : ℕ := r.1
        have hk : k < 2 * b := by omega
        let j : Fin b := ⟨k / 2, by omega⟩
        have ht : ψ (s, a) + sc (2 * (j : ℤ)) w ∈ shifts :=
          Finset.mem_image.mpr ⟨(s, a, j), by simp [hs, ha], rfl⟩
        refine ⟨ψ (s, a) + sc (2 * (j : ℤ)) w, ht, ?_⟩
        rw [add_zero] at hps
        subst hps
        by_cases hpar : k % 2 = 0
        · refine ⟨0, by simp, ?_⟩
          have hk2 : (r : ℤ) = 2 * (j : ℤ) := by
            change (k : ℤ) = 2 * ((k / 2 : ℕ) : ℤ)
            omega
          rw [add_zero, hk2]
        · refine ⟨w, by simp, ?_⟩
          have hk2 : (r : ℤ) = 2 * (j : ℤ) + 1 := by
            change (k : ℤ) = 2 * ((k / 2 : ℕ) : ℤ) + 1
            omega
          rw [hk2, sc_add, sc_one, add_assoc]
      · let k : ℕ := r.1 + b
        have hk : k < 2 * b := by omega
        let j : Fin b := ⟨k / 2, by omega⟩
        have ht : ψ (s, a) + sc (2 * (j : ℤ)) w ∈ shifts :=
          Finset.mem_image.mpr ⟨(s, a, j), by simp [hs, ha], rfl⟩
        refine ⟨ψ (s, a) + sc (2 * (j : ℤ)) w, ht, ?_⟩
        subst hps
        rw [hstep, add_assoc, ← sc_add]
        by_cases hpar : k % 2 = 0
        · refine ⟨0, by simp, ?_⟩
          have hk2 : (b : ℤ) + (r : ℤ) = 2 * (j : ℤ) := by
            change (b : ℤ) + (r.1 : ℤ) = 2 * (((r.1 + b) / 2 : ℕ) : ℤ)
            omega
          rw [add_zero, hk2]
        · refine ⟨w, by simp, ?_⟩
          have hk2 : (b : ℤ) + (r : ℤ) = 2 * (j : ℤ) + 1 := by
            change (b : ℤ) + (r.1 : ℤ) = 2 * (((r.1 + b) / 2 : ℕ) : ℤ) + 1
            omega
          rw [hk2, sc_add, sc_one, add_assoc]
    · rintro ⟨t, ht, x, hx, rfl⟩
      rcases Finset.mem_image.mp ht with ⟨⟨s, a, j⟩, hm, rfl⟩
      simp only [Finset.mem_product, Finset.mem_univ, and_true] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hsB0 : s ∈ B₀ := by
        have : s ∈ (B₀ : Set Lattice) := by
          rw [hScov]
          exact Set.mem_biUnion (Finset.mem_coe.mpr hm.1) ⟨0, by simp, by simp⟩
        exact Finset.mem_coe.mp this
      have hsdB0 : s + d ∈ B₀ := by
        have : s + d ∈ (B₀ : Set Lattice) := by
          rw [hScov]
          exact Set.mem_biUnion (Finset.mem_coe.mpr hm.1) ⟨d, by simp, rfl⟩
        exact Finset.mem_coe.mp this
      have hfrom_k : ∀ k : Fin (2 * b),
          ∃ p ∈ B₀, ∃ r : Fin b, ψ (p, a) + sc (r : ℤ) w = ψ (s, a) + sc (k.1 : ℤ) w := by
        intro k
        by_cases hlt : k.1 < b
        · exact ⟨s, hsB0, ⟨k.1, hlt⟩, rfl⟩
        · refine ⟨s + d, hsdB0, ⟨k.1 - b, by omega⟩, ?_⟩
          rw [hstep, add_assoc, ← sc_add]
          congr 2
          have hsub : ((k.1 - b : ℕ) : ℤ) = (k.1 : ℤ) - (b : ℤ) := Int.ofNat_sub (by omega)
          rw [hsub]
          ring
      rcases hx with rfl | rfl
      · rcases hfrom_k ⟨2 * j.1, by omega⟩ with ⟨p, hp, r, hpeq⟩
        refine ⟨(p, a, r), ⟨hp, hm.2⟩, ?_⟩
        rw [hpeq, add_zero]
        congr 2
      · rcases hfrom_k ⟨2 * j.1 + 1, by omega⟩ with ⟨p, hp, r, hpeq⟩
        refine ⟨(p, a, r), ⟨hp, hm.2⟩, ?_⟩
        rw [hpeq, add_assoc]
        congr 1
        have : ((2 * j.1 + 1 : ℕ) : ℤ) = 2 * (j : ℤ) + 1 := by push_cast; ring
        rw [this, sc_add, sc_one]

private def phi (w₁ w₂ w₃ : Lattice) (b₁ b₂ b₃ : ℕ) :
    Lattice × Fin b₁ × Fin b₂ × Fin b₃ → Lattice :=
  fun ⟨p, r₁, r₂, r₃⟩ =>
    sc (p.1 * (b₁ : ℤ) + (r₁ : ℤ)) w₁ +
    sc (p.2 * (b₂ : ℤ) + (r₂ : ℤ)) w₂ +
    sc (r₃ : ℤ) w₃

private lemma phi_injective
    (w₁ w₂ w₃ : Lattice) (b₁ b₂ b₃ : ℕ)
    (hb1 : 0 < b₁) (hb2 : 0 < b₂) (hb3 : 0 < b₃)
    (hgcd1 : Nat.gcd (Nat.gcd b₁ b₂) b₃ = 1)
    (hrel1 : (b₁ : ℤ) * w₁.1 + (b₂ : ℤ) * w₂.1 = (b₃ : ℤ) * w₃.1)
    (hrel2 : (b₁ : ℤ) * w₁.2 + (b₂ : ℤ) * w₂.2 = (b₃ : ℤ) * w₃.2)
    (hw12 : w₁.1 * w₂.2 - w₁.2 * w₂.1 ≠ 0) :
    Function.Injective (phi w₁ w₂ w₃ b₁ b₂ b₃) := by
  rintro ⟨p, r₁, r₂, r₃⟩ ⟨p', r₁', r₂', r₃'⟩ heq
  have hf1 : (p.1 * (b₁ : ℤ) + (r₁ : ℤ)) * w₁.1 + (p.2 * (b₂ : ℤ) + (r₂ : ℤ)) * w₂.1 +
      (r₃ : ℤ) * w₃.1 =
      (p'.1 * (b₁ : ℤ) + (r₁' : ℤ)) * w₁.1 + (p'.2 * (b₂ : ℤ) + (r₂' : ℤ)) * w₂.1 +
      (r₃' : ℤ) * w₃.1 := congrArg Prod.fst heq
  have hf2 : (p.1 * (b₁ : ℤ) + (r₁ : ℤ)) * w₁.2 + (p.2 * (b₂ : ℤ) + (r₂ : ℤ)) * w₂.2 +
      (r₃ : ℤ) * w₃.2 =
      (p'.1 * (b₁ : ℤ) + (r₁' : ℤ)) * w₁.2 + (p'.2 * (b₂ : ℤ) + (r₂' : ℤ)) * w₂.2 +
      (r₃' : ℤ) * w₃.2 := congrArg Prod.snd heq
  let dx : ℤ := p.1 - p'.1
  let dy : ℤ := p.2 - p'.2
  let dr₁ : ℤ := (r₁ : ℤ) - (r₁' : ℤ)
  let dr₂ : ℤ := (r₂ : ℤ) - (r₂' : ℤ)
  let dr₃ : ℤ := (r₃ : ℤ) - (r₃' : ℤ)
  let A : ℤ := (b₃ : ℤ) * (dx * (b₁ : ℤ) + dr₁) + (b₁ : ℤ) * dr₃
  let B : ℤ := (b₃ : ℤ) * (dy * (b₂ : ℤ) + dr₂) + (b₂ : ℤ) * dr₃
  have hAB1 : A * w₁.1 + B * w₂.1 = 0 := by
    dsimp only [A, B, dx, dy, dr₁, dr₂, dr₃]
    linear_combination (b₃ : ℤ) * hf1 + ((r₃ : ℤ) - (r₃' : ℤ)) * hrel1
  have hAB2 : A * w₁.2 + B * w₂.2 = 0 := by
    dsimp only [A, B, dx, dy, dr₁, dr₂, dr₃]
    linear_combination (b₃ : ℤ) * hf2 + ((r₃ : ℤ) - (r₃' : ℤ)) * hrel2
  have hA0 : A = 0 := by
    have hmul : A * (w₁.1 * w₂.2 - w₁.2 * w₂.1) = 0 := by
      linear_combination w₂.2 * hAB1 - w₂.1 * hAB2
    exact (mul_eq_zero.mp hmul).resolve_right hw12
  have hB0 : B = 0 := by
    have hmul : B * (w₁.1 * w₂.2 - w₁.2 * w₂.1) = 0 := by
      linear_combination w₁.1 * hAB2 - w₁.2 * hAB1
    exact (mul_eq_zero.mp hmul).resolve_right hw12
  have hdvd3_1 : (b₃ : ℤ) ∣ (b₁ : ℤ) * dr₃ :=
    ⟨-(dx * (b₁ : ℤ) + dr₁), by dsimp only [A] at hA0; linarith⟩
  have hdvd3_2 : (b₃ : ℤ) ∣ (b₂ : ℤ) * dr₃ :=
    ⟨-(dy * (b₂ : ℤ) + dr₂), by dsimp only [B] at hB0; linarith⟩
  have hdvd3 : (b₃ : ℤ) ∣ dr₃ := dvd_of_gcd3_eq_one hgcd1 hdvd3_1 hdvd3_2
  have hdr3 : dr₃ = 0 := eq_zero_of_dvd_and_lt hdvd3
    (by dsimp only [dr₃]; omega) (by dsimp only [dr₃]; omega)
  have hr3 : r₃ = r₃' := Fin.ext (by dsimp only [dr₃] at hdr3; omega)
  have hA0' : dx * (b₁ : ℤ) + dr₁ = 0 := by
    have hb3z : (b₃ : ℤ) ≠ 0 := by positivity
    dsimp only [A] at hA0
    rw [hdr3, mul_zero, add_zero] at hA0
    exact (mul_eq_zero.mp hA0).resolve_left hb3z
  have hdvd1' : (b₁ : ℤ) ∣ dr₁ := ⟨-dx, by linarith⟩
  have hdr1 : dr₁ = 0 := eq_zero_of_dvd_and_lt hdvd1'
    (by dsimp only [dr₁]; omega) (by dsimp only [dr₁]; omega)
  have hr1 : r₁ = r₁' := Fin.ext (by dsimp only [dr₁] at hdr1; omega)
  have hdx : dx = 0 := by
    have hb1z : (b₁ : ℤ) ≠ 0 := by positivity
    rw [hdr1, add_zero] at hA0'
    exact (mul_eq_zero.mp hA0').resolve_right hb1z
  have hB0' : dy * (b₂ : ℤ) + dr₂ = 0 := by
    have hb3z : (b₃ : ℤ) ≠ 0 := by positivity
    dsimp only [B] at hB0
    rw [hdr3, mul_zero, add_zero] at hB0
    exact (mul_eq_zero.mp hB0).resolve_left hb3z
  have hdvd2' : (b₂ : ℤ) ∣ dr₂ := ⟨-dy, by linarith⟩
  have hdr2 : dr₂ = 0 := eq_zero_of_dvd_and_lt hdvd2'
    (by dsimp only [dr₂]; omega) (by dsimp only [dr₂]; omega)
  have hr2 : r₂ = r₂' := Fin.ext (by dsimp only [dr₂] at hdr2; omega)
  have hdy : dy = 0 := by
    have hb2z : (b₂ : ℤ) ≠ 0 := by positivity
    rw [hdr2, add_zero] at hB0'
    exact (mul_eq_zero.mp hB0').resolve_right hb2z
  have hp : p = p' := Prod.ext (by dsimp only [dx] at hdx; omega) (by dsimp only [dy] at hdy; omega)
  subst hp hr1 hr2 hr3
  rfl

private lemma tiles_from_relation
    (B₀ : Finset Lattice)
    (hB0_mem : (0, 0) ∈ B₀)
    (hB0_10 : TilesByTranslation {0, (1, 0)} B₀)
    (hB0_01 : TilesByTranslation {0, (0, 1)} B₀)
    (hB0_11 : TilesByTranslation {0, (1, 1)} B₀)
    (w₁ w₂ w₃ : Lattice) (b₁ b₂ b₃ : ℕ)
    (hb1 : 0 < b₁) (hb2 : 0 < b₂) (hb3 : 0 < b₃)
    (hgcd1 : Nat.gcd (Nat.gcd b₁ b₂) b₃ = 1)
    (hrel1 : (b₁ : ℤ) * w₁.1 + (b₂ : ℤ) * w₂.1 = (b₃ : ℤ) * w₃.1)
    (hrel2 : (b₁ : ℤ) * w₁.2 + (b₂ : ℤ) * w₂.2 = (b₃ : ℤ) * w₃.2)
    (hw12 : w₁.1 * w₂.2 - w₁.2 * w₂.1 ≠ 0) :
    ∃ B : Finset Lattice, B.Nonempty ∧
      TilesByTranslation {0, w₁} B ∧
      TilesByTranslation {0, w₂} B ∧
      TilesByTranslation {0, w₃} B := by
  have hrel : sc (b₁ : ℤ) w₁ + sc (b₂ : ℤ) w₂ = sc (b₃ : ℤ) w₃ := by
    ext
    · exact hrel1
    · exact hrel2
  have hΦinj : Function.Injective (phi w₁ w₂ w₃ b₁ b₂ b₃) :=
    phi_injective w₁ w₂ w₃ b₁ b₂ b₃ hb1 hb2 hb3 hgcd1 hrel1 hrel2 hw12
  let B : Finset Lattice :=
    (B₀ ×ˢ (Finset.univ : Finset (Fin b₁)) ×ˢ
      (Finset.univ : Finset (Fin b₂)) ×ˢ (Finset.univ : Finset (Fin b₃))).image
      (phi w₁ w₂ w₃ b₁ b₂ b₃)
  have hBne : B.Nonempty := by
    refine ⟨phi w₁ w₂ w₃ b₁ b₂ b₃ ((0, 0), ⟨0, hb1⟩, ⟨0, hb2⟩, ⟨0, hb3⟩),
      Finset.mem_image.mpr ⟨((0, 0), ⟨0, hb1⟩, ⟨0, hb2⟩, ⟨0, hb3⟩), ?_, rfl⟩⟩
    simp [hB0_mem]
  have htile_w1 : TilesByTranslation {0, w₁} B := by
    let ψ₁ : Lattice × (Fin b₂ × Fin b₃) → Lattice := fun ⟨p, r₂, r₃⟩ =>
      sc (p.1 * (b₁ : ℤ)) w₁ + sc (p.2 * (b₂ : ℤ) + (r₂ : ℤ)) w₂ + sc (r₃ : ℤ) w₃
    have hF1_eq : ∀ (p : Lattice) (r₁ : Fin b₁) (r₂ : Fin b₂) (r₃ : Fin b₃),
        ψ₁ (p, (r₂, r₃)) + sc (r₁ : ℤ) w₁ = phi w₁ w₂ w₃ b₁ b₂ b₃ (p, r₁, r₂, r₃) := by
      intro p r₁ r₂ r₃
      ext <;> simp [ψ₁, phi, sc] <;> ring
    have hstep1 : ∀ p a, ψ₁ (p + (1, 0), a) = ψ₁ (p, a) + sc (b₁ : ℤ) w₁ := by
      intro p ⟨r₂, r₃⟩
      ext <;> simp [ψ₁, sc] <;> ring
    have hinj1 : Function.Injective
        (fun x : Lattice × (Fin b₂ × Fin b₃) × Fin b₁ => ψ₁ (x.1, x.2.1) + sc (x.2.2 : ℤ) w₁) := by
      rintro ⟨p, ⟨r₂, r₃⟩, r₁⟩ ⟨p', ⟨r₂', r₃'⟩, r₁'⟩ h
      dsimp only at h
      rw [hF1_eq, hF1_eq] at h
      have h' := hΦinj h
      rcases Prod.mk.inj h' with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
      rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      rfl
    have ht := tiles_expand (A := (Finset.univ : Finset (Fin b₂ × Fin b₃)))
      (by decide) hb1 hB0_10 ψ₁ hstep1 hinj1
    have hBeq : ((B₀ ×ˢ (Finset.univ : Finset (Fin b₂ × Fin b₃)) ×ˢ
        (Finset.univ : Finset (Fin b₁))).image
        (fun x : Lattice × (Fin b₂ × Fin b₃) × Fin b₁ => ψ₁ (x.1, x.2.1) + sc (x.2.2 : ℤ) w₁)) = B := by
      ext z
      simp only [B, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨p, ⟨r₂, r₃⟩, r₁⟩, hp, rfl⟩
        exact ⟨(p, r₁, r₂, r₃), hp, (hF1_eq p r₁ r₂ r₃).symm⟩
      · rintro ⟨⟨p, r₁, r₂, r₃⟩, hp, rfl⟩
        exact ⟨(p, (r₂, r₃), r₁), hp, hF1_eq p r₁ r₂ r₃⟩
    rwa [hBeq] at ht
  have htile_w2 : TilesByTranslation {0, w₂} B := by
    let ψ₂ : Lattice × (Fin b₁ × Fin b₃) → Lattice := fun ⟨p, r₁, r₃⟩ =>
      sc (p.1 * (b₁ : ℤ) + (r₁ : ℤ)) w₁ + sc (p.2 * (b₂ : ℤ)) w₂ + sc (r₃ : ℤ) w₃
    have hF2_eq : ∀ (p : Lattice) (r₁ : Fin b₁) (r₂ : Fin b₂) (r₃ : Fin b₃),
        ψ₂ (p, (r₁, r₃)) + sc (r₂ : ℤ) w₂ = phi w₁ w₂ w₃ b₁ b₂ b₃ (p, r₁, r₂, r₃) := by
      intro p r₁ r₂ r₃
      ext <;> simp [ψ₂, phi, sc] <;> ring
    have hstep2 : ∀ p a, ψ₂ (p + (0, 1), a) = ψ₂ (p, a) + sc (b₂ : ℤ) w₂ := by
      intro p ⟨r₁, r₃⟩
      ext <;> simp [ψ₂, sc] <;> ring
    have hinj2 : Function.Injective
        (fun x : Lattice × (Fin b₁ × Fin b₃) × Fin b₂ => ψ₂ (x.1, x.2.1) + sc (x.2.2 : ℤ) w₂) := by
      rintro ⟨p, ⟨r₁, r₃⟩, r₂⟩ ⟨p', ⟨r₁', r₃'⟩, r₂'⟩ h
      dsimp only at h
      rw [hF2_eq, hF2_eq] at h
      have h' := hΦinj h
      rcases Prod.mk.inj h' with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
      rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      rfl
    have ht := tiles_expand (A := (Finset.univ : Finset (Fin b₁ × Fin b₃)))
      (by decide) hb2 hB0_01 ψ₂ hstep2 hinj2
    have hBeq : ((B₀ ×ˢ (Finset.univ : Finset (Fin b₁ × Fin b₃)) ×ˢ
        (Finset.univ : Finset (Fin b₂))).image
        (fun x : Lattice × (Fin b₁ × Fin b₃) × Fin b₂ => ψ₂ (x.1, x.2.1) + sc (x.2.2 : ℤ) w₂)) = B := by
      ext z
      simp only [B, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨p, ⟨r₁, r₃⟩, r₂⟩, hp, rfl⟩
        exact ⟨(p, r₁, r₂, r₃), hp, (hF2_eq p r₁ r₂ r₃).symm⟩
      · rintro ⟨⟨p, r₁, r₂, r₃⟩, hp, rfl⟩
        exact ⟨(p, (r₁, r₃), r₂), hp, hF2_eq p r₁ r₂ r₃⟩
    rwa [hBeq] at ht
  have htile_w3 : TilesByTranslation {0, w₃} B := by
    let ψ₃ : Lattice × (Fin b₁ × Fin b₂) → Lattice := fun ⟨p, r₁, r₂⟩ =>
      sc (p.1 * (b₁ : ℤ) + (r₁ : ℤ)) w₁ + sc (p.2 * (b₂ : ℤ) + (r₂ : ℤ)) w₂
    have hF3_eq : ∀ (p : Lattice) (r₁ : Fin b₁) (r₂ : Fin b₂) (r₃ : Fin b₃),
        ψ₃ (p, (r₁, r₂)) + sc (r₃ : ℤ) w₃ = phi w₁ w₂ w₃ b₁ b₂ b₃ (p, r₁, r₂, r₃) := by
      intro p r₁ r₂ r₃
      rfl
    have hstep3 : ∀ p a, ψ₃ (p + (1, 1), a) = ψ₃ (p, a) + sc (b₃ : ℤ) w₃ := by
      intro p ⟨r₁, r₂⟩
      have h1 : ψ₃ (p + (1, 1), (r₁, r₂)) = ψ₃ (p, (r₁, r₂)) + (sc (b₁ : ℤ) w₁ + sc (b₂ : ℤ) w₂) := by
        ext <;> simp [ψ₃, sc] <;> ring
      rw [h1, hrel]
    have hinj3 : Function.Injective
        (fun x : Lattice × (Fin b₁ × Fin b₂) × Fin b₃ => ψ₃ (x.1, x.2.1) + sc (x.2.2 : ℤ) w₃) := by
      rintro ⟨p, ⟨r₁, r₂⟩, r₃⟩ ⟨p', ⟨r₁', r₂'⟩, r₃'⟩ h
      dsimp only at h
      rw [hF3_eq, hF3_eq] at h
      have h' := hΦinj h
      rcases Prod.mk.inj h' with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
      rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      rfl
    have ht := tiles_expand (A := (Finset.univ : Finset (Fin b₁ × Fin b₂)))
      (by decide) hb3 hB0_11 ψ₃ hstep3 hinj3
    have hBeq : ((B₀ ×ˢ (Finset.univ : Finset (Fin b₁ × Fin b₂)) ×ˢ
        (Finset.univ : Finset (Fin b₃))).image
        (fun x : Lattice × (Fin b₁ × Fin b₂) × Fin b₃ => ψ₃ (x.1, x.2.1) + sc (x.2.2 : ℤ) w₃)) = B := by
      ext z
      simp only [B, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨p, ⟨r₁, r₂⟩, r₃⟩, hp, rfl⟩
        exact ⟨(p, r₁, r₂, r₃), hp, (hF3_eq p r₁ r₂ r₃).symm⟩
      · rintro ⟨⟨p, r₁, r₂, r₃⟩, hp, rfl⟩
        exact ⟨(p, (r₁, r₂), r₃), hp, hF3_eq p r₁ r₂ r₃⟩
    rwa [hBeq] at ht
  exact ⟨B, hBne, htile_w1, htile_w2, htile_w3⟩

end OMA.P_mo_425311_R2_H1

theorem OMA.solution : OMA.R_mo_425311_R2.H1 := by
  open OMA.S_mo_425311 OMA.P_mo_425311_R2_H1 in
  intro v₁ v₂ v₃ h12 h23 h31
  let c₁ : ℤ := v₂.1 * v₃.2 - v₂.2 * v₃.1
  let c₂ : ℤ := v₃.1 * v₁.2 - v₃.2 * v₁.1
  let c₃ : ℤ := v₁.1 * v₂.2 - v₁.2 * v₂.1
  have hc1 : c₁ ≠ 0 := h23
  have hc2 : c₂ ≠ 0 := h31
  have hc3 : c₃ ≠ 0 := h12
  have hcramer1 : c₁ * v₁.1 + c₂ * v₂.1 + c₃ * v₃.1 = 0 := by
    dsimp only [c₁, c₂, c₃]; ring
  have hcramer2 : c₁ * v₁.2 + c₂ * v₂.2 + c₃ * v₃.2 = 0 := by
    dsimp only [c₁, c₂, c₃]; ring
  let g : ℕ := Nat.gcd (Nat.gcd c₁.natAbs c₂.natAbs) c₃.natAbs
  have hgpos : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hg0
    have h12_0 : Nat.gcd c₁.natAbs c₂.natAbs = 0 :=
      (Nat.gcd_eq_zero_iff.mp hg0).1
    have h1_0 : c₁.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h12_0).1
    exact hc1 (Int.natAbs_eq_zero.mp h1_0)
  let b₁ : ℕ := c₁.natAbs / g
  let b₂ : ℕ := c₂.natAbs / g
  let b₃ : ℕ := c₃.natAbs / g
  have hdvd1 : g ∣ c₁.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hdvd2 : g ∣ c₂.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hdvd3 : g ∣ c₃.natAbs := Nat.gcd_dvd_right _ _
  have hgb1 : g * b₁ = c₁.natAbs := Nat.mul_div_cancel' hdvd1
  have hgb2 : g * b₂ = c₂.natAbs := Nat.mul_div_cancel' hdvd2
  have hgb3 : g * b₃ = c₃.natAbs := Nat.mul_div_cancel' hdvd3
  have hb1 : 0 < b₁ := by
    have : 0 < c₁.natAbs := Int.natAbs_pos.mpr hc1
    nlinarith
  have hb2 : 0 < b₂ := by
    have : 0 < c₂.natAbs := Int.natAbs_pos.mpr hc2
    nlinarith
  have hb3 : 0 < b₃ := by
    have : 0 < c₃.natAbs := Int.natAbs_pos.mpr hc3
    nlinarith
  have hgcd1 : Nat.gcd (Nat.gcd b₁ b₂) b₃ = 1 := by
    let d := Nat.gcd (Nat.gcd b₁ b₂) b₃
    have hdpos : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro hd0
      have : b₁ = 0 := (Nat.gcd_eq_zero_iff.mp (Nat.gcd_eq_zero_iff.mp hd0).1).1
      omega
    have hgd1 : g * d ∣ c₁.natAbs := by
      rw [← hgb1]
      exact mul_dvd_mul_left g (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    have hgd2 : g * d ∣ c₂.natAbs := by
      rw [← hgb2]
      exact mul_dvd_mul_left g (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have hgd3 : g * d ∣ c₃.natAbs := by
      rw [← hgb3]
      exact mul_dvd_mul_left g (Nat.gcd_dvd_right _ _)
    have hgdg : g * d ∣ g := Nat.dvd_gcd (Nat.dvd_gcd hgd1 hgd2) hgd3
    have hle : g * d ≤ g := Nat.le_of_dvd hgpos hgdg
    have hdle : d ≤ 1 := by nlinarith
    omega
  let w₁ : Lattice := if 0 < c₁ then v₁ else -v₁
  let w₂ : Lattice := if 0 < c₂ then v₂ else -v₂
  let w₃ : Lattice := if 0 < c₃ then -v₃ else v₃
  have hw1_1 : (c₁.natAbs : ℤ) * w₁.1 = c₁ * v₁.1 := by
    dsimp only [w₁]; split_ifs with h
    · rw [Int.natAbs_of_nonneg h.le]
    · have hle : c₁ ≤ 0 := by omega
      rw [Int.ofNat_natAbs_of_nonpos hle]; simp
  have hw1_2 : (c₁.natAbs : ℤ) * w₁.2 = c₁ * v₁.2 := by
    dsimp only [w₁]; split_ifs with h
    · rw [Int.natAbs_of_nonneg h.le]
    · have hle : c₁ ≤ 0 := by omega
      rw [Int.ofNat_natAbs_of_nonpos hle]; simp
  have hw2_1 : (c₂.natAbs : ℤ) * w₂.1 = c₂ * v₂.1 := by
    dsimp only [w₂]; split_ifs with h
    · rw [Int.natAbs_of_nonneg h.le]
    · have hle : c₂ ≤ 0 := by omega
      rw [Int.ofNat_natAbs_of_nonpos hle]; simp
  have hw2_2 : (c₂.natAbs : ℤ) * w₂.2 = c₂ * v₂.2 := by
    dsimp only [w₂]; split_ifs with h
    · rw [Int.natAbs_of_nonneg h.le]
    · have hle : c₂ ≤ 0 := by omega
      rw [Int.ofNat_natAbs_of_nonpos hle]; simp
  have hw3_1 : (c₃.natAbs : ℤ) * w₃.1 = -(c₃ * v₃.1) := by
    dsimp only [w₃]; split_ifs with h
    · rw [Int.natAbs_of_nonneg h.le]; simp
    · have hle : c₃ ≤ 0 := by omega
      rw [Int.ofNat_natAbs_of_nonpos hle]; ring
  have hw3_2 : (c₃.natAbs : ℤ) * w₃.2 = -(c₃ * v₃.2) := by
    dsimp only [w₃]; split_ifs with h
    · rw [Int.natAbs_of_nonneg h.le]; simp
    · have hle : c₃ ≤ 0 := by omega
      rw [Int.ofNat_natAbs_of_nonpos hle]; ring
  have hrel1 : (b₁ : ℤ) * w₁.1 + (b₂ : ℤ) * w₂.1 = (b₃ : ℤ) * w₃.1 := by
    have hgz : (g : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hgz
    have h1 : (g : ℤ) * (b₁ : ℤ) = (c₁.natAbs : ℤ) := by exact_mod_cast hgb1
    have h2 : (g : ℤ) * (b₂ : ℤ) = (c₂.natAbs : ℤ) := by exact_mod_cast hgb2
    have h3 : (g : ℤ) * (b₃ : ℤ) = (c₃.natAbs : ℤ) := by exact_mod_cast hgb3
    linear_combination w₁.1 * h1 + w₂.1 * h2 - w₃.1 * h3 + hw1_1 + hw2_1 - hw3_1 + hcramer1
  have hrel2 : (b₁ : ℤ) * w₁.2 + (b₂ : ℤ) * w₂.2 = (b₃ : ℤ) * w₃.2 := by
    have hgz : (g : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hgz
    have h1 : (g : ℤ) * (b₁ : ℤ) = (c₁.natAbs : ℤ) := by exact_mod_cast hgb1
    have h2 : (g : ℤ) * (b₂ : ℤ) = (c₂.natAbs : ℤ) := by exact_mod_cast hgb2
    have h3 : (g : ℤ) * (b₃ : ℤ) = (c₃.natAbs : ℤ) := by exact_mod_cast hgb3
    linear_combination w₁.2 * h1 + w₂.2 * h2 - w₃.2 * h3 + hw1_2 + hw2_2 - hw3_2 + hcramer2
  have hw12 : w₁.1 * w₂.2 - w₁.2 * w₂.1 ≠ 0 := by
    dsimp only [w₁, w₂]
    split_ifs
    · exact h12
    · intro h; apply h12; simp at h; linarith
    · intro h; apply h12; simp at h; linarith
    · intro h; apply h12; simp at h; linarith
  rcases tiles_from_relation templateB0 templateB0_mem_zero
      templateB0_tiles_10 templateB0_tiles_01 templateB0_tiles_11
      w₁ w₂ w₃ b₁ b₂ b₃ hb1 hb2 hb3 hgcd1 hrel1 hrel2 hw12 with
    ⟨B, hBne, htile_w1, htile_w2, htile_w3⟩
  refine ⟨B, hBne, ?_, ?_, ?_⟩
  · dsimp only [w₁] at htile_w1
    split_ifs at htile_w1
    · exact htile_w1
    · exact tiles_neg htile_w1
  · dsimp only [w₂] at htile_w2
    split_ifs at htile_w2
    · exact htile_w2
    · exact tiles_neg htile_w2
  · dsimp only [w₃] at htile_w3
    split_ifs at htile_w3
    · exact tiles_neg htile_w3
    · exact htile_w3
