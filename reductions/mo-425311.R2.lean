import OMAStatements.S_mo_425311
import Mathlib

/-!
# Reduction of common domino tilings to pairwise non-parallel triples and ≥ 4 canonical vectors

Credit: @bigdegenenergy

Any finite system of two-point lattice dominoes `D_1, …, D_n ⊂ ℤ²` normalizes by translation
and sign to a deduplicated finite set `V` of difference vectors in the strict lexicographically
positive half-plane `{v ∈ ℤ² : 0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)}`.
- Whenever `V` spans at most two rational directions (covering all `|V| ≤ 2`, all collinear or
  two-direction triples, and arbitrary `n`-domino systems confined to two lines), we construct
  an explicit common tiling directly via a linear image of an even-multiple lattice box.
- When `V` spans at least three rational directions and `|V| = 3` (which captures all remaining
  `n ≤ 3` instances), `V` consists of three pairwise non-parallel vectors (`H1`).
- The complementary open remainder (`H2`) consists of `m ≥ 4` distinct canonical difference
  vectors spanning at least three rational directions.
-/

namespace OMA.R_mo_425311_R2

open OMA.S_mo_425311

def H1 : Prop :=
  ∀ (v₁ v₂ v₃ : Lattice),
    v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0 →
    v₂.1 * v₃.2 - v₂.2 * v₃.1 ≠ 0 →
    v₃.1 * v₁.2 - v₃.2 * v₁.1 ≠ 0 →
      ∃ B : Finset Lattice, B.Nonempty ∧
        TilesByTranslation {0, v₁} B ∧
        TilesByTranslation {0, v₂} B ∧
        TilesByTranslation {0, v₃} B

def H2 : Prop :=
  ∀ (m : ℕ) (v : Fin m → Lattice),
    4 ≤ m →
    Function.Injective v →
    (∀ i, 0 < (v i).1 ∨ ((v i).1 = 0 ∧ 0 < (v i).2)) →
    (∃ i j k : Fin m,
      (v i).1 * (v j).2 - (v i).2 * (v j).1 ≠ 0 ∧
      (v j).1 * (v k).2 - (v j).2 * (v k).1 ≠ 0 ∧
      (v k).1 * (v i).2 - (v k).2 * (v i).1 ≠ 0) →
      ∃ B : Finset Lattice, B.Nonempty ∧ ∀ i, TilesByTranslation {0, v i} B

lemma tiles_pair_of_sub {a b : Lattice} {B : Finset Lattice}
    (h : TilesByTranslation {0, b - a} B) :
    TilesByTranslation {a, b} B := by
  rcases h with ⟨shifts, hdisj, hcov⟩
  have heq : ∀ t : Lattice,
      (fun x => (t - a) + x) '' (({a, b} : Finset Lattice) : Set Lattice) =
      (fun x => t + x) '' (({0, b - a} : Finset Lattice) : Set Lattice) := by
    intro t
    ext z
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (rfl | rfl)
    · left; abel
    · right; abel
    · left; abel
    · right; abel
  refine ⟨shifts.image (fun t => t - a), ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ hne
    rcases Finset.mem_image.mp hs₁ with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨t₂, ht₂, rfl⟩
    have htne : t₁ ≠ t₂ := fun h => hne (congrArg (fun t => t - a) h)
    have hd : Disjoint ((fun x => t₁ + x) '' (({0, b - a} : Finset Lattice) : Set Lattice))
        ((fun x => t₂ + x) '' (({0, b - a} : Finset Lattice) : Set Lattice)) := hdisj ht₁ ht₂ htne
    change Disjoint ((fun x => (t₁ - a) + x) '' (({a, b} : Finset Lattice) : Set Lattice))
      ((fun x => (t₂ - a) + x) '' (({a, b} : Finset Lattice) : Set Lattice))
    rwa [heq, heq]
  · change (B : Set Lattice) =
      ⋃ s ∈ ((shifts.image (fun t => t - a) : Finset Lattice) : Set Lattice),
        (fun x => s + x) '' (({a, b} : Finset Lattice) : Set Lattice)
    rw [hcov, Finset.coe_image]
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht, hz⟩
      exact ⟨t - a, ⟨t, ht, rfl⟩, by rwa [heq]⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, hz⟩
      exact ⟨t, ht, by rwa [← heq]⟩

lemma exists_canonical_vec (D : Finset Lattice) (hD : D.card = 2) :
    ∃ v : Lattice, (0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)) ∧
      ∀ B : Finset Lattice, TilesByTranslation {0, v} B → TilesByTranslation D B := by
  rcases Finset.card_eq_two.mp hD with ⟨a, b, hab, rfl⟩
  by_cases hpos : 0 < (b - a).1 ∨ ((b - a).1 = 0 ∧ 0 < (b - a).2)
  · exact ⟨b - a, hpos, fun _ h => tiles_pair_of_sub h⟩
  · refine ⟨a - b, ?_, fun B h => ?_⟩
    · have hne : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
        by_contra hc
        exact hab (Prod.ext (by omega) (by omega))
      simp only [Prod.fst_sub, Prod.snd_sub] at hpos ⊢
      omega
    · rw [Finset.pair_comm]
      exact tiles_pair_of_sub h

lemma tiles_map_additive {φ : Lattice → Lattice}
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (hinj : Function.Injective φ)
    {D B : Finset Lattice} (h : TilesByTranslation D B) :
    TilesByTranslation (D.image φ) (B.image φ) := by
  rcases h with ⟨shifts, hdisj, hcov⟩
  have himg : ∀ t : Lattice,
      (fun x => φ t + x) '' ((D.image φ : Finset Lattice) : Set Lattice) =
      φ '' ((fun x => t + x) '' (D : Set Lattice)) := by
    intro t
    ext z
    simp only [Finset.coe_image, Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨d, hdD, rfl⟩
      exact ⟨d, hdD, hadd t d⟩
    · rintro ⟨d, hdD, rfl⟩
      exact ⟨d, hdD, (hadd t d).symm⟩
  refine ⟨shifts.image φ, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ hne
    rcases Finset.mem_image.mp hs₁ with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨t₂, ht₂, rfl⟩
    have htne : t₁ ≠ t₂ := fun h => hne (congrArg φ h)
    have hd := hdisj ht₁ ht₂ htne
    change Disjoint ((fun x => φ t₁ + x) '' ((D.image φ : Finset Lattice) : Set Lattice))
      ((fun x => φ t₂ + x) '' ((D.image φ : Finset Lattice) : Set Lattice))
    rw [himg, himg]
    exact Set.disjoint_image_of_injective hinj hd
  · change ((B.image φ : Finset Lattice) : Set Lattice) =
      ⋃ t ∈ ((shifts.image φ : Finset Lattice) : Set Lattice),
        (fun x => t + x) '' ((D.image φ : Finset Lattice) : Set Lattice)
    rw [Finset.coe_image, Finset.coe_image, hcov, Set.image_iUnion₂]
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht, hz⟩
      exact ⟨φ t, ⟨t, ht, rfl⟩, by rwa [himg]⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, hz⟩
      exact ⟨t, ht, by rwa [← himg]⟩

lemma tiles_box_horiz (k q L : ℕ) (hk : 0 < k) :
    TilesByTranslation {0, ((k : ℤ), (0 : ℤ))}
      ((Finset.range (2 * k * q) ×ˢ Finset.range L).image
        (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)))) := by
  let shifts : Finset Lattice :=
    (Finset.range k ×ˢ (Finset.range q ×ˢ Finset.range L)).image
      (fun p : ℕ × (ℕ × ℕ) => ((p.1 : ℤ) + 2 * (k : ℤ) * (p.2.1 : ℤ), (p.2.2 : ℤ)))
  refine ⟨shifts, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₁) with ⟨⟨r₁, j₁, y₁⟩, hm₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₂) with ⟨⟨r₂, j₂, y₂⟩, hm₂, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hm₁ hm₂
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, add_zero] at hz₁ hz₂
    have huniq : ∀ (a₁ m₁ a₂ m₂ : ℕ), a₁ < k → a₂ < k →
        (a₁ : ℤ) + (k : ℤ) * (m₁ : ℤ) = (a₂ : ℤ) + (k : ℤ) * (m₂ : ℤ) →
        a₁ = a₂ ∧ m₁ = m₂ := by
      intro a₁ m₁ a₂ m₂ ha₁ ha₂ heq
      have hm : (m₁ : ℤ) = (m₂ : ℤ) := by nlinarith
      have hm' : m₁ = m₂ := by omega
      subst hm'
      exact ⟨by omega, rfl⟩
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h₂ | h₂
    · dsimp at h₂ ⊢
      exact h₂
    · injection h₂ with hx hy
      have ⟨_, hm⟩ := huniq r₁ (2 * j₁) r₂ (2 * j₂ + 1) hm₁.1 hm₂.1 (by push_cast; linarith)
      omega
    · injection h₂ with hx hy
      have ⟨_, hm⟩ := huniq r₁ (2 * j₁ + 1) r₂ (2 * j₂) hm₁.1 hm₂.1 (by push_cast; linarith)
      omega
    · injection h₂ with hx hy
      have ⟨hr, hm⟩ := huniq r₁ (2 * j₁ + 1) r₂ (2 * j₂ + 1) hm₁.1 hm₂.1 (by push_cast; linarith)
      have hj : j₁ = j₂ := by omega
      have hyy : y₁ = y₂ := by simp at hy; exact hy
      subst hr hj hyy
      rfl
  · ext z
    simp only [Finset.coe_image, Finset.coe_product, Set.mem_image, Set.mem_prod,
      Finset.mem_coe, Finset.mem_range, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      let r := x % k
      let m := x / k
      have hr : r < k := Nat.mod_lt x hk
      have hdiv : k * m + r = x := Nat.div_add_mod x k
      have hm : m < 2 * q := (Nat.div_lt_iff_lt_mul hk).mpr (by linarith)
      let j := m / 2
      have hj : j < q := by omega
      have ht : ((r : ℤ) + 2 * (k : ℤ) * (j : ℤ), (y : ℤ)) ∈ shifts :=
        Finset.mem_image.mpr ⟨(r, (j, y)), by simp [hr, hj, hy], rfl⟩
      refine ⟨((r : ℤ) + 2 * (k : ℤ) * (j : ℤ), (y : ℤ)), ht, ?_⟩
      have hdivz : (x : ℤ) = (k : ℤ) * (m : ℤ) + (r : ℤ) := by exact_mod_cast hdiv.symm
      by_cases hpar : m % 2 = 0
      · refine ⟨0, by simp, ?_⟩
        have hm2 : (m : ℤ) = 2 * (j : ℤ) := by omega
        rw [add_zero]
        ext
        · dsimp; nlinarith
        · rfl
      · refine ⟨((k : ℤ), (0 : ℤ)), by simp, ?_⟩
        have hm2 : (m : ℤ) = 2 * (j : ℤ) + 1 := by omega
        ext
        · simp only [Prod.fst_add]; nlinarith
        · simp only [Prod.snd_add, add_zero]
    · rintro ⟨t, ht, d, hd, rfl⟩
      rcases Finset.mem_image.mp ht with ⟨⟨r, j, y⟩, hmem, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range] at hmem
      rcases hmem with ⟨hr, hj, hy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · rw [add_zero]
        refine ⟨(r + 2 * k * j, y), ⟨by nlinarith, hy⟩, ?_⟩
        ext <;> simp [mul_comm, mul_left_comm]
      · refine ⟨(r + 2 * k * j + k, y), ⟨by nlinarith, hy⟩, ?_⟩
        ext <;> simp [add_assoc, mul_comm, mul_left_comm]

lemma exists_prim_dir (w : Lattice) (hw : 0 < w.1 ∨ (w.1 = 0 ∧ 0 < w.2)) :
    ∃ u : Lattice, (0 < u.1 ∨ (u.1 = 0 ∧ 0 < u.2)) ∧ Int.gcd u.1 u.2 = 1 ∧
      ∀ v : Lattice, (0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)) →
        w.1 * v.2 - w.2 * v.1 = 0 →
        ∃ k : ℕ, 0 < k ∧ v = ((k : ℤ) * u.1, (k : ℤ) * u.2) := by
  let g : ℕ := Int.gcd w.1 w.2
  have hwne : w.1 ≠ 0 ∨ w.2 ≠ 0 := by omega
  have hgpos : 0 < g := by
    rcases hwne with h1 | h2
    · exact Nat.pos_of_ne_zero (by simp [g, h1])
    · exact Nat.pos_of_ne_zero (by simp [g, h2])
  let u : Lattice := (w.1 / (g : ℤ), w.2 / (g : ℤ))
  have hdvd1 : (g : ℤ) ∣ w.1 := Int.gcd_dvd_left w.1 w.2
  have hdvd2 : (g : ℤ) ∣ w.2 := Int.gcd_dvd_right w.1 w.2
  have hw1 : w.1 = (g : ℤ) * u.1 := (Int.mul_ediv_cancel' hdvd1).symm
  have hw2 : w.2 = (g : ℤ) * u.2 := (Int.mul_ediv_cancel' hdvd2).symm
  have hupos : 0 < u.1 ∨ (u.1 = 0 ∧ 0 < u.2) := by
    rcases hw with h1 | ⟨h1, h2⟩
    · left; nlinarith
    · right
      have hu1 : u.1 = 0 := by nlinarith
      exact ⟨hu1, by nlinarith⟩
  have hugcd : Int.gcd u.1 u.2 = 1 := by
    have hgd := Int.gcd_div hdvd1 hdvd2
    simp only [Int.natAbs_natCast] at hgd
    change Int.gcd u.1 u.2 = g / g at hgd
    rw [hgd, Nat.div_self hgpos]
  refine ⟨u, hupos, hugcd, ?_⟩
  intro v hv hcross
  have hucross : u.1 * v.2 - u.2 * v.1 = 0 := by
    have hgz : (g : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hgz
    rw [hw1, hw2] at hcross
    linear_combination hcross
  have hbez : (1 : ℤ) = u.1 * Int.gcdA u.1 u.2 + u.2 * Int.gcdB u.1 u.2 := by
    have hb := Int.gcd_eq_gcd_ab u.1 u.2
    rw [hugcd] at hb
    exact hb
  let m : ℤ := v.1 * Int.gcdA u.1 u.2 + v.2 * Int.gcdB u.1 u.2
  have hv1 : v.1 = m * u.1 := by
    dsimp only [m]
    linear_combination v.1 * hbez - Int.gcdB u.1 u.2 * hucross
  have hv2 : v.2 = m * u.2 := by
    dsimp only [m]
    linear_combination v.2 * hbez + Int.gcdA u.1 u.2 * hucross
  have hmpos : 0 < m := by
    rcases hupos with hu1 | ⟨hu1, hu2⟩
    · rcases hv with hv1' | ⟨hv1', hv2'⟩
      · nlinarith
      · exfalso
        have hm0 : m = 0 := by nlinarith
        rw [hm0, zero_mul] at hv2
        omega
    · have hv10 : v.1 = 0 := by rw [hv1, hu1, mul_zero]
      have hv2' : 0 < v.2 := by omega
      nlinarith
  refine ⟨m.toNat, ?_, ?_⟩
  · omega
  · have hm : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hmpos.le
    ext <;> simp [hm, hv1, hv2]

lemma tiles_two_dirs (u₁ u₂ : Lattice) (hu : u₁.1 * u₂.2 - u₁.2 * u₂.1 ≠ 0)
    (V : Finset Lattice)
    (hV : ∀ v ∈ V, ∃ k : ℕ, 0 < k ∧
      (v = ((k : ℤ) * u₁.1, (k : ℤ) * u₁.2) ∨ v = ((k : ℤ) * u₂.1, (k : ℤ) * u₂.2))) :
    ∃ B : Finset Lattice, B.Nonempty ∧ ∀ v ∈ V, TilesByTranslation {0, v} B := by
  classical
  let mult : Lattice → ℕ := fun v =>
    if hv : v ∈ V then (hV v hv).choose else 1
  have hmult_pos : ∀ v ∈ V, 0 < mult v := by
    intro v hv
    simp only [mult, dif_pos hv]
    exact (hV v hv).choose_spec.1
  let M : ℕ := ∏ v ∈ V, mult v
  have hM : 0 < M := Finset.prod_pos hmult_pos
  let L : ℕ := 2 * M
  have hL : 0 < L := by omega
  let B₀ : Finset Lattice :=
    (Finset.range L ×ˢ Finset.range L).image (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)))
  let φ : Lattice → Lattice := fun p => (p.1 * u₁.1 + p.2 * u₂.1, p.1 * u₁.2 + p.2 * u₂.2)
  have hφ0 : φ 0 = 0 := by ext <;> simp [φ]
  have hφadd : ∀ x y, φ (x + y) = φ x + φ y := by
    intro x y; ext <;> simp [φ] <;> ring
  have hφinj : Function.Injective φ := by
    intro x y hxy
    have h1 : (x.1 - y.1) * u₁.1 + (x.2 - y.2) * u₂.1 = 0 := by
      have := congrArg Prod.fst hxy; simp only [φ] at this; linarith
    have h2 : (x.1 - y.1) * u₁.2 + (x.2 - y.2) * u₂.2 = 0 := by
      have := congrArg Prod.snd hxy; simp only [φ] at this; linarith
    have hx : (x.1 - y.1) * (u₁.1 * u₂.2 - u₁.2 * u₂.1) = 0 := by
      linear_combination u₂.2 * h1 - u₂.1 * h2
    have hy : (x.2 - y.2) * (u₁.1 * u₂.2 - u₁.2 * u₂.1) = 0 := by
      linear_combination u₁.1 * h2 - u₁.2 * h1
    rcases mul_eq_zero.mp hx with hx0 | hc
    · rcases mul_eq_zero.mp hy with hy0 | hc
      · ext <;> omega
      · exact absurd hc hu
    · exact absurd hc hu
  refine ⟨B₀.image φ, ?_, ?_⟩
  · refine Finset.Nonempty.image ?_ φ
    exact Finset.Nonempty.image (Finset.Nonempty.product ⟨0, Finset.mem_range.mpr hL⟩
      ⟨0, Finset.mem_range.mpr hL⟩) _
  · intro v hv
    have hk_pos : 0 < mult v := hmult_pos v hv
    have hk_spec : v = ((mult v : ℤ) * u₁.1, (mult v : ℤ) * u₁.2) ∨
        v = ((mult v : ℤ) * u₂.1, (mult v : ℤ) * u₂.2) := by
      simp only [mult, dif_pos hv]
      exact (hV v hv).choose_spec.2
    rcases Finset.dvd_prod_of_mem mult hv with ⟨q, hMq⟩
    have hq_pos : 0 < q := by
      by_contra hq0
      have : q = 0 := by omega
      rw [this, mul_zero] at hMq
      exact absurd hMq hM.ne'
    have hL_eq : L = 2 * mult v * q := by
      dsimp only [L, M]
      rw [hMq]
      ring
    have hB₀_horiz : TilesByTranslation {0, ((mult v : ℤ), (0 : ℤ))} B₀ := by
      have hh := tiles_box_horiz (mult v) q L hk_pos
      simpa only [B₀, hL_eq] using hh
    rcases hk_spec with hv1 | hv2
    · have himg := tiles_map_additive hφadd hφinj hB₀_horiz
      have hDimg : ({0, ((mult v : ℤ), (0 : ℤ))} : Finset Lattice).image φ = {0, v} := by
        ext z
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨w, rfl | rfl, rfl⟩
          · left; exact hφ0
          · right
            simp only [φ, zero_mul, add_zero]
            exact hv1.symm
        · rintro (rfl | hzv)
          · exact ⟨0, Or.inl rfl, hφ0⟩
          · rw [hzv]
            refine ⟨((mult v : ℤ), 0), Or.inr rfl, ?_⟩
            simp only [φ, zero_mul, add_zero]
            exact hv1.symm
      rwa [hDimg] at himg
    · let sw : Lattice → Lattice := Prod.swap
      have hswadd : ∀ x y, sw (x + y) = sw x + sw y := fun _ _ => rfl
      have hswinj : Function.Injective sw := Prod.swap_injective
      have hB₀_sw : B₀.image sw = B₀ := by
        ext z
        simp only [B₀, sw, Finset.mem_image, Finset.mem_product, Finset.mem_range]
        constructor
        · rintro ⟨_, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, rfl⟩
          exact ⟨(b, a), ⟨hb, ha⟩, rfl⟩
        · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          exact ⟨((b : ℤ), (a : ℤ)), ⟨(b, a), ⟨hb, ha⟩, rfl⟩, rfl⟩
      have hB₀_vert : TilesByTranslation {0, ((0 : ℤ), (mult v : ℤ))} B₀ := by
        have hv0 := tiles_map_additive hswadd hswinj hB₀_horiz
        rw [hB₀_sw] at hv0
        have hDsw : ({0, ((mult v : ℤ), (0 : ℤ))} : Finset Lattice).image sw =
            {0, ((0 : ℤ), (mult v : ℤ))} := by
          ext z
          simp [sw]
        rwa [hDsw] at hv0
      have himg := tiles_map_additive hφadd hφinj hB₀_vert
      have hDimg : ({0, ((0 : ℤ), (mult v : ℤ))} : Finset Lattice).image φ = {0, v} := by
        ext z
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨w, rfl | rfl, rfl⟩
          · left; exact hφ0
          · right
            simp only [φ, zero_mul, zero_add]
            exact hv2.symm
        · rintro (rfl | hzv)
          · exact ⟨0, Or.inl rfl, hφ0⟩
          · rw [hzv]
            refine ⟨(0, (mult v : ℤ)), Or.inr rfl, ?_⟩
            simp only [φ, zero_mul, zero_add]
            exact hv2.symm
      rwa [hDimg] at himg

theorem main : H1 → H2 → type_of% @OMA.S_mo_425311.main := by
  classical
  intro h1 h2 n D hD
  have hcanon := fun i => exists_canonical_vec (D i) (hD i)
  let vec : Fin n → Lattice := fun i => (hcanon i).choose
  have hvec_pos : ∀ i, 0 < (vec i).1 ∨ ((vec i).1 = 0 ∧ 0 < (vec i).2) :=
    fun i => (hcanon i).choose_spec.1
  have hvec_tiles : ∀ i (B : Finset Lattice),
      TilesByTranslation {0, vec i} B → TilesByTranslation (D i) B :=
    fun i => (hcanon i).choose_spec.2
  let V : Finset Lattice := Finset.univ.image vec
  have hV_pos : ∀ v ∈ V, 0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact hvec_pos i
  suffices hsuff : ∃ B : Finset Lattice, B.Nonempty ∧ ∀ v ∈ V, TilesByTranslation {0, v} B by
    rcases hsuff with ⟨B, hBne, hBt⟩
    exact ⟨B, hBne, fun i => hvec_tiles i B (hBt (vec i) (Finset.mem_image_of_mem vec (Finset.mem_univ i)))⟩
  by_cases h3 : ∃ v₁ ∈ V, ∃ v₂ ∈ V, ∃ v₃ ∈ V,
      v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0 ∧
      v₂.1 * v₃.2 - v₂.2 * v₃.1 ≠ 0 ∧
      v₃.1 * v₁.2 - v₃.2 * v₁.1 ≠ 0
  · rcases h3 with ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, hc12, hc23, hc31⟩
    have hv12 : v₁ ≠ v₂ := fun h => hc12 (by rw [h]; ring)
    have hv23 : v₂ ≠ v₃ := fun h => hc23 (by rw [h]; ring)
    have hv31 : v₃ ≠ v₁ := fun h => hc31 (by rw [h]; ring)
    let T : Finset Lattice := {v₁, v₂, v₃}
    have hTsub : T ⊆ V := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hTcard : T.card = 3 := by
      have h1_not : v₁ ∉ ({v₂, v₃} : Finset Lattice) := by simp [hv12, hv31.symm]
      have h2_not : v₂ ∉ ({v₃} : Finset Lattice) := by simp [hv23]
      rw [Finset.card_insert_of_notMem h1_not, Finset.card_insert_of_notMem h2_not,
        Finset.card_singleton]
    have hcard_ge : 3 ≤ V.card := hTcard ▸ Finset.card_le_card hTsub
    by_cases hcard3 : V.card = 3
    · have hTV : T = V := Finset.eq_of_subset_of_card_le hTsub (by omega)
      rcases h1 v₁ v₂ v₃ hc12 hc23 hc31 with ⟨B, hBne, ht1, ht2, ht3⟩
      refine ⟨B, hBne, ?_⟩
      intro v hv
      rw [← hTV] at hv
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · have hcard4 : 4 ≤ V.card := by omega
      let e : V ≃ Fin V.card := Finset.equivFinOfCardEq rfl
      let f : Fin V.card → Lattice := fun j => (e.symm j : Lattice)
      have hfinj : Function.Injective f := fun a b hab =>
        e.symm.injective (Subtype.ext hab)
      have hfpos : ∀ j, 0 < (f j).1 ∨ ((f j).1 = 0 ∧ 0 < (f j).2) :=
        fun j => hV_pos (e.symm j).1 (e.symm j).2
      have hf3 : ∃ i j k : Fin V.card,
          (f i).1 * (f j).2 - (f i).2 * (f j).1 ≠ 0 ∧
          (f j).1 * (f k).2 - (f j).2 * (f k).1 ≠ 0 ∧
          (f k).1 * (f i).2 - (f k).2 * (f i).1 ≠ 0 := by
        refine ⟨e ⟨v₁, hv₁⟩, e ⟨v₂, hv₂⟩, e ⟨v₃, hv₃⟩, ?_⟩
        simp [f, hc12, hc23, hc31]
      rcases h2 V.card f hcard4 hfinj hfpos hf3 with ⟨B, hBne, hBf⟩
      refine ⟨B, hBne, ?_⟩
      intro v hv
      have hfeq : f (e ⟨v, hv⟩) = v := by simp [f]
      rw [← hfeq]
      exact hBf (e ⟨v, hv⟩)
  · by_cases hVemp : V.Nonempty
    · rcases hVemp with ⟨w₁, hw₁⟩
      rcases exists_prim_dir w₁ (hV_pos w₁ hw₁) with ⟨u₁, hu₁pos, hu₁gcd, hu₁spec⟩
      by_cases hall1 : ∀ v ∈ V, w₁.1 * v.2 - w₁.2 * v.1 = 0
      · let u₂ : Lattice := if u₁ = (1, 0) then (0, 1) else (1, 0)
        have hu12 : u₁.1 * u₂.2 - u₁.2 * u₂.1 ≠ 0 := by
          by_cases heq : u₁ = (1, 0)
          · simp [u₂, heq]
          · simp only [u₂, if_neg heq, mul_zero, mul_one, zero_sub, neg_ne_zero]
            intro hu12_zero
            have hu11_pos : 0 < u₁.1 := by omega
            have hg1 : Int.gcd u₁.1 0 = 1 := by rw [← hu12_zero]; exact hu₁gcd
            simp only [Int.gcd_zero_right] at hg1
            have hu11_eq : u₁.1 = 1 := by omega
            exact heq (Prod.ext hu11_eq hu12_zero)
        refine tiles_two_dirs u₁ u₂ hu12 V ?_
        intro v hv
        rcases hu₁spec v (hV_pos v hv) (hall1 v hv) with ⟨k, hkpos, hveq⟩
        exact ⟨k, hkpos, Or.inl hveq⟩
      · simp only [not_forall] at hall1
        rcases hall1 with ⟨w₂, hw₂, hw12⟩
        rcases exists_prim_dir w₂ (hV_pos w₂ hw₂) with ⟨u₂, _, _, hu₂spec⟩
        rcases hu₁spec w₁ (hV_pos w₁ hw₁) (by ring) with ⟨k₁, hk₁pos, hw₁eq⟩
        rcases hu₂spec w₂ (hV_pos w₂ hw₂) (by ring) with ⟨k₂, hk₂pos, hw₂eq⟩
        have hu12 : u₁.1 * u₂.2 - u₁.2 * u₂.1 ≠ 0 := by
          intro h0
          apply hw12
          have hw11 : w₁.1 = (k₁ : ℤ) * u₁.1 := congrArg Prod.fst hw₁eq
          have hw12' : w₁.2 = (k₁ : ℤ) * u₁.2 := congrArg Prod.snd hw₁eq
          have hw21 : w₂.1 = (k₂ : ℤ) * u₂.1 := congrArg Prod.fst hw₂eq
          have hw22 : w₂.2 = (k₂ : ℤ) * u₂.2 := congrArg Prod.snd hw₂eq
          rw [hw11, hw12', hw21, hw22]
          linear_combination (k₁ : ℤ) * (k₂ : ℤ) * h0
        refine tiles_two_dirs u₁ u₂ hu12 V ?_
        intro v hv
        by_cases hc1 : w₁.1 * v.2 - w₁.2 * v.1 = 0
        · rcases hu₁spec v (hV_pos v hv) hc1 with ⟨k, hkpos, hveq⟩
          exact ⟨k, hkpos, Or.inl hveq⟩
        · have hc2 : w₂.1 * v.2 - w₂.2 * v.1 = 0 := by
            by_contra hc2
            apply h3
            refine ⟨w₁, hw₁, w₂, hw₂, v, hv, hw12, hc2, ?_⟩
            intro hc3
            apply hc1
            linear_combination -hc3
          rcases hu₂spec v (hV_pos v hv) hc2 with ⟨k, hkpos, hveq⟩
          exact ⟨k, hkpos, Or.inr hveq⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hVemp
      rw [hVemp]
      exact tiles_two_dirs (1, 0) (0, 1) (by decide) ∅ (fun _ hv => absurd hv (Finset.notMem_empty _))

end OMA.R_mo_425311_R2
