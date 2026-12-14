import OMAStatements.S_mo_212206
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup

namespace OMA.S_mo_212206

section Proof

open scoped commutatorElement

/-! ### Part 1: Lifting endomorphisms to `ProPCompletion p` and constructing `α` -/

private def x₀ : F2 := FreeGroup.of (0 : Fin 2)
private def y₀ : F2 := FreeGroup.of (1 : Fin 2)
private def commXY : F2 := x₀ * y₀ * x₀⁻¹ * y₀⁻¹

private lemma index_comap_dvd (f : F2 →* F2) (N : Subgroup F2) [N.Normal] :
    (N.comap f).index ∣ N.index := by
  let g : F2 →* F2 ⧸ N := (QuotientGroup.mk' N).comp f
  have hker : g.ker = N.comap f := by
    ext w
    simp [g, MonoidHom.mem_ker, Subgroup.mem_comap, QuotientGroup.eq_one_iff]
  have hcard1 : (N.comap f).index = Nat.card (F2 ⧸ g.ker) := by
    rw [hker, Subgroup.index_eq_card]
  have hcard2 : Nat.card (F2 ⧸ g.ker) = Nat.card g.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv
  have hcard3 : N.index = Nat.card (F2 ⧸ N) := Subgroup.index_eq_card N
  rw [hcard1, hcard2, hcard3]
  exact Subgroup.card_subgroup_dvd_card g.range

private def comapNormalPIndex (p : ℕ) [hp : Fact p.Prime] (f : F2 →* F2)
    (N : NormalPIndex p) : NormalPIndex p where
  toSubgroup := N.toSubgroup.comap f
  normal := N.normal.comap f
  index_eq_pow := by
    rcases N.index_eq_pow with ⟨k, hk⟩
    have hdvd : (N.toSubgroup.comap f).index ∣ p ^ k := by
      rw [← hk]; exact index_comap_dvd f N.toSubgroup
    rcases (Nat.dvd_prime_pow hp.out).mp hdvd with ⟨m, _, hm⟩
    exact ⟨m, hm⟩

private def infNormalPIndex (p : ℕ) [hp : Fact p.Prime]
    (N₁ N₂ : NormalPIndex p) : NormalPIndex p where
  toSubgroup := N₁.toSubgroup ⊓ N₂.toSubgroup
  normal := @Subgroup.normal_inf_normal _ _ N₁.toSubgroup N₂.toSubgroup N₁.normal N₂.normal
  index_eq_pow := by
    rcases N₁.index_eq_pow with ⟨m₁, hm₁⟩
    rcases N₂.index_eq_pow with ⟨m₂, hm₂⟩
    let φ : F2 →* (F2 ⧸ N₁.toSubgroup) × (F2 ⧸ N₂.toSubgroup) :=
      (QuotientGroup.mk' N₁.toSubgroup).prod (QuotientGroup.mk' N₂.toSubgroup)
    have hker : φ.ker = N₁.toSubgroup ⊓ N₂.toSubgroup := by
      ext w
      simp [φ, MonoidHom.mem_ker, Prod.ext_iff, QuotientGroup.eq_one_iff]
    have hdvd : (N₁.toSubgroup ⊓ N₂.toSubgroup).index ∣ p ^ (m₁ + m₂) := by
      rw [← hker, Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
      have hd := Subgroup.card_subgroup_dvd_card φ.range
      rw [Nat.card_prod, ← Subgroup.index_eq_card, ← Subgroup.index_eq_card, hm₁, hm₂,
        ← pow_add] at hd
      exact hd
    rcases (Nat.dvd_prime_pow hp.out).mp hdvd with ⟨m, _, hm⟩
    exact ⟨m, hm⟩

private def liftEnd (p : ℕ) [Fact p.Prime] (f : F2 →* F2) :
    ProPCompletion p →* ProPCompletion p where
  toFun x :=
    ⟨fun N => QuotientGroup.map (N.toSubgroup.comap f) N.toSubgroup f le_rfl
        (x.1 (comapNormalPIndex p f N)),
     fun N₁ N₂ h => by
       dsimp only
       have hcomap : (comapNormalPIndex p f N₁).toSubgroup ≤ (comapNormalPIndex p f N₂).toSubgroup :=
         Subgroup.comap_mono h
       have hx := x.2 (comapNormalPIndex p f N₁) (comapNormalPIndex p f N₂) hcomap
       rw [← hx]
       rcases QuotientGroup.mk_surjective (x.1 (comapNormalPIndex p f N₁)) with ⟨w, hw⟩
       rw [← hw]
       rfl⟩
  map_one' := by
    apply Subtype.ext; funext N
    exact map_one (QuotientGroup.map (N.toSubgroup.comap f) N.toSubgroup f le_rfl)
  map_mul' x y := by
    apply Subtype.ext; funext N
    exact map_mul (QuotientGroup.map (N.toSubgroup.comap f) N.toSubgroup f le_rfl)
      (x.1 (comapNormalPIndex p f N)) (y.1 (comapNormalPIndex p f N))

private lemma liftEnd_id (p : ℕ) [Fact p.Prime] (x : ProPCompletion p) :
    liftEnd p (MonoidHom.id F2) x = x := by
  apply Subtype.ext; funext N
  exact x.2 (comapNormalPIndex p (MonoidHom.id F2) N) N le_rfl

private lemma liftEnd_comp (p : ℕ) [Fact p.Prime] (f g : F2 →* F2) (x : ProPCompletion p) :
    liftEnd p (f.comp g) x = liftEnd p f (liftEnd p g x) := by
  apply Subtype.ext; funext N
  dsimp only [liftEnd, MonoidHom.coe_mk, OneHom.coe_mk]
  have hle : (comapNormalPIndex p (f.comp g) N).toSubgroup ≤
      (comapNormalPIndex p g (comapNormalPIndex p f N)).toSubgroup := le_rfl
  have hx := x.2 (comapNormalPIndex p (f.comp g) N)
    (comapNormalPIndex p g (comapNormalPIndex p f N)) hle
  rw [← hx]
  rcases QuotientGroup.mk_surjective (x.1 (comapNormalPIndex p (f.comp g) N)) with ⟨w, hw⟩
  rw [← hw]
  rfl

private lemma map_lcs_le {G H : Type*} [Group G] [Group H] (f : G →* H) (k : ℕ) :
    Subgroup.map f ((⊤ : Subgroup G).lowerCentralSeries k) ≤
      (⊤ : Subgroup H).lowerCentralSeries k := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
        Subgroup.map_commutator]
      exact Subgroup.commutator_mono ih le_top

/-! ### Explicit pro-`p` automorphism `ĥ` and its inverse via lower central series -/

private def hEnd : F2 →* F2 :=
  FreeGroup.lift fun i : Fin 2 => if i = 0 then x₀ * commXY else y₀

private def uWord : ℕ → F2
  | 0 => x₀
  | k + 1 => x₀ * (uWord k * y₀ * (uWord k)⁻¹ * y₀⁻¹)⁻¹

private def gEnd (k : ℕ) : F2 →* F2 :=
  FreeGroup.lift fun i : Fin 2 => if i = 0 then uWord k else y₀

private lemma comm_mem_lcs_succ {G : Type*} [Group G] {m : ℕ} {c : G}
    (hc : c ∈ (⊤ : Subgroup G).lowerCentralSeries m) (g : G) :
    g * c * g⁻¹ * c⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries (m + 1) := by
  rw [Subgroup.lowerCentralSeries_succ]
  have h1 : ⁅c, g⁆ ∈ ⁅(⊤ : Subgroup G).lowerCentralSeries m, ⊤⁆ :=
    Subgroup.commutator_mem_commutator hc (Subgroup.mem_top g)
  have hinv : ⁅c, g⁆⁻¹ ∈ ⁅(⊤ : Subgroup G).lowerCentralSeries m, ⊤⁆ :=
    Subgroup.inv_mem _ h1
  have heq : ⁅c, g⁆⁻¹ = g * c * g⁻¹ * c⁻¹ := by
    simp only [commutatorElement_def]
    group
  rwa [heq] at hinv

private lemma hEnd_uWord_mem_lcs : ∀ m : ℕ,
    hEnd (uWord m) * x₀⁻¹ ∈ (⊤ : Subgroup F2).lowerCentralSeries (m + 1)
  | 0 => by
      have h1 : hEnd (uWord 0) * x₀⁻¹ = x₀ * commXY * x₀⁻¹ := by
        simp only [uWord, hEnd, x₀, FreeGroup.lift_apply_of, ↓reduceIte]
      rw [h1]
      have hc : commXY ∈ (⊤ : Subgroup F2).lowerCentralSeries 1 := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
        have hmem : ⁅x₀, y₀⁆ ∈ ⁅(⊤ : Subgroup F2), (⊤ : Subgroup F2)⁆ :=
          Subgroup.commutator_mem_commutator (Subgroup.mem_top x₀) (Subgroup.mem_top y₀)
        simpa [commXY, commutatorElement_def] using hmem
      have : ((⊤ : Subgroup F2).lowerCentralSeries 1).Normal :=
        Subgroup.lowerCentralSeries_normal (⊤ : Subgroup F2) 1
      exact Subgroup.Normal.conj_mem inferInstance _ hc x₀
  | m + 1 => by
      have ih := hEnd_uWord_mem_lcs m
      set a := hEnd (uWord m)
      set c := a * x₀⁻¹
      have ha : a = c * x₀ := by simp [c]
      have hval : hEnd (uWord (m + 1)) * x₀⁻¹ =
          x₀ * ((x₀ * y₀ * x₀⁻¹) * c * (x₀ * y₀ * x₀⁻¹)⁻¹ * c⁻¹) * x₀⁻¹ := by
        have hx : hEnd x₀ = x₀ * commXY := by simp [hEnd, x₀]
        have hy : hEnd y₀ = y₀ := by simp [hEnd, y₀]
        have hu : hEnd (uWord (m + 1)) =
            hEnd x₀ * (a * hEnd y₀ * a⁻¹ * (hEnd y₀)⁻¹)⁻¹ := by
          simp only [uWord, map_mul, map_inv, a]
        rw [hu, hx, hy, ha]
        simp only [commXY]
        group
      rw [hval]
      have hcm := comm_mem_lcs_succ ih (x₀ * y₀ * x₀⁻¹)
      have : ((⊤ : Subgroup F2).lowerCentralSeries (m + 2)).Normal :=
        Subgroup.lowerCentralSeries_normal (⊤ : Subgroup F2) (m + 2)
      exact Subgroup.Normal.conj_mem inferInstance _ hcm x₀

private lemma gEnd_hEnd_x₀_mem_lcs : ∀ m : ℕ,
    gEnd m (hEnd x₀) * x₀⁻¹ ∈ (⊤ : Subgroup F2).lowerCentralSeries (m + 1)
  | 0 => by
      have h1 : gEnd 0 (hEnd x₀) * x₀⁻¹ = x₀ * commXY * x₀⁻¹ := by
        have h01 : (1 : Fin 2) ≠ 0 := by decide
        simp only [hEnd, gEnd, x₀, y₀, commXY, uWord, FreeGroup.lift_apply_of, ↓reduceIte,
          map_mul, map_inv, h01]
      rw [h1]
      have hc : commXY ∈ (⊤ : Subgroup F2).lowerCentralSeries 1 := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
        have hmem : ⁅x₀, y₀⁆ ∈ ⁅(⊤ : Subgroup F2), (⊤ : Subgroup F2)⁆ :=
          Subgroup.commutator_mem_commutator (Subgroup.mem_top x₀) (Subgroup.mem_top y₀)
        simpa [commXY, commutatorElement_def] using hmem
      have : ((⊤ : Subgroup F2).lowerCentralSeries 1).Normal :=
        Subgroup.lowerCentralSeries_normal (⊤ : Subgroup F2) 1
      exact Subgroup.Normal.conj_mem inferInstance _ hc x₀
  | m + 1 => by
      have ih := gEnd_hEnd_x₀_mem_lcs m
      have hgh : ∀ k : ℕ, gEnd k (hEnd x₀) =
          uWord k * (uWord k * y₀ * (uWord k)⁻¹ * y₀⁻¹) := by
        intro k
        have h01 : (1 : Fin 2) ≠ 0 := by decide
        simp only [hEnd, gEnd, x₀, y₀, commXY, FreeGroup.lift_apply_of, ↓reduceIte,
          map_mul, map_inv, h01]
      rw [hgh m] at ih
      set d := uWord (m + 1) * (uWord m)⁻¹
      have hd_eq : d = (uWord m * (uWord m * y₀ * (uWord m)⁻¹ * y₀⁻¹) * x₀⁻¹)⁻¹ := by
        simp only [d, uWord]
        group
      have hd_mem : d ∈ (⊤ : Subgroup F2).lowerCentralSeries (m + 1) := by
        rw [hd_eq]; exact Subgroup.inv_mem _ ih
      have hu1 : uWord (m + 1) = d * uWord m := by simp [d]
      have hval : gEnd (m + 1) (hEnd x₀) * x₀⁻¹ =
          (x₀ * y₀) * ((uWord m * y₀⁻¹ * (uWord m)⁻¹) * d *
            (uWord m * y₀⁻¹ * (uWord m)⁻¹)⁻¹ * d⁻¹) * (x₀ * y₀)⁻¹ := by
        rw [hgh (m + 1)]
        conv_lhs =>
          arg 1; arg 1; rw [uWord]
        rw [hu1]
        group
      rw [hval]
      have hcm := comm_mem_lcs_succ hd_mem (uWord m * y₀⁻¹ * (uWord m)⁻¹)
      have : ((⊤ : Subgroup F2).lowerCentralSeries (m + 2)).Normal :=
        Subgroup.lowerCentralSeries_normal (⊤ : Subgroup F2) (m + 2)
      exact Subgroup.Normal.conj_mem inferInstance _ hcm (x₀ * y₀)

private lemma exists_lcs_le_normalPIndex (p : ℕ) [hp : Fact p.Prime] (N : NormalPIndex p) :
    ∃ k : ℕ, (⊤ : Subgroup F2).lowerCentralSeries k ≤ N.toSubgroup := by
  rcases N.index_eq_pow with ⟨m, hm⟩
  have hcard : Nat.card (F2 ⧸ N.toSubgroup) = p ^ m := by
    rw [← Subgroup.index_eq_card, hm]
  have : Finite (F2 ⧸ N.toSubgroup) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero m hp.out.ne_zero)
  have hpg : IsPGroup p (F2 ⧸ N.toSubgroup) := IsPGroup.of_card hcard
  have hnil : Group.IsNilpotent (F2 ⧸ N.toSubgroup) := hpg.isNilpotent
  rcases (Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil) with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  intro w hw
  have hmem : QuotientGroup.mk' N.toSubgroup w ∈
      (⊤ : Subgroup (F2 ⧸ N.toSubgroup)).lowerCentralSeries k :=
    map_lcs_le (QuotientGroup.mk' N.toSubgroup) k ⟨w, hw, rfl⟩
  rw [hk, Subgroup.mem_bot] at hmem
  exact (QuotientGroup.eq_one_iff w).mp hmem

private lemma hEnd_gEnd_mod (N : Subgroup F2) [N.Normal] (k : ℕ)
    (hlcs : (⊤ : Subgroup F2).lowerCentralSeries (k + 1) ≤ N) (w : F2) :
    (QuotientGroup.mk (hEnd (gEnd k w)) : F2 ⧸ N) = QuotientGroup.mk w := by
  have heq : (QuotientGroup.mk' N).comp (hEnd.comp (gEnd k)) = QuotientGroup.mk' N := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change (QuotientGroup.mk (hEnd (gEnd k x₀)) : F2 ⧸ N) = QuotientGroup.mk x₀
      have hgx : gEnd k x₀ = uWord k := by simp [gEnd, x₀]
      rw [hgx]
      rw [QuotientGroup.eq]
      have hmem := hlcs (hEnd_uWord_mem_lcs k)
      have hconj := Subgroup.Normal.conj_mem inferInstance _ hmem x₀⁻¹
      have hinv := Subgroup.inv_mem N hconj
      simpa [mul_assoc] using hinv
    · change (QuotientGroup.mk (hEnd y₀) : F2 ⧸ N) = QuotientGroup.mk y₀
      simp [hEnd, y₀]
  exact DFunLike.congr_fun heq w

private lemma gEnd_hEnd_mod (N : Subgroup F2) [N.Normal] (k : ℕ)
    (hlcs : (⊤ : Subgroup F2).lowerCentralSeries (k + 1) ≤ N) (w : F2) :
    (QuotientGroup.mk (gEnd k (hEnd w)) : F2 ⧸ N) = QuotientGroup.mk w := by
  have heq : (QuotientGroup.mk' N).comp ((gEnd k).comp hEnd) = QuotientGroup.mk' N := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change (QuotientGroup.mk (gEnd k (hEnd x₀)) : F2 ⧸ N) = QuotientGroup.mk x₀
      rw [QuotientGroup.eq]
      have hmem := hlcs (gEnd_hEnd_x₀_mem_lcs k)
      have hconj := Subgroup.Normal.conj_mem inferInstance _ hmem x₀⁻¹
      have hinv := Subgroup.inv_mem N hconj
      simpa [mul_assoc] using hinv
    · change (QuotientGroup.mk (gEnd k (hEnd y₀)) : F2 ⧸ N) = QuotientGroup.mk y₀
      have h01 : (1 : Fin 2) ≠ 0 := by decide
      simp [hEnd, gEnd, y₀, h01]
  exact DFunLike.congr_fun heq w

private lemma lcs_antitone {G : Type*} [Group G] {m n : ℕ} (h : m ≤ n) :
    (⊤ : Subgroup G).lowerCentralSeries n ≤ (⊤ : Subgroup G).lowerCentralSeries m :=
  Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) h

private noncomputable def lcsClass (p : ℕ) [Fact p.Prime] (N : NormalPIndex p) : ℕ :=
  Classical.choose (exists_lcs_le_normalPIndex p N)

private lemma lcs_le_of_lcsClass (p : ℕ) [Fact p.Prime] (N : NormalPIndex p) :
    (⊤ : Subgroup F2).lowerCentralSeries (lcsClass p N + 1) ≤ N.toSubgroup :=
  (lcs_antitone (Nat.le_succ _)).trans (Classical.choose_spec (exists_lcs_le_normalPIndex p N))

private lemma gEnd_eq_mod_of_lcs (N : Subgroup F2) [N.Normal] (k₁ k₂ : ℕ)
    (hk₁ : (⊤ : Subgroup F2).lowerCentralSeries (k₁ + 1) ≤ N)
    (hk₂ : (⊤ : Subgroup F2).lowerCentralSeries (k₂ + 1) ≤ N) (w : F2) :
    (QuotientGroup.mk (gEnd k₁ w) : F2 ⧸ N) = QuotientGroup.mk (gEnd k₂ w) := by
  have h1 := gEnd_hEnd_mod N k₁ hk₁ (gEnd k₂ w)
  have hlcs_comap : (⊤ : Subgroup F2).lowerCentralSeries (k₂ + 1) ≤ N.comap (gEnd k₁) := by
    intro z hz
    rw [Subgroup.mem_comap]
    exact hk₂ (map_lcs_le (gEnd k₁) (k₂ + 1) ⟨z, hz, rfl⟩)
  have h2 := hEnd_gEnd_mod (N.comap (gEnd k₁)) k₂ hlcs_comap w
  have h3 : (QuotientGroup.mk (gEnd k₁ (hEnd (gEnd k₂ w))) : F2 ⧸ N) =
      QuotientGroup.mk (gEnd k₁ w) := by
    have hq := congrArg (QuotientGroup.map (N.comap (gEnd k₁)) N (gEnd k₁) le_rfl) h2
    exact hq
  exact h3.symm.trans h1

private lemma liftEnd_gEnd_eq_at (p : ℕ) [Fact p.Prime] (N : NormalPIndex p) (k₁ k₂ : ℕ)
    (hk₁ : (⊤ : Subgroup F2).lowerCentralSeries (k₁ + 1) ≤ N.toSubgroup)
    (hk₂ : (⊤ : Subgroup F2).lowerCentralSeries (k₂ + 1) ≤ N.toSubgroup)
    (x : ProPCompletion p) :
    (liftEnd p (gEnd k₁) x).1 N = (liftEnd p (gEnd k₂) x).1 N := by
  let M := infNormalPIndex p (comapNormalPIndex p (gEnd k₁) N) (comapNormalPIndex p (gEnd k₂) N)
  have hx1 := x.2 M (comapNormalPIndex p (gEnd k₁) N) inf_le_left
  have hx2 := x.2 M (comapNormalPIndex p (gEnd k₂) N) inf_le_right
  dsimp only [liftEnd, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← hx1, ← hx2]
  rcases QuotientGroup.mk_surjective (x.1 M) with ⟨w, hw⟩
  rw [← hw]
  exact gEnd_eq_mod_of_lcs N.toSubgroup k₁ k₂ hk₁ hk₂ w

private noncomputable def hInv (p : ℕ) [Fact p.Prime] :
    ProPCompletion p →* ProPCompletion p where
  toFun x :=
    ⟨fun N => (liftEnd p (gEnd (lcsClass p N)) x).1 N,
     fun N₁ N₂ h => by
       have h1 := (liftEnd p (gEnd (lcsClass p N₁)) x).2 N₁ N₂ h
       rw [h1]
       have hlcs12 : (⊤ : Subgroup F2).lowerCentralSeries (lcsClass p N₁ + 1) ≤ N₂.toSubgroup :=
         (lcs_le_of_lcsClass p N₁).trans h
       exact liftEnd_gEnd_eq_at p N₂ (lcsClass p N₁) (lcsClass p N₂)
         hlcs12 (lcs_le_of_lcsClass p N₂) x⟩
  map_one' := by
    apply Subtype.ext; funext N
    change (liftEnd p (gEnd (lcsClass p N)) 1).1 N = 1
    rw [map_one]; rfl
  map_mul' x y := by
    apply Subtype.ext; funext N
    change (liftEnd p (gEnd (lcsClass p N)) (x * y)).1 N = _
    rw [map_mul]; rfl

private lemma liftEnd_hEnd_hInv (p : ℕ) [Fact p.Prime] (x : ProPCompletion p) :
    liftEnd p hEnd (hInv p x) = x := by
  apply Subtype.ext; funext N
  let M := comapNormalPIndex p hEnd N
  have hM : (hInv p x).1 M = (liftEnd p (gEnd (lcsClass p M)) x).1 M := rfl
  have h1 : (liftEnd p hEnd (hInv p x)).1 N =
      (liftEnd p hEnd (liftEnd p (gEnd (lcsClass p M)) x)).1 N := by
    dsimp only [liftEnd, MonoidHom.coe_mk, OneHom.coe_mk]
    exact congrArg (QuotientGroup.map (N.toSubgroup.comap hEnd) N.toSubgroup hEnd le_rfl) hM
  rw [h1, ← liftEnd_comp]
  let k := max (lcsClass p M) (lcsClass p N)
  have hkM : (⊤ : Subgroup F2).lowerCentralSeries (k + 1) ≤ M.toSubgroup :=
    (lcs_antitone (Nat.succ_le_succ (le_max_left _ _))).trans (lcs_le_of_lcsClass p M)
  have hkN : (⊤ : Subgroup F2).lowerCentralSeries (k + 1) ≤ N.toSubgroup :=
    (lcs_antitone (Nat.succ_le_succ (le_max_right _ _))).trans (lcs_le_of_lcsClass p N)
  have h2 : (liftEnd p (hEnd.comp (gEnd (lcsClass p M))) x).1 N =
      (liftEnd p (hEnd.comp (gEnd k)) x).1 N := by
    rw [liftEnd_comp, liftEnd_comp]
    dsimp only [liftEnd, MonoidHom.coe_mk, OneHom.coe_mk]
    exact congrArg (QuotientGroup.map (N.toSubgroup.comap hEnd) N.toSubgroup hEnd le_rfl)
      (liftEnd_gEnd_eq_at p M (lcsClass p M) k (lcs_le_of_lcsClass p M) hkM x)
  rw [h2]
  let K := infNormalPIndex p (comapNormalPIndex p (hEnd.comp (gEnd k)) N) N
  have hx1 := x.2 K (comapNormalPIndex p (hEnd.comp (gEnd k)) N) inf_le_left
  have hx2 := x.2 K N inf_le_right
  dsimp only [liftEnd, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← hx1, ← hx2]
  rcases QuotientGroup.mk_surjective (x.1 K) with ⟨w, hw⟩
  rw [← hw]
  exact hEnd_gEnd_mod N.toSubgroup k hkN w

private lemma hInv_liftEnd_hEnd (p : ℕ) [Fact p.Prime] (x : ProPCompletion p) :
    hInv p (liftEnd p hEnd x) = x := by
  apply Subtype.ext; funext N
  change (liftEnd p (gEnd (lcsClass p N)) (liftEnd p hEnd x)).1 N = x.1 N
  rw [← liftEnd_comp]
  let K := infNormalPIndex p (comapNormalPIndex p ((gEnd (lcsClass p N)).comp hEnd) N) N
  have hx1 := x.2 K (comapNormalPIndex p ((gEnd (lcsClass p N)).comp hEnd) N) inf_le_left
  have hx2 := x.2 K N inf_le_right
  dsimp only [liftEnd, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← hx1, ← hx2]
  rcases QuotientGroup.mk_surjective (x.1 K) with ⟨w, hw⟩
  rw [← hw]
  exact gEnd_hEnd_mod N.toSubgroup (lcsClass p N) (lcs_le_of_lcsClass p N) w

private noncomputable def hAut (p : ℕ) [Fact p.Prime] : ContMulAut p where
  toMulAut :=
    { toFun := liftEnd p hEnd
      invFun := hInv p
      left_inv := hInv_liftEnd_hEnd p
      right_inv := liftEnd_hEnd_hInv p
      map_mul' := map_mul (liftEnd p hEnd) }
  continuous := fun N => by
    refine ⟨infNormalPIndex p (comapNormalPIndex p hEnd N)
      (comapNormalPIndex p (gEnd (lcsClass p N)) N), fun f hf => ?_⟩
    have hf1 : f.1 (comapNormalPIndex p hEnd N) = 1 := by
      have h := f.2 (infNormalPIndex p (comapNormalPIndex p hEnd N) (comapNormalPIndex p (gEnd (lcsClass p N)) N)) (comapNormalPIndex p hEnd N) inf_le_left
      rw [hf, map_one] at h; exact h.symm
    have hf2 : f.1 (comapNormalPIndex p (gEnd (lcsClass p N)) N) = 1 := by
      have h := f.2 (infNormalPIndex p (comapNormalPIndex p hEnd N) (comapNormalPIndex p (gEnd (lcsClass p N)) N)) (comapNormalPIndex p (gEnd (lcsClass p N)) N) inf_le_right
      rw [hf, map_one] at h; exact h.symm
    constructor
    · change QuotientGroup.map (N.toSubgroup.comap hEnd) N.toSubgroup hEnd le_rfl
        (f.1 (comapNormalPIndex p hEnd N)) = 1
      rw [hf1]; exact map_one _
    · change QuotientGroup.map (N.toSubgroup.comap (gEnd (lcsClass p N))) N.toSubgroup
        (gEnd (lcsClass p N)) le_rfl (f.1 (comapNormalPIndex p (gEnd (lcsClass p N)) N)) = 1
      rw [hf2]; exact map_one _

/-! ### Order-3 determinant-1 automorphism `σ` and conjugate `α = ĥ ∘ σ̂ ∘ ĥ⁻¹` -/

private def σEnd : F2 →* F2 :=
  FreeGroup.lift fun i : Fin 2 => if i = 0 then y₀ else y₀⁻¹ * x₀⁻¹

private def σInvEnd : F2 →* F2 :=
  FreeGroup.lift fun i : Fin 2 => if i = 0 then y₀⁻¹ * x₀⁻¹ else x₀

private lemma σEnd_comp_σInvEnd : σEnd.comp σInvEnd = MonoidHom.id F2 := by
  apply FreeGroup.ext_hom; intro i; fin_cases i
  · change σEnd (σInvEnd x₀) = x₀
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp only [σEnd, σInvEnd, x₀, y₀, FreeGroup.lift_apply_of, ↓reduceIte, map_mul, map_inv, h01]
    group
  · change σEnd (σInvEnd y₀) = y₀
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp [σEnd, σInvEnd, x₀, y₀, h01]

private lemma σInvEnd_comp_σEnd : σInvEnd.comp σEnd = MonoidHom.id F2 := by
  apply FreeGroup.ext_hom; intro i; fin_cases i
  · change σInvEnd (σEnd x₀) = x₀
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp [σEnd, σInvEnd, x₀, y₀, h01]
  · change σInvEnd (σEnd y₀) = y₀
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp only [σEnd, σInvEnd, x₀, y₀, FreeGroup.lift_apply_of, ↓reduceIte, map_mul, map_inv, h01]
    group

private lemma σEnd_cube : σEnd.comp (σEnd.comp σEnd) = MonoidHom.id F2 := by
  apply FreeGroup.ext_hom; intro i; fin_cases i
  · change σEnd (σEnd (σEnd x₀)) = x₀
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp only [σEnd, x₀, y₀, FreeGroup.lift_apply_of, ↓reduceIte, map_mul, map_inv, h01]
    group
  · change σEnd (σEnd (σEnd y₀)) = y₀
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp only [σEnd, x₀, y₀, FreeGroup.lift_apply_of, ↓reduceIte, map_mul, map_inv, h01]
    group

private def σAut (p : ℕ) [Fact p.Prime] : ContMulAut p where
  toMulAut :=
    { toFun := liftEnd p σEnd
      invFun := liftEnd p σInvEnd
      left_inv := fun x => by rw [← liftEnd_comp, σInvEnd_comp_σEnd, liftEnd_id]
      right_inv := fun x => by rw [← liftEnd_comp, σEnd_comp_σInvEnd, liftEnd_id]
      map_mul' := map_mul (liftEnd p σEnd) }
  continuous := fun N => by
    refine ⟨infNormalPIndex p (comapNormalPIndex p σEnd N) (comapNormalPIndex p σInvEnd N),
      fun f hf => ?_⟩
    have hf1 : f.1 (comapNormalPIndex p σEnd N) = 1 := by
      have h := f.2 (infNormalPIndex p (comapNormalPIndex p σEnd N) (comapNormalPIndex p σInvEnd N)) (comapNormalPIndex p σEnd N) inf_le_left
      rw [hf, map_one] at h; exact h.symm
    have hf2 : f.1 (comapNormalPIndex p σInvEnd N) = 1 := by
      have h := f.2 (infNormalPIndex p (comapNormalPIndex p σEnd N) (comapNormalPIndex p σInvEnd N)) (comapNormalPIndex p σInvEnd N) inf_le_right
      rw [hf, map_one] at h; exact h.symm
    constructor
    · change QuotientGroup.map (N.toSubgroup.comap σEnd) N.toSubgroup σEnd le_rfl
        (f.1 (comapNormalPIndex p σEnd N)) = 1
      rw [hf1]; exact map_one _
    · change QuotientGroup.map (N.toSubgroup.comap σInvEnd) N.toSubgroup σInvEnd le_rfl
        (f.1 (comapNormalPIndex p σInvEnd N)) = 1
      rw [hf2]; exact map_one _

private def compContMulAut (p : ℕ) [Fact p.Prime] (φ ψ : ContMulAut p) : ContMulAut p where
  toMulAut := ψ.toMulAut.trans φ.toMulAut
  continuous := fun N => by
    rcases φ.continuous N with ⟨M₁, hM₁⟩
    rcases ψ.continuous M₁ with ⟨M₂, hM₂⟩
    rcases ψ.continuous N with ⟨K₁, hK₁⟩
    rcases φ.continuous K₁ with ⟨K₂, hK₂⟩
    refine ⟨infNormalPIndex p M₂ K₂, fun f hf => ?_⟩
    have hM2 : f.1 M₂ = 1 := by
      have h := f.2 (infNormalPIndex p M₂ K₂) M₂ inf_le_left; rw [hf, map_one] at h; exact h.symm
    have hK2 : f.1 K₂ = 1 := by
      have h := f.2 (infNormalPIndex p M₂ K₂) K₂ inf_le_right; rw [hf, map_one] at h; exact h.symm
    constructor
    · exact (hM₁ _ (hM₂ f hM2).1).1
    · exact (hK₁ _ (hK₂ f hK2).2).2

private def symmContMulAut (p : ℕ) [Fact p.Prime] (φ : ContMulAut p) : ContMulAut p where
  toMulAut := φ.toMulAut.symm
  continuous := fun N => by
    rcases φ.continuous N with ⟨M, hM⟩
    exact ⟨M, fun f hf => ⟨(hM f hf).2, (hM f hf).1⟩⟩

private noncomputable def αAut (p : ℕ) [Fact p.Prime] : ContMulAut p :=
  compContMulAut p (hAut p) (compContMulAut p (σAut p) (symmContMulAut p (hAut p)))

private lemma αAut_finite_order (p : ℕ) [Fact p.Prime] :
    HasFiniteOrderOut p (αAut p) := by
  refine ⟨3, by omega, 1, fun z => ?_⟩
  simp only [one_mul, inv_one, mul_one]
  have hσ3 : ∀ x : ProPCompletion p,
      (σAut p).toMulAut ((σAut p).toMulAut ((σAut p).toMulAut x)) = x := by
    intro x
    change liftEnd p σEnd (liftEnd p σEnd (liftEnd p σEnd x)) = x
    rw [← liftEnd_comp, ← liftEnd_comp, MonoidHom.comp_assoc, σEnd_cube, liftEnd_id]
  have hα : ∀ x : ProPCompletion p,
      (αAut p).toMulAut x =
        (hAut p).toMulAut ((σAut p).toMulAut ((hAut p).toMulAut.symm x)) := fun _ => rfl
  change (αAut p).toMulAut ((αAut p).toMulAut ((αAut p).toMulAut z)) = z
  simp only [hα, MulEquiv.symm_apply_apply, hσ3, MulEquiv.apply_symm_apply]

private lemma αAut_ab_det_one (p : ℕ) [Fact p.Prime] :
    HasAbelianizationDetOne p (αAut p) := by
  intro k N hN
  refine ⟨0, -1, 1, -1, ?_, ?_, by ring⟩
  · have hab_h : (abModHom p k).comp hEnd = abModHom p k := by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · have h01 : (1 : Fin 2) ≠ 0 := by decide
        simp [abModHom, hEnd, x₀, y₀, commXY, h01, ← ofAdd_add, ← ofAdd_neg]
      · simp [abModHom, hEnd, y₀]
    have hab_g : ∀ m : ℕ, (abModHom p k).comp (gEnd m) = abModHom p k := by
      intro m
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · change abModHom p k (gEnd m x₀) = abModHom p k x₀
        have hgx : gEnd m x₀ = uWord m := by simp [gEnd, x₀]
        rw [hgx]
        induction m with
        | zero => rfl
        | succ m ih =>
            simp only [uWord, map_mul, map_inv]
            have h01 : (1 : Fin 2) ≠ 0 := by decide
            simp [abModHom, x₀, y₀, h01, ← ofAdd_add, ← ofAdd_neg]
      · have h01 : (1 : Fin 2) ≠ 0 := by decide
        simp [abModHom, gEnd, y₀, h01]
    have hcomap_h : ∀ w : F2,
        (QuotientGroup.mk (hEnd w) : F2 ⧸ N.toSubgroup) = QuotientGroup.mk w := by
      intro w
      rw [QuotientGroup.eq, hN, MonoidHom.mem_ker, map_mul, map_inv]
      have := DFunLike.congr_fun hab_h w
      simp only [MonoidHom.comp_apply] at this
      rw [this, inv_mul_cancel]
    have hcomap_g : ∀ (m : ℕ) (w : F2),
        (QuotientGroup.mk (gEnd m w) : F2 ⧸ N.toSubgroup) = QuotientGroup.mk w := by
      intro m w
      rw [QuotientGroup.eq, hN, MonoidHom.mem_ker, map_mul, map_inv]
      have := DFunLike.congr_fun (hab_g m) w
      simp only [MonoidHom.comp_apply] at this
      rw [this, inv_mul_cancel]
    have h_αx : ((αAut p).toMulAut (canonMap p x₀)).1 N =
        QuotientGroup.mk (hEnd (σEnd (gEnd (lcsClass p (comapNormalPIndex p (hEnd.comp σEnd) N)) x₀))) := by
      change (liftEnd p hEnd (liftEnd p σEnd (hInv p (canonMap p x₀)))).1 N = _
      rw [← liftEnd_comp]
      change QuotientGroup.map _ _ _ _ ((hInv p (canonMap p x₀)).1 (comapNormalPIndex p (hEnd.comp σEnd) N)) = _
      rfl
    rw [show FreeGroup.of (0 : Fin 2) = x₀ from rfl, h_αx, hcomap_h]
    have hσ_eq : (QuotientGroup.mk (σEnd (gEnd (lcsClass p (comapNormalPIndex p (hEnd.comp σEnd) N)) x₀)) :
        F2 ⧸ N.toSubgroup) = QuotientGroup.mk y₀ := by
      rw [QuotientGroup.eq, hN, MonoidHom.mem_ker, map_mul, map_inv]
      have hcomm : ∀ w : F2,
          abModHom p k (σEnd w) =
            (FreeGroup.lift fun i : Fin 2 =>
              if i = 0 then Multiplicative.ofAdd ((0 : ZMod (p ^ k)), (1 : ZMod (p ^ k)))
              else Multiplicative.ofAdd ((-1 : ZMod (p ^ k)), (-1 : ZMod (p ^ k)))) w := by
        intro w
        have h01 : (1 : Fin 2) ≠ 0 := by decide
        have heq : (abModHom p k).comp σEnd =
            FreeGroup.lift fun i : Fin 2 =>
              if i = 0 then Multiplicative.ofAdd ((0 : ZMod (p ^ k)), (1 : ZMod (p ^ k)))
              else Multiplicative.ofAdd ((-1 : ZMod (p ^ k)), (-1 : ZMod (p ^ k))) := by
          apply FreeGroup.ext_hom; intro i; fin_cases i
          · simp [abModHom, σEnd, y₀, h01]
          · simp [abModHom, σEnd, x₀, y₀, h01, ← ofAdd_add, ← ofAdd_neg]
        exact DFunLike.congr_fun heq w
      have hσ_g : abModHom p k (σEnd (gEnd (lcsClass p (comapNormalPIndex p (hEnd.comp σEnd) N)) x₀)) =
          abModHom p k (σEnd x₀) := by
        have h1 : ∀ m, abModHom p k (σEnd (uWord m)) = abModHom p k (σEnd x₀) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
              simp only [uWord, map_mul, map_inv, ih]
              have h01 : (1 : Fin 2) ≠ 0 := by decide
              simp [hcomm, x₀, y₀, h01, ← ofAdd_add, ← ofAdd_neg]
        simpa [gEnd, x₀] using h1 _
      rw [hσ_g]
      have hσx : σEnd x₀ = y₀ := by simp [σEnd, x₀]
      rw [hσx, inv_mul_cancel]
    rw [hσ_eq]
    rw [QuotientGroup.eq, hN, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_pow, map_pow]
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    have hne : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
    simp only [abModHom, x₀, y₀, FreeGroup.lift_apply_of, ↓reduceIte, h01, ZMod.val_zero, pow_zero,
      one_mul]
    rw [← ofAdd_nsmul, ← ofAdd_neg, ← ofAdd_add]
    simp only [Prod.smul_mk, smul_zero, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
      Prod.neg_mk, neg_zero, Prod.mk_add_mk, add_zero, neg_add_cancel]
    rfl
  · have hab_h : (abModHom p k).comp hEnd = abModHom p k := by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · have h01 : (1 : Fin 2) ≠ 0 := by decide
        simp [abModHom, hEnd, x₀, y₀, commXY, h01, ← ofAdd_add, ← ofAdd_neg]
      · simp [abModHom, hEnd, y₀]
    have hcomap_h : ∀ w : F2,
        (QuotientGroup.mk (hEnd w) : F2 ⧸ N.toSubgroup) = QuotientGroup.mk w := by
      intro w
      rw [QuotientGroup.eq, hN, MonoidHom.mem_ker, map_mul, map_inv]
      have := DFunLike.congr_fun hab_h w
      simp only [MonoidHom.comp_apply] at this
      rw [this, inv_mul_cancel]
    have h_αy : ((αAut p).toMulAut (canonMap p y₀)).1 N =
        QuotientGroup.mk (hEnd (σEnd (gEnd (lcsClass p (comapNormalPIndex p (hEnd.comp σEnd) N)) y₀))) := by
      change (liftEnd p hEnd (liftEnd p σEnd (hInv p (canonMap p y₀)))).1 N = _
      rw [← liftEnd_comp]
      change QuotientGroup.map _ _ _ _ ((hInv p (canonMap p y₀)).1 (comapNormalPIndex p (hEnd.comp σEnd) N)) = _
      rfl
    rw [show FreeGroup.of (1 : Fin 2) = y₀ from rfl, h_αy, hcomap_h]
    have hgy : gEnd (lcsClass p (comapNormalPIndex p (hEnd.comp σEnd) N)) y₀ = y₀ := by
      have h01 : (1 : Fin 2) ≠ 0 := by decide
      simp [gEnd, y₀, h01]
    rw [hgy]
    have hσy : σEnd y₀ = y₀⁻¹ * x₀⁻¹ := by
      have h01 : (1 : Fin 2) ≠ 0 := by decide
      simp [σEnd, y₀, h01]
    rw [hσy]
    rw [QuotientGroup.eq, hN, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv, map_inv,
      map_mul, map_pow, map_pow]
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    have hne : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
    simp only [abModHom, x₀, y₀, FreeGroup.lift_apply_of, ↓reduceIte, h01]
    rw [← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_neg, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add,
      ← ofAdd_neg, ← ofAdd_add]
    simp only [Prod.smul_mk, smul_zero, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
      Prod.neg_mk, neg_zero, Prod.mk_add_mk, add_zero, zero_add, neg_neg, add_neg_cancel]
    rfl

/-! ### Part 2: Nielsen's Theorem for `F2` -/

private def CommConj (u v : F2) : Prop :=
  ∃ w : F2, u * v * u⁻¹ * v⁻¹ = w * commXY * w⁻¹ ∨ u * v * u⁻¹ * v⁻¹ = w * commXY⁻¹ * w⁻¹

private lemma commConj_swap {u v : F2} (h : CommConj u v) : CommConj v u := by
  rcases h with ⟨w, h1 | h2⟩
  · refine ⟨w, Or.inr ?_⟩
    have : v * u * v⁻¹ * u⁻¹ = (u * v * u⁻¹ * v⁻¹)⁻¹ := by group
    rw [this, h1]; group
  · refine ⟨w, Or.inl ?_⟩
    have : v * u * v⁻¹ * u⁻¹ = (u * v * u⁻¹ * v⁻¹)⁻¹ := by group
    rw [this, h2]; group

private lemma commConj_inv_left {u v : F2} (h : CommConj u v) : CommConj u⁻¹ v := by
  rcases h with ⟨w, h1 | h2⟩
  · refine ⟨u⁻¹ * w, Or.inr ?_⟩
    have : u⁻¹ * v * u⁻¹⁻¹ * v⁻¹ = u⁻¹ * (u * v * u⁻¹ * v⁻¹)⁻¹ * u := by group
    rw [this, h1]; group
  · refine ⟨u⁻¹ * w, Or.inl ?_⟩
    have : u⁻¹ * v * u⁻¹⁻¹ * v⁻¹ = u⁻¹ * (u * v * u⁻¹ * v⁻¹)⁻¹ * u := by group
    rw [this, h2]; group

private lemma commConj_inv_right {u v : F2} (h : CommConj u v) : CommConj u v⁻¹ :=
  commConj_swap (commConj_inv_left (commConj_swap h))

private lemma commConj_mul_right {u v : F2} (h : CommConj u v) : CommConj (u * v) v := by
  have heq : (u * v) * v * (u * v)⁻¹ * v⁻¹ = u * v * u⁻¹ * v⁻¹ := by group
  simpa [CommConj, heq] using h

private lemma commConj_mul_left {u v : F2} (h : CommConj u v) : CommConj (v * u) v := by
  rcases h with ⟨w, h1 | h2⟩
  · refine ⟨v * w, Or.inl ?_⟩
    have : (v * u) * v * (v * u)⁻¹ * v⁻¹ = v * (u * v * u⁻¹ * v⁻¹) * v⁻¹ := by group
    rw [this, h1]; group
  · refine ⟨v * w, Or.inr ?_⟩
    have : (v * u) * v * (v * u)⁻¹ * v⁻¹ = v * (u * v * u⁻¹ * v⁻¹) * v⁻¹ := by group
    rw [this, h2]; group

private lemma commConj_base : ∀ (i j : Fin 2) (b₁ b₂ : Bool), i ≠ j →
    CommConj (FreeGroup.mk [(i, b₁)]) (FreeGroup.mk [(j, b₂)]) := by
  intro i j b₁ b₂ hij
  have hxy : CommConj x₀ y₀ := ⟨1, Or.inl (by simp [commXY])⟩
  have hmk : ∀ (k : Fin 2) (b : Bool),
      FreeGroup.mk [(k, b)] = if b then FreeGroup.of k else (FreeGroup.of k)⁻¹ := by
    intro k b; cases b <;> rfl
  rw [hmk, hmk]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · cases b₁ <;> cases b₂
    · exact commConj_inv_right (commConj_inv_left hxy)
    · exact commConj_inv_left hxy
    · exact commConj_inv_right hxy
    · exact hxy
  · cases b₁ <;> cases b₂
    · exact commConj_swap (commConj_inv_right (commConj_inv_left hxy))
    · exact commConj_swap (commConj_inv_right hxy)
    · exact commConj_swap (commConj_inv_left hxy)
    · exact commConj_swap hxy
  · exact (hij rfl).elim

private def wLen (w : F2) : ℕ := w.toWord.length

private lemma toWord_inv (w : F2) : w⁻¹.toWord = FreeGroup.invRev w.toWord :=
  FreeGroup.toWord_inv w

private lemma isReduced_invRev {L : List (Fin 2 × Bool)} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (FreeGroup.invRev L) := by
  have heq : (FreeGroup.mk L)⁻¹.toWord = FreeGroup.invRev L := by
    rw [FreeGroup.toWord_inv, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp h]
  rw [← heq]
  exact FreeGroup.isReduced_toWord

private lemma wLen_inv (w : F2) : wLen w⁻¹ = wLen w := by
  simp only [wLen, toWord_inv, FreeGroup.invRev, List.length_map, List.length_reverse]

private lemma wLen_eq_zero_iff (w : F2) : wLen w = 0 ↔ w = 1 := by
  simp [wLen, FreeGroup.toWord_eq_nil_iff]

private lemma invRev_invol (L : List (Fin 2 × Bool)) :
    FreeGroup.invRev (FreeGroup.invRev L) = L := by
  simp [FreeGroup.invRev, List.map_reverse, List.map_map, Function.comp_def]

private lemma invRev_append (L₁ L₂ : List (Fin 2 × Bool)) :
    FreeGroup.invRev (L₁ ++ L₂) = FreeGroup.invRev L₂ ++ FreeGroup.invRev L₁ := by
  simp [FreeGroup.invRev, List.reverse_append]

private lemma invRev_length (L : List (Fin 2 × Bool)) :
    (FreeGroup.invRev L).length = L.length := by
  simp [FreeGroup.invRev]

private lemma invRev_drop (L : List (Fin 2 × Bool)) (k : ℕ) :
    FreeGroup.invRev (L.drop k) = (FreeGroup.invRev L).take (L.length - k) := by
  simp [FreeGroup.invRev, List.reverse_drop]

private lemma isChain_of_append_left {α : Type*} {R : α → α → Prop} {L₁ L₂ : List α}
    (h : List.IsChain R (L₁ ++ L₂)) : List.IsChain R L₁ := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  have h1 := h i (by simp; omega)
  simpa [List.getElem_append_left (show i < L₁.length by omega),
    List.getElem_append_left (show i + 1 < L₁.length by omega)] using h1

private lemma reduced_append_cancel {L₁ L₂ : List (Fin 2 × Bool)}
    (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂) :
    ∃ (A C B : List (Fin 2 × Bool)),
      L₁ = A ++ C ∧ L₂ = FreeGroup.invRev C ++ B ∧
      FreeGroup.IsReduced (A ++ B) ∧
      (FreeGroup.mk L₁ * FreeGroup.mk L₂).toWord = A ++ B := by
  induction hn : L₁.length + L₂.length using Nat.strong_induction_on generalizing L₁ L₂ with
  | h n ih =>
    by_cases hred : FreeGroup.IsReduced (L₁ ++ L₂)
    · refine ⟨L₁, [], L₂, by simp, by simp [FreeGroup.invRev], hred, ?_⟩
      rw [FreeGroup.mul_mk, FreeGroup.toWord_mk]
      exact FreeGroup.isReduced_iff_reduce_eq.mp hred
    · -- L₁ and L₂ must be nonempty and their boundary letters are inverses
      cases hL1 : L₁.reverse with
      | nil =>
          have : L₁ = [] := List.reverse_eq_nil_iff.mp hL1
          subst this; simp at hred; exact (hred h₂).elim
      | cons a rA =>
          cases hL2 : L₂ with
          | nil =>
              subst hL2; simp at hred; exact (hred h₁).elim
          | cons b B' =>
              have hL1_eq : L₁ = rA.reverse ++ [a] := by
                have := congrArg List.reverse hL1
                simpa using this
              have hab : a.1 = b.1 ∧ a.2 = !b.2 := by
                by_contra hne
                apply hred
                rw [FreeGroup.IsReduced] at h₁ h₂ ⊢
                rw [hL1_eq] at h₁ ⊢
                rw [hL2] at h₂ ⊢
                exact List.IsChain.append h₁ h₂ (fun x hx y hy => by
                  have hx' : x = a := by
                    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
                    simpa using hx.symm
                  have hy' : y = b := by simpa using hy.symm
                  subst hx' hy'
                  intro h1
                  cases hx2 : x.2 <;> cases hy2 : y.2
                  · rfl
                  · exfalso; exact hne ⟨h1, by simp [hx2, hy2]⟩
                  · exfalso; exact hne ⟨h1, by simp [hx2, hy2]⟩
                  · rfl)
              have hL1_sub : FreeGroup.IsReduced rA.reverse := by
                rw [hL1_eq] at h₁; exact isChain_of_append_left h₁
              have hL2_sub : FreeGroup.IsReduced B' := by
                rw [hL2] at h₂; exact h₂.tail
              have hlt : rA.reverse.length + B'.length < n := by
                rw [← hn, hL1_eq, hL2]; simp; omega
              rcases ih _ hlt hL1_sub hL2_sub rfl with ⟨A, C, B, hA, hB, hAB, hprod⟩
              refine ⟨A, C ++ [a], B, ?_, ?_, hAB, ?_⟩
              · rw [hL1_eq, hA, List.append_assoc]
              · rw [invRev_append, List.append_assoc, ← hB]
                congr 1
                have hb : (a.1, !a.2) = b := by
                  cases a; cases b; simp only [Prod.mk.injEq] at hab ⊢
                  rcases hab with ⟨rfl, h2⟩
                  exact ⟨rfl, by cases h2; simp⟩
                simp [hb.symm]
              · rw [← hprod]
                congr 1
                rw [hL1_eq, FreeGroup.mul_mk]
                have hcancel : FreeGroup.mk ([a] ++ [b]) = 1 := by
                  have hb : b = (a.1, !a.2) := by
                    cases a; cases b; simp only [Prod.mk.injEq] at hab ⊢
                    rcases hab with ⟨rfl, h2⟩
                    exact ⟨rfl, by cases h2; simp⟩
                  rw [hb]
                  cases a with | mk i s =>
                  cases s
                  · exact inv_mul_cancel (FreeGroup.of i)
                  · exact mul_inv_cancel (FreeGroup.of i)
                calc FreeGroup.mk ((rA.reverse ++ [a]) ++ (b :: B'))
                    = FreeGroup.mk rA.reverse * FreeGroup.mk ([a] ++ [b]) * FreeGroup.mk B' := by
                        rw [FreeGroup.mul_mk, FreeGroup.mul_mk]; simp [List.append_assoc]
                  _ = FreeGroup.mk (rA.reverse ++ B') := by
                        rw [hcancel, mul_one, FreeGroup.mul_mk]

private lemma wLen_mul_self_gt {a : F2} (ha : a ≠ 1) : wLen a < wLen (a * a) := by
  rcases reduced_append_cancel (L₁ := a.toWord) (L₂ := a.toWord)
      FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord with
    ⟨A, C, B, h1, h2, _, hprod⟩
  rw [FreeGroup.mk_toWord] at hprod
  have hlen1 : a.toWord.length = A.length + C.length := by rw [h1, List.length_append]
  have hlen2 : a.toWord.length = C.length + B.length := by
    rw [h2, List.length_append, invRev_length]
  have hprod_len : wLen (a * a) = A.length + B.length := by
    simp [wLen, hprod]
  have hAC : 2 * C.length < a.toWord.length := by
    by_contra hge
    have hle : A.length ≤ C.length := by omega
    -- If C.length ≥ A.length, then A is an initial segment of invRev C
    -- Actually, a.toWord = A ++ C = invRev C ++ B. Since |A| ≤ |C|, the middle of a.toWord
    -- has two adjacent inverse letters!
    have hpos : 0 < a.toWord.length := by
      have := (wLen_eq_zero_iff a).not.mpr ha
      simp only [wLen] at this; omega
    have hmid : a.toWord.length / 2 < C.length ∨
        (a.toWord.length % 2 = 0 ∧ a.toWord.length / 2 = C.length) := by omega
    have hget : ∀ k (hk : k < C.length),
        a.toWord[a.toWord.length - 1 - k]'(by omega) =
          ((a.toWord[k]'(by omega)).1, !(a.toWord[k]'(by omega)).2) := by
      intro k hk
      have hL1 : a.toWord[a.toWord.length - 1 - k]'(by omega) =
          C[C.length - 1 - k]'(by omega) := by
        have := congrArg (fun L => L[a.toWord.length - 1 - k]?) h1
        simp only [List.getElem?_eq_getElem (show a.toWord.length - 1 - k < a.toWord.length by omega)] at this
        rw [List.getElem?_append_right (by omega),
          List.getElem?_eq_getElem (by omega)] at this
        have hidx : a.toWord.length - 1 - k - A.length = C.length - 1 - k := by omega
        simpa [hidx] using this
      have hL2 : a.toWord[k]'(by omega) =
          ((C[C.length - 1 - k]'(by omega)).1, !(C[C.length - 1 - k]'(by omega)).2) := by
        have := congrArg (fun L => L[k]?) h2
        simp only [List.getElem?_eq_getElem (show k < a.toWord.length by omega)] at this
        rw [List.getElem?_append_left (by rw [invRev_length]; exact hk)] at this
        rw [FreeGroup.invRev, List.getElem?_reverse (by simp; omega), List.length_map,
          List.getElem?_map,
          List.getElem?_eq_getElem (show C.length - 1 - k < C.length by omega)] at this
        simpa using this
      rw [hL1, hL2]
      cases C[C.length - 1 - k]'(by omega) with | mk i s =>
      simp
    rcases hmid with hlt | ⟨heven, heq⟩
    · -- k = a.toWord.length / 2 < C.length: if odd, mid = inv mid (impossible); if even, adj inverse!
      by_cases hodd : a.toWord.length % 2 = 1
      · have hk := hget (a.toWord.length / 2) hlt
        have hidx : a.toWord.length - 1 - a.toWord.length / 2 = a.toWord.length / 2 := by omega
        simp only [hidx] at hk
        cases hval : a.toWord[a.toWord.length / 2]'(by omega) with | mk i s =>
        rw [hval] at hk
        cases s <;> simp at hk
      · have h2k : a.toWord.length / 2 - 1 < C.length := by omega
        have hk := hget (a.toWord.length / 2 - 1) h2k
        have hidx : a.toWord.length - 1 - (a.toWord.length / 2 - 1) = a.toWord.length / 2 := by omega
        simp only [hidx] at hk
        have hred := FreeGroup.isReduced_toWord (x := a)
        rw [FreeGroup.IsReduced, List.isChain_iff_getElem] at hred
        have hchain := hred (a.toWord.length / 2 - 1) (by omega)
        have hidx2 : a.toWord.length / 2 - 1 + 1 = a.toWord.length / 2 := by omega
        simp only [hidx2, hk] at hchain
        have hcontr := hchain trivial; cases (a.toWord[a.toWord.length / 2 - 1]'(by omega)).2 <;> simp at hcontr
    · have h2k : a.toWord.length / 2 - 1 < C.length := by omega
      have hk := hget (a.toWord.length / 2 - 1) h2k
      have hidx : a.toWord.length - 1 - (a.toWord.length / 2 - 1) = a.toWord.length / 2 := by omega
      simp only [hidx] at hk
      have hred := FreeGroup.isReduced_toWord (x := a)
      rw [FreeGroup.IsReduced, List.isChain_iff_getElem] at hred
      have hchain := hred (a.toWord.length / 2 - 1) (by omega)
      have hidx2 : a.toWord.length / 2 - 1 + 1 = a.toWord.length / 2 := by omega
      simp only [hidx2, hk] at hchain
      have hcontr := hchain trivial; cases (a.toWord[a.toWord.length / 2 - 1]'(by omega)).2 <;> simp at hcontr
  change a.toWord.length < wLen (a * a)
  omega

private def lexDigit (x : Fin 2 × Bool) : ℕ :=
  1 + 2 * x.1.val + if x.2 then 1 else 0

private lemma lexDigit_bounds (x : Fin 2 × Bool) : 1 ≤ lexDigit x ∧ lexDigit x ≤ 4 := by
  rcases x with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [lexDigit]

private lemma lexDigit_inj {x y : Fin 2 × Bool} (h : lexDigit x = lexDigit y) : x = y := by
  rcases x with ⟨i, b⟩; rcases y with ⟨j, c⟩
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> simp [lexDigit] at h ⊢

private def lexRank : ℕ → List (Fin 2 × Bool) → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | m + 1, x :: xs => lexDigit x * 5 ^ m + lexRank m xs

private lemma lexRank_lt_pow : ∀ (m : ℕ) (L : List (Fin 2 × Bool)), lexRank m L < 5 ^ m
  | 0, _ => by simp [lexRank]
  | m + 1, [] => by simp [lexRank]
  | m + 1, x :: xs => by
      simp only [lexRank]
      have h1 := (lexDigit_bounds x).2
      have h2 := lexRank_lt_pow m xs
      have h5 : 5 ^ (m + 1) = 5 * 5 ^ m := by ring
      nlinarith

private lemma lexRank_init_lt :
    ∀ {k N : ℕ} {A B R₁ R₂ : List (Fin 2 × Bool)},
      A.length = k → B.length = k → k ≤ N →
      lexRank k A < lexRank k B →
      lexRank N (A ++ R₁) < lexRank N (B ++ R₂)
  | 0, N, [], [], R₁, R₂, _, _, _, hlt => by simp [lexRank] at hlt
  | k + 1, N, a :: A, b :: B, R₁, R₂, hA, hB, hle, hlt => by
      cases N with
      | zero => omega
      | succ M =>
          simp only [List.cons_append, lexRank] at hlt ⊢
          have ha := lexRank_lt_pow k A
          have hb := lexRank_lt_pow k B
          have hAR := lexRank_lt_pow M (A ++ R₁)
          have hBR := lexRank_lt_pow M (B ++ R₂)
          by_cases hab : lexDigit a = lexDigit b
          · rw [hab] at hlt ⊢
            have hlt' : lexRank k A < lexRank k B := by omega
            have ih := lexRank_init_lt (R₁ := R₁) (R₂ := R₂) (by simpa using hA) (by simpa using hB) (Nat.succ_le_succ_iff.mp hle) hlt'
            omega
          · have hlt_d : lexDigit a < lexDigit b := by
              by_contra hge
              have hgt : lexDigit b < lexDigit a := by omega
              have : lexDigit b * 5 ^ k + lexRank k B < lexDigit a * 5 ^ k := by nlinarith
              omega
            have hpow : 5 ^ M > 0 := by positivity
            nlinarith

private lemma lexRank_inj_of_length_eq :
    ∀ {k : ℕ} {A B : List (Fin 2 × Bool)},
      A.length = k → B.length = k → lexRank k A = lexRank k B → A = B
  | 0, [], [], _, _, _ => rfl
  | k + 1, a :: A, b :: B, hA, hB, heq => by
      simp only [lexRank] at heq
      have ha := lexRank_lt_pow k A
      have hb := lexRank_lt_pow k B
      have hd : lexDigit a = lexDigit b := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · nlinarith
        · nlinarith
      have hrest : lexRank k A = lexRank k B := by rw [hd] at heq; omega
      have heq_ab : a = b := lexDigit_inj hd
      have heq_AB : A = B := lexRank_inj_of_length_eq (by simpa using hA) (by simpa using hB) hrest
      rw [heq_ab, heq_AB]

private def leftHalf (w : F2) : List (Fin 2 × Bool) :=
  w.toWord.take (w.toWord.length / 2)

private lemma leftHalf_ne_leftHalf_inv {w : F2} (hw : w ≠ 1) (heven : wLen w % 2 = 0) :
    leftHalf w ≠ leftHalf w⁻¹ := by
  intro heq
  have hlen : 0 < w.toWord.length := by
    have := (wLen_eq_zero_iff w).not.mpr hw; simp only [wLen] at this; omega
  have h2 : w.toWord.length = 2 * (w.toWord.length / 2) := by
    simp only [wLen] at heven; omega
  have hinv : leftHalf w⁻¹ = FreeGroup.invRev (w.toWord.drop (w.toWord.length / 2)) := by
    simp only [leftHalf, toWord_inv, invRev_length]
    rw [invRev_drop]
    have hsub : w.toWord.length - w.toWord.length / 2 = w.toWord.length / 2 := by omega
    rw [hsub]
  rw [hinv] at heq
  have hdrop : w.toWord.drop (w.toWord.length / 2) = FreeGroup.invRev (leftHalf w) := by
    rw [heq, invRev_invol]
  have hred := FreeGroup.isReduced_toWord (x := w)
  rw [FreeGroup.IsReduced, List.isChain_iff_getElem] at hred
  have hk : w.toWord.length / 2 - 1 + 1 < w.toWord.length := by omega
  have hchain := hred (w.toWord.length / 2 - 1) hk
  have hidx1 : w.toWord[w.toWord.length / 2 - 1]'(by omega) =
      (leftHalf w)[w.toWord.length / 2 - 1]'(by simp [leftHalf]; omega) := by
    simp [leftHalf]
  have hidx2 : w.toWord[w.toWord.length / 2 - 1 + 1]'(by omega) =
      (w.toWord.drop (w.toWord.length / 2))[0]'(by simp; omega) := by
    simp only [List.getElem_drop]
    congr 1; omega
  have hval2 : w.toWord[w.toWord.length / 2 - 1 + 1]'(by omega) =
      (((leftHalf w)[w.toWord.length / 2 - 1]'(by simp [leftHalf]; omega)).1,
       !((leftHalf w)[w.toWord.length / 2 - 1]'(by simp [leftHalf]; omega)).2) := by
    rw [hidx2]
    have hget0 : (w.toWord.drop (w.toWord.length / 2))[0]'(by simp; omega) =
        (FreeGroup.invRev (leftHalf w))[0]'(by rw [invRev_length]; simp [leftHalf]; omega) := by
      have := congrArg (fun L => L[0]?) hdrop
      rw [List.getElem?_eq_getElem (by simp; omega),
        List.getElem?_eq_getElem (by rw [invRev_length]; simp [leftHalf]; omega)] at this
      exact Option.some.inj this
    rw [hget0]
    simp only [FreeGroup.invRev, List.getElem_map, List.getElem_reverse]
    have hlen_lh : (leftHalf w).length = w.toWord.length / 2 := by simp [leftHalf]; omega
    simp [hlen_lh]
  rw [hidx1, hval2] at hchain
  have hcontr := hchain rfl
  cases ((leftHalf w)[w.toWord.length / 2 - 1]'(by simp [leftHalf]; omega)).2 <;> simp at hcontr

private lemma nielsen_word_length {u v : F2}
    (hu : u ≠ 1) (hv : v ≠ 1)
    (hpair : ∀ a b : F2, a ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) → b ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) →
      a ≠ b⁻¹ → max (wLen a) (wLen b) ≤ wLen (a * b))
    (hmid : ∀ a b c : F2,
      a ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) → b ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) →
      c ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) → a ≠ b⁻¹ → b ≠ c⁻¹ →
      ∀ (A₁ C₁ B₁ A₂ C₂ B₂ : List (Fin 2 × Bool)),
        a.toWord = A₁ ++ C₁ → b.toWord = FreeGroup.invRev C₁ ++ B₁ →
        FreeGroup.IsReduced (A₁ ++ B₁) →
        b.toWord = A₂ ++ C₂ → c.toWord = FreeGroup.invRev C₂ ++ B₂ →
        FreeGroup.IsReduced (A₂ ++ B₂) →
        C₁.length + C₂.length < b.toWord.length) :
    ∀ L : List F2, L ≠ [] → (∀ a ∈ L, a ∈ ({u, u⁻¹, v, v⁻¹} : Set F2)) →
      List.IsChain (fun a b => a ≠ b⁻¹) L →
      ∀ a ∈ L, wLen a ≤ wLen L.prod := by
  -- Prove stronger inductive statement tracking the surviving suffix of the last letter!
  suffices hstrong : ∀ (L : List F2) (hne : L ≠ []),
      (∀ a ∈ L, a ∈ ({u, u⁻¹, v, v⁻¹} : Set F2)) →
      List.IsChain (fun a b => a ≠ b⁻¹) L →
      ∃ (P S : List (Fin 2 × Bool)) (last : F2),
        L.getLast hne = last ∧
        L.prod.toWord = P ++ S ∧
        ∃ (C_last : List (Fin 2 × Bool)),
          last.toWord = FreeGroup.invRev C_last ++ S ∧
          2 * C_last.length ≤ last.toWord.length ∧
          (∀ next ∈ ({u, u⁻¹, v, v⁻¹} : Set F2), last ≠ next⁻¹ →
            ∀ (A₂ C₂ B₂ : List (Fin 2 × Bool)),
              last.toWord = A₂ ++ C₂ → next.toWord = FreeGroup.invRev C₂ ++ B₂ →
              FreeGroup.IsReduced (A₂ ++ B₂) →
              C_last.length + C₂.length < last.toWord.length) ∧
          (∀ a ∈ L, wLen a ≤ (P ++ S).length) by
    intro L hne hmem hch a ha
    rcases hstrong L hne hmem hch with ⟨P, S, _, _, hprod, _, _, _, _, hle⟩
    simp only [wLen, hprod]; exact hle a ha
  intro L
  induction L using List.reverseRecOn with
  | nil => intro hne; exact (hne rfl).elim
  | append_singleton L' b ih =>
      intro _ hmem hch
      by_cases hL' : L' = []
      · subst hL'
        have hb_mem : b ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) := hmem b (by simp)
        have hb_ne1 : b ≠ 1 := by
          rcases hb_mem with rfl | rfl | rfl | rfl <;> simp [hu, hv]
        have hb_pos : 0 < b.toWord.length := by
          have := (wLen_eq_zero_iff b).not.mpr hb_ne1; simp only [wLen] at this; omega
        refine ⟨[], b.toWord, b, by simp, by simp, [], by simp [FreeGroup.invRev], by simp, ?_, ?_⟩
        · intro next hnext hne A₂ C₂ B₂ h1 h2 hred
          have hpair_bn := hpair b next hb_mem hnext hne
          have hprod_bn : (b * next).toWord = A₂ ++ B₂ := by
            have : b * next = FreeGroup.mk (A₂ ++ B₂) := by
              calc b * next = FreeGroup.mk b.toWord * FreeGroup.mk next.toWord := by
                    rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord]
                _ = FreeGroup.mk (A₂ ++ C₂) * FreeGroup.mk (FreeGroup.invRev C₂ ++ B₂) := by
                    rw [h1, h2]
                _ = FreeGroup.mk A₂ * (FreeGroup.mk C₂ * FreeGroup.mk (FreeGroup.invRev C₂)) *
                    FreeGroup.mk B₂ := by
                    simp only [FreeGroup.mul_mk, List.append_assoc]
                _ = FreeGroup.mk (A₂ ++ B₂) := by
                    rw [← FreeGroup.inv_mk, mul_inv_cancel, mul_one, FreeGroup.mul_mk]
            rw [this, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hred]
          have hlen_b : b.toWord.length = A₂.length + C₂.length := by rw [h1, List.length_append]
          have hlen_n : next.toWord.length = C₂.length + B₂.length := by
            rw [h2, List.length_append, invRev_length]
          have hlen_prod : wLen (b * next) = A₂.length + B₂.length := by simp [wLen, hprod_bn]
          have hC2 : 2 * C₂.length ≤ b.toWord.length := by
            simp only [wLen, hprod_bn, List.length_append, max_le_iff] at hpair_bn
            omega
          have hne_eq : C₂.length < b.toWord.length := by omega
          simpa using hne_eq
        · intro a ha; simp at ha; subst ha; simp [wLen]
      · have hmem' : ∀ a ∈ L', a ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) :=
          fun a ha => hmem a (List.mem_append_left _ ha)
        have hch' : List.IsChain (fun a b => a ≠ b⁻¹) L' :=
          isChain_of_append_left hch
        rcases ih hL' hmem' hch' with ⟨P, S, a, hlast, hprod, C_a, ha_eq, hCa_le, ha_next, hle'⟩
        have hb_mem : b ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) := hmem b (by simp)
        have ha_mem : a ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) := by
          rw [← hlast]; exact hmem' _ (List.getLast_mem hL')
        have hab_ne : a ≠ b⁻¹ := by
          have hdrop : L' = L'.dropLast ++ [a] := by
            rw [← hlast]; exact (List.dropLast_append_getLast hL').symm
          rw [hdrop, List.append_assoc] at hch
          have hsuf := hch.suffix (List.suffix_append _ _)
          simpa using hsuf
        rcases reduced_append_cancel (L₁ := a.toWord) (L₂ := b.toWord)
            FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord with
          ⟨A₂, C₂, B₂, ha2, hb2, hred2, hprod2⟩
        rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord] at hprod2
        have hstrict := ha_next b hb_mem hab_ne A₂ C₂ B₂ ha2 hb2 hred2
        -- Since C_a.length + C₂.length < a.toWord.length, S = mid ++ C₂ with mid nonempty!
        have hlen_a1 : a.toWord.length = C_a.length + S.length := by
          rw [ha_eq, List.length_append, invRev_length]
        have hlen_a2 : a.toWord.length = A₂.length + C₂.length := by
          rw [ha2, List.length_append]
        have hS_gt : C₂.length < S.length := by omega
        set mid := S.take (S.length - C₂.length)
        have hS_eq : S = mid ++ C₂ := by
          have h1 : S = mid ++ S.drop (S.length - C₂.length) := (List.take_append_drop _ _).symm
          have h2 : S.drop (S.length - C₂.length) = C₂ := by
            have := congrArg (fun L => L.drop A₂.length) (ha_eq.symm.trans ha2)
            have hca_le : (FreeGroup.invRev C_a).length ≤ A₂.length := by
              rw [invRev_length]; omega
            rw [List.drop_append, List.drop_append, List.drop_eq_nil_of_le hca_le, List.drop_eq_nil_of_le (le_refl A₂.length), Nat.sub_self, List.drop_zero, List.nil_append, List.nil_append] at this
            have hsub : A₂.length - C_a.length = S.length - C₂.length := by omega
            rw [invRev_length, hsub] at this
            exact this
          rw [← h2]; exact h1
        have hmid_ne : mid ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp [mid] at this; omega
        have hred_full : FreeGroup.IsReduced ((P ++ mid) ++ B₂) := by
          have hPS : FreeGroup.IsReduced (P ++ S) := by
            rw [← hprod]; exact FreeGroup.isReduced_toWord
          rw [hS_eq, ← List.append_assoc] at hPS
          have hPmid : FreeGroup.IsReduced (P ++ mid) := isChain_of_append_left hPS
          have hmidB : FreeGroup.IsReduced (mid ++ B₂) := by
            have hA2_eq : A₂ = FreeGroup.invRev C_a ++ mid := by
              have htot := ha_eq.symm.trans ha2
              rw [hS_eq, ← List.append_assoc] at htot
              exact (List.append_inj_left' htot rfl).symm
            rw [hA2_eq, List.append_assoc] at hred2
            exact hred2.suffix (List.suffix_append _ _)
          rw [FreeGroup.IsReduced] at hPmid hmidB ⊢
          have hB2_red : FreeGroup.IsReduced B₂ := hmidB.suffix (List.suffix_append _ _)
          exact List.IsChain.append hPmid hB2_red fun x hx y hy => by
            have hx' : mid.getLast? = some x := by
              rwa [List.getLast?_append_of_ne_nil _ hmid_ne] at hx
            cases hmid_rev : mid.reverse with
            | nil => exact (hmid_ne (List.reverse_eq_nil_iff.mp hmid_rev)).elim
            | cons m0 r0 =>
                have hmid_eq : mid = r0.reverse ++ [m0] := by
                  have := congrArg List.reverse hmid_rev; simpa using this
                cases hB2_eq : B₂ with
                | nil => simp [hB2_eq] at hy
                | cons b0 restB =>
                    have hxm : x = m0 := by
                      rw [hmid_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx'
                      simpa using hx'.symm
                    have hyb : y = b0 := by simpa [hB2_eq] using hy.symm
                    subst hxm hyb
                    rw [hmid_eq, hB2_eq, List.append_assoc] at hmidB
                    have hpair_red := hmidB.suffix (List.suffix_append _ _)
                    exact (List.isChain_cons_cons.mp hpair_red).1
        have hprod_new : (L' ++ [b]).prod.toWord = (P ++ mid) ++ B₂ := by
          have hmul : (L' ++ [b]).prod = FreeGroup.mk ((P ++ mid) ++ B₂) := by
            rw [List.prod_append, List.prod_singleton]
            calc L'.prod * b = FreeGroup.mk L'.prod.toWord * FreeGroup.mk b.toWord := by
                  rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord]
              _ = FreeGroup.mk (P ++ mid ++ C₂) * FreeGroup.mk (FreeGroup.invRev C₂ ++ B₂) := by
                  rw [hprod, hS_eq, ← List.append_assoc, hb2]
              _ = FreeGroup.mk (P ++ mid) *
                    (FreeGroup.mk C₂ * FreeGroup.mk (FreeGroup.invRev C₂)) * FreeGroup.mk B₂ := by
                  simp only [FreeGroup.mul_mk, List.append_assoc]
              _ = FreeGroup.mk ((P ++ mid) ++ B₂) := by
                  rw [← FreeGroup.inv_mk, mul_inv_cancel, mul_one, FreeGroup.mul_mk]
          rw [hmul, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hred_full]
        have hpair_ab := hpair a b ha_mem hb_mem hab_ne
        have hlen_b : b.toWord.length = C₂.length + B₂.length := by
          rw [hb2, List.length_append, invRev_length]
        have hlen_ab : wLen (a * b) = A₂.length + B₂.length := by simp [wLen, hprod2]
        have hC2_le_b : 2 * C₂.length ≤ b.toWord.length := by
          simp only [wLen, hprod2, List.length_append, max_le_iff] at hpair_ab
          omega
        refine ⟨P ++ mid, B₂, b, by simp, hprod_new, C₂, hb2, hC2_le_b, ?_, ?_⟩
        · intro next hnext hne A₃ C₃ B₃ h1 h2 hred3
          exact hmid a b next ha_mem hb_mem hnext hab_ne hne A₂ C₂ B₂ A₃ C₃ B₃
            ha2 hb2 hred2 h1 h2 hred3
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx' | rfl
          · have h1 := hle' x hx'
            have hmid_len : mid.length = S.length - C₂.length := by
              simp only [mid, List.length_take]; omega
            simp only [List.length_append] at h1 ⊢
            omega
          · have hmid_len : mid.length = S.length - C₂.length := by
              simp only [mid, List.length_take]; omega
            have ha_le_PS : wLen a ≤ (P ++ S).length := by
              rw [← hlast]; exact hle' _ (List.getLast_mem hL')
            simp only [wLen, List.length_append] at ha_le_PS ⊢
            simp only [wLen, hprod2, List.length_append, max_le_iff] at hpair_ab
            omega

private lemma f2_not_abelian : x₀ * y₀ ≠ y₀ * x₀ := by
  intro heq
  have h1 : (x₀ * y₀).toWord = [(0, true), (1, true)] := by
    have hred : FreeGroup.IsReduced [((0 : Fin 2), true), (1, true)] := by
      simp [FreeGroup.IsReduced]
    have hmk : x₀ * y₀ = FreeGroup.mk [(0, true), (1, true)] := rfl
    rw [hmk, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hred]
  have h2 : (y₀ * x₀).toWord = [(1, true), (0, true)] := by
    have hred : FreeGroup.IsReduced [((1 : Fin 2), true), (0, true)] := by
      simp [FreeGroup.IsReduced]
    have hmk : y₀ * x₀ = FreeGroup.mk [(1, true), (0, true)] := rfl
    rw [hmk, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hred]
  have h3 := congrArg FreeGroup.toWord heq
  rw [h1, h2] at h3
  simp at h3

private lemma mem_closure_two_iff_list (u v w : F2)
    (hw : w ∈ Subgroup.closure ({u, v} : Set F2)) :
    ∃ L : List F2, (∀ a ∈ L, a ∈ ({u, u⁻¹, v, v⁻¹} : Set F2)) ∧
      List.IsChain (fun a b => a ≠ b⁻¹) L ∧ L.prod = w := by
  have hraw : ∃ L : List F2, (∀ a ∈ L, a ∈ ({u, u⁻¹, v, v⁻¹} : Set F2)) ∧ L.prod = w := by
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
        rcases hx with hxu | hxv
        · rw [hxu]; exact ⟨[u], by simp, by simp⟩
        · rw [hxv]; exact ⟨[v], by simp, by simp⟩
    | one => exact ⟨[], by simp, rfl⟩
    | mul x y _ _ ihx ihy =>
        rcases ihx with ⟨Lx, hLx, rfl⟩
        rcases ihy with ⟨Ly, hLy, rfl⟩
        exact ⟨Lx ++ Ly, fun a ha => by
          rcases List.mem_append.mp ha with h | h
          · exact hLx a h
          · exact hLy a h, List.prod_append⟩
    | inv x _ ihx =>
        rcases ihx with ⟨Lx, hLx, rfl⟩
        refine ⟨(Lx.map Inv.inv).reverse, ?_, ?_⟩
        · intro a ha
          simp only [List.mem_reverse, List.mem_map] at ha
          rcases ha with ⟨b, hb, rfl⟩
          rcases hLx b hb with rfl | rfl | rfl | rfl <;> simp
        · have hprod_rev : ∀ L : List F2, (L.map Inv.inv).reverse.prod = L.prod⁻¹ := by
            intro L
            induction L with
            | nil => simp
            | cons hd tl ih => simp [List.prod_append, ih, mul_inv_rev]
          exact hprod_rev Lx
  -- Reduce adjacent inverse pairs by strong induction on L.length
  rcases hraw with ⟨L, hLmem, hLprod⟩
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | h n ih =>
    by_cases hch : List.IsChain (fun a b => a ≠ b⁻¹) L
    · exact ⟨L, hLmem, hch, hLprod⟩
    · rw [List.isChain_iff_getElem] at hch
      push Not at hch
      rcases hch with ⟨i, hi, heq⟩
      let L' := L.take i ++ L.drop (i + 2)
      have hlen' : L'.length < n := by
        simp only [L', List.length_append, List.length_take, List.length_drop]
        omega
      have hmem' : ∀ a ∈ L', a ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) := by
        intro a ha
        rcases List.mem_append.mp ha with h1 | h2
        · exact hLmem a (List.mem_of_mem_take h1)
        · exact hLmem a (List.mem_of_mem_drop h2)
      have hprod' : L'.prod = w := by
        have hsplit : L = L.take i ++ [L[i], L[i + 1]] ++ L.drop (i + 2) := by
          have h1 := (List.take_append_drop i L).symm
          have h2 : L.drop i = L[i] :: L[i + 1] :: L.drop (i + 2) := by
            rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
          rw [h2] at h1
          rw [List.append_assoc]; exact h1
        rw [← hLprod, hsplit]
        simp only [L', List.prod_append, List.prod_cons, List.prod_nil, mul_one]
        rw [heq, inv_mul_cancel, mul_one]
      exact ih L'.length hlen' L' hmem' hprod' rfl

private lemma nielsen_rank2 (u v : F2)
    (hgen : Subgroup.closure ({u, v} : Set F2) = ⊤) : CommConj u v := by
  -- Outer strong induction on M = wLen u + wLen v
  induction hM : wLen u + wLen v using Nat.strong_induction_on generalizing u v with
  | h M ihM =>
    -- Inner strong induction on lexRank sum at precision M
    let R := fun a b : F2 =>
      lexRank M (leftHalf a) + lexRank M (leftHalf a⁻¹) +
      lexRank M (leftHalf b) + lexRank M (leftHalf b⁻¹)
    induction hR : R u v using Nat.strong_induction_on generalizing u v with
    | h r ihr =>
      have hu : u ≠ 1 := by
        intro h1; subst h1
        have hcl : Subgroup.closure ({v} : Set F2) = ⊤ := by
          rw [← hgen]; apply le_antisymm
          · exact Subgroup.closure_mono (by simp)
          · rw [Subgroup.closure_le]; intro x hx; rcases hx with rfl | rfl
            · exact Subgroup.one_mem _
            · exact Subgroup.subset_closure (by simp)
        have hcomm : ∀ a b : F2, a * b = b * a := by
          intro a b
          have ha : a ∈ Subgroup.closure ({v} : Set F2) := by rw [hcl]; trivial
          have hb : b ∈ Subgroup.closure ({v} : Set F2) := by rw [hcl]; trivial
          rw [Subgroup.mem_closure_singleton] at ha hb
          rcases ha with ⟨m, rfl⟩; rcases hb with ⟨k, rfl⟩
          rw [← zpow_add, add_comm, zpow_add]
        exact f2_not_abelian (hcomm x₀ y₀)
      have hv : v ≠ 1 := by
        intro h1; subst h1
        have hcl : Subgroup.closure ({u} : Set F2) = ⊤ := by
          rw [← hgen]; apply le_antisymm
          · exact Subgroup.closure_mono (by simp)
          · rw [Subgroup.closure_le]; intro x hx; rcases hx with rfl | rfl
            · exact Subgroup.subset_closure (by simp)
            · exact Subgroup.one_mem _
        have hcomm : ∀ a b : F2, a * b = b * a := by
          intro a b
          have ha : a ∈ Subgroup.closure ({u} : Set F2) := by rw [hcl]; trivial
          have hb : b ∈ Subgroup.closure ({u} : Set F2) := by rw [hcl]; trivial
          rw [Subgroup.mem_closure_singleton] at ha hb
          rcases ha with ⟨m, rfl⟩; rcases hb with ⟨k, rfl⟩
          rw [← zpow_add, add_comm, zpow_add]
        exact f2_not_abelian (hcomm x₀ y₀)
      have hu_pos : 1 ≤ wLen u := by
        have := (wLen_eq_zero_iff u).not.mpr hu; omega
      have hv_pos : 1 ≤ wLen v := by
        have := (wLen_eq_zero_iff v).not.mpr hv; omega
      -- Base case: wLen u + wLen v = 2
      by_cases hM2 : M ≤ 2
      · have hu1 : u.toWord.length = 1 := by simp only [wLen] at hM hu_pos hv_pos; omega
        have hv1 : v.toWord.length = 1 := by simp only [wLen] at hM hu_pos hv_pos; omega
        cases htu : u.toWord with
        | nil => simp [htu] at hu1
        | cons au restu =>
            cases restu with
            | cons _ _ => simp [htu] at hu1
            | nil =>
              cases htv : v.toWord with
              | nil => simp [htv] at hv1
              | cons av restv =>
                  cases restv with
                  | cons _ _ => simp [htv] at hv1
                  | nil =>
                    have hueq : u = FreeGroup.mk [au] := by rw [← htu, FreeGroup.mk_toWord]
                    have hveq : v = FreeGroup.mk [av] := by rw [← htv, FreeGroup.mk_toWord]
                    have hij : au.1 ≠ av.1 := by
                      intro heq
                      have hsub : Subgroup.closure ({u, v} : Set F2) ≤
                          Subgroup.closure ({FreeGroup.of au.1} : Set F2) := by
                        rw [Subgroup.closure_le]
                        intro z hz
                        rcases hz with rfl | rfl
                        · rw [hueq]
                          rcases au with ⟨i, b⟩
                          cases b
                          · change (FreeGroup.of i)⁻¹ ∈ _
                            exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
                          · change FreeGroup.of i ∈ _
                            exact Subgroup.subset_closure (by simp)
                        · rw [hveq]
                          rcases av with ⟨j, b⟩
                          simp only at heq; subst heq
                          cases b
                          · change (FreeGroup.of au.1)⁻¹ ∈ _
                            exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
                          · change FreeGroup.of au.1 ∈ _
                            exact Subgroup.subset_closure (by simp)
                      rw [hgen, top_le_iff] at hsub
                      have hcomm : ∀ a b : F2, a * b = b * a := by
                        intro a b
                        have ha : a ∈ Subgroup.closure ({FreeGroup.of au.1} : Set F2) := by
                          rw [hsub]; trivial
                        have hb : b ∈ Subgroup.closure ({FreeGroup.of au.1} : Set F2) := by
                          rw [hsub]; trivial
                        rw [Subgroup.mem_closure_singleton] at ha hb
                        rcases ha with ⟨m, rfl⟩; rcases hb with ⟨k, rfl⟩
                        rw [← zpow_add, add_comm, zpow_add]
                      exact f2_not_abelian (hcomm x₀ y₀)
                    rw [hueq, hveq]
                    exact commConj_base au.1 av.1 au.2 av.2 hij
      · -- Inductive case: M ≥ 3
        -- Helper: closure invariance for replacing u by u*v, v*u, etc.
        have hmove_u : ∀ (u' : F2), (u' = u * v ∨ u' = u * v⁻¹ ∨ u' = v * u ∨ u' = v⁻¹ * u) →
            (Subgroup.closure ({u', v} : Set F2) = ⊤) ∧ (CommConj u' v → CommConj u v) := by
          intro u' hcase
          constructor
          · rw [← hgen]; apply le_antisymm
            · rw [Subgroup.closure_le]; intro z hz
              rcases hz with rfl | rfl
              · rcases hcase with rfl | rfl | rfl | rfl
                · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
                · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
                · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
                · exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
              · exact Subgroup.subset_closure (by simp)
            · rw [Subgroup.closure_le]; intro z hz
              rcases hz with hzu | hzv
              · rw [hzu]
                rcases hcase with rfl | rfl | rfl | rfl
                · have : u = (u * v) * v⁻¹ := by group
                  rw [this]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
                · have : u = (u * v⁻¹) * v := by group
                  rw [this]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
                · have : u = v⁻¹ * (v * u) := by group
                  rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
                · have : u = v * (v⁻¹ * u) := by group
                  rw [this]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
              · rw [hzv]; exact Subgroup.subset_closure (by simp)
          · intro hc
            rcases hcase with rfl | rfl | rfl | rfl
            · have : u = (u * v) * v⁻¹ := by group
              rw [this]; have h1 := commConj_inv_right (commConj_mul_right (commConj_inv_right hc)); simpa only [inv_inv] using h1
            · have : u = (u * v⁻¹) * v := by group
              rw [this]; exact commConj_mul_right hc
            · have : u = v⁻¹ * (v * u) := by group
              rw [this]; have h1 := commConj_inv_right (commConj_mul_left (commConj_inv_right hc)); simpa only [inv_inv] using h1
            · have : u = v * (v⁻¹ * u) := by group
              rw [this]; exact commConj_mul_left hc
        have hmove_v : ∀ (v' : F2), (v' = v * u ∨ v' = v * u⁻¹ ∨ v' = u * v ∨ v' = u⁻¹ * v) →
            (Subgroup.closure ({u, v'} : Set F2) = ⊤) ∧ (CommConj u v' → CommConj u v) := by
          intro v' hcase
          have hgen' : Subgroup.closure ({v, u} : Set F2) = ⊤ := by
            rw [Set.pair_comm]; exact hgen
          constructor
          · rw [Set.pair_comm, ← hgen']; apply le_antisymm
            · rw [Subgroup.closure_le]; intro z hz
              rcases hz with rfl | rfl
              · rcases hcase with rfl | rfl | rfl | rfl
                · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
                · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
                · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
                · exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
              · exact Subgroup.subset_closure (by simp)
            · rw [Subgroup.closure_le]; intro z hz
              rcases hz with hzv | hzu
              · rw [hzv]
                rcases hcase with rfl | rfl | rfl | rfl
                · have : v = (v * u) * u⁻¹ := by group
                  rw [this]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
                · have : v = (v * u⁻¹) * u := by group
                  rw [this]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
                · have : v = u⁻¹ * (u * v) := by group
                  rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
                · have : v = u * (u⁻¹ * v) := by group
                  rw [this]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
              · rw [hzu]; exact Subgroup.subset_closure (by simp)
          · intro hc
            apply commConj_swap
            have hc' := commConj_swap hc
            rcases hcase with rfl | rfl | rfl | rfl
            · have : v = (v * u) * u⁻¹ := by group
              rw [this]; have h1 := commConj_inv_right (commConj_mul_right (commConj_inv_right hc')); simpa only [inv_inv] using h1
            · have : v = (v * u⁻¹) * u := by group
              rw [this]; exact commConj_mul_right hc'
            · have : v = u⁻¹ * (u * v) := by group
              rw [this]; have h1 := commConj_inv_right (commConj_mul_left (commConj_inv_right hc')); simpa only [inv_inv] using h1
            · have : v = u * (u⁻¹ * v) := by group
              rw [this]; exact commConj_mul_left hc'
        -- Check if any elementary move strictly decreases wLen u + wLen v
        by_cases hshort :
            ∃ u' : F2, (u' = u * v ∨ u' = u * v⁻¹ ∨ u' = v * u ∨ u' = v⁻¹ * u) ∧ wLen u' < wLen u
        · rcases hshort with ⟨u', hcase, hlt⟩
          rcases hmove_u u' hcase with ⟨hgen', himp⟩
          exact himp (ihM (wLen u' + wLen v) (by omega) u' v hgen' rfl)
        by_cases hshortv :
            ∃ v' : F2, (v' = v * u ∨ v' = v * u⁻¹ ∨ v' = u * v ∨ v' = u⁻¹ * v) ∧ wLen v' < wLen v
        · rcases hshortv with ⟨v', hcase, hlt⟩
          rcases hmove_v v' hcase with ⟨hgen', himp⟩
          exact himp (ihM (wLen u + wLen v') (by omega) u v' hgen' rfl)
        -- Check if any elementary move preserves length and strictly decreases R u v
        by_cases hlexu :
            ∃ u' : F2, (u' = u * v ∨ u' = u * v⁻¹ ∨ u' = v * u ∨ u' = v⁻¹ * u) ∧
              wLen u' = wLen u ∧ R u' v < R u v
        · rcases hlexu with ⟨u', hcase, heq, hlt⟩
          rcases hmove_u u' hcase with ⟨hgen', himp⟩
          exact himp (ihr (R u' v) (by omega) u' v hgen' (by omega) rfl)
        by_cases hlexv :
            ∃ v' : F2, (v' = v * u ∨ v' = v * u⁻¹ ∨ v' = u * v ∨ v' = u⁻¹ * v) ∧
              wLen v' = wLen v ∧ R u v' < R u v
        · rcases hlexv with ⟨v', hcase, heq, hlt⟩
          rcases hmove_v v' hcase with ⟨hgen', himp⟩
          exact himp (ihr (R u v') (by omega) u v' hgen' (by omega) rfl)
        -- Now (u, v) is Nielsen-minimal! Derive contradiction with M ≥ 3.
        exfalso
        push Not at hshort hshortv hlexu hlexv
        have hpair : ∀ a b : F2, a ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) → b ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) →
            a ≠ b⁻¹ → max (wLen a) (wLen b) ≤ wLen (a * b) := by
          intro a b ha hb hne
          have hself : ∀ z : F2, z ≠ 1 → max (wLen z) (wLen z) ≤ wLen (z * z) := fun z hz => by
            simp only [max_self]; exact le_of_lt (wLen_mul_self_gt hz)
          have h_uv : max (wLen u) (wLen v) ≤ wLen (u * v) :=
            max_le (hshort (u * v) (Or.inl rfl)) (hshortv (u * v) (Or.inr (Or.inr (Or.inl rfl))))
          have h_uvi : max (wLen u) (wLen v) ≤ wLen (u * v⁻¹) := by
            have h1 := hshort (u * v⁻¹) (Or.inr (Or.inl rfl))
            have h2 := hshortv (v * u⁻¹) (Or.inr (Or.inl rfl))
            have hinv : wLen (v * u⁻¹) = wLen (u * v⁻¹) := by
              rw [← wLen_inv (u * v⁻¹), mul_inv_rev, inv_inv]
            exact max_le h1 (hinv ▸ h2)
          have h_vu : max (wLen u) (wLen v) ≤ wLen (v * u) :=
            max_le (hshort (v * u) (Or.inr (Or.inr (Or.inl rfl)))) (hshortv (v * u) (Or.inl rfl))
          have h_viu : max (wLen u) (wLen v) ≤ wLen (v⁻¹ * u) := by
            have h1 := hshort (v⁻¹ * u) (Or.inr (Or.inr (Or.inr rfl)))
            have h2 := hshortv (u⁻¹ * v) (Or.inr (Or.inr (Or.inr rfl)))
            have hinv : wLen (u⁻¹ * v) = wLen (v⁻¹ * u) := by
              rw [← wLen_inv (v⁻¹ * u), mul_inv_rev, inv_inv]
            exact max_le h1 (hinv ▸ h2)
          rcases ha with ha | ha | ha | ha <;> subst a <;> rcases hb with hb | hb | hb | hb <;> subst b
          · exact hself u hu
          · exact (hne (by simp)).elim
          · exact h_uv
          · simpa [wLen_inv] using h_uvi
          · exact (hne (by simp)).elim
          · exact hself u⁻¹ (inv_ne_one.mpr hu)
          · have : wLen (u⁻¹ * v) = wLen (v⁻¹ * u) := by
              rw [← wLen_inv (v⁻¹ * u), mul_inv_rev, inv_inv]
            simpa [wLen_inv, this] using h_viu
          · have : wLen (u⁻¹ * v⁻¹) = wLen (v * u) := by
              rw [← wLen_inv (v * u), mul_inv_rev]
            simpa [wLen_inv, this] using h_vu
          · simpa [max_comm] using h_vu
          · have : wLen (v * u⁻¹) = wLen (u * v⁻¹) := by
              rw [← wLen_inv (u * v⁻¹), mul_inv_rev, inv_inv]
            simpa [wLen_inv, max_comm, this] using h_uvi
          · exact hself v hv
          · exact (hne (by simp)).elim
          · simpa [wLen_inv, max_comm] using h_viu
          · have : wLen (v⁻¹ * u⁻¹) = wLen (u * v) := by
              rw [← wLen_inv (u * v), mul_inv_rev]
            simpa [wLen_inv, max_comm, this] using h_uv
          · exact (hne (by simp)).elim
          · exact hself v⁻¹ (inv_ne_one.mpr hv)
        -- Key half-cancellation lex inequality:
        -- If a, b ∈ {u^{±1}, v^{±1}}, a ≠ b⁻¹, and cancelLen(a, b) = |b|/2 (with |b| even),
        -- then lexRank M (leftHalf b⁻¹) ≤ lexRank M (leftHalf b) ... wait:
        -- Specifically, if a*b = A ++ B with |C| = |b|/2 (|b| even, |b| ≤ |a|),
        -- replacing a by a*b gives leftHalf((a*b)⁻¹) starting with leftHalf(b⁻¹)
        -- while leftHalf(a⁻¹) starts with leftHalf(b)!
        have hhalf_right : ∀ a b : F2,
            a ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) → b ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) → a ≠ b⁻¹ →
            ∀ (A C B : List (Fin 2 × Bool)),
              a.toWord = A ++ C → b.toWord = FreeGroup.invRev C ++ B →
              FreeGroup.IsReduced (A ++ B) →
              2 * C.length = b.toWord.length →
              lexRank (C.length) (leftHalf b) ≤ lexRank (C.length) (leftHalf b⁻¹) := by
          intro a b ha hb hne A C B hA hB hred hC
          have hlen_b : b.toWord.length = C.length + B.length := by
            rw [hB, List.length_append, invRev_length]
          have hlen_B : B.length = C.length := by omega
          have hlen_a : a.toWord.length = A.length + C.length := by rw [hA, List.length_append]
          have hprod : (a * b).toWord = A ++ B := by
            have : a * b = FreeGroup.mk (A ++ B) := by
              calc a * b = FreeGroup.mk a.toWord * FreeGroup.mk b.toWord := by
                    rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord]
                _ = FreeGroup.mk (A ++ C) * FreeGroup.mk (FreeGroup.invRev C ++ B) := by rw [hA, hB]
                _ = FreeGroup.mk A * (FreeGroup.mk C * FreeGroup.mk (FreeGroup.invRev C)) *
                    FreeGroup.mk B := by simp only [FreeGroup.mul_mk, List.append_assoc]
                _ = FreeGroup.mk (A ++ B) := by
                    rw [← FreeGroup.inv_mk, mul_inv_cancel, mul_one, FreeGroup.mul_mk]
            rw [this, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hred]
          have hlen_ab : wLen (a * b) = wLen a := by
            simp only [wLen, hprod, List.length_append, hlen_a, hlen_B]
          have hba : b.toWord.length ≤ a.toWord.length := by
            have h1 := hpair a b ha hb hne
            rw [hlen_ab] at h1
            simp only [wLen, max_le_iff] at h1; omega
          have hA_ge : C.length ≤ A.length := by omega
          have h_lh_ab : leftHalf (a * b) = leftHalf a := by
            simp only [leftHalf, hprod, hA, List.length_append, hlen_B]
            rw [List.take_append_of_le_length (by omega),
              List.take_append_of_le_length (by omega)]
          have h_lh_b : leftHalf b = FreeGroup.invRev C := by
            simp only [leftHalf, hB]
            have hhalf : (FreeGroup.invRev C ++ B).length / 2 = (FreeGroup.invRev C).length := by
              rw [List.length_append, invRev_length]; omega
            rw [hhalf, List.take_left]
          have h_lh_binv : leftHalf b⁻¹ = FreeGroup.invRev B := by
            simp only [leftHalf, toWord_inv, hB, invRev_append, invRev_invol]
            have hhalf : (FreeGroup.invRev B ++ C).length / 2 = (FreeGroup.invRev B).length := by
              rw [List.length_append, invRev_length]; omega
            rw [hhalf, List.take_left]
          have h_lh_ainv : ∃ R₁, leftHalf a⁻¹ = leftHalf b ++ R₁ := by
            refine ⟨(FreeGroup.invRev A).take (a.toWord.length / 2 - C.length), ?_⟩
            rw [h_lh_b]
            simp only [leftHalf, toWord_inv, hA, invRev_append]
            rw [List.take_append, invRev_length]
            have hlen_tot : (FreeGroup.invRev C ++ FreeGroup.invRev A).length = a.toWord.length := by
              rw [List.length_append, invRev_length, invRev_length, hlen_a]; omega
            rw [hlen_tot, List.take_of_length_le (by rw [invRev_length]; omega), ← hA]
          have h_lh_abinv : ∃ R₂, leftHalf (a * b)⁻¹ = leftHalf b⁻¹ ++ R₂ := by
            refine ⟨(FreeGroup.invRev A).take (a.toWord.length / 2 - C.length), ?_⟩
            rw [h_lh_binv]
            simp only [leftHalf, toWord_inv, hprod, invRev_append]
            rw [List.take_append, invRev_length]
            have hlen_tot : (FreeGroup.invRev B ++ FreeGroup.invRev A).length = a.toWord.length := by
              rw [List.length_append, invRev_length, invRev_length, hlen_a, hlen_B]; omega
            rw [hlen_tot, hlen_B]
            rw [List.take_of_length_le (by rw [invRev_length]; omega)]
          by_contra hlt_inv
          push Not at hlt_inv
          rcases h_lh_ainv with ⟨R₁, hR₁⟩
          rcases h_lh_abinv with ⟨R₂, hR₂⟩
          have hCM : C.length ≤ M := by
            have : wLen b ≤ M := by
              rcases hb with hb | hb | hb | hb <;> subst b <;> (try rw [wLen_inv]) <;> omega
            simp only [wLen] at this; omega
          have hrank_lt : lexRank M (leftHalf (a * b)⁻¹) < lexRank M (leftHalf a⁻¹) := by
            rw [hR₁, hR₂]
            exact lexRank_init_lt (by rw [h_lh_binv, invRev_length, hlen_B])
              (by rw [h_lh_b, invRev_length]) hCM hlt_inv
          -- Note: a ≠ b because wLen (a * a) > wLen a!
          have hab_diff : a ≠ b := by
            rintro rfl
            have ha_ne1 : a ≠ 1 := by rcases ha with rfl | rfl | rfl | rfl <;> simp [hu, hv]
            have := wLen_mul_self_gt ha_ne1
            omega
          -- Now apply hlexu or hlexv depending on whether a is u^{±1} or v^{±1}!
          rcases ha with ha | ha | ha | ha <;> subst a
          · rcases hb with hb | hb | hb | hb <;> subst b
            · exact (hab_diff rfl).elim
            · exact (hne (by simp)).elim
            · have hRlt : R (u * v) v < R u v := by simp only [R, h_lh_ab]; omega
              exact absurd hRlt (not_lt.mpr (hlexu (u * v) (Or.inl rfl) hlen_ab))
            · have hRlt : R (u * v⁻¹) v < R u v := by simp only [R, h_lh_ab]; omega
              exact absurd hRlt (not_lt.mpr (hlexu (u * v⁻¹) (Or.inr (Or.inl rfl)) hlen_ab))
          · rcases hb with hb | hb | hb | hb <;> subst b
            · exact (hne (by simp)).elim
            · exact (hab_diff rfl).elim
            · have hlen' : wLen (v⁻¹ * u) = wLen u := by
                have : (u⁻¹ * v)⁻¹ = v⁻¹ * u := by group
                rw [← this, wLen_inv, hlen_ab, wLen_inv]
              have hRlt : R (v⁻¹ * u) v < R u v := by
                have h1 : (v⁻¹ * u)⁻¹ = u⁻¹ * v := by group
                have h2 : leftHalf (v⁻¹ * u) = leftHalf (u⁻¹ * v)⁻¹ := by rw [← h1, inv_inv]
                have h3 : leftHalf (v⁻¹ * u)⁻¹ = leftHalf (u⁻¹ * v) := by rw [h1]
                simp only [R, h2, h3, h_lh_ab, inv_inv] at hrank_lt ⊢
                omega
              exact absurd hRlt (not_lt.mpr (hlexu (v⁻¹ * u) (Or.inr (Or.inr (Or.inr rfl))) hlen'))
            · have hlen' : wLen (v * u) = wLen u := by
                have : (u⁻¹ * v⁻¹)⁻¹ = v * u := by group
                rw [← this, wLen_inv, hlen_ab, wLen_inv]
              have hRlt : R (v * u) v < R u v := by
                have h1 : (v * u)⁻¹ = u⁻¹ * v⁻¹ := by group
                have h2 : leftHalf (v * u) = leftHalf (u⁻¹ * v⁻¹)⁻¹ := by rw [← h1, inv_inv]
                have h3 : leftHalf (v * u)⁻¹ = leftHalf (u⁻¹ * v⁻¹) := by rw [h1]
                simp only [R, h2, h3, h_lh_ab, inv_inv] at hrank_lt ⊢
                omega
              exact absurd hRlt (not_lt.mpr (hlexu (v * u) (Or.inr (Or.inr (Or.inl rfl))) hlen'))
          · rcases hb with hb | hb | hb | hb <;> subst b
            · have hRlt : R u (v * u) < R u v := by simp only [R, h_lh_ab]; omega
              exact absurd hRlt (not_lt.mpr (hlexv (v * u) (Or.inl rfl) hlen_ab))
            · have hRlt : R u (v * u⁻¹) < R u v := by simp only [R, h_lh_ab]; omega
              exact absurd hRlt (not_lt.mpr (hlexv (v * u⁻¹) (Or.inr (Or.inl rfl)) hlen_ab))
            · exact (hab_diff rfl).elim
            · exact (hne (by simp)).elim
          · rcases hb with hb | hb | hb | hb <;> subst b
            · have hlen' : wLen (u⁻¹ * v) = wLen v := by
                have : (v⁻¹ * u)⁻¹ = u⁻¹ * v := by group
                rw [← this, wLen_inv, hlen_ab, wLen_inv]
              have hRlt : R u (u⁻¹ * v) < R u v := by
                have h1 : (u⁻¹ * v)⁻¹ = v⁻¹ * u := by group
                have h2 : leftHalf (u⁻¹ * v) = leftHalf (v⁻¹ * u)⁻¹ := by rw [← h1, inv_inv]
                have h3 : leftHalf (u⁻¹ * v)⁻¹ = leftHalf (v⁻¹ * u) := by rw [h1]
                simp only [R, h2, h3, h_lh_ab, inv_inv] at hrank_lt ⊢
                omega
              exact absurd hRlt (not_lt.mpr (hlexv (u⁻¹ * v) (Or.inr (Or.inr (Or.inr rfl))) hlen'))
            · have hlen' : wLen (u * v) = wLen v := by
                have : (v⁻¹ * u⁻¹)⁻¹ = u * v := by group
                rw [← this, wLen_inv, hlen_ab, wLen_inv]
              have hRlt : R u (u * v) < R u v := by
                have h1 : (u * v)⁻¹ = v⁻¹ * u⁻¹ := by group
                have h2 : leftHalf (u * v) = leftHalf (v⁻¹ * u⁻¹)⁻¹ := by rw [← h1, inv_inv]
                have h3 : leftHalf (u * v)⁻¹ = leftHalf (v⁻¹ * u⁻¹) := by rw [h1]
                simp only [R, h2, h3, h_lh_ab, inv_inv] at hrank_lt ⊢
                omega
              exact absurd hRlt (not_lt.mpr (hlexv (u * v) (Or.inr (Or.inr (Or.inl rfl))) hlen'))
            · exact (hne (by simp)).elim
            · exact (hab_diff rfl).elim
        -- Now prove hmid: no triple a b c cancels all of b!
        have hmid : ∀ a b c : F2,
            a ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) → b ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) →
            c ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) → a ≠ b⁻¹ → b ≠ c⁻¹ →
            ∀ (A₁ C₁ B₁ A₂ C₂ B₂ : List (Fin 2 × Bool)),
              a.toWord = A₁ ++ C₁ → b.toWord = FreeGroup.invRev C₁ ++ B₁ →
              FreeGroup.IsReduced (A₁ ++ B₁) →
              b.toWord = A₂ ++ C₂ → c.toWord = FreeGroup.invRev C₂ ++ B₂ →
              FreeGroup.IsReduced (A₂ ++ B₂) →
              C₁.length + C₂.length < b.toWord.length := by
          intro a b c ha hb hc hab hbc A₁ C₁ B₁ A₂ C₂ B₂ hA₁ hB₁ hred₁ hA₂ hB₂ hred₂
          have hpair1 := hpair a b ha hb hab
          have hpair2 := hpair b c hb hc hbc
          have hprod1 : (a * b).toWord = A₁ ++ B₁ := by
            have : a * b = FreeGroup.mk (A₁ ++ B₁) := by
              calc a * b = FreeGroup.mk a.toWord * FreeGroup.mk b.toWord := by
                    rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord]
                _ = FreeGroup.mk (A₁ ++ C₁) * FreeGroup.mk (FreeGroup.invRev C₁ ++ B₁) := by rw [hA₁, hB₁]
                _ = FreeGroup.mk A₁ * (FreeGroup.mk C₁ * FreeGroup.mk (FreeGroup.invRev C₁)) *
                    FreeGroup.mk B₁ := by simp only [FreeGroup.mul_mk, List.append_assoc]
                _ = FreeGroup.mk (A₁ ++ B₁) := by
                    rw [← FreeGroup.inv_mk, mul_inv_cancel, mul_one, FreeGroup.mul_mk]
            rw [this, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hred₁]
          have hprod2 : (b * c).toWord = A₂ ++ B₂ := by
            have : b * c = FreeGroup.mk (A₂ ++ B₂) := by
              calc b * c = FreeGroup.mk b.toWord * FreeGroup.mk c.toWord := by
                    rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord]
                _ = FreeGroup.mk (A₂ ++ C₂) * FreeGroup.mk (FreeGroup.invRev C₂ ++ B₂) := by rw [hA₂, hB₂]
                _ = FreeGroup.mk A₂ * (FreeGroup.mk C₂ * FreeGroup.mk (FreeGroup.invRev C₂)) *
                    FreeGroup.mk B₂ := by simp only [FreeGroup.mul_mk, List.append_assoc]
                _ = FreeGroup.mk (A₂ ++ B₂) := by
                    rw [← FreeGroup.inv_mk, mul_inv_cancel, mul_one, FreeGroup.mul_mk]
            rw [this, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hred₂]
          have hlen_a : a.toWord.length = A₁.length + C₁.length := by rw [hA₁, List.length_append]
          have hlen_b1 : b.toWord.length = C₁.length + B₁.length := by
            rw [hB₁, List.length_append, invRev_length]
          have hlen_b2 : b.toWord.length = A₂.length + C₂.length := by rw [hA₂, List.length_append]
          have hlen_c : c.toWord.length = C₂.length + B₂.length := by
            rw [hB₂, List.length_append, invRev_length]
          have hC1_le : 2 * C₁.length ≤ b.toWord.length := by
            simp only [wLen, hprod1, List.length_append, max_le_iff] at hpair1; omega
          have hC2_le : 2 * C₂.length ≤ b.toWord.length := by
            simp only [wLen, hprod2, List.length_append, max_le_iff] at hpair2; omega
          by_contra hge
          have hC1_eq : 2 * C₁.length = b.toWord.length := by omega
          have hC2_eq : 2 * C₂.length = b.toWord.length := by omega
          have hC12 : C₁.length = C₂.length := by omega
          have h1 := hhalf_right a b ha hb hab A₁ C₁ B₁ hA₁ hB₁ hred₁ hC1_eq
          -- Apply hhalf_right to (c⁻¹, b⁻¹)!
          have hc_inv : c⁻¹ ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) := by
            rcases hc with rfl | rfl | rfl | rfl <;> simp
          have hb_inv : b⁻¹ ∈ ({u, u⁻¹, v, v⁻¹} : Set F2) := by
            rcases hb with rfl | rfl | rfl | rfl <;> simp
          have hcb_ne : c⁻¹ ≠ b⁻¹⁻¹ := by
            intro h; apply hbc; rw [inv_inv] at h; exact h.symm
          have h2 := hhalf_right c⁻¹ b⁻¹ hc_inv hb_inv hcb_ne
            (FreeGroup.invRev B₂) C₂ (FreeGroup.invRev A₂)
            (by rw [toWord_inv, hB₂, invRev_append, invRev_invol])
            (by rw [toWord_inv, hA₂, invRev_append])
            (by rw [← invRev_append]; exact isReduced_invRev hred₂)
            (by rw [toWord_inv, invRev_length]; exact hC2_eq)
          simp only [inv_inv] at h2
          rw [← hC12] at h2
          have heq_rank : lexRank C₁.length (leftHalf b) = lexRank C₁.length (leftHalf b⁻¹) :=
            le_antisymm h1 h2
          have hlen_lh1 : (leftHalf b).length = C₁.length := by simp [leftHalf]; omega
          have hlen_lh2 : (leftHalf b⁻¹).length = C₁.length := by
            simp only [leftHalf, toWord_inv, List.length_take, invRev_length]; omega
          have heq_lh := lexRank_inj_of_length_eq hlen_lh1 hlen_lh2 heq_rank
          have hb_ne1 : b ≠ 1 := by rcases hb with rfl | rfl | rfl | rfl <;> simp [hu, hv]
          exact leftHalf_ne_leftHalf_inv hb_ne1 (by simp [wLen]; omega) heq_lh
        -- Now apply nielsen_word_length!
        have hnwl := nielsen_word_length hu hv hpair hmid
        -- Since M ≥ 3, either wLen u ≥ 2 or wLen v ≥ 2!
        have hlen_x : wLen x₀ = 1 := by
          have : x₀.toWord = [(0, true)] := by
            have hred : FreeGroup.IsReduced [((0 : Fin 2), true)] := by simp [FreeGroup.IsReduced]
            exact FreeGroup.isReduced_iff_reduce_eq.mp hred
          simp [wLen, this]
        have hlen_y : wLen y₀ = 1 := by
          have : y₀.toWord = [(1, true)] := by
            have hred : FreeGroup.IsReduced [((1 : Fin 2), true)] := by simp [FreeGroup.IsReduced]
            exact FreeGroup.isReduced_iff_reduce_eq.mp hred
          simp [wLen, this]
        have hmx : x₀ ∈ Subgroup.closure ({u, v} : Set F2) := by rw [hgen]; trivial
        have hmy : y₀ ∈ Subgroup.closure ({u, v} : Set F2) := by rw [hgen]; trivial
        rcases mem_closure_two_iff_list u v x₀ hmx with ⟨Lx, hLx_mem, hLx_ch, hLx_prod⟩
        rcases mem_closure_two_iff_list u v y₀ hmy with ⟨Ly, hLy_mem, hLy_ch, hLy_prod⟩
        have hLx_ne : Lx ≠ [] := by
          intro hnil; subst hnil; simp at hLx_prod
          have := congrArg wLen hLx_prod; rw [hlen_x] at this
          have h1 : wLen (1 : F2) = 0 := (wLen_eq_zero_iff 1).mpr rfl
          omega
        have hLy_ne : Ly ≠ [] := by
          intro hnil; subst hnil; simp at hLy_prod
          have := congrArg wLen hLy_prod; rw [hlen_y] at this
          have h1 : wLen (1 : F2) = 0 := (wLen_eq_zero_iff 1).mpr rfl
          omega
        by_cases huv : 2 ≤ wLen u
        · -- Neither Lx nor Ly can contain u or u⁻¹, so x₀, y₀ ∈ closure {v}
          have hx_in : x₀ ∈ Subgroup.closure ({v} : Set F2) := by
            rw [← hLx_prod]
            refine Subgroup.list_prod_mem _ fun a ha => ?_
            have hale := hnwl Lx hLx_ne hLx_mem hLx_ch a ha
            rw [hLx_prod, hlen_x] at hale
            rcases hLx_mem a ha with rfl | rfl | rfl | rfl
            · omega
            · rw [wLen_inv] at hale; omega
            · exact Subgroup.subset_closure (by simp)
            · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
          have hy_in : y₀ ∈ Subgroup.closure ({v} : Set F2) := by
            rw [← hLy_prod]
            refine Subgroup.list_prod_mem _ fun a ha => ?_
            have hale := hnwl Ly hLy_ne hLy_mem hLy_ch a ha
            rw [hLy_prod, hlen_y] at hale
            rcases hLy_mem a ha with rfl | rfl | rfl | rfl
            · omega
            · rw [wLen_inv] at hale; omega
            · exact Subgroup.subset_closure (by simp)
            · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
          rw [Subgroup.mem_closure_singleton] at hx_in hy_in
          rcases hx_in with ⟨m, hm⟩; rcases hy_in with ⟨k, hk⟩
          apply f2_not_abelian
          rw [← hm, ← hk, ← zpow_add, add_comm, zpow_add]
        · have hv2 : 2 ≤ wLen v := by omega
          have hx_in : x₀ ∈ Subgroup.closure ({u} : Set F2) := by
            rw [← hLx_prod]
            refine Subgroup.list_prod_mem _ fun a ha => ?_
            have hale := hnwl Lx hLx_ne hLx_mem hLx_ch a ha
            rw [hLx_prod, hlen_x] at hale
            rcases hLx_mem a ha with rfl | rfl | rfl | rfl
            · exact Subgroup.subset_closure (by simp)
            · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
            · omega
            · rw [wLen_inv] at hale; omega
          have hy_in : y₀ ∈ Subgroup.closure ({u} : Set F2) := by
            rw [← hLy_prod]
            refine Subgroup.list_prod_mem _ fun a ha => ?_
            have hale := hnwl Ly hLy_ne hLy_mem hLy_ch a ha
            rw [hLy_prod, hlen_y] at hale
            rcases hLy_mem a ha with rfl | rfl | rfl | rfl
            · exact Subgroup.subset_closure (by simp)
            · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
            · omega
            · rw [wLen_inv] at hale; omega
          rw [Subgroup.mem_closure_singleton] at hx_in hy_in
          rcases hx_in with ⟨m, hm⟩; rcases hy_in with ⟨k, hk⟩
          apply f2_not_abelian
          rw [← hm, ← hk, ← zpow_add, add_comm, zpow_add]

private lemma aut_commXY_conj (ψ : MulAut F2) :
    ∃ w : F2, ψ commXY = w * commXY * w⁻¹ ∨ ψ commXY = w * commXY⁻¹ * w⁻¹ := by
  have hgen : Subgroup.closure ({ψ x₀, ψ y₀} : Set F2) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hpre : ψ.symm z ∈ Subgroup.closure ({x₀, y₀} : Set F2) := by
      have htop : Subgroup.closure ({x₀, y₀} : Set F2) = ⊤ := by
        rw [eq_top_iff]
        intro w _
        rw [← FreeGroup.mk_toWord (x := w)]
        induction w.toWord with
        | nil => exact Subgroup.one_mem _
        | cons hd tl ih =>
            rcases hd with ⟨i, b⟩
            have hmk : FreeGroup.mk ((i, b) :: tl) =
                (if b then FreeGroup.of i else (FreeGroup.of i)⁻¹) * FreeGroup.mk tl := by
              cases b <;> rfl
            rw [hmk]
            refine Subgroup.mul_mem _ ?_ ih
            fin_cases i <;> cases b
            · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [x₀]))
            · exact Subgroup.subset_closure (by simp [x₀])
            · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [y₀]))
            · exact Subgroup.subset_closure (by simp [y₀])
      rw [htop]; trivial
    have hmap : ψ (ψ.symm z) ∈ Subgroup.map ψ.toMonoidHom (Subgroup.closure ({x₀, y₀} : Set F2)) :=
      ⟨ψ.symm z, hpre, rfl⟩
    rw [MulEquiv.apply_symm_apply, MonoidHom.map_closure, Set.image_pair] at hmap
    exact hmap
  have hc := nielsen_rank2 (ψ x₀) (ψ y₀) hgen
  simpa [CommConj, commXY, map_mul, map_inv] using hc

/-! ### Part 3: Finite `p`-group `Unit4 (ZMod (p^2))` and degree-4 obstruction -/

private inductive Mon4 : Type
  | e : Mon4
  | m1 : Bool → Mon4
  | m2 : Bool → Bool → Mon4
  | m3 : Bool → Bool → Bool → Mon4
  | m4 : Bool → Bool → Bool → Bool → Mon4
  deriving DecidableEq

private def algMul {R : Type*} [CommRing R] (f g : Mon4 → R) : Mon4 → R
  | .e => f .e * g .e
  | .m1 a => f .e * g (.m1 a) + f (.m1 a) * g .e
  | .m2 a b => f .e * g (.m2 a b) + f (.m1 a) * g (.m1 b) + f (.m2 a b) * g .e
  | .m3 a b c =>
      f .e * g (.m3 a b c) + f (.m1 a) * g (.m2 b c) +
      f (.m2 a b) * g (.m1 c) + f (.m3 a b c) * g .e
  | .m4 a b c d =>
      f .e * g (.m4 a b c d) + f (.m1 a) * g (.m3 b c d) +
      f (.m2 a b) * g (.m2 c d) + f (.m3 a b c) * g (.m1 d) +
      f (.m4 a b c d) * g .e

private def algOne {R : Type*} [CommRing R] : Mon4 → R
  | .e => 1
  | _ => 0

private def algInv {R : Type*} [CommRing R] (f : Mon4 → R) : Mon4 → R
  | .e => 1
  | .m1 a => -f (.m1 a)
  | .m2 a b => -f (.m2 a b) + f (.m1 a) * f (.m1 b)
  | .m3 a b c =>
      -f (.m3 a b c) + f (.m1 a) * f (.m2 b c) + f (.m2 a b) * f (.m1 c) -
      f (.m1 a) * f (.m1 b) * f (.m1 c)
  | .m4 a b c d =>
      -f (.m4 a b c d) + f (.m1 a) * f (.m3 b c d) + f (.m2 a b) * f (.m2 c d) +
      f (.m3 a b c) * f (.m1 d) - f (.m1 a) * f (.m1 b) * f (.m2 c d) -
      f (.m1 a) * f (.m2 b c) * f (.m1 d) - f (.m2 a b) * f (.m1 c) * f (.m1 d) +
      f (.m1 a) * f (.m1 b) * f (.m1 c) * f (.m1 d)

private abbrev Unit4 (R : Type*) [CommRing R] : Type _ :=
  { f : Mon4 → R // f .e = 1 }

private instance {R : Type*} [CommRing R] : Group (Unit4 R) where
  mul f g := ⟨algMul f.1 g.1, by simp [algMul, f.2, g.2]⟩
  mul_assoc f g h := by
    apply Subtype.ext; funext m
    change algMul (algMul f.1 g.1) h.1 m = algMul f.1 (algMul g.1 h.1) m
    cases m <;> simp only [algMul] <;> ring
  one := ⟨algOne, rfl⟩
  one_mul f := by
    apply Subtype.ext; funext m
    change algMul algOne f.1 m = f.1 m
    cases m <;> simp only [algMul, algOne] <;> ring
  mul_one f := by
    apply Subtype.ext; funext m
    change algMul f.1 algOne m = f.1 m
    cases m <;> simp only [algMul, algOne] <;> ring
  inv f := ⟨algInv f.1, rfl⟩
  inv_mul_cancel f := by
    apply Subtype.ext; funext m
    change algMul (algInv f.1) f.1 m = algOne m
    cases m <;> simp only [algMul, algInv, algOne, f.2] <;> ring

private abbrev mon4NonE : Type :=
  Bool ⊕ (Bool × Bool) ⊕ (Bool × Bool × Bool) ⊕ (Bool × Bool × Bool × Bool)

private def mon4NonEToMon4 : mon4NonE → { m : Mon4 // m ≠ Mon4.e }
  | .inl a => ⟨.m1 a, by intro h; cases h⟩
  | .inr (.inl (a, b)) => ⟨.m2 a b, by intro h; cases h⟩
  | .inr (.inr (.inl (a, b, c))) => ⟨.m3 a b c, by intro h; cases h⟩
  | .inr (.inr (.inr (a, b, c, d))) => ⟨.m4 a b c d, by intro h; cases h⟩

private def unit4EquivFun (R : Type*) [CommRing R] : Unit4 R ≃ (mon4NonE → R) where
  toFun f x := f.1 (mon4NonEToMon4 x).1
  invFun g := ⟨fun m =>
    match m with
    | .e => 1
    | .m1 a => g (.inl a)
    | .m2 a b => g (.inr (.inl (a, b)))
    | .m3 a b c => g (.inr (.inr (.inl (a, b, c))))
    | .m4 a b c d => g (.inr (.inr (.inr (a, b, c, d)))), rfl⟩
  left_inv f := by
    apply Subtype.ext; funext m
    cases m
    · exact f.2.symm
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv g := by
    funext x
    rcases x with a | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c, d⟩ <;> rfl

private lemma card_unit4_zmod (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (Unit4 (ZMod (p ^ 2))) = p ^ 60 := by
  have hne : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  rw [Nat.card_congr (unit4EquivFun (ZMod (p ^ 2))), Nat.card_fun]
  have hcard_mon : Nat.card mon4NonE = 30 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hcard_mon, Nat.card_eq_fintype_card, ZMod.card (p ^ 2), ← pow_mul]

private def genX (R : Type*) [CommRing R] : Unit4 R :=
  ⟨fun m => match m with | .e => 1 | .m1 false => 1 | _ => 0, rfl⟩

private def genY (R : Type*) [CommRing R] : Unit4 R :=
  ⟨fun m => match m with | .e => 1 | .m1 true => 1 | _ => 0, rfl⟩

private def magnusHom (R : Type*) [CommRing R] : F2 →* Unit4 R :=
  FreeGroup.lift fun i : Fin 2 => if i = 0 then genX R else genY R

private def magnusNormalPIndex (p : ℕ) [hp : Fact p.Prime] : NormalPIndex p where
  toSubgroup := (magnusHom (ZMod (p ^ 2))).ker
  normal := MonoidHom.normal_ker _
  index_eq_pow := by
    have hcard : (magnusHom (ZMod (p ^ 2))).ker.index ∣ p ^ 60 := by
      rw [Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange (magnusHom (ZMod (p ^ 2)))).toEquiv,
        ← card_unit4_zmod p]
      exact Subgroup.card_subgroup_dvd_card (magnusHom (ZMod (p ^ 2))).range
    rcases (Nat.dvd_prime_pow hp.out).mp hcard with ⟨m, _, hm⟩
    exact ⟨m, hm⟩

private lemma unit4_lcs5_bot {R : Type*} [CommRing R] :
    (⊤ : Subgroup (Unit4 R)).lowerCentralSeries 4 = ⊥ := by
  -- Every commutator of elements at filtration depth d₁, d₂ has depth ≥ d₁ + d₂!
  let fil : ℕ → Subgroup (Unit4 R) := fun d =>
    { carrier := { f |
        (1 ≤ d → ∀ a, f.1 (.m1 a) = 0) ∧
        (2 ≤ d → ∀ a b, f.1 (.m2 a b) = 0) ∧
        (3 ≤ d → ∀ a b c, f.1 (.m3 a b c) = 0) ∧
        (4 ≤ d → ∀ a b c d', f.1 (.m4 a b c d') = 0) }
      one_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
      mul_mem' := by
        rintro f g ⟨hf1, hf2, hf3, hf4⟩ ⟨hg1, hg2, hg3, hg4⟩
        refine ⟨fun h1 a => ?_, fun h2 a b => ?_, fun h3 a b c => ?_, fun h4 a b c d' => ?_⟩
        · change algMul f.1 g.1 (.m1 a) = 0
          simp [algMul, f.2, g.2, hf1 h1, hg1 h1]
        · change algMul f.1 g.1 (.m2 a b) = 0
          simp [algMul, f.2, g.2, hf1 (by omega), hg1 (by omega), hf2 h2, hg2 h2]
        · change algMul f.1 g.1 (.m3 a b c) = 0
          simp [algMul, f.2, g.2, hf1 (by omega), hg1 (by omega), hf2 (by omega), hg2 (by omega),
            hf3 h3, hg3 h3]
        · change algMul f.1 g.1 (.m4 a b c d') = 0
          simp [algMul, f.2, g.2, hf1 (by omega), hg1 (by omega), hf2 (by omega), hg2 (by omega),
            hf3 (by omega), hg3 (by omega), hf4 h4, hg4 h4]
      inv_mem' := by
        rintro f ⟨hf1, hf2, hf3, hf4⟩
        refine ⟨fun h1 a => ?_, fun h2 a b => ?_, fun h3 a b c => ?_, fun h4 a b c d' => ?_⟩
        · change algInv f.1 (.m1 a) = 0
          simp [algInv, hf1 h1]
        · change algInv f.1 (.m2 a b) = 0
          simp [algInv, hf1 (by omega), hf2 h2]
        · change algInv f.1 (.m3 a b c) = 0
          simp [algInv, hf1 (by omega), hf2 (by omega), hf3 h3]
        · change algInv f.1 (.m4 a b c d') = 0
          simp [algInv, hf1 (by omega), hf2 (by omega), hf3 (by omega), hf4 h4] }
  have hcomm : ∀ (d : ℕ) (f g : Unit4 R), f ∈ fil d → f * g * f⁻¹ * g⁻¹ ∈ fil (d + 1) := by
    intro d f g ⟨hf1, hf2, hf3, hf4⟩
    refine ⟨fun h1 a => ?_, fun h2 a b => ?_, fun h3 a b c => ?_, fun h4 a b c d' => ?_⟩
    · change algMul (algMul (algMul f.1 g.1) (algInv f.1)) (algInv g.1) (.m1 a) = 0
      simp only [algMul, algInv, f.2, g.2]; ring
    · change algMul (algMul (algMul f.1 g.1) (algInv f.1)) (algInv g.1) (.m2 a b) = 0
      simp only [algMul, algInv, f.2, g.2, hf1 (by omega)]; ring
    · change algMul (algMul (algMul f.1 g.1) (algInv f.1)) (algInv g.1) (.m3 a b c) = 0
      simp only [algMul, algInv, f.2, g.2, hf1 (by omega), hf2 (by omega)]; ring
    · change algMul (algMul (algMul f.1 g.1) (algInv f.1)) (algInv g.1) (.m4 a b c d') = 0
      simp only [algMul, algInv, f.2, g.2, hf1 (by omega), hf2 (by omega), hf3 (by omega)]; ring
  have hle : ∀ k : ℕ, (⊤ : Subgroup (Unit4 R)).lowerCentralSeries k ≤ fil k := by
    intro k
    induction k with
    | zero => intro f _; refine ⟨by omega, by omega, by omega, by omega⟩
    | succ n ih =>
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
        intro f hf g _
        exact hcomm n f g (ih hf)
  rw [eq_bot_iff]
  intro f hf
  rcases hle 4 hf with ⟨h1, h2, h3, h4⟩
  rw [Subgroup.mem_bot]
  apply Subtype.ext; funext m
  cases m
  · exact f.2
  · exact h1 (by omega) _
  · exact h2 (by omega) _ _
  · exact h3 (by omega) _ _ _
  · exact h4 (by omega) _ _ _ _

private lemma magnus_lcs4_le (p : ℕ) [Fact p.Prime] :
    (⊤ : Subgroup F2).lowerCentralSeries 4 ≤ (magnusNormalPIndex p).toSubgroup := by
  intro w hw
  have hmem : magnusHom (ZMod (p ^ 2)) w ∈
      (⊤ : Subgroup (Unit4 (ZMod (p ^ 2)))).lowerCentralSeries 4 :=
    map_lcs_le (magnusHom (ZMod (p ^ 2))) 4 ⟨w, hw, rfl⟩
  rw [unit4_lcs5_bot, Subgroup.mem_bot] at hmem
  exact hmem

private def tabXYZ : Unit4 ℤ :=
  ⟨fun m => match m with
    | .e => 1
    | .m1 false => 1
    | .m1 true => 1
    | .m2 false true => 1
    | _ => 0, rfl⟩

private def tabV3PhiyZ : Unit4 ℤ :=
  ⟨fun m => match m with
    | .e => 1
    | .m1 false => -1
    | .m2 false false => 1
    | .m2 false true => -2
    | .m2 true false => 2
    | .m3 false false false => -1
    | .m3 false false true => 2
    | .m3 true false false => -2
    | .m3 true false true => 2
    | .m3 true true false => -2
    | .m4 false false false false => 1
    | .m4 false false false true => -4
    | .m4 false false true false => 6
    | .m4 false false true true => 2
    | .m4 false true false false => -6
    | .m4 false true false true => -3
    | .m4 false true true false => -1
    | .m4 true false false false => 4
    | .m4 true false false true => -3
    | .m4 true false true false => 5
    | .m4 true true false true => -2
    | .m4 true true true false => 2
    | _ => 0, rfl⟩

private def tabCZ : Unit4 ℤ :=
  ⟨fun m => match m with
    | .e => 1
    | .m2 false true => 1
    | .m2 true false => -1
    | .m3 false true false => -1
    | .m3 false true true => -1
    | .m3 true false false => 1
    | .m3 true false true => 1
    | .m4 false true false false => 1
    | .m4 false true false true => 1
    | .m4 false true true true => 1
    | .m4 true false false false => -1
    | .m4 true false false true => -1
    | .m4 true false true true => -1
    | _ => 0, rfl⟩

private def tabPhiyZ : Unit4 ℤ :=
  ⟨fun m => match m with
    | .e => 1
    | .m1 false => -1
    | .m1 true => -1
    | .m2 false false => 1
    | .m2 false true => -1
    | .m2 true false => 2
    | .m2 true true => 1
    | .m3 false false false => -1
    | .m3 false true false => 2
    | .m3 false true true => 1
    | .m3 true false false => -3
    | .m3 true true false => -2
    | .m3 true true true => -1
    | .m4 false false false false => 1
    | .m4 false true false false => -3
    | .m4 false true true false => -2
    | .m4 false true true true => -1
    | .m4 true false false false => 4
    | .m4 true true false false => 3
    | .m4 true true true false => 2
    | .m4 true true true true => 1
    | _ => 0, rfl⟩

private def tabV1Z : Unit4 ℤ :=
  ⟨fun m => match m with
    | .e => 1
    | .m1 true => 1
    | .m2 false true => -1
    | .m2 true false => 1
    | .m3 false false true => 1
    | .m3 false true false => -1
    | .m3 false true true => -1
    | .m3 true false true => 2
    | .m3 true true false => -1
    | .m4 false false false true => -1
    | .m4 false false true false => 1
    | .m4 false true false true => 1
    | .m4 false true true true => 1
    | .m4 true false false true => -1
    | .m4 true false true false => -1
    | .m4 true false true true => -2
    | .m4 true true false false => 1
    | .m4 true true false true => 1
    | _ => 0, rfl⟩

private def tabV2Z : Unit4 ℤ :=
  ⟨fun m => match m with
    | .e => 1
    | .m1 true => 1
    | .m2 false true => -1
    | .m2 true false => 1
    | .m3 false false true => 2
    | .m3 false true false => -3
    | .m3 false true true => -2
    | .m3 true false false => 1
    | .m3 true false true => 4
    | .m3 true true false => -2
    | .m4 false false false true => -3
    | .m4 false false true false => 5
    | .m4 false false true true => 2
    | .m4 false true false false => -2
    | .m4 false true false true => -3
    | .m4 false true true false => 1
    | .m4 false true true true => 1
    | .m4 true false false true => -1
    | .m4 true false true false => 1
    | .m4 true false true true => -1
    | .m4 true true false true => -1
    | .m4 true true true false => 1
    | _ => 0, rfl⟩

private def tabV3Z : Unit4 ℤ :=
  ⟨fun m => match m with
    | .e => 1
    | .m1 true => 1
    | .m2 false true => -1
    | .m2 true false => 1
    | .m3 false false true => 2
    | .m3 false true false => -3
    | .m3 false true true => -2
    | .m3 true false false => 1
    | .m3 true false true => 4
    | .m3 true true false => -2
    | .m4 false false false true => -4
    | .m4 false false true false => 8
    | .m4 false false true true => 4
    | .m4 false true false false => -5
    | .m4 false true false true => -7
    | .m4 false true true false => 1
    | .m4 true false false false => 1
    | .m4 true false false true => -1
    | .m4 true false true false => 5
    | .m4 true false true true => 2
    | .m4 true true false false => -2
    | .m4 true true false true => -4
    | .m4 true true true false => 2
    | _ => 0, rfl⟩

private def tabAcZ : Unit4 ℤ :=
  ⟨fun m => match m with
    | .e => 1
    | .m2 false true => 1
    | .m2 true false => -1
    | .m3 false false true => -2
    | .m3 false true false => 3
    | .m3 false true true => 2
    | .m3 true false false => -1
    | .m3 true false true => -5
    | .m3 true true false => 3
    | .m4 false false false true => 4
    | .m4 false false true false => -8
    | .m4 false false true true => -4
    | .m4 false true false false => 5
    | .m4 false true false true => 8
    | .m4 false true true false => -2
    | .m4 true false false false => -1
    | .m4 true false false true => 2
    | .m4 true false true false => -7
    | .m4 true false true true => -4
    | .m4 true true false false => 3
    | .m4 true true false true => 9
    | .m4 true true true false => -5
    | _ => 0, rfl⟩

private def castUnit4 (R : Type*) [CommRing R] : Unit4 ℤ →* Unit4 R where
  toFun u := ⟨fun m => (u.1 m : R), by simp [u.2]⟩
  map_one' := by
    apply Subtype.ext; funext m
    show ((algOne m : ℤ) : R) = algOne m
    cases m <;> simp [algOne]
  map_mul' u v := by
    apply Subtype.ext; funext m
    show ((algMul u.1 v.1 m : ℤ) : R) = algMul (fun x => (u.1 x : R)) (fun x => (v.1 x : R)) m
    cases m <;> simp only [algMul, Int.cast_add, Int.cast_mul]

private lemma magnusHom_eq_castUnit4 (R : Type*) [CommRing R] (w : F2) :
    magnusHom R w = castUnit4 R (magnusHom ℤ w) := by
  have heq : magnusHom R = (castUnit4 R).comp (magnusHom ℤ) := by
    apply FreeGroup.ext_hom; intro i; fin_cases i
    · apply Subtype.ext; funext m; cases m with
      | e => simp [magnusHom, castUnit4, genX]
      | m1 a => cases a <;> simp [magnusHom, castUnit4, genX]
      | m2 _ _ => simp [magnusHom, castUnit4, genX]
      | m3 _ _ _ => simp [magnusHom, castUnit4, genX]
      | m4 _ _ _ _ => simp [magnusHom, castUnit4, genX]
    · have h01 : (1 : Fin 2) ≠ 0 := by decide
      apply Subtype.ext; funext m; cases m with
      | e => simp [magnusHom, castUnit4, genY, h01]
      | m1 a => cases a <;> simp [magnusHom, castUnit4, genY, h01]
      | m2 _ _ => simp [magnusHom, castUnit4, genY, h01]
      | m3 _ _ _ => simp [magnusHom, castUnit4, genY, h01]
      | m4 _ _ _ _ => simp [magnusHom, castUnit4, genY, h01]
  exact DFunLike.congr_fun heq w

private lemma magnusHom_commXY_int : magnusHom ℤ commXY = tabCZ := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hXZ : magnusHom ℤ x₀ = genX ℤ := by simp [magnusHom, x₀]
  have hYZ : magnusHom ℤ y₀ = genY ℤ := by simp [magnusHom, y₀, h01]
  have hXY : genX ℤ * genY ℤ = tabXYZ := by
    apply Subtype.ext; funext m
    cases m with
    | e => rfl
    | m1 a => cases a <;> rfl
    | m2 a b => cases a <;> cases b <;> rfl
    | m3 a b c' => cases a <;> cases b <;> cases c' <;> rfl
    | m4 a b c' d' => cases a <;> cases b <;> cases c' <;> cases d' <;> rfl
  rw [commXY, map_mul, map_mul, map_mul, map_inv, map_inv, hXZ, hYZ, hXY]
  apply Subtype.ext; funext m
  cases m with
  | e => rfl
  | m1 a => cases a <;> rfl
  | m2 a b => cases a <;> cases b <;> rfl
  | m3 a b c' => cases a <;> cases b <;> cases c' <;> rfl
  | m4 a b c' d' => cases a <;> cases b <;> cases c' <;> cases d' <;> rfl

private lemma magnusHom_target_int :
    magnusHom ℤ (hEnd (σEnd (gEnd 3 commXY))) = tabAcZ := by
  let φZ : F2 →* Unit4 ℤ := (magnusHom ℤ).comp (hEnd.comp σEnd)
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hXZ : magnusHom ℤ x₀ = genX ℤ := by simp [magnusHom, x₀]
  have hYZ : magnusHom ℤ y₀ = genY ℤ := by simp [magnusHom, y₀, h01]
  have hφZ_x : φZ x₀ = genY ℤ := by
    change magnusHom ℤ (hEnd (σEnd x₀)) = genY ℤ
    have h1 : σEnd x₀ = y₀ := by simp [σEnd, x₀]
    have h2 : hEnd y₀ = y₀ := by simp [hEnd, y₀, h01]
    rw [h1, h2, hYZ]
  have hφZ_y : φZ y₀ = tabPhiyZ := by
    change magnusHom ℤ (hEnd (σEnd y₀)) = tabPhiyZ
    have h1 : σEnd y₀ = y₀⁻¹ * x₀⁻¹ := by simp [σEnd, y₀, h01]
    have h2 : hEnd y₀ = y₀ := by simp [hEnd, y₀, h01]
    have h3 : hEnd x₀ = x₀ * commXY := by simp [hEnd, x₀]
    rw [h1, map_mul, map_inv, map_inv, h2, h3, map_mul, map_inv, map_inv, map_mul,
      hYZ, hXZ, magnusHom_commXY_int]
    apply Subtype.ext; funext m
    cases m with
    | e => rfl
    | m1 a => cases a <;> rfl
    | m2 a b => cases a <;> cases b <;> rfl
    | m3 a b c' => cases a <;> cases b <;> cases c' <;> rfl
    | m4 a b c' d' => cases a <;> cases b <;> cases c' <;> cases d' <;> rfl
  have hv1 : φZ (uWord 1) = tabV1Z := by
    simp only [uWord, map_mul, map_inv, hφZ_x, hφZ_y]
    apply Subtype.ext; funext m
    cases m with
    | e => rfl
    | m1 a => cases a <;> rfl
    | m2 a b => cases a <;> cases b <;> rfl
    | m3 a b c' => cases a <;> cases b <;> cases c' <;> rfl
    | m4 a b c' d' => cases a <;> cases b <;> cases c' <;> cases d' <;> rfl
  have hv2 : φZ (uWord 2) = tabV2Z := by
    rw [show uWord 2 = x₀ * (uWord 1 * y₀ * (uWord 1)⁻¹ * y₀⁻¹)⁻¹ from rfl]
    simp only [map_mul, map_inv, hφZ_x, hφZ_y, hv1]
    apply Subtype.ext; funext m
    cases m with
    | e => rfl
    | m1 a => cases a <;> rfl
    | m2 a b => cases a <;> cases b <;> rfl
    | m3 a b c' => cases a <;> cases b <;> cases c' <;> rfl
    | m4 a b c' d' => cases a <;> cases b <;> cases c' <;> cases d' <;> rfl
  have hv3 : φZ (uWord 3) = tabV3Z := by
    rw [show uWord 3 = x₀ * (uWord 2 * y₀ * (uWord 2)⁻¹ * y₀⁻¹)⁻¹ from rfl]
    simp only [map_mul, map_inv, hφZ_x, hφZ_y, hv2]
    apply Subtype.ext; funext m
    cases m with
    | e => rfl
    | m1 a => cases a <;> rfl
    | m2 a b => cases a <;> cases b <;> rfl
    | m3 a b c' => cases a <;> cases b <;> cases c' <;> rfl
    | m4 a b c' d' => cases a <;> cases b <;> cases c' <;> cases d' <;> rfl
  have hv3p : tabV3Z * tabPhiyZ = tabV3PhiyZ := by
    apply Subtype.ext; funext m
    cases m with
    | e => rfl
    | m1 a => cases a <;> rfl
    | m2 a b => cases a <;> cases b <;> rfl
    | m3 a b c' => cases a <;> cases b <;> cases c' <;> rfl
    | m4 a b c' d' => cases a <;> cases b <;> cases c' <;> cases d' <;> rfl
  have hg3x : gEnd 3 x₀ = uWord 3 := by simp [gEnd, x₀]
  have hg3y : gEnd 3 y₀ = y₀ := by simp [gEnd, y₀, h01]
  have hcomp : ∀ w : F2, magnusHom ℤ (hEnd (σEnd w)) = φZ w := fun _ => rfl
  rw [hcomp (gEnd 3 commXY)]
  simp only [commXY, map_mul, map_inv, hg3x, hg3y, hv3, hφZ_y, hv3p]
  apply Subtype.ext; funext m
  cases m with
  | e => rfl
  | m1 a => cases a <;> rfl
  | m2 a b => cases a <;> cases b <;> rfl
  | m3 a b c' => cases a <;> cases b <;> cases c' <;> rfl
  | m4 a b c' d' => cases a <;> cases b <;> cases c' <;> cases d' <;> rfl

private lemma not_conj_in_unit4 (p : ℕ) [hp : Fact p.Prime] :
    ∀ g : Unit4 (ZMod (p ^ 2)),
      g * castUnit4 (ZMod (p ^ 2)) tabCZ ≠ castUnit4 (ZMod (p ^ 2)) tabAcZ * g ∧
      g * (castUnit4 (ZMod (p ^ 2)) tabCZ)⁻¹ ≠ castUnit4 (ZMod (p ^ 2)) tabAcZ * g := by
  intro g
  set R := ZMod (p ^ 2)
  set c := castUnit4 R tabCZ
  set ac := castUnit4 R tabAcZ
  have h2ne0 : (2 : R) ≠ 0 := by
    intro h0
    have h4 : 4 ≤ p ^ 2 := by
      have hp2 : 2 ≤ p := hp.out.two_le
      nlinarith
    have hval := congrArg ZMod.val h0
    have hlt : 2 < p ^ 2 := by omega
    rw [ZMod.val_zero, show (2 : R) = ((2 : ℕ) : R) from rfl, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt] at hval
    omega
  have hc_cast : ∀ m : Mon4, c.1 m = (tabCZ.1 m : R) := fun _ => rfl
  have hac_cast : ∀ m : Mon4, ac.1 m = (tabAcZ.1 m : R) := fun _ => rfl
  constructor
  · intro heq
    have h_fft := congrArg (fun u : Unit4 R => u.1 (.m3 false false true)) heq
    have h_ffft := congrArg (fun u : Unit4 R => u.1 (.m4 false false false true)) heq
    have h_fftf := congrArg (fun u : Unit4 R => u.1 (.m4 false false true false)) heq
    change algMul g.1 c.1 (.m3 false false true) = algMul ac.1 g.1 (.m3 false false true) at h_fft
    change algMul g.1 c.1 (.m4 false false false true) =
      algMul ac.1 g.1 (.m4 false false false true) at h_ffft
    change algMul g.1 c.1 (.m4 false false true false) =
      algMul ac.1 g.1 (.m4 false false true false) at h_fftf
    simp only [algMul, g.2, hc_cast, hac_cast, tabCZ, tabAcZ] at h_fft h_ffft h_fftf
    push_cast at h_fft h_ffft h_fftf
    have h1 : g.1 (.m1 false) = -2 := by
      have := congrArg (fun x : R => x - g.1 (.m3 false false true)) h_fft
      simpa using this
    have h2 : g.1 (.m2 false false) = 4 := by
      have := congrArg (fun x : R => x - g.1 (.m4 false false false true)) h_ffft
      simpa using this
    have h3 : -g.1 (.m1 false) - g.1 (.m2 false false) = -2 * g.1 (.m1 false) - 8 := by
      have hsub := congrArg (fun x : R => x - g.1 (.m4 false false true false)) h_fftf
      calc -g.1 (.m1 false) - g.1 (.m2 false false)
          = (1 * 0 + g.1 (.m1 false) * -1 + g.1 (.m2 false false) * -1 +
              g.1 (.m3 false false true) * 0 + g.1 (.m4 false false true false) * 1) -
              g.1 (.m4 false false true false) := by ring
        _ = (1 * g.1 (.m4 false false true false) + 0 * g.1 (.m3 false true false) +
              0 * g.1 (.m2 true false) + -2 * g.1 (.m1 false) + -8 * 1) -
              g.1 (.m4 false false true false) := hsub
        _ = -2 * g.1 (.m1 false) - 8 := by ring
    rw [h1, h2] at h3
    apply h2ne0
    calc (2 : R) = (-(-2 : R) - 4) - (-2 * (-2 : R) - 8) := by ring
      _ = (-2 * (-2 : R) - 8) - (-2 * (-2 : R) - 8) := by rw [h3]
      _ = 0 := by ring
  · intro heq
    have h_ft := congrArg (fun u : Unit4 R => u.1 (.m2 false true)) heq
    change algMul g.1 (algInv c.1) (.m2 false true) = algMul ac.1 g.1 (.m2 false true) at h_ft
    simp only [algMul, algInv, g.2, hc_cast, hac_cast, tabCZ, tabAcZ] at h_ft
    push_cast at h_ft
    apply h2ne0
    calc (2 : R) = (1 * g.1 (.m2 false true) + 0 * g.1 (.m1 true) + 1 * 1) -
            (1 * (-1 + 0 * 0) + g.1 (.m1 false) * -0 + g.1 (.m2 false true) * 1) := by ring
      _ = (1 * (-1 + 0 * 0) + g.1 (.m1 false) * -0 + g.1 (.m2 false true) * 1) -
            (1 * (-1 + 0 * 0) + g.1 (.m1 false) * -0 + g.1 (.m2 false true) * 1) := by rw [← h_ft]
      _ = 0 := by ring

private lemma αAut_not_in_closure (p : ℕ) [Fact p.Prime] :
    ¬ InClosureOutF2 p (αAut p) := by
  intro hin
  let N₀ := magnusNormalPIndex p
  rcases hin N₀ with ⟨ψ, g, hψ⟩
  have hcomm := hψ commXY
  have hα_comm : ((αAut p).toMulAut (canonMap p commXY)).1 N₀ =
      QuotientGroup.mk (hEnd (σEnd (gEnd 3 commXY))) := by
    change (liftEnd p hEnd (liftEnd p σEnd (hInv p (canonMap p commXY)))).1 N₀ = _
    rw [← liftEnd_comp]
    let M := comapNormalPIndex p (hEnd.comp σEnd) N₀
    change QuotientGroup.map _ _ _ _ ((liftEnd p (gEnd (lcsClass p M)) (canonMap p commXY)).1 M) = _
    have h4M : (⊤ : Subgroup F2).lowerCentralSeries (3 + 1) ≤ M.toSubgroup := by
      intro w hw
      show (hEnd.comp σEnd) w ∈ N₀.toSubgroup
      exact magnus_lcs4_le p (map_lcs_le (hEnd.comp σEnd) 4 ⟨w, hw, rfl⟩)
    rw [liftEnd_gEnd_eq_at p M (lcsClass p M) 3 (lcs_le_of_lcsClass p M) h4M (canonMap p commXY)]
    rfl
  rw [hα_comm] at hcomm
  rcases QuotientGroup.mk_surjective (g.1 N₀) with ⟨gw, hgw⟩
  rw [← hgw] at hcomm
  have hmag_t : magnusHom (ZMod (p ^ 2)) (hEnd (σEnd (gEnd 3 commXY))) =
      castUnit4 (ZMod (p ^ 2)) tabAcZ := by
    rw [magnusHom_eq_castUnit4, magnusHom_target_int]
  have hmag_c : magnusHom (ZMod (p ^ 2)) commXY =
      castUnit4 (ZMod (p ^ 2)) tabCZ := by
    rw [magnusHom_eq_castUnit4, magnusHom_commXY_int]
  generalize htw : hEnd (σEnd (gEnd 3 commXY)) = target at hcomm hmag_t
  have hq_eq : (QuotientGroup.mk target : F2 ⧸ (magnusHom (ZMod (p ^ 2))).ker) =
      QuotientGroup.mk (gw * ψ commXY * gw⁻¹) := by
    have hc : (canonMap p (ψ commXY)).1 N₀ = QuotientGroup.mk (ψ commXY) := rfl
    rw [hc, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at hcomm
    exact hcomm
  have hmag_eq : magnusHom (ZMod (p ^ 2)) target =
      magnusHom (ZMod (p ^ 2)) (gw * ψ commXY * gw⁻¹) := by
    have hmem : target⁻¹ * (gw * ψ commXY * gw⁻¹) ∈ (magnusHom (ZMod (p ^ 2))).ker :=
      QuotientGroup.eq.mp hq_eq
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hmem
    exact hmem
  rw [hmag_t] at hmag_eq
  rcases aut_commXY_conj ψ with ⟨w, h1 | h2⟩
  · rw [h1, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hmag_c] at hmag_eq
    let gU := magnusHom (ZMod (p ^ 2)) (gw * w)
    have hconj : gU * castUnit4 (ZMod (p ^ 2)) tabCZ =
        castUnit4 (ZMod (p ^ 2)) tabAcZ * gU := by
      simp only [gU, map_mul]
      rw [hmag_eq]
      group
    exact (not_conj_in_unit4 p gU).1 hconj
  · rw [h2, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, hmag_c] at hmag_eq
    let gU := magnusHom (ZMod (p ^ 2)) (gw * w)
    have hconj : gU * (castUnit4 (ZMod (p ^ 2)) tabCZ)⁻¹ =
        castUnit4 (ZMod (p ^ 2)) tabAcZ * gU := by
      simp only [gU, map_mul]
      rw [hmag_eq]
      group
    exact (not_conj_in_unit4 p gU).2 hconj

/-! ### Part 4: Main theorem -/

lemma main_proof : ∀ (p : ℕ) [Fact p.Prime],
    ∃ φ : ContMulAut p,
      HasFiniteOrderOut p φ ∧
      ¬ InClosureOutF2 p φ ∧
      HasAbelianizationDetOne p φ := fun p _ =>
  ⟨αAut p, αAut_finite_order p, αAut_not_in_closure p, αAut_ab_det_one p⟩

end Proof

end OMA.S_mo_212206

theorem OMA.solution : type_of% @OMA.S_mo_212206.main :=
  OMA.S_mo_212206.main_proof
