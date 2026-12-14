import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H2_R2
/-!
Mordell-Weil finite generation for the requested reduction step.
Reused from the merged main proof
proofs/EllipticCurveRank.RatEllipticCurve._02062_le_density_rank_zero.R1.H2.lean,
main commit 0c7c846c7687eee3d969604d6ac182f8461f74a6, credit Karataam.
The Mordell-Weil development is reused from the merged proof
proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H1.lean, credit nijv.
Original source: MichaelStollBayreuth/EllipticCurves,
commit 2164fb57f067b75cd515029cddb2be50fd059983,
Copyright 2026 Michael Stoll, Apache-2.0.
The empty-S Selmer argument and the finite-valuation quotient replace the general S-integer construction.
The height arguments are backported from Mathlib v4.36.0,
Copyright Michael Stoll and Mathlib contributors, Apache-2.0.
-/
abbrev IsMulFG (M : Type*) [Group M] : Prop := Group.FG M
abbrev IsAddFG (M : Type*) [AddGroup M] : Prop := AddGroup.FG M
noncomputable def Ideal.ramIdxU {S : Type*} [CommRing S] (P : Ideal S) (R : Type*) [CommRing R]
    [Algebra R S] : Nat := Ideal.ramificationIdx' (P.under R) P
instance numberFieldUnitsGroupFG (K : Type*) [Field K] [NumberField K] :
    Group.FG (NumberField.RingOfIntegers K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
namespace WeierstrassCurve.Affine
section
variable {R : Type*} {F : Type*} [CommRing R] [Field F] {W' : Affine R} {W : Affine F} [DecidableEq F]
lemma cw {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
     W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
       ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^2) /
         (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]
lemma eo {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq
lemma fq [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [eo h, sq_eq_zero_iff, negY]
  grind only
lemma gd {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose H
    rw [b₂, b₄, b₆] at H
    grobner
lemma iw {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (fq h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [eo h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [eo h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h
end
namespace Point
section
variable {F : Type*} [Field F] {W : Affine F}
variable [DecidableEq F]
lemma iz {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← iw h.1 hn, xRep_some]
lemma jc {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, cw hn]
lemma je {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    cw hn]
  grind only [negY]
end
end Point
section
variable {F : Type*} [Field F] {W : Affine F}
lemma jf (x : F) : {P : W.Point | P.xRep = ![x, 1]}.Finite := by
  rcases Set.eq_empty_or_nonempty {P : W.Point | P.xRep = ![x, 1]} with h | h
  · exact h ▸ Set.finite_empty
  choose Q hQ using h
  simp only [Set.mem_setOf_eq] at hQ
  rw [show {P | P.xRep = ![x, 1]} = {Q, -Q} by ext : 1; simp [← hQ, Point.xRep_eq_xRep_iff]]
  simp
lemma jg (x : F) : {P : W.Point | P.xRep 0 = x}.Finite := by
  have : {P : W.Point | P.xRep 0 = x} ⊆ {P | P.xRep = ![x, 1]} ∪ {0} := by
    intro P hP
    match P with
    | 0 => simp
    | .some x' y h => simp_all [Point.xRep_some]
  exact (jf x).union (Set.finite_singleton 0) |>.subset this
end
end WeierstrassCurve.Affine
namespace WeierstrassCurve.Affine.Point
variable {R : Type*} [CommRing R] {W' : Affine R}
lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)
open Nat in
lemma jh (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]
section
variable {F : Type*} [Field F] {W : Affine F}
lemma jo {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring
lemma jq {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [jo]
  ext i : 1
  fin_cases i <;> dsimp <;> ring
variable [DecidableEq F]
private lemma jr (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    rw [jq]
    by_cases H : y = W.negY x y
    · have H' := (fq h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, gd h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (fq h.1).not.mpr H
      exact ⟨_, H', by simp [sym2x, iz h H, mul_div_cancel₀ _ H']⟩
lemma jt (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (addSubMap W · |>.eval <| sym2x P Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.jr
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_comm, sym2x_neg_right] using P.jr
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.jh⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_comm, sym2x_neg_right, sym2x_neg_left] using Q.jh
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq => by grind only [X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [jo, sym2x, jc hP hQ hxPQ,
      je hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp [field] <;> grobner
end
end WeierstrassCurve.Affine.Point
namespace WeierstrassCurve.Affine
open Height
variable {F : Type*} [Field F] [AdmissibleAbsValues F] {W : Affine F}
section
noncomputable def Point.mwHeight (P : W.Point) : Real :=
  logHeight P.xRep
lemma Point.ju (P : W.Point) : P.mwHeight = logHeight P.xRep :=
  (rfl)
lemma Point.jw {P : W.Point} :
    P.mwHeight = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [mwHeight, xRep]
  | some .. => simpa [mwHeight] using (logHeight₁_eq_logHeight _).symm
variable (W)
lemma ko :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (P.mwHeight + Q.mwHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q => ?_⟩
  rw [P.ju, Q.ju, Point.sym2x_eq]
  have H₁ := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]
variable [W.IsElliptic]
theorem oa [DecidableEq F] :
    ∃ C, ∀ (P Q : W.Point),
      |(P + Q).mwHeight + (P - Q).mwHeight - 2 * (P.mwHeight + Q.mwHeight)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := ko W
  obtain ⟨C₂, hC₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q => ?_⟩
  obtain ⟨t, ht₀, ht⟩ := Point.jt P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have hPQ := hC₁ P Q
  have haddsub := hC₁ (P + Q) (P - Q)
  have hC := ht ▸ hC₂ (P.sym2x Q)
  grind only [= abs.eq_1, = max_def]
end
section
instance [Northcott (logHeight₁ (K := F))] : Northcott (Point.mwHeight (F := F) (W := W)) := by
  eta_expand
  simp only [Point.jw]
  rw [← Function.comp_def]
  have : Filter.TendstoCofinite fun P : W.Point => P.xRep 0 :=
    (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr jg
  exact Northcott.comp_of_finite_fibers ..
variable [Northcott (logHeight₁ (K := F))]
end
end WeierstrassCurve.Affine
section
section
section
variable {G H : Type*} [Group G] [Group H]
def MonoidHom.oq {f : G → H} (hf₁ : f 1 = 1)
    (hf : ∀ a b c, a * b * c = 1 → f a * f b * f c = 1) :
    G →* H :=
  .ofMapMulInv f fun x y => by
    have (x : G) : f x⁻¹ = (f x)⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv', ← mul_one (_ * _)]
      nth_rewrite 1 [← hf₁]
      exact hf _ _ _ <| by group
    rw [eq_mul_inv_iff_mul_eq, eq_comm, ← inv_mul_eq_one, ← mul_assoc, ← this]
    exact hf _ _ _ <| by group
lemma Subgroup.oz {f : G →* H} (hf : Function.Injective f)
    (S : Subgroup H) [Finite S] : Finite (S.comap f) :=
  .of_injective (fun x => (⟨f x, x.2⟩ : S)) fun _ _ h =>
    Subtype.ext <| hf <| congrArg Subtype.val h
instance Subgroup.instFinitePi {ι : Type*} [Finite ι] {G : ι → Type*} [(i : ι) → Group (G i)]
    {S : (i : ι) → Subgroup (G i)} [(i : ι) → Finite (S i)] :
    Finite (Subgroup.pi Set.univ S) :=
  .of_injective (fun x i => (⟨x.1 i, x.2 i (Set.mem_univ i)⟩ : S i)) fun _ _ h =>
    Subtype.ext <| funext fun i => congrArg Subtype.val (congrFun h i)
end
section
variable {α : Type*} [Monoid α]
lemma IsUnit.qd {a : α} (h : IsUnit a) (n : Nat) :
    (∃ x, x ^ n = h.unit) ↔ ∃ x, x ^ n = a := by
  refine ⟨fun ⟨x, hx⟩ => ⟨x, ?_⟩, fun ⟨x, hx⟩ => ?_⟩
  · simpa using congrArg Units.val hx
  · cases n with
    | zero => exact ⟨1, Units.ext (by simpa using hx)⟩
    | succ _ => exact ⟨(isUnit_pow_succ_iff.mp (hx ▸ h)).unit, Units.ext hx⟩
theorem Squarefree.map {β : Type*} [Monoid β] (e : α ≃* β) {r : α} (h : Squarefree r) :
    Squarefree (e r) := by
  intro x ⟨c, hc⟩
  have hd : e.symm x * e.symm x ∣ r :=
    ⟨e.symm c, by simpa [mul_assoc] using congrArg e.symm hc⟩
  simpa using (h _ hd).map e
end
section
abbrev Units.modPow (α : Type*) [CommMonoid α] (n : Nat) : Type _ :=
  αˣ ⧸ (powMonoidHom n : αˣ →* αˣ).range
def QuotientGroup.qo {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : Nat) :
    G ⧸ (powMonoidHom n : G →* G).range ≃* H ⧸ (powMonoidHom n : H →* H).range :=
  QuotientGroup.congr _ _ e <| by
    ext x
    simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨e u, by simp⟩
    · rintro ⟨u, rfl⟩
      exact ⟨e.symm u ^ n, ⟨_, rfl⟩, by simp⟩
namespace Units.modPow
variable {α β : Type*} [CommMonoid α] [CommMonoid β] {a b c : α}
open QuotientGroup
lemma qu (ha : IsUnit a) (n : Nat) :
    (ha.unit : Units.modPow α n) = 1 ↔ ∃ z, z ^ n = a := by
  simp [IsUnit.qd]
lemma qw (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) (n : Nat) :
    (ha.unit : Units.modPow α n) * hb.unit * hc.unit = 1 ↔ ∃ z, z ^ n = a * b * c := by
  simp only [← mk_mul, ← IsUnit.unit_mul]
  exact qu ((ha.mul hb).mul hc) n
lemma mk_eq_one_iff {u : αˣ} (n : Nat) :
    (QuotientGroup.mk u : Units.modPow α n) = 1 ↔ ∃ w : αˣ, w ^ n = u := by
  simp
lemma mk_eq_mk_iff {u v : αˣ} (n : Nat) :
    (QuotientGroup.mk u : Units.modPow α n) = QuotientGroup.mk v ↔ ∃ w : αˣ, v = u * w ^ n := by
  simp only [QuotientGroup.eq, MonoidHom.mem_range, powMonoidHom_apply]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, by rw [hw]; group⟩, fun ⟨w, hw⟩ => ⟨w, by rw [hw]; group⟩⟩
@[simp]
lemma pow_eq_one {n : Nat} (m : Units.modPow α n) : m ^ n = 1 := by
  obtain ⟨u, rfl⟩ := mk'_surjective _ m
  rw [mk'_apply, ← mk_pow]
  exact (mk_eq_one_iff n).mpr ⟨u, rfl⟩
def congr (e : α ≃* β) (n : Nat) : Units.modPow α n ≃* Units.modPow β n :=
  qo (Units.mapEquiv e) n
noncomputable def piEquiv {ι : Type*} (α : ι → Type*) [(i : ι) → CommMonoid (α i)] (n : Nat) :
    Units.modPow ((i : ι) → α i) n ≃* ((i : ι) → Units.modPow (α i) n) :=
  (qo MulEquiv.piUnits n).trans <|
    mulEquivPiModRangePowMonoidHom (fun i => (α i)ˣ) n
end Units.modPow
end
section
end
section
end
section
open Polynomial
variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t a b : L}
lemma Valuation.sw (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a * b) = 1) :
    v a = 1 := by
  refine le_antisymm ha ?_
  calc (1 : Γ) = v a * v b := by rw [← map_mul, hab]
    _ ≤ v a * 1 := by gcongr
    _ = v a := mul_one _
lemma Valuation.tj {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, v (p.coeff i) ≤ 1) (ht : 1 < v t) :
    v (p.eval t) = v t ^ p.natDegree := by
  set n := p.natDegree with hn
  have h0 : v t ≠ 0 := (zero_lt_one.trans ht).ne'
  have heval : p.eval t = (∑ i ∈ Finset.range n, p.coeff i * t ^ i) + t ^ n := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul]
  have hlt : v (∑ i ∈ Finset.range n, p.coeff i * t ^ i) < v (t ^ n) := by
    rw [map_pow]
    refine v.map_sum_lt (pow_ne_zero n h0) fun i hi => ?_
    rw [Finset.mem_range] at hi
    calc v (p.coeff i * t ^ i) ≤ 1 * v t ^ i := by
          rw [map_mul, map_pow]; gcongr; exact hcoeff i hi
      _ = v t ^ i := one_mul _
      _ < v t ^ n := pow_lt_pow_right₀ ht hi
  rw [heval, v.map_add_eq_of_lt_right hlt, map_pow]
lemma Valuation.tw {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, v (p.coeff i) ≤ 1) (hdeg : p.natDegree ≠ 0)
    (heq : p.eval t = 0) :
    v t ≤ 1 := by
  by_contra! hlt
  have h := v.tj hp hcoeff hlt
  rw [heq, map_zero] at h
  exact (zero_lt_one.trans hlt).ne' (pow_eq_zero_iff hdeg |>.mp h.symm)
end
section
open IsDedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
lemma IsDedekindDomain.HeightOneSpectrum.uj {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite := by
  refine ((Support.finite R x).union (Support.finite R x⁻¹)).subset fun v hv => ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_
    rw [Support, Set.mem_ofPred_eq, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact h
  · exact .inl h
lemma IsDedekindDomain.HeightOneSpectrum.vk (v : HeightOneSpectrum R)
    (u : Kˣ) (m : Multiplicative Int) :
    v.valuationOfNeZero u = m ↔ v.valuation K (u : K) = (m : WithZero (Multiplicative Int)) := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]
lemma IsDedekindDomain.HeightOneSpectrum.vq (v : HeightOneSpectrum R)
    {n : Nat} {u z : Kˣ} (h : v.valuation K (u : K) = v.valuation K (z : K) ^ n) :
    (n : Int) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  have hu : v.valuationOfNeZero u = v.valuationOfNeZero z ^ n := by
    rw [vk]
    push_cast
    rw [valuationOfNeZero_eq, h]
  exact ⟨Multiplicative.toAdd (v.valuationOfNeZero z), by rw [hu]; simp [toAdd_pow]⟩
lemma IsDedekindDomain.HeightOneSpectrum.wc (v : HeightOneSpectrum R)
    (n : Nat) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (v.valuationOfNeZero u) : Int) : ZMod n) :=
  rfl
lemma IsDedekindDomain.HeightOneSpectrum.xd
    (v : HeightOneSpectrum R) (n : Nat) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) = 1 ↔
      (n : Int) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  rw [wc, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
variable (R) (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra R B]
def IsDedekindDomain.HeightOneSpectrum.zo (S : Set (HeightOneSpectrum R)) :
    Set (HeightOneSpectrum B) :=
  {w | ∃ v ∈ S, v.asIdeal = w.asIdeal.under R}
instance IsDedekindDomain.HeightOneSpectrum.instLiesOverUnder [Algebra.IsIntegral R B]
    (w : HeightOneSpectrum B) :
    w.asIdeal.LiesOver (w.under R).asIdeal :=
  Ideal.over_under ..
lemma IsDedekindDomain.HeightOneSpectrum.aad [Algebra.IsIntegral R B]
    (S : Set (HeightOneSpectrum R)) (w : HeightOneSpectrum B) :
    w ∈ zo R B S ↔ w.under R ∈ S := by
  refine ⟨fun ⟨v, hv, hva⟩ => ?_, fun hw => ⟨w.under R, hw, rfl⟩⟩
  rwa [show w.under R = v from HeightOneSpectrum.ext hva.symm]
lemma IsDedekindDomain.HeightOneSpectrum.aae [Algebra.IsIntegral R B]
    [Module.IsTorsionFree R B] {S : Set (HeightOneSpectrum R)} (hS : S.Finite) :
    (zo R B S).Finite := by
  have hsub : zo R B S ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum B | w.asIdeal ∈ v.asIdeal.primesOver B} :=
    fun w ⟨v, hv, hva⟩ => Set.mem_biUnion hv ⟨w.isPrime, ⟨hva⟩⟩
  refine (hS.biUnion fun v _ => ?_).subset hsub
  have := v.isMaximal
  exact (IsDedekindDomain.primesOver_finite v.asIdeal B).preimage
    (fun a _ b _ hab => HeightOneSpectrum.ext hab)
def IsDedekindDomain.aal (L : Type*) [Field L] [Algebra B L] [IsFractionRing B L]
    (S : Set (HeightOneSpectrum R)) (n : Nat) : Subgroup (Units.modPow L n) :=
  selmerGroup (R := B) (K := L) (S := HeightOneSpectrum.zo R B S) (n := n)
namespace IsDiscreteValuationRing
variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {A}
end IsDiscreteValuationRing
namespace IsDedekindDomain.HeightOneSpectrum
variable {B C : Type*} [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]
variable {L N : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Field N] [Algebra C N] [IsFractionRing C N]
end IsDedekindDomain.HeightOneSpectrum
end
namespace Polynomial
variable {R : Type*} [CommRing R] {g : R[X]}
section
variable [Nontrivial R] {q : R[X]} {n : Nat}
lemma abh {p : R[X]} (hdeg : p.natDegree ≤ 1)
    {x : R} (hx : p.IsRoot x) :
    ∃ γ, p = C γ * (X - C x) := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, by simp⟩
  have h1 : (X - C x).leadingCoeff * q.leadingCoeff ≠ 0 := by
    rwa [(monic_X_sub_C x).leadingCoeff, one_mul, leadingCoeff_ne_zero]
  rw [natDegree_mul' h1, natDegree_X_sub_C] at hdeg
  refine ⟨q.coeff 0, ?_⟩
  nth_rw 1 [eq_C_of_natDegree_eq_zero (by lia : q.natDegree = 0), mul_comm]
lemma abl (hg : g.Monic) (hdvd : g ∣ q)
    (hq : q.degree < g.degree) : q = 0 :=
  ((modByMonic_eq_self_iff hg).mpr hq).symm.trans <| (modByMonic_eq_zero_iff_dvd hg).mpr hdvd
end
end Polynomial
open Polynomial LinearMap LinearEquiv
namespace AdjoinRoot
variable {R : Type*} [CommRing R] {g : R[X]} {n : Nat}
@[simp]
lemma abo (hg : g.Monic) (q : R[X]) : mk g (q %ₘ g) = mk g q := by
  simpa using mk_leftInverse hg (mk g q)
lemma abr [Nontrivial R] (hg : g.Monic) (a : AdjoinRoot g) :
    ∃ p, p.degree < g.degree ∧ a = mk g p := by
  obtain ⟨q, rfl⟩ := mk_surjective a
  exact ⟨q %ₘ g, degree_modByMonic_lt q hg, (abo hg q).symm⟩
lemma abt [Nontrivial R] (hg : g.Monic) {p q : R[X]}
    (hp : p.degree < g.degree) (hq : q.degree < g.degree) :
    mk g p = mk g q ↔ p = q :=
  ⟨fun h => sub_eq_zero.mp <| abl hg (mk_eq_mk.mp h) <|
    (degree_sub_le p q).trans_lt (max_lt hp hq), fun h => h ▸ rfl⟩
end AdjoinRoot
section
open Polynomial UniqueFactorizationMonoid
namespace Polynomial
variable {K : Type*} [Field K] {f : K[X]}
abbrev Factors (f : K[X]) : Type _ := {p : K[X] // p.Monic ∧ Irreducible p ∧ p ∣ f}
namespace Factors
lemma monic (p : f.Factors) : (p : K[X]).Monic := p.2.1
lemma irreducible (p : f.Factors) : Irreducible (p : K[X]) := p.2.2.1
lemma dvd (p : f.Factors) : (p : K[X]) ∣ f := p.2.2.2
lemma ne_zero (p : f.Factors) : (p : K[X]) ≠ 0 := p.irreducible.ne_zero
lemma separable (hf : f.Separable) (p : f.Factors) : (p : K[X]).Separable :=
  hf.of_dvd p.dvd
lemma mem_normalizedFactors_iff [DecidableEq K] (hf : f ≠ 0) {p : K[X]} :
    p ∈ normalizedFactors f ↔ p.Monic ∧ Irreducible p ∧ p ∣ f := by
  rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff' hf]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂ ▸ monic_normalize h₁.ne_zero, h₁, h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁.normalize_eq_self, h₃⟩⟩
lemma finite (hf : f ≠ 0) : Finite f.Factors := by
  classical
  have h : Finite {p : K[X] // p ∈ normalizedFactors f} :=
    (normalizedFactors f).finite_toSet.to_subtype
  exact .of_injective _
    (Subtype.impEmbedding _ (· ∈ normalizedFactors f)
      fun p hp => (mem_normalizedFactors_iff hf).mpr hp).injective
lemma isCoprime {p q : f.Factors} (hne : p ≠ q) : IsCoprime (p : K[X]) (q : K[X]) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mp <| Ideal.isCoprime_iff_sup_eq.mpr <|
    Ideal.IsMaximal.coprime_of_ne
      (PrincipalIdealRing.isMaximal_of_irreducible p.irreducible)
      (PrincipalIdealRing.isMaximal_of_irreducible q.irreducible)
      fun h => hne <| Subtype.ext <| eq_of_monic_of_associated p.monic q.monic <|
        Ideal.span_singleton_eq_span_singleton.mp h
lemma abu {p q : f.Factors} (hne : p ≠ q) :
    IsCoprime (Ideal.span {(p : K[X])}) (Ideal.span {(q : K[X])}) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mpr (isCoprime hne)
lemma associated_prod [Fintype f.Factors] (hf : f ≠ 0) (hsq : Squarefree f) :
    Associated (∏ p : f.Factors, (p : K[X])) f := by
  classical
  have hprod : ∏ p : f.Factors, (p : K[X]) =
      ∏ p : {p : K[X] // p ∈ (normalizedFactors f).toFinset}, (p : K[X]) :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun p => by
        rw [Multiset.mem_toFinset, mem_normalizedFactors_iff hf]) _ _
      fun x => by rw [Equiv.subtypeEquivRight_apply]
  have hcoe : ∏ p : {p : K[X] // p ∈ (normalizedFactors f).toFinset}, (p : K[X]) =
      ∏ p ∈ (normalizedFactors f).toFinset, p :=
    Finset.prod_coe_sort _ fun x => x
  rw [hprod, hcoe, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hf).mp hsq),
    Multiset.map_id']
  exact prod_normalizedFactors hf
lemma abw (hf : f ≠ 0) (hsq : Squarefree f) :
    Ideal.span {f} = ⨅ p : f.Factors, Ideal.span {(p : K[X])} := by
  have : Fintype f.Factors := @Fintype.ofFinite _ (finite hf)
  rw [Ideal.iInf_span_singleton fun _ _ hpq => isCoprime hpq]
  exact (Ideal.span_singleton_eq_span_singleton.mpr (associated_prod hf hsq)).symm
end Factors
end Polynomial
namespace AdjoinRoot
variable {K : Type*} [Field K] {f : K[X]}
instance instFactIrreducible (p : f.Factors) : Fact (Irreducible (p : K[X])) := ⟨p.irreducible⟩
instance instFiniteDimensional (p : f.Factors) : FiniteDimensional K (AdjoinRoot (p : K[X])) :=
  (powerBasis p.irreducible.ne_zero).finite
instance instNumberField [NumberField K] (p : f.Factors) :
    NumberField (AdjoinRoot (p : K[X])) :=
  .of_module_finite K _
lemma aby (p : f.Factors) : minpoly K (root (p : K[X])) = (p : K[X]) := by
  rw [minpoly_root p.irreducible.ne_zero, p.monic.leadingCoeff, inv_one, map_one, mul_one]
open IntermediateField in
lemma acd (hf : f.Separable) (p : f.Factors) :
    Algebra.IsSeparable K (AdjoinRoot (p : K[X])) := by
  have hsep : IsSeparable K (root (p : K[X])) := by
    rw [IsSeparable, aby p]
    exact p.separable hf
  have htop : K⟮root (p : K[X])⟯ = ⊤ :=
    adjoin_eq_top_of_algebra (F := K) (S := {root (p : K[X])}) adjoinRoot_eq_top
  have h := (isSeparable_adjoin_simple_iff_isSeparable K (AdjoinRoot (p : K[X]))).2 hsep
  rw [htop] at h
  exact (isSeparable_top (F := K) (E := AdjoinRoot (p : K[X]))).mp h
noncomputable def ace (hf : f ≠ 0) (hsq : Squarefree f) :
    AdjoinRoot f ≃ₐ[K] ((p : f.Factors) → AdjoinRoot (p : K[X])) :=
  have : Finite f.Factors := Factors.finite hf
  AlgEquiv.ofRingEquiv (f :=
    (Ideal.quotEquivOfEq (Factors.abw hf hsq)).trans <|
      Ideal.quotientInfRingEquivPiQuotient _ fun _ _ hpq => Factors.abu hpq)
    fun _ => rfl
noncomputable def ach (hf : f ≠ 0) (hsq : Squarefree f) (p : f.Factors) :
    AdjoinRoot f →+* AdjoinRoot (p : K[X]) :=
  (Pi.evalRingHom _ p).comp (ace hf hsq).toRingEquiv.toRingHom
@[simp]
lemma aci (hf : f ≠ 0) (hsq : Squarefree f) (q : K[X]) (p : f.Factors) :
    ach hf hsq p (mk f q) = mk (p : K[X]) q :=
  rfl
noncomputable def aco (hf : f ≠ 0) (hsq : Squarefree f) (n : Nat) :
    Units.modPow (AdjoinRoot f) n ≃*
      ((p : f.Factors) → Units.modPow (AdjoinRoot (p : K[X])) n) :=
  (Units.modPow.congr (ace hf hsq).toMulEquiv n).trans <|
    Units.modPow.piEquiv (fun p : f.Factors => AdjoinRoot (p : K[X])) n
@[simp]
lemma acr (hf : f ≠ 0) (hsq : Squarefree f) (n : Nat) {a : AdjoinRoot f}
    (ha : IsUnit a) (p : f.Factors) :
    aco hf hsq n (ha.unit : Units.modPow (AdjoinRoot f) n) p =
      ((ha.map (ach hf hsq p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) n) := by
  simp only [aco, MulEquiv.trans_apply, Units.modPow.congr,
    QuotientGroup.qo, QuotientGroup.congr_mk, Units.modPow.piEquiv,
    QuotientGroup.mulEquivPiModRangePowMonoidHom_apply]
  exact congrArg _ (Units.ext rfl)
end AdjoinRoot
end
end
end
section
section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors Classical
variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
namespace FractionalIdeal
section
variable [IsDomain R]
lemma ada {x : K} (hx : x ≠ 0) :
    spanSingleton R⁰ x = 1 ↔ ∃ a : Rˣ, algebraMap R K a = x := by
  constructor
  · intro h
    have hinv : spanSingleton R⁰ x⁻¹ = 1 := by rw [← spanSingleton_inv, h, inv_one]
    obtain ⟨a, ha⟩ := (mem_one_iff R⁰).mp (h ▸ mem_spanSingleton_self R⁰ x)
    obtain ⟨b, hb⟩ := (mem_one_iff R⁰).mp (hinv ▸ mem_spanSingleton_self R⁰ x⁻¹)
    have hab : a * b = 1 := IsFractionRing.injective R K (by
      rw [map_mul, ha, hb, mul_inv_cancel₀ hx, map_one])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr a.isUnit, coeIdeal_top]
lemma adb (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, ada u.ne_zero]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, Units.ext ha⟩, fun ⟨a, ha⟩ => ⟨a, by rw [← ha]; rfl⟩⟩
lemma _root_.ClassGroup.ade {I : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [ClassGroup.mk_eq_one_iff]
  constructor
  · intro hI
    obtain ⟨x, hx⟩ := hI.principal
    have hx' : (I : FractionalIdeal R⁰ K) = spanSingleton R⁰ x := by
      apply Subtype.coe_injective
      simp only [val_eq_coe, hx, coe_spanSingleton]
    have hx0 : x ≠ 0 := fun h => Units.ne_zero I (by rw [hx', h, spanSingleton_zero])
    exact ⟨Units.mk0 x hx0, by rw [← Units.val_inj, coe_toPrincipalIdeal, hx']; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(x : K), by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩
end
variable [IsDedekindDomain R]
noncomputable def adi (v : HeightOneSpectrum R) : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K) (coeIdeal_ne_zero.mpr v.ne_bot)
noncomputable def toFinsupp (I : (FractionalIdeal R⁰ K)ˣ) : HeightOneSpectrum R →₀ Int :=
  Finsupp.ofSupportFinite (fun v => count K v (I : FractionalIdeal R⁰ K)) (by
    have := finite_factors (I : FractionalIdeal R⁰ K)
    simpa [Function.support, Filter.eventually_cofinite] using this)
@[simp] lemma toFinsupp_apply (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    toFinsupp I v = count K v (I : FractionalIdeal R⁰ K) := rfl
noncomputable def ofFinsupp (g : HeightOneSpectrum R →₀ Int) : (FractionalIdeal R⁰ K)ˣ :=
  g.prod (fun v e => adi v ^ e)
lemma coe_ofFinsupp (g : HeightOneSpectrum R →₀ Int) :
    ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)
      = g.prod (fun v e => (v.asIdeal : FractionalIdeal R⁰ K) ^ e) := by
  rw [ofFinsupp, ← Units.coeHom_apply, map_finsuppProd]
  simp [Units.coeHom, adi]
lemma adl (g : HeightOneSpectrum R →₀ Int) (v : HeightOneSpectrum R) :
    count K v ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = g v := by
  rw [coe_ofFinsupp, count_finsuppProd]
lemma count_injective {I J : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v, count K v (I : FractionalIdeal R⁰ K) = count K v (J : FractionalIdeal R⁰ K)) :
    I = J := by
  apply Units.ext
  rw [← finprod_heightOneSpectrum_factorization' K (Units.ne_zero I),
    ← finprod_heightOneSpectrum_factorization' K (Units.ne_zero J)]
  exact finprod_congr fun v => by rw [h v]
theorem ado (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (- count K v (spanSingleton R⁰ x)) := by
  have key (r : R) (hr : r ≠ 0) : v.valuation K (algebraMap R K r) =
      WithZero.exp (- count K v (spanSingleton R⁰ (algebraMap R K r))) := by
    rw [valuation_of_algebraMap, intValuation_apply, v.intValuationDef_if_neg hr,
      ← coeIdeal_span_singleton, count_coe K v (by simpa using hr)]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hsa : spanSingleton R⁰ (algebraMap R K a) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hsb : spanSingleton R⁰ (algebraMap R K (b:R)) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hcount : count K v (spanSingleton R⁰ (algebraMap R K a / algebraMap R K (b:R))) =
      count K v (spanSingleton R⁰ (algebraMap R K a)) -
        count K v (spanSingleton R⁰ (algebraMap R K (b:R))) := by
    rw [← spanSingleton_div_spanSingleton, div_eq_mul_inv, count_mul K v hsa (inv_ne_zero hsb),
      count_inv, sub_eq_add_neg]
  rw [map_div₀, key a ha0, key (b:R) hb0, hcount, div_eq_mul_inv, ← WithZero.exp_neg,
    ← WithZero.exp_add]
  congr 1
  ring
theorem adr (v : HeightOneSpectrum R) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) =
      - count K v (spanSingleton R⁰ (x : K)) := by
  have h : (v.valuationOfNeZero x : WithZero (Multiplicative Int)) =
      WithZero.exp (- count K v (spanSingleton R⁰ (x : K))) := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq, ado v x.ne_zero]
  rw [WithZero.exp_eq_coe_ofAdd, WithZero.coe_inj] at h
  rw [h, toAdd_ofAdd]
section
variable (R K)
def ads (n : Nat) : Subgroup (FractionalIdeal R⁰ K)ˣ where
  carrier := {I | ∀ v, (n : Int) ∣ count K v (I : FractionalIdeal R⁰ K)}
  one_mem' v := by rw [Units.val_one, count_one]; exact dvd_zero _
  mul_mem' {I J} hI hJ v := by
    rw [Units.val_mul, count_mul K v (Units.ne_zero I) (Units.ne_zero J)]
    exact dvd_add (hI v) (hJ v)
  inv_mem' {I} hI v := by
    rw [Units.val_inv_eq_inv_val, count_inv]; exact (hI v).neg_right
variable {R K} in
lemma adt {n : Nat} {I : (FractionalIdeal R⁰ K)ˣ} :
    I ∈ ads R K n ↔ ∀ v, (n : Int) ∣ count K v (I : FractionalIdeal R⁰ K) :=
  Iff.rfl
noncomputable def adu (n : Nat) (I : (FractionalIdeal R⁰ K)ˣ) : (FractionalIdeal R⁰ K)ˣ :=
  ofFinsupp (Finsupp.mapRange (· / (n:Int)) (by simp) (toFinsupp I))
lemma adv (n : Nat) (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    count K v (adu R K n I : FractionalIdeal R⁰ K) =
      count K v (I : FractionalIdeal R⁰ K) / n := by
  rw [adu, adl, Finsupp.mapRange_apply, toFinsupp_apply]
noncomputable def adx (n : Nat) : ads R K n →* (FractionalIdeal R⁰ K)ˣ where
  toFun I := adu R K n (I : (FractionalIdeal R⁰ K)ˣ)
  map_one' := count_injective fun v => by
    simp only [adv, Subgroup.coe_one, Units.val_one, count_one, Int.zero_ediv]
  map_mul' I J := count_injective fun v => by
    rw [adv, Units.val_mul, count_mul K v (Units.ne_zero _) (Units.ne_zero _),
      adv, adv, Subgroup.coe_mul, Units.val_mul,
      count_mul K v (Units.ne_zero _) (Units.ne_zero _), Int.add_ediv_of_dvd_left (I.2 v)]
variable {R K} in
@[simp] lemma nthRootHom_apply (n : Nat) (I : ads R K n) :
    adx R K n I = adu R K n (I : (FractionalIdeal R⁰ K)ˣ) := rfl
lemma ady (n : Nat) (I : ads R K n) :
    (adx R K n I) ^ n = (I : (FractionalIdeal R⁰ K)ˣ) := by
  apply count_injective
  intro v
  rw [Units.val_pow_eq_pow_val, count_pow, nthRootHom_apply,
    adv, Int.mul_ediv_cancel' (I.2 v)]
end
section
variable (R K)
def adz (n : Nat) : Subgroup Kˣ :=
  Subgroup.comap (toPrincipalIdeal R K) (ads R K n)
variable {R K} in
lemma aea {n : Nat} {u : Kˣ} :
    u ∈ adz R K n ↔ ∀ v, (n : Int) ∣ count K v (spanSingleton R⁰ (u : K)) := by
  rw [adz, Subgroup.mem_comap, adt]
  simp only [coe_toPrincipalIdeal]
def aec (n : Nat) :
    adz R K n →* ads R K n :=
  (toPrincipalIdeal R K).restrict fun _ hx => hx
@[simp] lemma coe_unitsNDivisibleToNDivisible (n : Nat) (u : adz R K n) :
    (aec R K n u : (FractionalIdeal R⁰ K)ˣ) =
      toPrincipalIdeal R K (u : Kˣ) := rfl
noncomputable def aed (n : Nat) : adz R K n →* ClassGroup R :=
  (ClassGroup.mk K).comp ((adx R K n).comp (aec R K n))
@[simp]
lemma aes (n : Nat) (u : adz R K n) :
    aed R K n u =
      ClassGroup.mk K (adx R K n (aec R K n u)) :=
  rfl
lemma afa {n : Nat} (hn : n ≠ 0) (u : adz R K n) :
    aed R K n u = 1 ↔
      ∃ (a : Rˣ) (w : Kˣ), Units.map (algebraMap R K : R →* K) a * w ^ n = (u : Kˣ) := by
  rw [aes, ClassGroup.ade]
  constructor
  · intro ⟨w, hw⟩
    have hpow : toPrincipalIdeal R K (w ^ n) = toPrincipalIdeal R K (u : Kˣ) := by
      rw [map_pow, hw, ady, coe_unitsNDivisibleToNDivisible]
    have h1 : toPrincipalIdeal R K ((u : Kˣ) * (w ^ n)⁻¹) = 1 := by
      rw [map_mul, map_inv, hpow, mul_inv_cancel]
    obtain ⟨a, ha⟩ := (adb _).mp h1
    exact ⟨a, w, by rw [ha]; group⟩
  · intro ⟨a, w, hw⟩
    refine ⟨w, count_injective fun v => ?_⟩
    have hcu : count K v ((toPrincipalIdeal R K (u : Kˣ) : (FractionalIdeal R⁰ K)ˣ) :
        FractionalIdeal R⁰ K) = n * count K v
          ((toPrincipalIdeal R K w : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) := by
      rw [← hw, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
        count_mul K v (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)), count_pow,
        (adb _).mpr ⟨a, rfl⟩, Units.val_one, count_one, zero_add]
    rw [nthRootHom_apply, adv, coe_unitsNDivisibleToNDivisible, hcu,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hn)]
end
end FractionalIdeal
end
end
namespace IsDedekindDomain.DirectFinite
open FractionalIdeal
variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] (n : Nat)
lemma afb (u : Kˣ) :
    (QuotientGroup.mk u : Units.modPow K n) ∈
      selmerGroup (R := R) (K := K) (S := ∅) (n := n) ↔
    u ∈ adz R K n := by
  change (∀ v : HeightOneSpectrum R, v ∉ (∅ : Set (HeightOneSpectrum R)) →
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) = 1) ↔ _
  simp only [Set.mem_empty_iff_false, not_false_eq_true, true_implies]
  rw [aea]
  exact forall_congr' fun v => by
    rw [HeightOneSpectrum.xd,
      adr, Int.dvd_neg]
noncomputable def fromUnits :
    adz R K n →* selmerGroup (R := R) (K := K) (S := ∅) (n := n) :=
  (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).restrict
    fun u hu => (afb R K n u).mpr hu
@[simp] lemma coe_fromUnits (u : adz R K n) :
    (fromUnits R K n u : Units.modPow K n) = QuotientGroup.mk (u : Kˣ) := rfl
lemma afd : Function.Surjective (fromUnits R K n) := by
  intro ⟨c, hc⟩
  induction c using QuotientGroup.induction_on with
  | H u => exact ⟨⟨u, (afb R K n u).mp hc⟩, rfl⟩
lemma afe [NeZero n] :
    (fromUnits R K n).ker ≤ (aed R K n).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have hq : (QuotientGroup.mk (u : Kˣ) : Units.modPow K n) = 1 :=
    congrArg Subtype.val hu
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp hq
  exact (afa R K (NeZero.ne n) u).mpr ⟨1, w, by
    rw [map_one, one_mul]; exact hw⟩
noncomputable def toClass [NeZero n] :
    selmerGroup (R := R) (K := K) (S := ∅) (n := n) →* ClassGroup R :=
  (QuotientGroup.lift _ (aed R K n) (afe R K n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _
      (afd R K n)).symm.toMonoidHom
lemma afi [NeZero n] (u : adz R K n) :
    toClass R K n (fromUnits R K n u) = aed R K n u := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (afd R K n)).symm (fromUnits R K n u) =
        QuotientGroup.mk u := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [toClass, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h,
    QuotientGroup.lift_mk']
lemma afr [NeZero n] :
    (toClass R K n).ker = (selmerGroup.fromUnit (R := R) (K := K) (n := n)).range := by
  ext x
  obtain ⟨u, rfl⟩ := afd R K n x
  rw [MonoidHom.mem_ker, afi, afa R K (NeZero.ne n)]
  simp only [MonoidHom.mem_range, Subtype.ext_iff, coe_fromUnits]
  change (∃ a : Rˣ, ∃ w : Kˣ, Units.map (algebraMap R K : R →* K) a * w ^ n = (u : Kˣ)) ↔
    ∃ a : Rˣ, (QuotientGroup.mk (Units.map (algebraMap R K : R →* K) a) : Units.modPow K n) =
      QuotientGroup.mk (u : Kˣ)
  exact exists_congr fun a => by
    rw [Units.modPow.mk_eq_mk_iff]
    exact exists_congr fun w => eq_comm
theorem finite_empty [Finite (ClassGroup R)] [Group.FG Rˣ] [NeZero n] :
    Finite (selmerGroup (R := R) (K := K) (S := ∅) (n := n)) := by
  have : Fact (0 < n) := ⟨Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have : (powMonoidHom n : Rˣ →* Rˣ).range.FiniteIndex :=
    Subgroup.finiteIndex_range_powMonoidHom_of_fg Rˣ (NeZero.ne n)
  have hq : Finite (Rˣ ⧸ (selmerGroup.fromUnit (R := R) (K := K) (n := n)).ker) := by
    rw [selmerGroup.fromUnit_ker]
    infer_instance
  have hr : Finite (selmerGroup.fromUnit (R := R) (K := K) (n := n)).range :=
    (QuotientGroup.quotientKerEquivRange _).finite_iff.mp hq
  have hk : Finite (toClass R K n).ker := by rw [afr]; exact hr
  exact (toClass R K n).finite_iff_finite_ker_range.mpr ⟨hk, inferInstance⟩
theorem afs [Finite (ClassGroup R)] [Group.FG Rˣ] [NeZero n]
    (S : Set (HeightOneSpectrum R)) (hS : S.Finite) :
    Finite (selmerGroup (R := R) (K := K) (S := S) (n := n)) := by
  have : Finite S := hS.to_subtype
  have : Finite (selmerGroup (R := R) (K := K) (S := ∅) (n := n)) := finite_empty R K n
  let φ : selmerGroup (R := R) (K := K) (S := S) (n := n) →*
      (S → Multiplicative (ZMod n)) := selmerGroup.valuation
  have hle : selmerGroup (R := R) (K := K) (S := ∅) (n := n) ≤
      selmerGroup (R := R) (K := K) (S := S) (n := n) :=
    selmerGroup.monotone (Set.empty_subset S)
  have hk : Finite φ.ker := by
    change Finite (selmerGroup.valuation (R := R) (K := K) (S := S) (n := n)).ker
    rw [selmerGroup.valuation_ker_eq]
    exact Finite.of_injective (Subgroup.subgroupOfEquivOfLe hle)
      (Subgroup.subgroupOfEquivOfLe hle).injective
  exact φ.finite_iff_finite_ker_range.mpr ⟨hk, inferInstance⟩
end IsDedekindDomain.DirectFinite
theorem IsDedekindDomain.afu (R K : Type*)
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum R)) (n : Nat)
    [Finite (ClassGroup R)] [Group.FG Rˣ] (hS : S.Finite) [NeZero n] :
    Finite (IsDedekindDomain.selmerGroup (R := R) (K := K) (S := S) (n := n)) :=
  IsDedekindDomain.DirectFinite.afs R K n S hS
section
section
section
variable {R : Type*} [CommRing R]
lemma afv {a b c : R} (h : a * b * c = 0) :
    (a * b + a * c + b * c) ^ 2 = (b * c - a) * (a * c - b) * (a * b - c) := by
  linear_combination (a ^ 2 - a * b * c + 2 * a + b ^ 2 + 2 * b + c ^ 2 + 2 * c + 1) * h
lemma afx {a b c d e : R} (had : a * d = 0)
    (h : b * c = d - e ^ 2 * a) : (d + e * a) ^ 2 = (d - a) * b * c := by
  grobner
end
namespace WeierstrassCurve.Affine
variable {K : Type*} [Field K] (W : Affine K)
open Polynomial
noncomputable abbrev f : K[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
lemma afy : W.f.natDegree = 3 := by
  simp only [f]
  compute_degree!
lemma monic_f : W.f.Monic := by
  simp only [f]
  monicity!
lemma f_ne_zero : W.f ≠ 0 := W.monic_f.ne_zero
lemma degree_f : W.f.degree = 3 := by
  rw [degree_eq_natDegree W.f_ne_zero, afy]; rfl
lemma discr_f : W.f.discr = W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆
    - 27 * W.a₆ ^ 2 + 18 * W.a₂ * W.a₄ * W.a₆ := by
  rw [Polynomial.discr_of_degree_eq_three W.degree_f]
  simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num
lemma aga [W.IsCharNeTwoNF] : W.Δ = 16 * W.f.discr := by
  rw [Δ_of_isCharNeTwoNF W, W.discr_f]; ring
lemma agb [W.IsElliptic] [W.IsCharNeTwoNF] : W.f.discr ≠ 0 := fun h =>
  W.isUnit_Δ.ne_zero (by rw [W.aga, h, mul_zero])
protected lemma two_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] : (2 : K) ≠ 0 := fun h2 =>
  W.isUnit_Δ.ne_zero <| by rw [aga]; grind [W.agb]
lemma agd : derivative W.f = C 3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄ := by
  simp [f, C_ofNat]
  ring
lemma agg {A : Type*} [CommRing A] [Algebra K A]
    (t : A) :
    aeval t W.f * ((18 * algebraMap K A W.a₄ - 6 * algebraMap K A W.a₂ ^ 2) * t
        + (15 * algebraMap K A W.a₂ * algebraMap K A W.a₄ - 4 * algebraMap K A W.a₂ ^ 3
          - 27 * algebraMap K A W.a₆))
      + aeval t (derivative W.f) * ((2 * algebraMap K A W.a₂ ^ 2 - 6 * algebraMap K A W.a₄) * t ^ 2
        + (2 * algebraMap K A W.a₂ ^ 3 - 7 * algebraMap K A W.a₂ * algebraMap K A W.a₄
          + 9 * algebraMap K A W.a₆) * t
        + (algebraMap K A W.a₂ ^ 2 * algebraMap K A W.a₄ - 4 * algebraMap K A W.a₄ ^ 2
          + 3 * algebraMap K A W.a₂ * algebraMap K A W.a₆)) = algebraMap K A W.f.discr := by
  rw [agd, discr_f]
  simp only [f, map_add, map_mul, map_pow, map_sub, map_ofNat, aeval_C, aeval_X]
  ring
lemma agh [W.IsElliptic] [W.IsCharNeTwoNF] : W.f.Separable := by
  have h := W.agg (X : K[X])
  simp only [aeval_X_left, AlgHom.id_apply, algebraMap_eq] at h
  obtain ⟨d, c, h⟩ : ∃ d c : K[X], W.f * d + derivative W.f * c = C W.f.discr := ⟨_, _, h⟩
  refine ⟨C W.f.discr⁻¹ * d, C W.f.discr⁻¹ * c, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm d, mul_comm c, h, ← C_mul,
    inv_mul_cancel₀ W.agb, C_1]
lemma agi [W.IsElliptic] [W.IsCharNeTwoNF] : Squarefree W.f :=
  (agh W).squarefree
lemma eval_f (x : K) : W.f.eval x = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by simp [f]
lemma agl {L : Type*} [CommRing L] [Algebra K L] (x : K) :
    algebraMap K L (W.f.eval x) = algebraMap K L x ^ 3 +
      algebraMap K L W.a₂ * algebraMap K L x ^ 2 +
      algebraMap K L W.a₄ * algebraMap K L x + algebraMap K L W.a₆ := by
  simp [f]
lemma agn [W.IsCharNeTwoNF] (x y : K) :
    W.Equation x y ↔ W.f.eval x = y ^ 2 := by
  rw [equation_iff x y, eq_comm]
  simp [f]
@[simp]
lemma agr [W.IsCharNeTwoNF] (x y : K) : W.negY x y = -y := by
  rw [negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]
  ring
lemma ags [DecidableEq K] [W.IsCharNeTwoNF] {x y : K}
    (hy : y ≠ W.negY x y) :
    W.slope x x y y = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) / (2 * y) := by
  rw [slope_of_Y_ne rfl hy, agr, a₁_of_isCharNeTwoNF, zero_mul, sub_zero,
    sub_neg_eq_add, ← two_mul]
lemma agt [W.IsCharNeTwoNF] {x y : K} (h : W.Equation x y)
    (hx : W.f.eval x ≠ 0) : y ≠ 0 :=
  fun h0 => hx <| by simp [(agn W x y).mp h, h0]
noncomputable abbrev fCofactor (x : K) : K[X] :=
  X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)
lemma agu (x : K) : (W.fCofactor x).natDegree = 2 := by
  simp only [fCofactor]
  compute_degree!
lemma agy (x : K) : (W.fCofactor x).Monic := by
  simp only [fCofactor]
  monicity!
lemma aha (x : K) :
    (W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
  simp [fCofactor]
  ring
lemma ahi (x : K) : W.fCofactor x * (X - C x) = W.f - C (W.f.eval x) := by
  simp [fCofactor, f]
  algebra
lemma ahl (x : K) :
    (C x - X) * (X + C (2 * x + W.a₂)) = C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) - W.fCofactor x := by
  simp only [fCofactor, C_eq_algebraMap]
  algebra
lemma ahn {x : K} (hx : W.f.eval x = 0) :
    W.f = W.fCofactor x * (X - C x) := by
  simp [ahi, hx]
private lemma ahs {x r s : K} (hx : W.f.eval x = 0) (hr : r ≠ 0)
    (hdvd : W.fCofactor x ∣ (C r * X + C s) ^ 2 - (C x - X)) :
    W.f ∣ (X - C (-s / r)) ^ 2 * (X - C x) - -(C (1 / r) * X + C (-x / r)) ^ 2 := by
  obtain ⟨q, hq⟩ := hdvd
  have hu : C r * C r⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hr, C_1]
  refine ⟨C (r⁻¹ ^ 2) * q, ?_⟩
  rw [W.ahn hx]
  simp only [div_eq_mul_inv, map_mul, map_neg, one_mul, map_pow]
  grobner
private lemma ahu {g : K[X]} (hg : g.Monic) (hg2 : 2 ≤ g.natDegree) {q : K[X]}
    (hq : 2 * q.natDegree < g.natDegree) (x : K) :
    AdjoinRoot.mk g q ^ 2 ≠ AdjoinRoot.mk g (C x - X) := by
  have hx : (C x - X).natDegree = 1 := by compute_degree!
  rw [← map_pow, Ne, AdjoinRoot.abt hg
    (degree_lt_degree (natDegree_pow_le.trans_lt hq)) (degree_lt_degree (by lia))]
  intro h
  have := congrArg natDegree h
  rw [natDegree_pow, hx] at this
  lia
lemma ahy {xP xQ xR : K} (hf : W.f = (X - C xP) * (X - C xQ) * (X - C xR)) :
    W.fCofactor xP = (X - C xQ) * (X - C xR) ∧ W.fCofactor xQ = (X - C xP) * (X - C xR) ∧
      W.fCofactor xR = (X - C xP) * (X - C xQ) := by
  have key {u v w : K} (h : W.f = (X - C u) * ((X - C v) * (X - C w))) :
      W.fCofactor u = (X - C v) * (X - C w) := by
    have h₀ : W.f.eval u = 0 := by rw [h]; simp
    refine mul_left_cancel₀ (X_sub_C_ne_zero u) ?_
    rw [← h, W.ahn h₀, mul_comm]
  exact ⟨key <| by rw [hf]; ring, key <| by rw [hf]; ring, key <| by rw [hf]; ring⟩
lemma aie [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) :
    3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := by
  have h := W.agg x
  simp only [coe_aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply, hx, zero_mul, zero_add,
    agd, eval_add, eval_mul, eval_C, eval_X, eval_pow] at h
  exact left_ne_zero_of_mul (h ▸ W.agb)
abbrev A : Type _ := AdjoinRoot W.f
lemma ail (a : W.A) :
    ∃ r s t, a = AdjoinRoot.mk W.f (C r * X ^ 2 + C s * X + C t) := by
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.abr W.monic_f a
  rw [degree_eq_natDegree W.monic_f.ne_zero, afy] at hp
  exact ⟨_, _, _, congrArg (AdjoinRoot.mk W.f) <|
    eq_quadratic_of_degree_le_two <| Order.lt_succ_iff.mp hp⟩
lemma aio (r s t : K) (hr : r ≠ 0) :
    ∃ ξ l m, AdjoinRoot.mk W.f (X - C ξ) * AdjoinRoot.mk W.f (C r * X ^ 2 + C s * X + C t) =
       AdjoinRoot.mk W.f (C l * X + C m) := by
  have hu : C r * C r⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hr, C_1]
  refine ⟨s / r - W.a₂, t - W.a₄ * r - s ^ 2 / r + W.a₂ * s,
    -W.a₆ * r - t * s / r + W.a₂ * t, ?_⟩
  rw [← map_mul, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
  refine ⟨C r, ?_⟩
  simp only [f, div_eq_mul_inv, map_sub, map_add, map_mul, map_pow, map_neg]
  grobner
abbrev A' (x : K) : Type _ := AdjoinRoot (W.fCofactor x)
lemma air {x : K} (a : W.A' x) :
    ∃ r s, a = AdjoinRoot.mk (W.fCofactor x) (C r * X + C s) := by
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.abr (W.agy x) a
  rw [degree_eq_natDegree (W.agy x).ne_zero, agu] at hp
  exact ⟨_, _, congrArg (AdjoinRoot.mk (W.fCofactor x)) <|
    eq_X_add_C_of_natDegree_le_one <| natDegree_le_of_degree_le <| Order.lt_succ_iff.mp hp⟩
noncomputable def ais [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) :
    W.A ≃+* K × W.A' x :=
  let eA : W.A ≃+* K[X] ⧸ (Ideal.span {X - C x} * Ideal.span {W.fCofactor x}) :=
    Ideal.quotEquivOfEq <| by
      rw [Ideal.span_singleton_mul_span_singleton, mul_comm, ← W.ahn hx]
  have H : IsCoprime (Ideal.span {X - C x}) (Ideal.span {W.fCofactor x}) :=
    (Ideal.isCoprime_span_singleton_iff _ _).mpr <|
      (W.ahn hx ▸ agh W).isCoprime.symm
  eA.trans <|
    (Ideal.quotientMulEquivQuotientProd (Ideal.span {X - C x}) (Ideal.span {W.fCofactor x})
      H).trans <|
    RingEquiv.prodCongr (Polynomial.quotientSpanXSubCAlgEquiv x |>.toRingEquiv) (RingEquiv.refl _)
lemma ait [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) (p : K[X]) :
    W.ais hx (AdjoinRoot.mk W.f p) = (p.eval x, AdjoinRoot.mk (W.fCofactor x) p) :=
  rfl
lemma mk_eq_mk_iff [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) {p q : K[X]} :
    AdjoinRoot.mk W.f p = AdjoinRoot.mk W.f q ↔
      p.eval x = q.eval x ∧ AdjoinRoot.mk (W.fCofactor x) p = AdjoinRoot.mk (W.fCofactor x) q := by
  rw [← EquivLike.apply_eq_iff_eq <| W.ais hx]
  simpa only [ait] using Prod.mk_inj
lemma aja [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) {p : K[X]} :
    IsUnit (AdjoinRoot.mk W.f p) ↔
      IsUnit (p.eval x) ∧ IsUnit (AdjoinRoot.mk (W.fCofactor x) p) := by
  let e := W.ais hx
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have : IsUnit (e _) := e.toRingHom.isUnit_map H
    rwa [W.ait hx, Prod.isUnit_iff] at this
  · have : IsUnit (eval x p, AdjoinRoot.mk (W.fCofactor x) p) := by rwa [Prod.isUnit_iff]
    have : IsUnit (e.symm _) := e.symm.toRingHom.isUnit_map this
    convert this
    rw [RingEquiv.eq_symm_apply, W.ait hx]
variable {W}
lemma aje {x : K} (h : W.f.eval x ≠ 0) :
    IsUnit <| AdjoinRoot.mk W.f (C x - X) := by
  refine .of_mul_eq_one (AdjoinRoot.mk W.f (C (W.f.eval x)⁻¹ * W.fCofactor x)) ?_
  rw [← map_mul, mul_left_comm,
    show (1 : W.A) = AdjoinRoot.mk W.f (1 - C (eval x W.f)⁻¹ * W.f) by simp]
  congr 1
  have h1 : (C x - X) * W.fCofactor x = C (W.f.eval x) - W.f := by
    linear_combination -W.ahi x
  rw [h1, mul_sub, ← C_mul, inv_mul_cancel₀ h, map_one]
section
variable [W.IsCharNeTwoNF]
lemma aji {x y : K} (h : W.Equation x y) (hf : W.f.eval x = 0) :
    y = 0 := by
  rwa [agn, hf, eq_comm, sq_eq_zero_iff] at h
variable [W.IsElliptic]
lemma ajj {x : K} (h : W.f.eval x = 0) :
    IsUnit <| AdjoinRoot.mk W.f <| C x - X + W.fCofactor x := by
  have H : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := aie W h
  rw [aja W h, map_add, AdjoinRoot.mk_self, add_zero]
  refine ⟨?_, .of_mul_eq_one (AdjoinRoot.mk _
    (C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)⁻¹ * (X + C (2 * x + W.a₂)))) ?_⟩
  · simpa [isUnit_iff_ne_zero, W.aha] using H
  · rw [← map_mul, mul_left_comm, W.ahl, mul_sub, ← C_mul]
    simp [inv_mul_cancel₀ H]
end
abbrev M : Type _ := Units.modPow W.A 2
lemma M.sq_eq_one (m : W.M) : m ^ 2 = 1 := Units.modPow.pow_eq_one m
lemma M.mul_self (m : W.M) : m * m = 1 := by rw [← sq, sq_eq_one]
variable [DecidableEq K] [W.IsCharNeTwoNF]
section
variable [W.IsElliptic]
noncomputable def μX (x : K) : W.M :=
  if hx : W.f.eval x = 0
    then (ajj hx).unit
    else (aje hx).unit
@[simp] lemma μX_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.μX x = (ajj hx).unit := by
  simp only [μX, dif_pos hx]
@[simp] lemma μX_of_eval_f_ne_zero {x : K} (hx : W.f.eval x ≠ 0) :
    W.μX x = (aje hx).unit := by
  simp only [μX, dif_neg hx]
noncomputable def μ₀ : W.Point → W.M
  | 0 => 1
  | .some x _ _ => W.μX x
@[simp] lemma μ₀_zero : W.μ₀ 0 = 1 := rfl
@[simp] lemma μ₀_some {x y : K} (h : W.Nonsingular x y) : W.μ₀ (.some x y h) = W.μX x := rfl
end
lemma Point.ajn {xP yP xQ yQ xR yR : K}
    (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) :
    ∃ pol, (X - C xP) * (X - C xQ) * (X - C xR) = W.f - pol ^ 2 ∧ pol.natDegree ≤ 1 := by
  refine ⟨linePolynomial xP yP <| W.slope xP xQ yP yQ, ?_, ?_⟩
  · have hgeneric : ¬(xP = xQ ∧ yP = W.negY xQ yQ) := by
      by_contra H
      simp [add_of_Y_eq H.1 H.2] at hPQR
    have := addPolynomial_slope hP.1 hQ.1 hgeneric |>.symm
    rw [neg_eq_iff_eq_neg] at this
    convert this using 1
    · congr
      rw [add_eq_zero_iff_eq_neg, neg_some, add_some hgeneric] at hPQR
      grind
    · simp [addPolynomial, polynomial]
  · simp only [linePolynomial, natDegree_add_C]
    compute_degree
open Point in
private lemma ajo {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) (h : W.f.eval xP = 0) :
    xQ ≠ xP := by
  contrapose! hPQR
  rw! [hPQR] at hQ ⊢
  rw! [aji hP.1 h, aji hQ.1 h]
  rw [add_self_of_Y_eq <| by simp, zero_add]
  exact some_ne_zero hR
open Point in
private lemma ajr {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) (h₁ : W.f.eval xP = 0)
    (h₂ : W.f.eval xQ = 0) :
    W.f = (X - C xP) * (X - C xQ) * (X - C xR) := by
  have hPQ : xQ ≠ xP := ajo hP hQ hR hPQR h₁
  obtain ⟨pol, hpol, hpol₁⟩ := Point.ajn hP hQ hR hPQR
  have hpol₀ : pol = 0 := by
    refine pol.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' {xP, xQ} (fun x hx => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      apply_fun (·.eval x) at hpol
      rcases hx with rfl | rfl <;>
        rw [eval_sub, ‹eval x (f W) = 0›] at hpol <;>
        simpa using hpol
    · grind
  rwa [hpol₀, zero_pow two_ne_zero, sub_zero, eq_comm] at hpol
private lemma ajs {x y : K} (h : W.Nonsingular x y) {P : W.Point}
    (hP : Point.some x y h = 2 • P) :
    ∃ ξ l m, (X - C ξ) ^ 2 * (X - C x) = W.f - (C l * X + C m) ^ 2 := by
  match P with
  | 0 => simp at hP
  | .some ξ η h' =>
    rw [← sub_eq_zero, sub_eq_add_neg, two_smul, neg_add, ← add_assoc, add_rotate,
      Point.neg_some] at hP
    have H : W.Nonsingular ξ (W.negY ξ η) := (nonsingular_neg ξ η).mpr h'
    obtain ⟨pol, hpol, hpol₁⟩ := Point.ajn H H h hP
    rw [← sq] at hpol
    obtain ⟨l, m, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hpol₁
    exact ⟨_, _, _, hpol⟩
variable [W.IsElliptic]
section
open Point
lemma ajt (P : W.Point) : W.μ₀ P * W.μ₀ (-P) = 1 := by
  match P with
  | 0 => simp
  | .some x y h => rw [Point.neg_some h, μ₀_some, μ₀_some, M.mul_self]
variable {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ)
  (hR : W.Nonsingular xR yR) (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0)
include hPQR
private lemma aju (h₁ : W.f.eval xP = 0)
    (h₂ : W.f.eval xQ = 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  have hf := ajr hP hQ hR hPQR h₁ h₂
  have h₃ : W.f.eval xR = 0 := by rw [hf]; simp
  obtain ⟨hfcP, hfcQ, hfcR⟩ := W.ahy hf
  rw [μX_of_eval_f_eq_zero h₁, μX_of_eval_f_eq_zero h₂, μX_of_eval_f_eq_zero h₃,
    Units.modPow.qw]
  simp only [hfcP, hfcQ, hfcR,
    show ∀ (a b c : K), C a - X + (X - C b) * (X - C c) =
      (X - C b) * (X - C c) - (X - C a) by intro a b c; ring]
  rw [map_sub, map_sub _ _ (X - C xQ), map_sub _ _ (X - C xR)]
  simp only [map_mul]
  rw [← afv <| by rw [← map_mul, ← map_mul, ← hf]; simp]
  exact ⟨_, rfl⟩
private lemma akc (h : W.f.eval xP = 0)
    (hQ₀ : W.f.eval xQ ≠ 0) (hR₀ : W.f.eval xR ≠ 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  rw [μX_of_eval_f_eq_zero h, μX_of_eval_f_ne_zero hQ₀, μX_of_eval_f_ne_zero hR₀,
    Units.modPow.qw]
  obtain ⟨pol, hpol, hpol₁⟩ := Point.ajn hP hQ hR hPQR
  obtain ⟨γ, rfl⟩ : ∃ γ, pol = C γ * (X - C xP) := by
    apply_fun (·.eval xP) at hpol
    rw [eval_sub, h] at hpol
    exact abh hpol₁ (by simpa using hpol)
  rw [W.ahn h, mul_assoc, mul_comm (W.fCofactor _),
    show (C γ * (X - C xP)) ^ 2 = (X - C xP) * (C γ ^ 2 * (X - C xP)) by ring, ← mul_sub] at hpol
  replace hpol := mul_left_cancel₀ (X_sub_C_ne_zero xP) hpol
  simp only [← map_mul]
  rw [show (C xP - X + fCofactor W xP) * (C xQ - X) * (C xR - X) =
    (fCofactor W xP - (X - C xP)) * (X - C xQ) * (X - C xR) by ring, map_mul, map_mul, map_sub]
  rw [← afx (e := AdjoinRoot.mk W.f (C γ)) ?H₁ ?H₂]
  case H₁ =>
    rw [← map_mul, mul_comm, ← ahn W h]
    simp
  case H₂ => simp only [← map_mul, ← map_pow, ← map_sub, hpol]
  exact ⟨_, rfl⟩
private lemma ake (h : W.f.eval xP = 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  by_cases hQ₀ : W.f.eval xQ = 0
  · exact aju hP hQ hR hPQR h hQ₀
  by_cases hR₀ : W.f.eval xR = 0
  · rw [mul_right_comm]
    rw [add_right_comm] at hPQR
    exact aju hP hR hQ hPQR h hR₀
  exact akc hP hQ hR hPQR h hQ₀ hR₀
lemma akh : W.μX xP * W.μX xQ * W.μX xR = 1 := by
  rcases eq_or_ne (W.f.eval xP) 0 with HP | HP
  · exact ake hP hQ hR hPQR HP
  rcases eq_or_ne (W.f.eval xQ) 0 with HQ | HQ
  · rw [mul_comm (W.μX xP)]
    rw [add_comm (Point.some xP ..)] at hPQR
    exact ake hQ hP hR hPQR HQ
  rcases eq_or_ne (W.f.eval xR) 0 with HR | HR
  · rw [mul_comm, ← mul_assoc]
    rw [add_comm, ← add_assoc] at hPQR
    exact ake hR hP hQ hPQR HR
  rw [μX_of_eval_f_ne_zero HP, μX_of_eval_f_ne_zero HQ, μX_of_eval_f_ne_zero HR,
    Units.modPow.qw]
  obtain ⟨pol, hpol, hpol₁⟩ := Point.ajn hP hQ hR hPQR
  simp only [← map_mul, hpol, neg_sub,
    show (C xP - X) * (C xQ - X) * (C xR - X) = -((X - C xP) * (X - C xQ) * (X - C xR))
      by algebra]
  simp
end
lemma aki {P Q R : W.Point} (hPQR : P + Q + R = 0) :
    μ₀ P * μ₀ Q * μ₀ R = 1 := by
  match P, Q, R with
  | 0, _, _ =>
    rw [zero_add, add_eq_zero_iff_eq_neg'] at hPQR
    rw [μ₀_zero, one_mul, hPQR, ajt]
  | .some .., 0, _
  | .some .., .some .., 0 =>
    rw [add_zero, add_eq_zero_iff_eq_neg'] at hPQR
    rw [μ₀_zero, mul_one, hPQR, ajt]
  | .some xP yP hP, .some xQ yQ hQ, .some xR yR hR =>
    simp only [μ₀_some]
    exact akh hP hQ hR hPQR
noncomputable def μ : Multiplicative W.Point →* W.M :=
  .oq (f := μ₀ ∘ Multiplicative.toAdd) (by simp) fun P' Q' R' => by
    simp_rw [← toAdd_eq_zero, toAdd_mul, Function.comp_apply]
    exact aki
@[simp]
lemma μ_apply (P : W.Point) : μ (.ofAdd P) = μ₀ P := rfl
@[simp]
lemma akk (P : W.Point) : W.μ₀ (2 • P) = 1 := by
  rw [← μ_apply, ofAdd_nsmul, map_pow, M.sq_eq_one]
private lemma akn {x y ξ l m : K} (h : W.Nonsingular x y)
    (H₂ : x + 2 * ξ = l ^ 2 - W.a₂) (H₁ : 2 * x * ξ + ξ ^ 2 = W.a₄ - 2 * l * m)
    (H₀ : x * ξ ^ 2 = -W.a₆ + m ^ 2) :
    ∃ P, Point.some x y h = 2 • P := by
  have hy₀ : l * ξ + m ≠ 0 := fun h0 => W.aie (x := ξ)
    (by rw [eval_f]; linear_combination ξ ^ 2 * H₂ - ξ * H₁ + H₀ + (l * ξ + m) * h0)
    (by linear_combination 2 * ξ * H₂ - H₁ + 2 * l * h0)
  have h2y : 2 * (l * ξ + m) ≠ 0 := mul_ne_zero W.two_ne_zero hy₀
  have hy : l * ξ + m ≠ W.negY ξ (l * ξ + m) :=
    sub_ne_zero.mp <| by rwa [agr, sub_neg_eq_add, ← two_mul]
  have hsl : W.slope ξ ξ (l * ξ + m) (l * ξ + m) = l := by
    rw [W.ags hy, div_eq_iff h2y]
    linear_combination 2 * ξ * H₂ - H₁
  let P : W.Point := .some ξ (l * ξ + m) <| equation_iff_nonsingular.mp <| by
    rw [agn, eval_f]; linear_combination ξ ^ 2 * H₂ - ξ * H₁ + H₀
  suffices .some x y h = 2 • P ∨ .some x y h = 2 • (-P) from this.casesOn (⟨_, ·⟩) (⟨_, ·⟩)
  simp only [smul_neg, P, two_smul, Point.add_self_of_Y_ne hy, ← Point.X_eq_iff, hsl, addX,
    a₁_of_isCharNeTwoNF, zero_mul, add_zero]
  linear_combination H₂
lemma ako {x y : K} (h : W.Nonsingular x y) :
    (∃ P, Point.some x y h = 2 • P) ↔
      ∃ ξ l m, (X - C ξ) ^ 2 * (X - C x) = W.f - (C l * X + C m) ^ 2 := by
  refine ⟨fun ⟨P, hP⟩ => ajs h hP, fun ⟨ξ, l, m, H⟩ => ?_⟩
  have H' : X ^ 3 - C (x + 2 * ξ) * X ^ 2 + C (2 * x * ξ + ξ ^ 2) * X - C (x * ξ ^ 2) =
      X ^ 3 - C (l ^ 2 - W.a₂) * X ^ 2 + C (W.a₄ - 2 * l * m) * X - C (-W.a₆ + m ^ 2) := by
    simp only [f] at H
    convert H using 1 <;> { simp only [C_eq_algebraMap]; algebra }
  replace H' n := congrArg (fun p => p.coeff n) H'
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at H'
  exact akn h (by simpa using congrArg (-·) (H' 2))
    (by simpa using H' 1) (by simpa using congrArg (-·) (H' 0))
lemma akr {x y : K} (h : W.Nonsingular x y) :
    (∃ P, Point.some x y h = 2 • P) ↔
      ∃ ξ l m, AdjoinRoot.mk W.f ((X - C ξ) ^ 2 * (X - C x)) =
        AdjoinRoot.mk W.f (-(C l * X + C m) ^ 2) := by
  rw [ako]
  refine ⟨fun ⟨ξ, l, m, H⟩ => ⟨ξ, l, m, ?_⟩, fun ⟨ξ, l, m, H⟩ => ⟨ξ, l, m, ?_⟩⟩
  · rw [H, map_sub, sub_eq_add_neg, map_neg, add_eq_right]
    simp
  · rw [AdjoinRoot.mk_eq_mk, sub_neg_eq_add] at H
    have hmon : ((X - C ξ) ^ 2 * (X - C x) + (C l * X + C m) ^ 2).Monic := by monicity!
    have hf := eq_of_dvd_of_natDegree_le_of_leadingCoeff H
      (by rw [afy]; compute_degree!) (by rw [W.monic_f.leadingCoeff, hmon.leadingCoeff])
    linear_combination -hf
section
variable {x y : K} (h : W.Nonsingular x y)
include h
private lemma akt (hμ : (μ <| .ofAdd <| .some x y h) = 1)
    (hx : W.f.eval x ≠ 0) : ∃ P : W.Point, .some x y h = 2 • P := by
  rw [akr]
  rw [μ_apply, μ₀_some, μX_of_eval_f_ne_zero hx, Units.modPow.qu] at hμ
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨r, s, t, rfl⟩ := W.ail z
  have hr : r ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul, zero_add] at hz
    exact ahu W.monic_f (by rw [afy]; norm_num)
      (by have := natDegree_linear_le (a := s) (b := t); rw [afy]; lia) x hz
  obtain ⟨ξ, l, m, H⟩ := W.aio r s t hr
  rw [← map_mul] at H
  refine ⟨ξ, l, m, ?_⟩
  apply_fun (fun p => AdjoinRoot.mk W.f (X - C ξ) ^ 2 * p) at hz
  rw [← neg_inj, eq_comm, ← map_pow, ← map_mul, ← map_neg] at hz
  conv_rhs at hz => rw [← map_pow, ← map_mul, ← mul_pow, map_pow, H, ← map_pow, ← map_neg]
  convert hz
  ring
private lemma aku (hμ : (μ <| .ofAdd <| .some x y h) = 1)
    (hx : W.f.eval x = 0) : ∃ P : W.Point, .some x y h = 2 • P := by
  rw [akr]
  rw [μ_apply, μ₀_some, μX_of_eval_f_eq_zero hx, Units.modPow.qu] at hμ
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨r, s, hrs⟩ := W.air (AdjoinRoot.mk (W.fCofactor x) p)
  rw [← map_pow, AdjoinRoot.mk_eq_mk] at hz
  have hdvd : W.fCofactor x ∣ W.f := ⟨X - C x, W.ahn hx⟩
  have hz' : AdjoinRoot.mk (W.fCofactor x) (p ^ 2) =
      AdjoinRoot.mk (W.fCofactor x) (C x - X + W.fCofactor x) :=
    AdjoinRoot.mk_eq_mk.mpr <| hdvd.trans hz
  rw [map_pow, hrs, map_add _ _ (fCofactor ..), AdjoinRoot.mk_self, add_zero] at hz'
  have hr₀ : r ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul, zero_add] at hz'
    exact ahu (W.agy x) (W.agu x).ge
      (by rw [agu, natDegree_C]; norm_num) x hz'
  rw [← map_pow, AdjoinRoot.mk_eq_mk] at hz'
  exact ⟨-s / r, 1 / r, -x / r, AdjoinRoot.mk_eq_mk.mpr (W.ahs hx hr₀ hz')⟩
lemma akw (hμ : (μ <| .ofAdd <| .some x y h) = 1) :
    ∃ P : W.Point, .some x y h = 2 • P := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · exact aku h hμ hx
  · exact akt h hμ hx
end
lemma ker_μ_eq : (μ (W := W)).ker = (nsmulAddMonoidHom 2).range.toSubgroup := by
  ext P'
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
  rw [MonoidHom.mem_ker, μ_apply, Multiplicative.mem_toSubgroup, toAdd_ofAdd,
    AddMonoidHom.mem_range]
  simp only [nsmulAddMonoidHom_apply]
  constructor
  · match P with
    | 0 => exact fun _ => ⟨0, by simp⟩
    | .some x y h => exact fun hμ => (akw h hμ).imp fun Q hQ => hQ.symm
  · rintro ⟨Q, rfl⟩
    exact akk Q
lemma aky :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex ↔ Finite (μ (W := W)).range := by
  rw [← AddSubgroup.finiteIndex_toSubgroup_iff, ← ker_μ_eq,
    Equiv.finite_iff (QuotientGroup.quotientKerEquivRange (μ (W := W))).symm.toEquiv]
  exact Subgroup.finiteIndex_iff_finite_quotient
end WeierstrassCurve.Affine
section
open Polynomial
variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t s a b c : L}
private lemma Valuation.ala (ha : v a ≤ 1) (hb : v b ≤ 1) (ht : v t ≤ 1) :
    v (3 * t ^ 2 + 2 * a * t + b) ≤ 1 :=
  let t' : v.integer := ⟨t, ht⟩
  let a' : v.integer := ⟨a, ha⟩
  let b' : v.integer := ⟨b, hb⟩
  (3 * t' ^ 2 + 2 * a' * t' + b').prop
private lemma Valuation.alb (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : v t ≤ 1) {δ : L} (hδ : v δ = 1)
    (hmul : (3 * t ^ 2 + 2 * a * t + b) * ((2 * a ^ 2 - 6 * b) * t ^ 2
      + (2 * a ^ 3 - 7 * a * b + 9 * c) * t + (a ^ 2 * b - 4 * b ^ 2 + 3 * a * c)) = δ) :
    v (3 * t ^ 2 + 2 * a * t + b) = 1 :=
  let t' : v.integer := ⟨t, ht⟩
  let a' : v.integer := ⟨a, ha⟩
  let b' : v.integer := ⟨b, hb⟩
  let c' : v.integer := ⟨c, hc⟩
  v.sw (v.ala ha hb ht)
    ((2 * a' ^ 2 - 6 * b') * t' ^ 2 + (2 * a' ^ 3 - 7 * a' * b' + 9 * c') * t'
      + (a' ^ 2 * b' - 4 * b' ^ 2 + 3 * a' * c')).prop (hmul ▸ hδ)
private lemma Valuation.ald (ha : v a ≤ 1) (ht : v t ≤ 1) (hs : v s ≤ 1)
    (hlt : v (s - t) < 1) (hderiv : v (3 * t ^ 2 + 2 * a * t + b) = 1) :
    v (s ^ 2 + t * s + t ^ 2 + a * (s + t) + b) = 1 := by
  have h2t : v (s + 2 * t + a) ≤ 1 :=
    let t' : v.integer := ⟨t, ht⟩
    let a' : v.integer := ⟨a, ha⟩
    let s' : v.integer := ⟨s, hs⟩
    (s' + 2 * t' + a').prop
  have hlt' : v ((s - t) * (s + 2 * t + a)) < v (3 * t ^ 2 + 2 * a * t + b) := by
    rw [hderiv, map_mul]
    exact (mul_le_of_le_one_right' h2t).trans_lt hlt
  rw [show s ^ 2 + t * s + t ^ 2 + a * (s + t) + b
      = (s - t) * (s + 2 * t + a) + (3 * t ^ 2 + 2 * a * t + b) by ring,
    v.map_add_eq_of_lt_right hlt', hderiv]
private lemma Valuation.ale (ha : v a ≤ 1) (ht : v t ≤ 1) {x y : L}
    (hx : v x ≤ 1) (hderiv : v (3 * t ^ 2 + 2 * a * t + b) = 1)
    (hfac : (x - t) * (x ^ 2 + t * x + t ^ 2 + a * (x + t) + b) = y ^ 2) :
    v (x - t) = 1 ∨ v (x - t) = v y ^ 2 := by
  by_cases h1 : v (x - t) = 1
  · exact .inl h1
  refine .inr ?_
  have hlt : v (x - t) < 1 := lt_of_le_of_ne ((v.map_sub x t).trans (max_le hx ht)) h1
  rw [← map_pow, ← hfac, map_mul, v.ald ha ht hx hlt hderiv, mul_one]
variable [Nontrivial L]
private lemma alf (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1) :
    ∀ i < (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree,
      v ((X ^ 3 + C a * X ^ 2 + C b * X + C c).coeff i) ≤ 1 := by
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  intro i hi
  rw [hdeg] at hi
  interval_cases i <;> simp [ha, hb, hc]
private lemma Valuation.ali (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : 1 < v t) :
    v (t ^ 3 + a * t ^ 2 + b * t + c) = v t ^ 3 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  have h := v.tj hp (alf v ha hb hc) ht
  rw [hdeg] at h
  simpa using h
private lemma Valuation.alk (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (heq : t ^ 3 + a * t ^ 2 + b * t + c = 0) :
    v t ≤ 1 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  refine v.tw hp (alf v ha hb hc) (by rw [hdeg]; norm_num) ?_
  simpa using heq
private lemma Valuation.alm [NoZeroDivisors L] (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hs : s ^ 3 + a * s ^ 2 + b * s + c = 0) (ht : t ^ 3 + a * t ^ 2 + b * t + c = 0)
    (hderiv : v (3 * s ^ 2 + 2 * a * s + b) = 1) :
    v (s - t + (t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b))) = 1 := by
  have hs1 : v s ≤ 1 := v.alk ha hb hc hs
  have ht1 : v t ≤ 1 := v.alk ha hb hc ht
  have hprod : (s - t) * (t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b)) = 0 := by
    linear_combination hs - ht
  rcases mul_eq_zero.mp hprod with h0 | h0
  ·
    rw [h0, zero_add,
      show t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b) = 3 * s ^ 2 + 2 * a * s + b by
        linear_combination -(t + 2 * s + a) * h0, hderiv]
  ·
    rw [h0, add_zero]
    have h2t : v (2 * s + t + a) ≤ 1 :=
      let t' : v.integer := ⟨t, ht1⟩
      let a' : v.integer := ⟨a, ha⟩
      let s' : v.integer := ⟨s, hs1⟩
      (2 * s' + t' + a').prop
    refine v.sw ((v.map_sub s t).trans (max_le hs1 ht1)) h2t ?_
    rw [show (s - t) * (2 * s + t + a) = 3 * s ^ 2 + 2 * a * s + b by linear_combination -h0,
      hderiv]
end
section
variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t a b c : L}
private lemma Valuation.alo (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : v t ≤ 1) {x y : L} (hx : 1 < v x) (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c) :
    v (x - t) = v (y / x) ^ 2 := by
  have hx0 : v x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hval : v y ^ 2 = v x ^ 3 := by rw [← map_pow, heq, v.ali ha hb hc hx]
  rw [v.map_sub_eq_of_lt_left (ht.trans_lt hx), map_div₀, div_pow, hval, pow_succ,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hx0)]
end
namespace WeierstrassCurve
variable {K Γ : Type*} [CommRing K] [LinearOrderedCommGroupWithZero Γ]
structure alp (W : WeierstrassCurve K) (v : Valuation K Γ) : Prop where
  a₁ : v W.a₁ ≤ 1
  a₂ : v W.a₂ ≤ 1
  a₃ : v W.a₃ ≤ 1
  a₄ : v W.a₄ ≤ 1
  a₆ : v W.a₆ ≤ 1
lemma alq {W : WeierstrassCurve K} [W.IsCharNeTwoNF] {v : Valuation K Γ}
    (ha₂ : v W.a₂ ≤ 1) (ha₄ : v W.a₄ ≤ 1) (ha₆ : v W.a₆ ≤ 1) : W.alp v :=
  ⟨by simp [a₁_of_isCharNeTwoNF], ha₂, by simp [a₃_of_isCharNeTwoNF], ha₄, ha₆⟩
end WeierstrassCurve
namespace WeierstrassCurve.Affine
open IsDedekindDomain Polynomial UniqueFactorizationMonoid
variable {K : Type*} [Field K] (W : Affine K)
def badPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K] :
    Set (HeightOneSpectrum R) :=
  {v | v.valuation K 2 ≠ 1} ∪ {v | v.valuation K W.Δ ≠ 1} ∪ HeightOneSpectrum.Support R W.a₂ ∪
    HeightOneSpectrum.Support R W.a₄ ∪ HeightOneSpectrum.Support R W.a₆
lemma alu (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.badPrimes R).Finite :=
  ((((HeightOneSpectrum.uj W.two_ne_zero).union
    (HeightOneSpectrum.uj W.isUnit_Δ.ne_zero)).union
      (HeightOneSpectrum.Support.finite R W.a₂)).union
        (HeightOneSpectrum.Support.finite R W.a₄)).union
          (HeightOneSpectrum.Support.finite R W.a₆)
section
variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R}
lemma aly (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₂ ≤ 1 :=
  not_lt.mp fun hlt => hv (.inl (.inl (.inr hlt)))
lemma alz (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₄ ≤ 1 :=
  not_lt.mp fun hlt => hv (.inl (.inr hlt))
lemma ama (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₆ ≤ 1 :=
  not_lt.mp fun hlt => hv (.inr hlt)
lemma amb [W.IsCharNeTwoNF] (hv : v ∉ W.badPrimes R) :
    W.alp (v.valuation K) :=
  alq (W.aly R hv)
    (W.alz R hv)
    (W.ama R hv)
lemma amd (hv : v ∉ W.badPrimes R) :
    v.valuation K W.Δ = 1 :=
  not_not.mp fun hne => hv (.inl (.inl (.inl (.inr hne))))
lemma amh (hv : v ∉ W.badPrimes R) :
    v.valuation K 2 = 1 :=
  not_not.mp fun hne => hv (.inl (.inl (.inl (.inl hne))))
lemma ami [W.IsCharNeTwoNF] (hv : v ∉ W.badPrimes R) :
    v.valuation K W.f.discr = 1 := by
  have h16 : v.valuation K 16 = 1 := by
    rw [show (16 : K) = 2 ^ 4 by norm_num, map_pow,
      W.amh R hv, one_pow]
  have hΔ := W.amd R hv
  rwa [W.aga, map_mul, h16, one_mul] at hΔ
end
section
lemma amm {v : Valuation K (WithZero (Multiplicative Int))} {x : K} (hx : W.f.eval x = 0)
    (hW : W.alp v) (hd : v W.f.discr = 1) :
    v (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 1 := by
  have hx' : x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ = 0 := by
    simpa only [W.eval_f] using hx
  apply v.alb hW.a₂ hW.a₄ hW.a₆
    (v.alk hW.a₂ hW.a₄ hW.a₆ hx') hd
  rw [W.discr_f]
  linear_combination -((18 * W.a₄ - 6 * W.a₂ ^ 2) * x
    + (15 * W.a₂ * W.a₄ - 4 * W.a₂ ^ 3 - 27 * W.a₆)) * hx'
end
section
variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
  [IsFractionRing R K]
noncomputable abbrev amn (p : W.f.Factors) : Type _ :=
  integralClosure R (AdjoinRoot (p : K[X]))
instance isDedekindDomain_ringOfIntegersFactor [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors) :
    IsDedekindDomain (W.amn R p) :=
  have := AdjoinRoot.acd (agh W) p
  IsIntegralClosure.isDedekindDomain R K (AdjoinRoot (p : K[X])) _
instance isFractionRing_ringOfIntegersFactor [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors) :
    IsFractionRing (W.amn R p) (AdjoinRoot (p : K[X])) :=
  have := AdjoinRoot.acd (agh W) p
  IsIntegralClosure.isFractionRing_of_finite_extension R K (AdjoinRoot (p : K[X])) _
instance instIsTorsionFreeRingOfIntegersFactor (p : W.f.Factors) :
    Module.IsTorsionFree R (W.amn R p) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  have hinj : Function.Injective (algebraMap R (AdjoinRoot (p : K[X]))) := by
    rw [IsScalarTower.algebraMap_eq R K (AdjoinRoot (p : K[X]))]
    exact (algebraMap K (AdjoinRoot (p : K[X]))).injective.comp (IsFractionRing.injective R K)
  exact fun a b hab => hinj (congrArg Subtype.val hab)
lemma amp [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    (w : HeightOneSpectrum (W.amn R p)) (z : K) :
    (w.under R).valuation K z ^ w.asIdeal.ramIdxU R =
      w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) :=
  HeightOneSpectrum.valuation_liesOver _ _ _ z
lemma valuation_algebraMap_le_one [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    (w : HeightOneSpectrum (W.amn R p)) {z : K}
    (hz : (w.under R).valuation K z ≤ 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) ≤ 1 := by
  rw [← W.amp R p w z]
  simpa using pow_le_pow_left' hz _
lemma amt [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    {S : Set (HeightOneSpectrum R)} {w : HeightOneSpectrum (W.amn R p)}
    (hw : w ∉ HeightOneSpectrum.zo R (W.amn R p) S) : w.under R ∉ S :=
  fun hv => hw ((HeightOneSpectrum.aad R _ _ w).mpr hv)
lemma amu (p : W.f.Factors) :
    AdjoinRoot.root (p : K[X]) ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ = 0 := by
  have hz : AdjoinRoot.mk (p : K[X]) W.f = 0 :=
    AdjoinRoot.mk_eq_zero.mpr p.dvd
  simpa [f, AdjoinRoot.algebraMap_eq] using hz
lemma amy (p : W.f.Factors) :
    (3 * AdjoinRoot.root (p : K[X]) ^ 2 + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₄)
        * ((2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 2 - 6 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄) * AdjoinRoot.root (p : K[X]) ^ 2
          + (2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 3 - 7 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ + 9 * algebraMap K (AdjoinRoot (p : K[X])) W.a₆) * AdjoinRoot.root (p : K[X])
          + (algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ - 4 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ ^ 2 + 3 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) W.a₆)) =
      algebraMap K (AdjoinRoot (p : K[X])) W.f.discr := by
  have h := W.agg (AdjoinRoot.root (p : K[X]))
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero.mpr p.dvd, zero_mul,
    zero_add, agd] at h
  simpa only [map_add, map_mul, map_pow, map_ofNat, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    AdjoinRoot.algebraMap_eq] using h
lemma ana (p : W.f.Factors) (x : K) :
    AdjoinRoot.mk (p : K[X]) (W.fCofactor x) =
      AdjoinRoot.root (p : K[X]) ^ 2 + (algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₂) * AdjoinRoot.root (p : K[X]) + (algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) := by
  simp only [fCofactor, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    ← AdjoinRoot.algebraMap_eq]
variable [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
  {w : HeightOneSpectrum (W.amn R p)}
  (hW : W.alp ((w.under R).valuation K)) (hd : (w.under R).valuation K W.f.discr = 1)
  (hderiv : w.valuation (AdjoinRoot (p : K[X]))
    (3 * AdjoinRoot.root (p : K[X]) ^ 2
      + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X])
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1)
include hW in
lemma anc : w.valuation (AdjoinRoot (p : K[X])) (AdjoinRoot.root (p : K[X])) ≤ 1 :=
  Valuation.alk _
    (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄)
    (W.valuation_algebraMap_le_one R p w hW.a₆)
    (W.amu p)
lemma valuation_algebraMap_eq_one {z : K} (hz : (w.under R).valuation K z = 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) = 1 := by
  rw [← W.amp R p w z, hz, one_pow]
include hW hd in
lemma ane :
    w.valuation (AdjoinRoot (p : K[X])) (3 * AdjoinRoot.root (p : K[X]) ^ 2 + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1 :=
  Valuation.alb _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
    (W.anc R p hW) (W.valuation_algebraMap_eq_one R p hd)
    (W.amy p)
include hW in
lemma anf {x : K} (hx : W.f.eval x = 0)
    (hdx : (w.under R).valuation K (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) + AdjoinRoot.mk (p : K[X]) (W.fCofactor x)) = 1 := by
  rw [W.ana p x]
  refine Valuation.alm _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
    (by rw [← W.agl, hx, map_zero]) (W.amu p) ?_
  simpa only [map_add, map_mul, map_pow, map_ofNat] using
    W.valuation_algebraMap_eq_one R p (w := w) hdx
end
section
variable [W.IsElliptic] [W.IsCharNeTwoNF]
  (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (p : W.f.Factors)
  {x y : K} (h : W.Equation x y) (hx : W.f.eval x ≠ 0)
  (u : (AdjoinRoot (p : K[X]))ˣ)
  (hu : (u : AdjoinRoot (p : K[X])) =
    algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]))
  (w : HeightOneSpectrum (W.amn R p))
  (hW : W.alp ((w.under R).valuation K))
  (hderiv : w.valuation (AdjoinRoot (p : K[X]))
    (3 * AdjoinRoot.root (p : K[X]) ^ 2
      + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X])
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1)
include h hx hu hW
lemma ang
    (hx' : 1 < w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x)) :
    (2 : Int) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have hx0 : algebraMap K (AdjoinRoot (p : K[X])) x ≠ 0 := (w.valuation (AdjoinRoot (p : K[X]))).ne_zero_iff.mp (zero_lt_one.trans hx').ne'
  have hy0 : algebraMap K (AdjoinRoot (p : K[X])) y ≠ 0 := (_root_.map_ne_zero _).mpr (W.agt h hx)
  have heq : algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 = algebraMap K (AdjoinRoot (p : K[X])) x ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ := by
    rw [← W.agl, (agn W x y).mp h, map_pow]
  have hkey : w.valuation (AdjoinRoot (p : K[X])) u = w.valuation (AdjoinRoot (p : K[X])) (Units.mk0 _ (div_ne_zero hy0 hx0)) ^ 2 := by
    rw [hu, Units.val_mk0]
    exact Valuation.alo _ (W.valuation_algebraMap_le_one R p w hW.a₂)
      (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
      (W.anc R p hW) hx' heq
  simpa using w.vq hkey
include hderiv in
lemma anh
    (hx' : w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x) ≤ 1) :
    (2 : Int) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have hy0 : algebraMap K (AdjoinRoot (p : K[X])) y ≠ 0 := (_root_.map_ne_zero _).mpr (W.agt h hx)
  have heq : algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 = algebraMap K (AdjoinRoot (p : K[X])) x ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ := by
    rw [← W.agl, (agn W x y).mp h, map_pow]
  have hfac : (algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X])) * (algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + AdjoinRoot.root (p : K[X]) * algebraMap K (AdjoinRoot (p : K[X])) x + AdjoinRoot.root (p : K[X]) ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X])) x + AdjoinRoot.root (p : K[X]))
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 := by
    linear_combination -W.amu p - heq
  rcases Valuation.ale _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.anc R p hW) hx' hderiv hfac with h1 | h1
  · simpa using w.vq (n := 2) (z := 1)
      (by rw [Units.val_one, map_one, one_pow, hu, h1])
  · simpa using w.vq (n := 2) (z := Units.mk0 _ hy0)
      (by simpa [hu] using h1)
include hderiv in
lemma anj :
    (2 : Int) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  by_cases hx' : 1 < w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x)
  · exact W.ang R p h hx u hu w hW hx'
  · exact W.anh R p h hx u hu w hW hderiv
      (not_lt.mp hx')
end
section
variable [W.IsElliptic] [W.IsCharNeTwoNF]
lemma ank (x : K) (p : W.f.Factors) :
    AdjoinRoot.ach W.f_ne_zero W.agi p (AdjoinRoot.mk W.f (C x - X)) =
      algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) := by
  rw [AdjoinRoot.aci, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]
lemma anm (x : K) (p : W.f.Factors) :
    AdjoinRoot.ach W.f_ne_zero W.agi p
        (AdjoinRoot.mk W.f (C x - X + W.fCofactor x)) =
      algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) + AdjoinRoot.mk (p : K[X]) (W.fCofactor x) := by
  rw [AdjoinRoot.aci, map_add, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]
variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (S : Set (HeightOneSpectrum R))
noncomputable def ano (p : W.f.Factors) :
    Subgroup (Units.modPow (AdjoinRoot (p : K[X])) 2) :=
  IsDedekindDomain.aal R (W.amn R p) (AdjoinRoot (p : K[X])) S 2
noncomputable def anw :
    Subgroup ((p : W.f.Factors) → Units.modPow (AdjoinRoot (p : K[X])) 2) :=
  Subgroup.pi Set.univ (W.ano R S)
noncomputable def anz : Subgroup W.M :=
  (W.anw R S).comap
    (AdjoinRoot.aco W.f_ne_zero W.agi 2).toMonoidHom
lemma apa (m : W.M) :
    m ∈ W.anz R S ↔ ∀ p : W.f.Factors,
      AdjoinRoot.aco W.f_ne_zero W.agi 2 m p ∈
        W.ano R S p := by
  simp [anz, anw, Subgroup.mem_pi]
lemma ape (p : W.f.Factors) (u : (AdjoinRoot (p : K[X]))ˣ) :
    (QuotientGroup.mk u : Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.ano R S p ↔
      ∀ w : HeightOneSpectrum (W.amn R p),
        w ∉ HeightOneSpectrum.zo R (W.amn R p) S →
          (2 : Int) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) :=
  forall₂_congr fun w _ => HeightOneSpectrum.xd w 2 u
variable (hS : ∀ v ∉ S, W.alp (v.valuation K)) (hSd : ∀ v ∉ S, v.valuation K W.f.discr = 1)
include hS hSd in
lemma aph {x y : K} (h : W.Equation x y)
    (hx : W.f.eval x ≠ 0) (p : W.f.Factors) :
    (((aje hx).map
      (AdjoinRoot.ach W.f_ne_zero W.agi p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.ano R S p := by
  rw [W.ape R S p]
  intro w hw
  have hv := W.amt R p hw
  refine W.anj R p h hx _ ?_ w (hS _ hv)
    (W.ane R p (hS _ hv) (hSd _ hv))
  exact W.ank x p
include hS hSd in
lemma apk {x : K} (hx : W.f.eval x = 0)
    (p : W.f.Factors) :
    (((ajj hx).map
      (AdjoinRoot.ach W.f_ne_zero W.agi p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.ano R S p := by
  rw [W.ape R S p]
  intro w hw
  have hv := W.amt R p hw
  set u := ((ajj hx).map
    (AdjoinRoot.ach W.f_ne_zero W.agi p)).unit with hudef
  have hval : w.valuation (AdjoinRoot (p : K[X])) (u : AdjoinRoot (p : K[X])) = 1 := by
    rw [hudef, IsUnit.unit_spec, W.anm x p]
    exact W.anf R p (hS _ hv) hx
      (W.amm hx (hS _ hv) (hSd _ hv))
  simpa using w.vq (n := 2) (z := 1) (by simp [hval])
section
variable [DecidableEq K]
include hS hSd in
lemma apl {x y : K} (h : W.Equation x y) (p : W.f.Factors) :
    AdjoinRoot.aco W.f_ne_zero W.agi 2 (W.μX x) p ∈
      W.ano R S p := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · rw [μX_of_eval_f_eq_zero hx, AdjoinRoot.acr]
    exact W.apk R S hS hSd hx p
  · rw [μX_of_eval_f_ne_zero hx, AdjoinRoot.acr]
    exact W.aph R S hS hSd h hx p
include hS hSd in
theorem apo : (μ (W := W)).range ≤ W.anz R S := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [μ_apply]
  match P with
  | 0 => rw [μ₀_zero]; exact one_mem _
  | .some x y h =>
    rw [μ₀_some, apa]
    exact fun p => W.apl R S hS hSd h.1 p
end
section
variable [(p : W.f.Factors) → Finite (ClassGroup (W.amn R p))]
  [(p : W.f.Factors) → IsMulFG (W.amn R p)ˣ]
theorem apr (hS : S.Finite) (p : W.f.Factors) :
    Finite (W.ano R S p) :=
  afu (W.amn R p) (AdjoinRoot (p : K[X]))
    (HeightOneSpectrum.zo R (W.amn R p) S) 2
    (HeightOneSpectrum.aae R (W.amn R p) hS)
theorem aps (hS : S.Finite) : Finite (W.anz R S) := by
  have := Polynomial.Factors.finite W.f_ne_zero
  have (p : W.f.Factors) : Finite (W.ano R S p) :=
    W.apr R S hS p
  have : Finite (W.anw R S) := Subgroup.instFinitePi
  exact Subgroup.oz
    (AdjoinRoot.aco W.f_ne_zero W.agi 2).injective (W.anw R S)
variable [DecidableEq K]
include R in
theorem apt :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex := by
  rw [aky]
  have := W.aps R (W.badPrimes R) (W.alu R)
  exact ((W.anz R (W.badPrimes R) : Set W.M).toFinite.subset
    (W.apo R (W.badPrimes R)
      (fun _ hv => W.amb R hv)
      (fun _ hv => W.ami R hv))).to_subtype
end
end
end WeierstrassCurve.Affine
end
end
section
section
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] {W : Affine F}
section
open Height
variable [AdmissibleAbsValues F] [Northcott (logHeight₁ (K := F))] [DecidableEq F]
  [W.toAffine.IsElliptic]
theorem fg_point (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] [W.IsCharNeTwoNF]
    [(p : W.f.Factors) → Finite (ClassGroup (W.amn R p))]
    [(p : W.f.Factors) → IsMulFG (W.amn R p)ˣ] :
    IsAddFG W.Point := by
  have H₂ (P : W.Point) : 0 ≤ P.mwHeight := by
    rw [Point.ju P]
    positivity
  obtain ⟨C, hC⟩ := oa W
  exact AddCommGroup.fg_of_descent' (W.apt R) H₂ hC
end
end WeierstrassCurve.Affine
end
end
theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H2_R2.H1 := by
  intro E
  letI : E.toWeierstrass.IsCharNeTwoNF := ⟨rfl, rfl⟩
  have (p : E.toWeierstrass.f.Factors) :
      Finite (ClassGroup (E.toWeierstrass.amn Int p)) := by
    change Finite (ClassGroup (NumberField.RingOfIntegers (AdjoinRoot (p : Polynomial Rat))))
    infer_instance
  have (p : E.toWeierstrass.f.Factors) :
      IsMulFG (E.toWeierstrass.amn Int p)ˣ := by
    change Group.FG (NumberField.RingOfIntegers (AdjoinRoot (p : Polynomial Rat)))ˣ
    infer_instance
  exact Module.Finite.iff_addGroup_fg.mpr
    (WeierstrassCurve.Affine.fg_point (W := E.toWeierstrass) Int)
