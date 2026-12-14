import OMAStatements.S_mo_327786

namespace OMA.P_mo_327786

open OMA.S_mo_327786

/-!
# Proof of mo-327786: Localization of multiplicity and fibers of the normal cone

1. Section 1: Ideal powers and normal cone graded pieces commute with localization S^{-1}.
2. Section 2: Concrete degree-4 generator space W_t = ker(lambda_t) and stabilization
   W_t * W_t = K[x, y]_8 for t not in {0, 1, -1}, plus Hilbert-Samuel length formula.
3. Section 3: Univariate polynomial ring Poly1 K over any Field K with Euclidean division,
   Euclidean GCD, Bezout identity, and p^2 | q^2 -> p | q.
4. Section 4: Extension of any GradedFiberIso K t1 t2 from A_{t1} to K[x, y]_4,
   recovery of M in GL_2(K), hyperplane preservation, and binary-quartic I/J invariant
   identities yielding (1 + 3 t2^2)^3 (t1 - t1^3)^2 = (1 + 3 t1^2)^3 (t2 - t2^3)^2.
5. Section 5: Concrete failure of generic isomorphism over Q (A_2 != A_3 and for every
   finite excluded set B : List Rat, strictly decreasing j(n) for n >= 2 gives non-isomorphic
   fibers inside A^1_Q \ B).
-/

-- ============================================================================
-- Section 1: Commutation of ideal powers and normal cone pieces with localization
-- ============================================================================

section LocalizationNormalCone

variable {R : Type} [CommRing R]

private theorem idealPow_mul_left (I : IdealSub R) (r : R) {d : Nat} {a : R}
    (ha : IdealPow I d a) : IdealPow I d (r * a) := by
  induction ha with
  | zero_deg x => exact IdealPow.zero_deg (r * x)
  | zero_mem d => rw [mul_zero]; exact IdealPow.zero_mem d
  | add_mem _ _ ih1 ih2 => rw [mul_add]; exact IdealPow.add_mem ih1 ih2
  | mul_mem h1 h2 _ => rw [← mul_assoc]; exact IdealPow.mul_mem (I.mul_mem_left r h1) h2

private theorem idealPow_neg (I : IdealSub R) {d : Nat} {a : R}
    (ha : IdealPow I d a) : IdealPow I d (-a) := by
  rw [← neg_one_mul]
  exact idealPow_mul_left I (-1) ha

private theorem idealPow_one_mp (I : IdealSub R) {d : Nat} {a : R}
    (ha : IdealPow I d a) (hd : d = 1) : I.mem a := by
  induction ha with
  | zero_deg _ => exact absurd hd (by omega)
  | zero_mem _ => exact I.zero_mem
  | add_mem _ _ ih1 ih2 => exact I.add_mem (ih1 hd) (ih2 hd)
  | mul_mem h1 _ _ => rw [mul_comm]; exact I.mul_mem_left _ h1

private theorem idealPow_one_mpr (I : IdealSub R) {a : R} (ha : I.mem a) :
    IdealPow I 1 a := by
  rw [← mul_one a]
  exact IdealPow.mul_mem ha (IdealPow.zero_deg 1)

private theorem locRel_refl (S : MultSub R) (p : R × { s : R // S.mem s }) :
    locRel S p p :=
  ⟨⟨1, S.one_mem⟩, by ring⟩

private theorem locRel_symm (S : MultSub R) {p q : R × { s : R // S.mem s }}
    (h : locRel S p q) : locRel S q p := by
  rcases h with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  have h1 : u.1 * (q.1 * p.2.1 - p.1 * q.2.1) = -(u.1 * (p.1 * q.2.1 - q.1 * p.2.1)) := by ring
  rw [h1, hu, neg_zero]

private theorem locRel_trans (S : MultSub R) {p q r : R × { s : R // S.mem s }}
    (h1 : locRel S p q) (h2 : locRel S q r) : locRel S p r := by
  rcases h1 with ⟨u1, hu1⟩
  rcases h2 with ⟨u2, hu2⟩
  refine ⟨⟨u1.1 * u2.1 * q.2.1, S.mul_mem (S.mul_mem u1.2 u2.2) q.2.2⟩, ?_⟩
  have hid : u1.1 * u2.1 * q.2.1 * (p.1 * r.2.1 - r.1 * p.2.1) =
      u2.1 * r.2.1 * (u1.1 * (p.1 * q.2.1 - q.1 * p.2.1)) +
      u1.1 * p.2.1 * (u2.1 * (q.1 * r.2.1 - r.1 * q.2.1)) := by ring
  rw [hid, hu1, hu2, mul_zero, mul_zero, add_zero]

private theorem quot_exact_of_equiv {α : Type} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsymm : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop := Quot.lift (fun x => r a x) (fun _ _ hxy =>
    propext ⟨fun hax => htrans hax hxy, fun hay => htrans hay (hsymm hxy)⟩)
  have ha : P (Quot.mk r a) := hrefl a
  rw [h] at ha
  exact ha

private theorem loc_eq_iff (S : MultSub R) (p q : R × { s : R // S.mem s }) :
    Quot.mk (locRel S) p = Quot.mk (locRel S) q ↔ locRel S p q :=
  ⟨quot_exact_of_equiv (locRel_refl S) (locRel_symm S) (locRel_trans S), Quot.sound⟩

private theorem locIdealPow_iff (S : MultSub R) (I : IdealSub R) (d : Nat) (x : LocRing R S) :
    LocIdealPow S I d x ↔ locExtPow S I d x := by
  constructor
  · intro hx
    induction hx with
    | zero_deg z =>
      induction z using Quot.ind with
      | _ p => exact ⟨p.1, p.2, IdealPow.zero_deg p.1, rfl⟩
    | zero_mem d =>
      exact ⟨0, ⟨1, S.one_mem⟩, IdealPow.zero_mem d, rfl⟩
    | add_mem _ _ ih1 ih2 =>
      rcases ih1 with ⟨a, sa, ha, rfl⟩
      rcases ih2 with ⟨b, sb, hb, rfl⟩
      refine ⟨a * sb.1 + b * sa.1, ⟨sa.1 * sb.1, S.mul_mem sa.2 sb.2⟩, ?_, rfl⟩
      have ha' : IdealPow I _ (sb.1 * a) := idealPow_mul_left I sb.1 ha
      have hb' : IdealPow I _ (sa.1 * b) := idealPow_mul_left I sa.1 hb
      rw [mul_comm a sb.1, mul_comm b sa.1]
      exact IdealPow.add_mem ha' hb'
    | mul_mem h1 _ ih2 =>
      rcases h1 with ⟨a, sa, ha, rfl⟩
      rcases ih2 with ⟨b, sb, hb, rfl⟩
      refine ⟨a * b, ⟨sa.1 * sb.1, S.mul_mem sa.2 sb.2⟩, ?_, rfl⟩
      exact IdealPow.mul_mem (idealPow_one_mp I ha rfl) hb
  · rintro ⟨a, s, ha, rfl⟩
    revert s
    induction ha with
    | zero_deg r =>
      intro s
      exact LocIdealPow.zero_deg _
    | zero_mem d =>
      intro s
      have heq : Quot.mk (locRel S) (0, s) = Quot.mk (locRel S) (0, ⟨1, S.one_mem⟩) :=
        Quot.sound ⟨⟨1, S.one_mem⟩, by ring⟩
      rw [heq]
      exact LocIdealPow.zero_mem d
    | @add_mem _ a b _ _ ih1 ih2 =>
      intro s
      have heq : Quot.mk (locRel S) (a + b, s) =
          locAdd S (Quot.mk (locRel S) (a, s)) (Quot.mk (locRel S) (b, s)) := by
        apply Quot.sound
        exact ⟨⟨1, S.one_mem⟩, by ring⟩
      rw [heq]
      exact LocIdealPow.add_mem (ih1 s) (ih2 s)
    | @mul_mem _ a b h1 _ ih2 =>
      intro s
      have heq : Quot.mk (locRel S) (a * b, s) =
          locMul S (Quot.mk (locRel S) (a, ⟨1, S.one_mem⟩)) (Quot.mk (locRel S) (b, s)) := by
        apply Quot.sound
        exact ⟨⟨1, S.one_mem⟩, by ring⟩
      rw [heq]
      exact LocIdealPow.mul_mem ⟨a, ⟨1, S.one_mem⟩, idealPow_one_mpr I h1, rfl⟩ (ih2 s)

private theorem grLocRel_refl (S : MultSub R) (I : IdealSub R) (d : Nat)
    (x : { z : LocRing R S // locExtPow S I d z }) : grLocRel S I d x x := by
  rcases x.2 with ⟨a, sa, _, hxa⟩
  refine ⟨a, a, sa, sa, ⟨1, S.one_mem⟩, hxa, hxa, ?_⟩
  have h0 : (1 : R) * (a * sa.1 - a * sa.1) = 0 := by ring
  rw [h0]
  exact IdealPow.zero_mem (d + 1)

private theorem grLocRel_symm (S : MultSub R) (I : IdealSub R) (d : Nat)
    {x y : { z : LocRing R S // locExtPow S I d z }}
    (h : grLocRel S I d x y) : grLocRel S I d y x := by
  rcases h with ⟨a, b, sa, sb, u, hxa, hyb, hu⟩
  refine ⟨b, a, sb, sa, u, hyb, hxa, ?_⟩
  have h1 : u.1 * (b * sa.1 - a * sb.1) = -(u.1 * (a * sb.1 - b * sa.1)) := by ring
  rw [h1]
  exact idealPow_neg I hu

private theorem grLocRel_trans (S : MultSub R) (I : IdealSub R) (d : Nat)
    {x y z : { w : LocRing R S // locExtPow S I d w }}
    (h1 : grLocRel S I d x y) (h2 : grLocRel S I d y z) : grLocRel S I d x z := by
  rcases h1 with ⟨a, b1, sa, sb1, u1, hxa, hy1, hu1⟩
  rcases h2 with ⟨b2, c, sb2, sc, u2, hy2, hzc, hu2⟩
  have hbeq : Quot.mk (locRel S) (b1, sb1) = Quot.mk (locRel S) (b2, sb2) :=
    hy1.symm.trans hy2
  rcases (loc_eq_iff S (b1, sb1) (b2, sb2)).mp hbeq with ⟨u3, hu3⟩
  refine ⟨a, c, sa, sc,
    ⟨u1.1 * u2.1 * u3.1 * sb1.1 * sb2.1,
      S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem u1.2 u2.2) u3.2) sb1.2) sb2.2⟩,
    hxa, hzc, ?_⟩
  have hid : u1.1 * u2.1 * u3.1 * sb1.1 * sb2.1 * (a * sc.1 - c * sa.1) =
      (u2.1 * u3.1 * sb2.1 * sc.1) * (u1.1 * (a * sb1.1 - b1 * sa.1)) +
      (u1.1 * u2.1 * sa.1 * sc.1) * (u3.1 * (b1 * sb2.1 - b2 * sb1.1)) +
      (u1.1 * u3.1 * sb1.1 * sa.1) * (u2.1 * (b2 * sc.1 - c * sb2.1)) := by ring
  rw [hid, hu3, mul_zero, add_zero]
  exact IdealPow.add_mem (idealPow_mul_left I _ hu1) (idealPow_mul_left I _ hu2)

private theorem canonLocGrMap_bijective (S : MultSub R) (I : IdealSub R) (d : Nat) :
    Function.Bijective (canonLocGrMap S I d) := by
  constructor
  · intro x y hxy
    induction x using Quot.ind with
    | _ p =>
      induction y using Quot.ind with
      | _ q =>
        have hrel : grLocRel S I d
            ⟨Quot.mk (locRel S) (p.1.1, p.2), ⟨p.1.1, p.2, p.1.2, rfl⟩⟩
            ⟨Quot.mk (locRel S) (q.1.1, q.2), ⟨q.1.1, q.2, q.1.2, rfl⟩⟩ :=
          quot_exact_of_equiv (grLocRel_refl S I d) (grLocRel_symm S I d) (grLocRel_trans S I d) hxy
        rcases hrel with ⟨a, b, sa, sb, u, hp, hq, hu⟩
        rcases (loc_eq_iff S (p.1.1, p.2) (a, sa)).mp hp with ⟨u1, hu1⟩
        rcases (loc_eq_iff S (q.1.1, q.2) (b, sb)).mp hq with ⟨u2, hu2⟩
        apply Quot.sound
        refine ⟨⟨u.1 * u1.1 * u2.1 * sa.1 * sb.1,
          S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem u.2 u1.2) u2.2) sa.2) sb.2⟩, ?_⟩
        have hid : u.1 * u1.1 * u2.1 * sa.1 * sb.1 * (p.1.1 * q.2.1 - q.1.1 * p.2.1) =
            (u.1 * u2.1 * sb.1 * q.2.1) * (u1.1 * (p.1.1 * sa.1 - a * p.2.1)) +
            (u1.1 * u2.1 * p.2.1 * q.2.1) * (u.1 * (a * sb.1 - b * sa.1)) +
            (-(u.1 * u1.1 * sa.1 * p.2.1)) * (u2.1 * (q.1.1 * sb.1 - b * q.2.1)) := by ring
        rw [hid, hu1, hu2, mul_zero, mul_zero, zero_add, add_zero]
        exact idealPow_mul_left I _ hu
  · intro y
    induction y using Quot.ind with
    | _ z =>
      rcases z.2 with ⟨a, s, ha, hza⟩
      refine ⟨Quot.mk (locGrRel S I d) (⟨a, ha⟩, s), ?_⟩
      dsimp only [canonLocGrMap]
      congr 1
      exact Subtype.ext hza.symm

end LocalizationNormalCone

-- ============================================================================
-- Section 2: Concrete W_t = ker(lambda_t), W_t * W_t = K[x,y]_8, and hsLength
-- ============================================================================

section ConcreteQuarticSpan

variable {K : Type} [Field K]

private theorem finSum_congr {n : Nat} (f g : Fin n → K) (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
        h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => dsimp only [finSum]; ring
  | succ m ih =>
    dsimp only [finSum]
    rw [ih]
    ring

private theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => dsimp only [finSum]; ring
  | succ m ih =>
    dsimp only [finSum]
    rw [ih]
    ring

private theorem finSum_zero {n : Nat} (f : Fin n → K) (h : ∀ i, f i = 0) :
    finSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩, add_zero]

private theorem inSpan4_iff (t : K) (f : HomBiPoly K 4) :
    InSpan4 t f ↔ quarticLinearForm t f = 0 := by
  constructor
  · rintro ⟨c1, c2, c3, c4, hf⟩
    dsimp only [quarticLinearForm]
    rw [hf ⟨0, by omega⟩, hf ⟨2, by omega⟩, hf ⟨4, by omega⟩]
    simp [gen1, gen2, gen3, gen4]; ring
  · intro hlf
    refine ⟨f ⟨1, by omega⟩, f ⟨3, by omega⟩, f ⟨0, by omega⟩, f ⟨2, by omega⟩, fun i => ?_⟩
    dsimp only [quarticLinearForm] at hlf
    match i with
    | ⟨0, _⟩ => simp [gen1, gen2, gen3, gen4]
    | ⟨1, _⟩ => simp [gen1, gen2, gen3, gen4]
    | ⟨2, _⟩ => simp [gen1, gen2, gen3, gen4]
    | ⟨3, _⟩ => simp [gen1, gen2, gen3, gen4]
    | ⟨4, _⟩ =>
      simp [gen1, gen2, gen3, gen4]
      have h4 : f 4 = -(f 0 + t * f 2) := by
        have h := congrArg (fun x => x - (f 0 + t * f 2)) hlf
        calc f 4 = f 0 + t * f 2 + f 4 - (f 0 + t * f 2) := by ring
          _ = 0 - (f 0 + t * f 2) := h
          _ = -(f 0 + t * f 2) := by ring
      rw [h4]; ring

private theorem inSpan4_smul (t c : K) {f : HomBiPoly K 4} (hf : InSpan4 t f) :
    InSpan4 t (homSmul c f) := by
  rw [inSpan4_iff] at hf ⊢
  dsimp only [quarticLinearForm, homSmul] at hf ⊢
  have h : c * f ⟨0, by omega⟩ + t * (c * f ⟨2, by omega⟩) + c * f ⟨4, by omega⟩ =
      c * (f ⟨0, by omega⟩ + t * f ⟨2, by omega⟩ + f ⟨4, by omega⟩) := by ring
  rw [h, hf, mul_zero]

private theorem gen1_inSpan4 (t : K) : InSpan4 t (gen1 (K := K)) :=
  (inSpan4_iff t _).mpr (by simp [quarticLinearForm, gen1])

private theorem gen2_inSpan4 (t : K) : InSpan4 t (gen2 (K := K)) :=
  (inSpan4_iff t _).mpr (by simp [quarticLinearForm, gen2])

private theorem gen3_inSpan4 (t : K) : InSpan4 t (gen3 (K := K)) :=
  (inSpan4_iff t _).mpr (by simp [quarticLinearForm, gen3])

private theorem gen4_inSpan4 (t : K) : InSpan4 t (gen4 t) :=
  (inSpan4_iff t _).mpr (by simp [quarticLinearForm, gen4])

private theorem homMul_smul_left {n m : Nat} (c : K) (f : HomBiPoly K n) (g : HomBiPoly K m)
    (k : Fin (n + m + 1)) :
    homMul (homSmul c f) g k = c * homMul f g k := by
  dsimp only [homMul, homSmul]
  rw [← finSum_mul_left]
  apply finSum_congr
  intro i
  by_cases h : i.val ≤ k.val ∧ k.val - i.val ≤ m
  · rw [dif_pos h, dif_pos h, mul_assoc]
  · rw [dif_neg h, dif_neg h, mul_zero]

private theorem prod_span4_full (t : K) (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1)
    (h : HomBiPoly K 8) : InProdSpan4 t h := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hd : t ^ 2 - 1 ≠ 0 := by
    intro hc
    have hfac : (t - 1) * (t + 1) = 0 := by
      have : (t - 1) * (t + 1) = t ^ 2 - 1 := by ring
      rw [this, hc]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact ht1 (sub_eq_zero.mp h1)
    · exact htm1 (eq_neg_of_add_eq_zero_left h2)
  let h0 := h ⟨0, by omega⟩
  let h1 := h ⟨1, by omega⟩
  let h2 := h ⟨2, by omega⟩
  let h3 := h ⟨3, by omega⟩
  let h4 := h ⟨4, by omega⟩
  let h5 := h ⟨5, by omega⟩
  let h6 := h ⟨6, by omega⟩
  let h7 := h ⟨7, by omega⟩
  let h8 := h ⟨8, by omega⟩
  let c0 := 2 * h0 + h0 * (t ^ 2)⁻¹ + h2 * t + h2 * t⁻¹ + h4 - h8 * (t ^ 2)⁻¹
  let c1 := h1
  let c2 := (-h1 * t - h3 - h5 * t - h7) * (t ^ 2 - 1)⁻¹
  let c3 := (-2 * h0 + 2 * h8 + t * (-h2 + h6)) * t⁻¹
  let c4 := (h1 * t + h3 * t ^ 2 + h5 * t + h7) * (t ^ 2 - 1)⁻¹
  let c5 := (-h1 - h3 * t - h5 - h7 * t) * (t ^ 2 - 1)⁻¹
  let c6 := h0
  let c7 := h2
  let c8 := (-h0 - h2 * t + h8) * (t ^ 2)⁻¹
  let f : Fin 9 → HomBiPoly K 4 := fun j =>
    match j with
    | ⟨0, _⟩ => homSmul c0 gen1
    | ⟨1, _⟩ => homSmul c1 gen1
    | ⟨2, _⟩ => homSmul c2 gen1
    | ⟨3, _⟩ => homSmul c3 gen2
    | ⟨4, _⟩ => homSmul c4 gen2
    | ⟨5, _⟩ => homSmul c5 gen2
    | ⟨6, _⟩ => homSmul c6 gen3
    | ⟨7, _⟩ => homSmul c7 gen3
    | ⟨8, _⟩ => homSmul c8 (gen4 t)
  let g : Fin 9 → HomBiPoly K 4 := fun j =>
    match j with
    | ⟨0, _⟩ => gen2
    | ⟨1, _⟩ => gen3
    | ⟨2, _⟩ => gen4 t
    | ⟨3, _⟩ => gen2
    | ⟨4, _⟩ => gen3
    | ⟨5, _⟩ => gen4 t
    | ⟨6, _⟩ => gen3
    | ⟨7, _⟩ => gen4 t
    | ⟨8, _⟩ => gen4 t
  refine ⟨9, f, g, fun j => ?_, fun k => ?_⟩
  · match j with
    | ⟨0, _⟩ => exact ⟨inSpan4_smul t c0 (gen1_inSpan4 t), gen2_inSpan4 t⟩
    | ⟨1, _⟩ => exact ⟨inSpan4_smul t c1 (gen1_inSpan4 t), gen3_inSpan4 t⟩
    | ⟨2, _⟩ => exact ⟨inSpan4_smul t c2 (gen1_inSpan4 t), gen4_inSpan4 t⟩
    | ⟨3, _⟩ => exact ⟨inSpan4_smul t c3 (gen2_inSpan4 t), gen2_inSpan4 t⟩
    | ⟨4, _⟩ => exact ⟨inSpan4_smul t c4 (gen2_inSpan4 t), gen3_inSpan4 t⟩
    | ⟨5, _⟩ => exact ⟨inSpan4_smul t c5 (gen2_inSpan4 t), gen4_inSpan4 t⟩
    | ⟨6, _⟩ => exact ⟨inSpan4_smul t c6 (gen3_inSpan4 t), gen3_inSpan4 t⟩
    | ⟨7, _⟩ => exact ⟨inSpan4_smul t c7 (gen3_inSpan4 t), gen4_inSpan4 t⟩
    | ⟨8, _⟩ => exact ⟨inSpan4_smul t c8 (gen4_inSpan4 t), gen4_inSpan4 t⟩
  · have htinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    have ht2inv : t ^ 2 * (t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht2
    have hdinv : (t ^ 2 - 1) * (t ^ 2 - 1)⁻¹ = 1 := mul_inv_cancel₀ hd
    have hinv_t : t * (t ^ 2)⁻¹ = t⁻¹ := by
      calc t * (t ^ 2)⁻¹ = (t * t⁻¹) * (t * (t ^ 2)⁻¹) := by rw [htinv, one_mul]
        _ = t⁻¹ * (t ^ 2 * (t ^ 2)⁻¹) := by ring
        _ = t⁻¹ := by rw [ht2inv, mul_one]
    have hfin9 : ∀ F : Fin 9 → K,
        finSum 9 F = F ⟨0, by omega⟩ + F ⟨1, by omega⟩ + F ⟨2, by omega⟩ +
          F ⟨3, by omega⟩ + F ⟨4, by omega⟩ + F ⟨5, by omega⟩ +
          F ⟨6, by omega⟩ + F ⟨7, by omega⟩ + F ⟨8, by omega⟩ := fun F => by
      simp [finSum]
    have hfin5 : ∀ F : Fin 5 → K,
        finSum 5 F = F ⟨0, by omega⟩ + F ⟨1, by omega⟩ + F ⟨2, by omega⟩ +
          F ⟨3, by omega⟩ + F ⟨4, by omega⟩ := fun F => by
      simp [finSum]
    have heval : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 : K) (k : Fin 9),
        let f' : Fin 9 → HomBiPoly K 4 := fun j =>
          match j with
          | ⟨0, _⟩ => homSmul a0 gen1
          | ⟨1, _⟩ => homSmul a1 gen1
          | ⟨2, _⟩ => homSmul a2 gen1
          | ⟨3, _⟩ => homSmul a3 gen2
          | ⟨4, _⟩ => homSmul a4 gen2
          | ⟨5, _⟩ => homSmul a5 gen2
          | ⟨6, _⟩ => homSmul a6 gen3
          | ⟨7, _⟩ => homSmul a7 gen3
          | ⟨8, _⟩ => homSmul a8 (gen4 t)
        finSum 9 (fun j => homMul (f' j) (g j) k) =
          match k with
          | ⟨0, _⟩ => a6
          | ⟨1, _⟩ => a1
          | ⟨2, _⟩ => a7
          | ⟨3, _⟩ => a2 + a4
          | ⟨4, _⟩ => a0 - 2 * a6 - t * a7 + a8
          | ⟨5, _⟩ => -a1 - t * a2 + a5
          | ⟨6, _⟩ => a3 - a7 - 2 * t * a8
          | ⟨7, _⟩ => -a4 - t * a5
          | ⟨8, _⟩ => a6 + t * a7 + t ^ 2 * a8 := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 a8 k
      dsimp only
      match k with
      | ⟨0, _⟩ => rw [hfin9]; simp [g, homMul, hfin5, homSmul, gen1, gen2, gen3, gen4]
      | ⟨1, _⟩ => rw [hfin9]; simp [g, homMul, hfin5, homSmul, gen1, gen2, gen3, gen4]
      | ⟨2, _⟩ => rw [hfin9]; simp [g, homMul, hfin5, homSmul, gen1, gen2, gen3, gen4]
      | ⟨3, _⟩ => rw [hfin9]; simp [g, homMul, hfin5, homSmul, gen1, gen2, gen3, gen4]
      | ⟨4, _⟩ => rw [hfin9]; simp [g, homMul, hfin5, homSmul, gen1, gen2, gen3, gen4]; ring
      | ⟨5, _⟩ => rw [hfin9]; simp [g, homMul, hfin5, homSmul, gen1, gen2, gen3, gen4]; ring
      | ⟨6, _⟩ => rw [hfin9]; simp [g, homMul, hfin5, homSmul, gen1, gen2, gen3, gen4]; ring
      | ⟨7, _⟩ => rw [hfin9]; simp [g, homMul, hfin5, homSmul, gen1, gen2, gen3, gen4]; ring
      | ⟨8, _⟩ => rw [hfin9]; simp [g, homMul, hfin5, homSmul, gen1, gen2, gen3, gen4]; ring
    rw [heval c0 c1 c2 c3 c4 c5 c6 c7 c8 k]
    match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ =>
      dsimp only [c2, c4]
      calc h3 = h3 * ((t ^ 2 - 1) * (t ^ 2 - 1)⁻¹) := by rw [hdinv, mul_one]
        _ = (-h1 * t - h3 - h5 * t - h7) * (t ^ 2 - 1)⁻¹ +
            (h1 * t + h3 * t ^ 2 + h5 * t + h7) * (t ^ 2 - 1)⁻¹ := by ring
    | ⟨4, _⟩ =>
      dsimp only [c0, c6, c7, c8]
      calc h4 = 2 * h0 + h0 * (t ^ 2)⁻¹ + h2 * t + h2 * t⁻¹ + h4 - h8 * (t ^ 2)⁻¹ -
            2 * h0 - t * h2 + (-h0 - h2 * t + h8) * (t ^ 2)⁻¹ +
            h2 * (t * (t ^ 2)⁻¹ - t⁻¹) := by ring
        _ = 2 * h0 + h0 * (t ^ 2)⁻¹ + h2 * t + h2 * t⁻¹ + h4 - h8 * (t ^ 2)⁻¹ -
            2 * h0 - t * h2 + (-h0 - h2 * t + h8) * (t ^ 2)⁻¹ := by
            rw [hinv_t, sub_self, mul_zero, add_zero]
    | ⟨5, _⟩ =>
      dsimp only [c1, c2, c5]
      calc h5 = h5 * ((t ^ 2 - 1) * (t ^ 2 - 1)⁻¹) + h1 * ((t ^ 2 - 1) * (t ^ 2 - 1)⁻¹ - 1) := by
            rw [hdinv]; ring
        _ = -h1 - t * ((-h1 * t - h3 - h5 * t - h7) * (t ^ 2 - 1)⁻¹) +
            (-h1 - h3 * t - h5 - h7 * t) * (t ^ 2 - 1)⁻¹ := by ring
    | ⟨6, _⟩ =>
      dsimp only [c3, c7, c8]
      calc h6 = h6 * (t * t⁻¹) + 2 * (h0 - h8) * (t * (t ^ 2)⁻¹ - t⁻¹) +
            h2 * (2 * (t ^ 2 * (t ^ 2)⁻¹) - t * t⁻¹ - 1) := by
            rw [htinv, hinv_t, ht2inv]; ring
        _ = (-2 * h0 + 2 * h8 + t * (-h2 + h6)) * t⁻¹ - h2 -
            2 * t * ((-h0 - h2 * t + h8) * (t ^ 2)⁻¹) := by ring
    | ⟨7, _⟩ =>
      dsimp only [c4, c5]
      calc h7 = h7 * ((t ^ 2 - 1) * (t ^ 2 - 1)⁻¹) := by rw [hdinv, mul_one]
        _ = -((h1 * t + h3 * t ^ 2 + h5 * t + h7) * (t ^ 2 - 1)⁻¹) -
            t * ((-h1 - h3 * t - h5 - h7 * t) * (t ^ 2 - 1)⁻¹) := by ring
    | ⟨8, _⟩ =>
      dsimp only [c6, c7, c8]
      calc h8 = h0 + h2 * t + (-h0 - h2 * t + h8) * (t ^ 2 * (t ^ 2)⁻¹) := by
            rw [ht2inv, mul_one]; ring
        _ = h0 + t * h2 + t ^ 2 * ((-h0 - h2 * t + h8) * (t ^ 2)⁻¹) := by ring

private theorem hsLength_formula :
    hsLength 1 = 11 ∧ ∀ n : Nat, 2 ≤ n → 2 * hsLength n = 16 * n ^ 2 + 4 * n := by
  refine ⟨rfl, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  dsimp only [hsLength]
  have heven : 2 ∣ (4 * (k + 2) + 1) * (4 * (k + 2)) := by
    refine ⟨(4 * (k + 2) + 1) * (2 * (k + 2)), ?_⟩
    ring
  rw [Nat.mul_div_cancel' heven]
  ring

end ConcreteQuarticSpan

-- ============================================================================
-- Section 3: Univariate polynomial ring Poly1 K and Euclidean GCD
-- ============================================================================

section UnivariatePoly

variable {K : Type} [Field K]

private structure Poly1 (K : Type) [Field K] where
  coeff : Nat → K
  supp : ∃ N : Nat, ∀ i, N ≤ i → coeff i = 0

private theorem poly1_ext {p q : Poly1 K} (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  cases p; cases q; congr 1; funext i; exact h i

private def pZero : Poly1 K := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

private def pConst (c : K) : Poly1 K :=
  ⟨fun i => if i = 0 then c else 0, ⟨1, fun i hi => if_neg (by omega)⟩⟩

private def pOne : Poly1 K := pConst 1

private def pAdd (p q : Poly1 K) : Poly1 K :=
  ⟨fun i => p.coeff i + q.coeff i, by
    rcases p.supp with ⟨Np, hp⟩
    rcases q.supp with ⟨Nq, hq⟩
    refine ⟨max Np Nq, fun i hi => ?_⟩
    rw [hp i (Nat.le_trans (Nat.le_max_left _ _) hi),
        hq i (Nat.le_trans (Nat.le_max_right _ _) hi), add_zero]⟩

private def pNeg (p : Poly1 K) : Poly1 K :=
  ⟨fun i => -p.coeff i, by
    rcases p.supp with ⟨N, hp⟩
    exact ⟨N, fun i hi => by rw [hp i hi, neg_zero]⟩⟩

private def pSub (p q : Poly1 K) : Poly1 K := pAdd p (pNeg q)

private def pSmul (c : K) (p : Poly1 K) : Poly1 K :=
  ⟨fun i => c * p.coeff i, by
    rcases p.supp with ⟨N, hp⟩
    exact ⟨N, fun i hi => by rw [hp i hi, mul_zero]⟩⟩

private def pShift (k : Nat) (p : Poly1 K) : Poly1 K :=
  ⟨fun i => if k ≤ i then p.coeff (i - k) else 0, by
    rcases p.supp with ⟨N, hp⟩
    refine ⟨N + k, fun i hi => ?_⟩
    rw [if_pos (by omega)]
    exact hp (i - k) (by omega)⟩

private def pMul (p q : Poly1 K) : Poly1 K :=
  ⟨fun k => finSum (k + 1) (fun i => p.coeff i.val * q.coeff (k - i.val)), by
    rcases p.supp with ⟨Np, hp⟩
    rcases q.supp with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun k hk => finSum_zero _ (fun i => ?_)⟩
    by_cases hi : Np ≤ i.val
    · rw [hp i.val hi, zero_mul]
    · rw [hq (k - i.val) (by omega), mul_zero]⟩

private theorem finSum_single {n : Nat} (j : Nat) (hj : j < n) (f : Fin n → K)
    (h : ∀ i : Fin n, i.val ≠ j → f i = 0) :
    finSum n f = f ⟨j, hj⟩ := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    dsimp only [finSum]
    by_cases hjm : j = m
    · subst hjm
      rw [finSum_zero _ (fun i => h i.castSucc (Nat.ne_of_lt i.isLt)), zero_add]
    · have hlt : j < m := by omega
      rw [ih hlt (fun i => f i.castSucc) (fun i hi => h i.castSucc hi),
          h ⟨m, Nat.lt_succ_self m⟩ (Ne.symm hjm), add_zero]
      rfl

private theorem pAdd_comm (p q : Poly1 K) : pAdd p q = pAdd q p :=
  poly1_ext (fun _ => add_comm _ _)

private theorem pAdd_assoc (p q r : Poly1 K) : pAdd (pAdd p q) r = pAdd p (pAdd q r) :=
  poly1_ext (fun _ => add_assoc _ _ _)

private theorem pAdd_zero (p : Poly1 K) : pAdd p pZero = p :=
  poly1_ext (fun _ => add_zero _)

private theorem pZero_add (p : Poly1 K) : pAdd pZero p = p :=
  poly1_ext (fun _ => zero_add _)

private theorem pSub_self (p : Poly1 K) : pSub p p = pZero :=
  poly1_ext (fun _ => add_neg_cancel _)

private theorem pMul_comm (p q : Poly1 K) : pMul p q = pMul q p := by
  apply poly1_ext; intro k
  dsimp only [pMul]
  have hrev : ∀ (m : Nat) (f : Fin m → K),
      finSum m f = finSum m (fun i => f ⟨m - 1 - i.val, by omega⟩) := by
    intro m f
    induction m with
    | zero => rfl
    | succ m ih =>
      have hfin : ∀ (r : Nat) (g : Fin (r + 1) → K),
          finSum (r + 1) g = finSum r (fun i => g i.castSucc) + g ⟨r, Nat.lt_succ_self r⟩ :=
        fun _ _ => rfl
      have hsplit : ∀ (r : Nat) (g : Fin (r + 1) → K),
          finSum (r + 1) g = g ⟨0, by omega⟩ + finSum r (fun i => g ⟨i.val + 1, by omega⟩) := by
        intro r g
        induction r with
        | zero => dsimp only [finSum]; ring
        | succ r ihr =>
          rw [hfin (r + 1), ihr (fun i => g i.castSucc), add_assoc]
          rfl
      rw [hfin m f, hsplit m (fun i => f ⟨m + 1 - 1 - i.val, by omega⟩)]
      have h0 : (⟨m + 1 - 1 - 0, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
      rw [h0, add_comm]
      congr 1
      rw [ih (fun i => f i.castSucc)]
      apply finSum_congr; intro i
      congr 1; apply Fin.ext; simp only [Fin.val_castSucc]; omega
  rw [hrev (k + 1)]
  apply finSum_congr; intro i
  dsimp only
  have h1 : k + 1 - 1 - i.val = k - i.val := by omega
  rw [h1]
  have h2 : k - (k - i.val) = i.val := by omega
  rw [h2, mul_comm]

private theorem pMul_one (p : Poly1 K) : pMul p pOne = p := by
  apply poly1_ext; intro k
  dsimp only [pMul, pOne, pConst]
  rw [finSum_single k (Nat.lt_succ_self k)]
  · dsimp only
    rw [Nat.sub_self, if_pos rfl, mul_one]
  · intro i hi
    have hne : k - i.val ≠ 0 := by omega
    rw [if_neg hne, mul_zero]

private theorem pOne_mul (p : Poly1 K) : pMul pOne p = p := by
  rw [pMul_comm, pMul_one]

private theorem pMul_zero (p : Poly1 K) : pMul p pZero = pZero := by
  apply poly1_ext; intro k
  dsimp only [pMul, pZero]
  exact finSum_zero _ (fun _ => mul_zero _)

private theorem pZero_mul (p : Poly1 K) : pMul pZero p = pZero := by
  rw [pMul_comm, pMul_zero]

private theorem pMul_add (p q r : Poly1 K) : pMul p (pAdd q r) = pAdd (pMul p q) (pMul p r) := by
  apply poly1_ext; intro k
  dsimp only [pMul, pAdd]
  rw [← finSum_add]
  apply finSum_congr; intro i; ring

private theorem pAdd_mul (p q r : Poly1 K) : pMul (pAdd p q) r = pAdd (pMul p r) (pMul q r) := by
  rw [pMul_comm, pMul_add, pMul_comm r p, pMul_comm r q]

private theorem pMul_neg (p q : Poly1 K) : pMul p (pNeg q) = pNeg (pMul p q) := by
  apply poly1_ext; intro k
  dsimp only [pMul, pNeg]
  have h : finSum (k + 1) (fun i => p.coeff i.val * -q.coeff (k - i.val)) =
      finSum (k + 1) (fun i => (-1 : K) * (p.coeff i.val * q.coeff (k - i.val))) :=
    finSum_congr _ _ (fun i => by ring)
  rw [h, finSum_mul_left]; ring

private theorem pMul_sub (p q r : Poly1 K) : pMul p (pSub q r) = pSub (pMul p q) (pMul p r) := by
  dsimp only [pSub]; rw [pMul_add, pMul_neg]

private theorem pSub_mul (p q r : Poly1 K) : pMul (pSub p q) r = pSub (pMul p r) (pMul q r) := by
  rw [pMul_comm, pMul_sub, pMul_comm r p, pMul_comm r q]

private theorem pMul_assoc (p q r : Poly1 K) : pMul (pMul p q) r = pMul p (pMul q r) := by
  apply poly1_ext; intro k
  dsimp only [pMul]
  -- Swap finite sums over i + j + l = k
  have hsum_swap : ∀ (n : Nat) (F : Nat → Nat → K),
      finSum (n + 1) (fun i => finSum (i.val + 1) (fun j => F j.val (i.val - j.val))) =
      finSum (n + 1) (fun j => finSum (n - j.val + 1) (fun l => F j.val l.val)) := by
    intro n F
    have hfin : ∀ (r : Nat) (g : Fin (r + 1) → K),
        finSum (r + 1) g = finSum r (fun i => g i.castSucc) + g ⟨r, Nat.lt_succ_self r⟩ :=
      fun _ _ => rfl
    induction n with
    | zero =>
      rfl
    | succ m ih =>
      have hL1 : finSum (m + 1 + 1) (fun i => finSum (i.val + 1) (fun j => F j.val (i.val - j.val))) =
          finSum (m + 1) (fun i => finSum (i.val + 1) (fun j => F j.val (i.val - j.val))) +
          (finSum (m + 1) (fun j => F j.val (m + 1 - j.val)) + F (m + 1) (m + 1 - (m + 1))) := rfl
      have hR1 : finSum (m + 1 + 1) (fun j => finSum (m + 1 - j.val + 1) (fun l => F j.val l.val)) =
          finSum (m + 1) (fun j => finSum (m + 1 - j.val + 1) (fun l => F j.val l.val)) +
          finSum (m + 1 - (m + 1) + 1) (fun l => F (m + 1) l.val) := rfl
      have hstep : finSum (m + 1) (fun j : Fin (m + 1) =>
            finSum (m + 1 - j.val + 1) (fun l => F j.val l.val)) =
          finSum (m + 1) (fun j : Fin (m + 1) =>
            finSum (m - j.val + 1) (fun l => F j.val l.val) + F j.val (m + 1 - j.val)) := by
        apply finSum_congr; intro j
        have heq : m + 1 - j.val = (m - j.val) + 1 := by omega
        have h1 : ∀ (a b : Nat) (hab : a = b) (g : Nat → K),
            finSum (a + 1) (fun l => g l.val) = finSum (b + 1) (fun l => g l.val) := by
          intro a b hab g; subst hab; rfl
        rw [h1 (m + 1 - j.val) ((m - j.val) + 1) heq (fun l => F j.val l)]
        rw [hfin (m - j.val + 1)]
        dsimp only
        congr 1; rw [← heq]
      have hlast : m + 1 - (m + 1) = 0 := Nat.sub_self (m + 1)
      have h0 : finSum (m + 1 - (m + 1) + 1) (fun l => F (m + 1) l.val) = F (m + 1) 0 := by
        have h1 : ∀ (a : Nat) (ha : a = 0) (g : Nat → K),
            finSum (a + 1) (fun l => g l.val) = g 0 := by
          intro a ha g; subst ha; simp only [finSum, zero_add]
        exact h1 (m + 1 - (m + 1)) hlast (fun l => F (m + 1) l)
      rw [hL1, hR1, ih, hstep, finSum_add, h0, hlast, add_assoc]
  have hL : finSum (k + 1) (fun i =>
        finSum (i.val + 1) (fun j => p.coeff j.val * q.coeff (i.val - j.val)) * r.coeff (k - i.val)) =
      finSum (k + 1) (fun i =>
        finSum (i.val + 1) (fun j => p.coeff j.val * (q.coeff (i.val - j.val) * r.coeff (k - (j.val + (i.val - j.val)))))) := by
    apply finSum_congr; intro i
    rw [mul_comm, ← finSum_mul_left]
    apply finSum_congr; intro j
    have hij : j.val + (i.val - j.val) = i.val := by omega
    rw [hij]; ring
  rw [hL, hsum_swap k (fun j l => p.coeff j * (q.coeff l * r.coeff (k - (j + l))))]
  apply finSum_congr; intro j
  rw [← finSum_mul_left]
  apply finSum_congr; intro l
  have hsub : k - (j.val + l.val) = k - j.val - l.val := by omega
  rw [hsub]

private theorem pMul_const (c : K) (p : Poly1 K) : pMul (pConst c) p = pSmul c p := by
  apply poly1_ext; intro k
  dsimp only [pMul, pConst, pSmul]
  rw [finSum_single 0 (Nat.zero_lt_succ k)]
  · dsimp only; rw [if_pos rfl, Nat.sub_zero]
  · intro i hi; rw [if_neg hi, zero_mul]

private theorem pMul_shift (s : Nat) (p q : Poly1 K) : pMul (pShift s p) q = pShift s (pMul p q) := by
  apply poly1_ext; intro k
  dsimp only [pMul, pShift]
  by_cases hsk : s ≤ k
  · rw [if_pos hsk]
    have hsplit : ∀ (m : Nat) (f : Nat → K),
        finSum (s + m + 1) (fun i => if s ≤ i.val then f (i.val - s) else 0) =
        finSum (m + 1) (fun j => f j.val) := by
      intro m f
      induction m with
      | zero =>
        rw [finSum_single s (by omega)]
        · dsimp only [finSum]; rw [if_pos (Nat.le_refl s), Nat.sub_self, zero_add]
        · intro i hi
          have hlt : ¬(s ≤ i.val) := by omega
          rw [if_neg hlt]
      | succ m ih =>
        have hfin : ∀ (r : Nat) (g : Fin (r + 1) → K),
            finSum (r + 1) g = finSum r (fun i => g i.castSucc) + g ⟨r, Nat.lt_succ_self r⟩ :=
          fun _ _ => rfl
        have hL1 : finSum (s + (m + 1) + 1) (fun i => if s ≤ i.val then f (i.val - s) else 0) =
            finSum (s + m + 1) (fun i => if s ≤ i.val then f (i.val - s) else 0) +
            (if s ≤ s + m + 1 then f (s + m + 1 - s) else 0) := rfl
        rw [hL1, hfin (m + 1)]
        dsimp only
        rw [ih, if_pos (by omega)]
        have hsub : s + m + 1 - s = m + 1 := by omega
        rw [hsub]
        rfl
    obtain ⟨m, rfl⟩ : ∃ m, k = s + m := ⟨k - s, by omega⟩
    have hsub : s + m - s = m := by omega
    rw [hsub]
    have hcongr : finSum (s + m + 1) (fun i => (if s ≤ i.val then p.coeff (i.val - s) else 0) * q.coeff (s + m - i.val)) =
        finSum (s + m + 1) (fun i => if s ≤ i.val then p.coeff (i.val - s) * q.coeff (m - (i.val - s)) else 0) := by
      apply finSum_congr; intro i
      by_cases hi : s ≤ i.val
      · rw [if_pos hi, if_pos hi]
        have : s + m - i.val = m - (i.val - s) := by omega
        rw [this]
      · rw [if_neg hi, if_neg hi, zero_mul]
    rw [hcongr]
    exact hsplit m (fun j => p.coeff j * q.coeff (m - j))
  · rw [if_neg hsk]
    apply finSum_zero; intro i
    have hi : ¬(s ≤ i.val) := by omega
    rw [if_neg hi, zero_mul]

private theorem has_max_coeff (p : Poly1 K) (hp : p ≠ pZero) :
    ∃ d : Nat, p.coeff d ≠ 0 ∧ ∀ i, d < i → p.coeff i = 0 := by
  rcases p.supp with ⟨N, hN⟩
  have haux : ∀ n : Nat, (∀ i, n ≤ i → p.coeff i = 0) →
      ∃ d : Nat, p.coeff d ≠ 0 ∧ ∀ i, d < i → p.coeff i = 0 := by
    intro n
    induction n with
    | zero =>
      intro h0
      exact absurd (poly1_ext (fun i => h0 i (Nat.zero_le i))) hp
    | succ m ih =>
      intro hm
      by_cases hcm : p.coeff m = 0
      · apply ih
        intro i hi
        by_cases him : i = m
        · rw [him]; exact hcm
        · exact hm i (by omega)
      · exact ⟨m, hcm, fun i hi => hm i hi⟩
  exact haux N hN

private theorem pMul_lead_deg {p q : Poly1 K} {dp dq : Nat}
    (hp_ne : p.coeff dp ≠ 0) (hp_max : ∀ i, dp < i → p.coeff i = 0)
    (hq_ne : q.coeff dq ≠ 0) (hq_max : ∀ i, dq < i → q.coeff i = 0) :
    (pMul p q).coeff (dp + dq) = p.coeff dp * q.coeff dq ∧
    (pMul p q).coeff (dp + dq) ≠ 0 ∧
    (∀ i, dp + dq < i → (pMul p q).coeff i = 0) := by
  have hlead : (pMul p q).coeff (dp + dq) = p.coeff dp * q.coeff dq := by
    dsimp only [pMul]
    rw [finSum_single dp (by omega)]
    · dsimp only; have hsub : dp + dq - dp = dq := (by omega); rw [hsub]
    · intro i hi
      by_cases hlt : dp < i.val
      · rw [hp_max i.val hlt, zero_mul]
      · rw [hq_max (dp + dq - i.val) (by omega), mul_zero]
  refine ⟨hlead, by rw [hlead]; exact mul_ne_zero hp_ne hq_ne, fun k hk => ?_⟩
  dsimp only [pMul]
  apply finSum_zero; intro i
  by_cases hlt : dp < i.val
  · rw [hp_max i.val hlt, zero_mul]
  · rw [hq_max (k - i.val) (by omega), mul_zero]

private theorem pMul_ne_zero {p q : Poly1 K} (hp : p ≠ pZero) (hq : q ≠ pZero) :
    pMul p q ≠ pZero := by
  rcases has_max_coeff p hp with ⟨dp, hp_ne, hp_max⟩
  rcases has_max_coeff q hq with ⟨dq, hq_ne, hq_max⟩
  rcases pMul_lead_deg hp_ne hp_max hq_ne hq_max with ⟨_, hne, _⟩
  intro h
  exact hne (by rw [h]; rfl)

private theorem pMul_left_cancel {p q r : Poly1 K} (hp : p ≠ pZero)
    (h : pMul p q = pMul p r) : q = r := by
  by_contra hne
  have hsub_ne : pSub q r ≠ pZero := by
    intro hz
    apply hne
    apply poly1_ext; intro i
    have hi := congrArg (fun s : Poly1 K => s.coeff i) hz
    dsimp only [pSub, pAdd, pNeg, pZero] at hi
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hi)
  have hprod : pMul p (pSub q r) = pZero := by
    rw [pMul_sub, h, pSub_self]
  exact pMul_ne_zero hp hsub_ne hprod

private def pDvd (a b : Poly1 K) : Prop := ∃ c : Poly1 K, b = pMul a c

private theorem pDvd_refl (a : Poly1 K) : pDvd a a := ⟨pOne, (pMul_one a).symm⟩

private theorem pDvd_zero (a : Poly1 K) : pDvd a pZero := ⟨pZero, (pMul_zero a).symm⟩

private theorem pDvd_trans {a b c : Poly1 K} (h1 : pDvd a b) (h2 : pDvd b c) : pDvd a c := by
  rcases h1 with ⟨u, rfl⟩
  rcases h2 with ⟨v, rfl⟩
  exact ⟨pMul u v, pMul_assoc a u v⟩

private theorem pDvd_add {a b c : Poly1 K} (h1 : pDvd a b) (h2 : pDvd a c) : pDvd a (pAdd b c) := by
  rcases h1 with ⟨u, rfl⟩
  rcases h2 with ⟨v, rfl⟩
  exact ⟨pAdd u v, (pMul_add a u v).symm⟩

private theorem pDvd_sub {a b c : Poly1 K} (h1 : pDvd a b) (h2 : pDvd a c) : pDvd a (pSub b c) := by
  rcases h1 with ⟨u, rfl⟩
  rcases h2 with ⟨v, rfl⟩
  exact ⟨pSub u v, (pMul_sub a u v).symm⟩

private theorem pDvd_mul_left {a b : Poly1 K} (c : Poly1 K) (h : pDvd a b) : pDvd a (pMul c b) := by
  rcases h with ⟨u, rfl⟩
  refine ⟨pMul c u, ?_⟩
  rw [← pMul_assoc c a u, pMul_comm c a, pMul_assoc a c u]

private theorem pDivMod_aux (b : Poly1 K) {db : Nat}
    (hb_ne : b.coeff db ≠ 0) (hb_max : ∀ i, db < i → b.coeff i = 0) :
    ∀ (N : Nat) (a : Poly1 K), (∀ i, N ≤ i → a.coeff i = 0) →
      ∃ q r : Poly1 K, a = pAdd (pMul q b) r ∧ ∀ i, db ≤ i → r.coeff i = 0 := by
  intro N
  induction N with
  | zero =>
    intro a ha
    refine ⟨pZero, a, ?_, fun i _ => ha i (Nat.zero_le i)⟩
    rw [pZero_mul, pZero_add]
  | succ m ih =>
    intro a ha
    by_cases hlt : m < db
    · refine ⟨pZero, a, ?_, fun i hi => ha i (by omega)⟩
      rw [pZero_mul, pZero_add]
    · let c := a.coeff m * (b.coeff db)⁻¹
      let step := pShift (m - db) (pConst c)
      let a' := pSub a (pMul step b)
      have ha' : ∀ i, m ≤ i → a'.coeff i = 0 := by
        intro i hi
        dsimp only [a', pSub, pAdd, pNeg]
        have hstep_b : (pMul step b).coeff i =
            if m - db ≤ i then c * b.coeff (i - (m - db)) else 0 := by
          dsimp only [step]
          rw [pMul_shift, pMul_const]
          rfl
        rw [hstep_b, if_pos (by omega)]
        by_cases him : i = m
        · subst him
          have hsub : i - (i - db) = db := by omega
          rw [hsub]
          dsimp only [c]
          rw [mul_assoc, inv_mul_cancel₀ hb_ne, mul_one, add_neg_cancel]
        · rw [ha i (by omega), hb_max (i - (m - db)) (by omega), mul_zero, neg_zero, add_zero]
      rcases ih a' ha' with ⟨q', r, hqr, hr⟩
      refine ⟨pAdd step q', r, ?_, hr⟩
      rw [pAdd_mul, pAdd_assoc, ← hqr]
      apply poly1_ext; intro i
      dsimp only [a', pSub, pAdd, pNeg]; ring

private theorem pGcd_bezout_aux :
    ∀ (N : Nat) (a b : Poly1 K), (∀ i, N ≤ i → b.coeff i = 0) →
      ∃ d u v : Poly1 K, pDvd d a ∧ pDvd d b ∧ pAdd (pMul u a) (pMul v b) = d := by
  intro N
  induction N with
  | zero =>
    intro a b hb
    have hb0 : b = pZero := poly1_ext (fun i => hb i (Nat.zero_le i))
    subst hb0
    exact ⟨a, pOne, pZero, pDvd_refl a, pDvd_zero a, by rw [pOne_mul, pZero_mul, pAdd_zero]⟩
  | succ m ih =>
    intro a b hb
    by_cases hbm : b.coeff m = 0
    · apply ih a b
      intro i hi
      by_cases him : i = m
      · rw [him]; exact hbm
      · exact hb i (by omega)
    · rcases a.supp with ⟨Na, hNa⟩
      rcases pDivMod_aux b hbm (fun i hi => hb i hi) Na a hNa with ⟨q, r, hqr, hr⟩
      rcases ih b r hr with ⟨d, u, v, hdb, hdr, hbez⟩
      refine ⟨d, v, pSub u (pMul v q), ?_, hdb, ?_⟩
      · rw [hqr]
        exact pDvd_add (pDvd_mul_left q hdb) hdr
      · rw [hqr, pMul_add, pSub_mul, ← hbez]
        apply poly1_ext; intro i
        have hassoc := congrArg (fun s : Poly1 K => s.coeff i) (pMul_assoc v q b)
        dsimp only [pSub, pAdd, pNeg] at hassoc ⊢
        rw [hassoc]; ring

private theorem pGcd_bezout (a b : Poly1 K) :
    ∃ d u v : Poly1 K, pDvd d a ∧ pDvd d b ∧ pAdd (pMul u a) (pMul v b) = d := by
  rcases b.supp with ⟨Nb, hNb⟩
  exact pGcd_bezout_aux Nb a b hNb

private theorem pCoprime_mul_dvd {a b c u v : Poly1 K}
    (hbez : pAdd (pMul u a) (pMul v b) = pOne) (hdvd : pDvd a (pMul b c)) :
    pDvd a c := by
  have hc : c = pAdd (pMul (pMul u c) a) (pMul v (pMul b c)) := by
    calc c = pMul pOne c := (pOne_mul c).symm
      _ = pMul (pAdd (pMul u a) (pMul v b)) c := by rw [hbez]
      _ = pAdd (pMul (pMul u a) c) (pMul (pMul v b) c) := pAdd_mul _ _ _
      _ = pAdd (pMul (pMul u c) a) (pMul v (pMul b c)) := by
          rw [pMul_assoc u a c, pMul_comm a c, ← pMul_assoc u c a, pMul_assoc v b c]
  rw [hc]
  exact pDvd_add (pDvd_mul_left (pMul u c) (pDvd_refl a)) (pDvd_mul_left v hdvd)

private theorem pCoprime_mul_right {a b1 b2 u1 v1 u2 v2 : Poly1 K}
    (h1 : pAdd (pMul u1 a) (pMul v1 b1) = pOne)
    (h2 : pAdd (pMul u2 a) (pMul v2 b2) = pOne) :
    ∃ u v : Poly1 K, pAdd (pMul u a) (pMul v (pMul b1 b2)) = pOne := by
  refine ⟨pAdd (pMul u1 (pMul u2 a)) (pAdd (pMul u1 (pMul v2 b2)) (pMul (pMul v1 b1) u2)),
    pMul v1 v2, ?_⟩
  have hprod : pMul (pAdd (pMul u1 a) (pMul v1 b1)) (pAdd (pMul u2 a) (pMul v2 b2)) = pOne := by
    rw [h1, h2, pMul_one]
  rw [← hprod]
  have h12 : pMul (pAdd (pMul u1 a) (pMul v1 b1)) (pAdd (pMul u2 a) (pMul v2 b2)) =
      pAdd (pAdd (pMul (pMul u1 a) (pMul u2 a)) (pMul (pMul u1 a) (pMul v2 b2)))
           (pAdd (pMul (pMul v1 b1) (pMul u2 a)) (pMul (pMul v1 b1) (pMul v2 b2))) := by
    rw [pMul_add, pAdd_mul, pAdd_mul]
    apply poly1_ext; intro i; dsimp only [pAdd]; ring
  rw [h12, pAdd_mul, pAdd_mul]
  have hm1 : pMul (pMul u1 (pMul u2 a)) a = pMul (pMul u1 a) (pMul u2 a) := by
    calc pMul (pMul u1 (pMul u2 a)) a
        = pMul u1 (pMul (pMul u2 a) a) := pMul_assoc _ _ _
      _ = pMul u1 (pMul a (pMul u2 a)) := by rw [pMul_comm (pMul u2 a) a]
      _ = pMul (pMul u1 a) (pMul u2 a) := (pMul_assoc _ _ _).symm
  have hm2 : pMul (pMul u1 (pMul v2 b2)) a = pMul (pMul u1 a) (pMul v2 b2) := by
    calc pMul (pMul u1 (pMul v2 b2)) a
        = pMul u1 (pMul (pMul v2 b2) a) := pMul_assoc _ _ _
      _ = pMul u1 (pMul a (pMul v2 b2)) := by rw [pMul_comm (pMul v2 b2) a]
      _ = pMul (pMul u1 a) (pMul v2 b2) := (pMul_assoc _ _ _).symm
  have hm3 : pMul (pMul (pMul v1 b1) u2) a = pMul (pMul v1 b1) (pMul u2 a) :=
    pMul_assoc _ _ _
  have hm4 : pMul (pMul v1 v2) (pMul b1 b2) = pMul (pMul v1 b1) (pMul v2 b2) := by
    calc pMul (pMul v1 v2) (pMul b1 b2)
        = pMul v1 (pMul v2 (pMul b1 b2)) := pMul_assoc _ _ _
      _ = pMul v1 (pMul (pMul v2 b1) b2) := by rw [← pMul_assoc v2 b1 b2]
      _ = pMul v1 (pMul (pMul b1 v2) b2) := by rw [pMul_comm v2 b1]
      _ = pMul v1 (pMul b1 (pMul v2 b2)) := by rw [pMul_assoc b1 v2 b2]
      _ = pMul (pMul v1 b1) (pMul v2 b2) := (pMul_assoc _ _ _).symm
  rw [hm1, hm2, hm3, hm4]
  apply poly1_ext; intro i
  dsimp only [pAdd]; ring

private theorem pCoprime_pow4 {a b u v : Poly1 K}
    (hbez : pAdd (pMul u a) (pMul v b) = pOne) :
    ∃ u' v' : Poly1 K,
      pAdd (pMul u' (pMul (pMul a a) (pMul a a))) (pMul v' (pMul (pMul b b) (pMul b b))) = pOne := by
  rcases pCoprime_mul_right hbez hbez with ⟨u2, v2, h2⟩
  rcases pCoprime_mul_right h2 h2 with ⟨u4, v4, h4⟩
  have h4' : pAdd (pMul v4 (pMul (pMul b b) (pMul b b))) (pMul u4 a) = pOne := by
    rw [pAdd_comm]; exact h4
  rcases pCoprime_mul_right h4' h4' with ⟨w2, z2, hz2⟩
  rcases pCoprime_mul_right hz2 hz2 with ⟨w4, z4, hz4⟩
  exact ⟨z4, w4, by rw [pAdd_comm]; exact hz4⟩

private theorem pSq_dvd_sq {a b : Poly1 K} (ha : a ≠ pZero)
    (hdvd : pDvd (pMul a a) (pMul b b)) : pDvd a b := by
  rcases pGcd_bezout a b with ⟨d, u, v, ⟨a', ha'⟩, ⟨b', hb'⟩, hbez⟩
  have hd_ne : d ≠ pZero := by
    intro h0; subst h0; rw [pZero_mul] at ha'; exact ha ha'
  have hcop : pAdd (pMul u a') (pMul v b') = pOne := by
    apply pMul_left_cancel hd_ne
    rw [pMul_add, pMul_one]
    have h1 : pMul d (pMul u a') = pMul u a := by
      rw [ha', ← pMul_assoc, pMul_comm d u, pMul_assoc]
    have h2 : pMul d (pMul v b') = pMul v b := by
      rw [hb', ← pMul_assoc, pMul_comm d v, pMul_assoc]
    rw [h1, h2]; exact hbez
  rcases hdvd with ⟨c, hc⟩
  have hdd_ne : pMul d d ≠ pZero := pMul_ne_zero hd_ne hd_ne
  have hdiv' : pDvd a' (pMul b' b') := by
    refine ⟨pMul a' c, ?_⟩
    apply pMul_left_cancel hdd_ne
    have hL : pMul (pMul d d) (pMul b' b') = pMul b b := by
      rw [hb']
      calc pMul (pMul d d) (pMul b' b')
          = pMul d (pMul d (pMul b' b')) := pMul_assoc _ _ _
        _ = pMul d (pMul (pMul d b') b') := by rw [← pMul_assoc d b' b']
        _ = pMul d (pMul b' (pMul d b')) := by rw [pMul_comm (pMul d b') b']
        _ = pMul (pMul d b') (pMul d b') := (pMul_assoc _ _ _).symm
    have hR : pMul (pMul d d) (pMul a' (pMul a' c)) = pMul (pMul a a) c := by
      rw [ha']
      have : pMul (pMul (pMul d a') (pMul d a')) c = pMul (pMul d d) (pMul a' (pMul a' c)) := by
        calc pMul (pMul (pMul d a') (pMul d a')) c
            = pMul (pMul (pMul d d) (pMul a' a')) c := by
              congr 1
              calc pMul (pMul d a') (pMul d a')
                  = pMul d (pMul a' (pMul d a')) := pMul_assoc _ _ _
                _ = pMul d (pMul (pMul a' d) a') := by rw [← pMul_assoc a' d a']
                _ = pMul d (pMul (pMul d a') a') := by rw [pMul_comm a' d]
                _ = pMul d (pMul d (pMul a' a')) := by rw [pMul_assoc d a' a']
                _ = pMul (pMul d d) (pMul a' a') := (pMul_assoc _ _ _).symm
          _ = pMul (pMul d d) (pMul (pMul a' a') c) := pMul_assoc _ _ _
          _ = pMul (pMul d d) (pMul a' (pMul a' c)) := by rw [pMul_assoc a' a' c]
      exact this.symm
    rw [hL, hR, hc]
  have hdvd_b' : pDvd a' b' := pCoprime_mul_dvd hcop hdiv'
  rcases hdvd_b' with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [hb', hk, ha', pMul_assoc]

-- Embedding HomBiPoly K n -> Poly1 K

private def toPoly1 {n : Nat} (f : HomBiPoly K n) : Poly1 K :=
  ⟨fun i => if h : i ≤ n then f ⟨i, by omega⟩ else 0,
    ⟨n + 1, fun i hi => dif_neg (by omega)⟩⟩

private theorem toPoly1_inj {n : Nat} {f g : HomBiPoly K n} (h : toPoly1 f = toPoly1 g) :
    f = g := by
  funext i
  have hi := congrArg (fun p : Poly1 K => p.coeff i.val) h
  dsimp only [toPoly1] at hi
  rw [dif_pos (by omega), dif_pos (by omega)] at hi
  exact hi

private theorem toPoly1_add {n : Nat} (f g : HomBiPoly K n) :
    toPoly1 (homAdd f g) = pAdd (toPoly1 f) (toPoly1 g) := by
  apply poly1_ext; intro i
  dsimp only [toPoly1, homAdd, pAdd]
  by_cases hi : i ≤ n
  · rw [dif_pos hi, dif_pos hi, dif_pos hi]
  · rw [dif_neg hi, dif_neg hi, dif_neg hi, add_zero]

private theorem toPoly1_smul {n : Nat} (c : K) (f : HomBiPoly K n) :
    toPoly1 (homSmul c f) = pSmul c (toPoly1 f) := by
  apply poly1_ext; intro i
  dsimp only [toPoly1, homSmul, pSmul]
  by_cases hi : i ≤ n
  · rw [dif_pos hi, dif_pos hi]
  · rw [dif_neg hi, dif_neg hi, mul_zero]

private theorem toPoly1_mul {n m : Nat} (f : HomBiPoly K n) (g : HomBiPoly K m) :
    toPoly1 (homMul f g) = pMul (toPoly1 f) (toPoly1 g) := by
  apply poly1_ext; intro k
  dsimp only [toPoly1, homMul, pMul]
  by_cases hk : k ≤ n + m
  · rw [dif_pos hk]
    have hsplit : ∀ (r : Nat) (F : Nat → K),
        (∀ i, n < i → F i = 0) → (∀ i, k < i → F i = 0) →
        n ≤ r → k ≤ r →
        finSum (n + 1) (fun i => F i.val) = finSum (k + 1) (fun i => F i.val) := by
      intro r F hFn hFk _ _
      have hpad : ∀ (a b : Nat), a ≤ b → (∀ i, a < i → F i = 0) →
          finSum (a + 1) (fun i => F i.val) = finSum (b + 1) (fun i => F i.val) := by
        intro a b hab hFa
        induction b with
        | zero =>
          have : a = 0 := by omega
          subst this; rfl
        | succ b ih =>
          by_cases h : a = b + 1
          · subst h; rfl
          · have hstep : finSum (b + 1 + 1) (fun i => F i.val) =
                finSum (b + 1) (fun i => F i.val) + F (b + 1) := rfl
            rw [hstep, ← ih (by omega), hFa (b + 1) (by omega), add_zero]
      by_cases hnk : n ≤ k
      · exact hpad n k hnk hFn
      · exact (hpad k n (by omega) hFk).symm
    let F : Nat → K := fun i =>
      (if h1 : i ≤ n then f ⟨i, by omega⟩ else 0) *
      (if h2 : i ≤ k ∧ k - i ≤ m then g ⟨k - i, by omega⟩ else 0)
    have hL : finSum (n + 1) (fun i : Fin (n + 1) =>
          if h : i.val ≤ k ∧ k - i.val ≤ m then f i * g ⟨k - i.val, by omega⟩ else 0) =
        finSum (n + 1) (fun i => F i.val) := by
      apply finSum_congr; intro i
      dsimp only [F]
      have hin : i.val ≤ n := by omega
      by_cases h : i.val ≤ k ∧ k - i.val ≤ m
      · rw [dif_pos h, dif_pos hin, dif_pos h]
      · rw [dif_neg h, dif_pos hin, dif_neg h, mul_zero]
    have hR : finSum (k + 1) (fun i : Fin (k + 1) =>
          (if h1 : i.val ≤ n then f ⟨i.val, by omega⟩ else 0) *
          (if h2 : k - i.val ≤ m then g ⟨k - i.val, by omega⟩ else 0)) =
        finSum (k + 1) (fun i => F i.val) := by
      apply finSum_congr; intro i
      dsimp only [F]
      have hik : i.val ≤ k := by omega
      by_cases h1 : i.val ≤ n
      · rw [dif_pos h1]
        by_cases h2 : k - i.val ≤ m
        · rw [dif_pos h2, dif_pos ⟨hik, h2⟩]
        · rw [dif_neg h2, dif_neg (fun hc => h2 hc.2)]
      · rw [dif_neg h1, zero_mul, zero_mul]
    rw [hL, hR]
    exact hsplit (max n k) F
      (fun i hi => by dsimp only [F]; rw [dif_neg (by omega), zero_mul])
      (fun i hi => by dsimp only [F]; have hnot : ¬(i ≤ k ∧ k - i ≤ m) := (by omega); rw [dif_neg hnot, mul_zero])
      (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · rw [dif_neg hk]
    symm
    apply finSum_zero; intro i
    by_cases h1 : i.val ≤ n
    · rw [dif_pos h1, dif_neg (by omega), mul_zero]
    · rw [dif_neg h1, zero_mul]

private def fromPoly1 (n : Nat) (p : Poly1 K) : HomBiPoly K n :=
  fun i => p.coeff i.val

private theorem toPoly1_fromPoly1 {n : Nat} (p : Poly1 K) (hp : ∀ i, n < i → p.coeff i = 0) :
    toPoly1 (fromPoly1 n p) = p := by
  apply poly1_ext; intro i
  dsimp only [toPoly1, fromPoly1]
  by_cases hi : i ≤ n
  · rw [dif_pos hi]
  · rw [dif_neg hi]; exact (hp i (by omega)).symm

private theorem poly1_dvd_deg_le {a b : Poly1 K} {na nb : Nat}
    (ha : a ≠ pZero) (hbound_b : ∀ i, nb < i → b.coeff i = 0)
    (hc : b = pMul a c) (hda : ∃ d, na ≤ d ∧ a.coeff d ≠ 0) :
    ∀ i, nb - na < i → c.coeff i = 0 := by
  intro i hi
  by_contra hci
  have hc_ne : c ≠ pZero := fun h0 => hci (by rw [h0]; rfl)
  rcases has_max_coeff a ha with ⟨da, hda_ne, hda_max⟩
  rcases has_max_coeff c hc_ne with ⟨dc, hdc_ne, hdc_max⟩
  rcases hda with ⟨d0, hd0_ge, hd0_ne⟩
  have hda_ge : na ≤ da := by
    by_contra hlt
    exact hd0_ne (hda_max d0 (by omega))
  have hdc_ge : i ≤ dc := by
    by_contra hlt
    exact hci (hdc_max i (by omega))
  rcases pMul_lead_deg hda_ne hda_max hdc_ne hdc_max with ⟨_, hlead_ne, _⟩
  rw [← hc] at hlead_ne
  exact hlead_ne (hbound_b (da + dc) (by omega))

end UnivariatePoly

-- ============================================================================
-- Section 4: GradedFiberIso -> j-invariant equality
-- ============================================================================

section JInvariantObstruction

variable {K : Type} [Field K]

private theorem fiberVal_add {t : K} {d : Nat} (x y : FiberPiece K t d) :
    fiberVal (fiberAdd x y) = homAdd (fiberVal x) (fiberVal y) := by
  cases d with
  | zero => rfl
  | succ d =>
    cases d with
    | zero => rfl
    | succ d => rfl

private theorem fiberVal_smul {t : K} {d : Nat} (c : K) (x : FiberPiece K t d) :
    fiberVal (fiberSmul c x) = homSmul c (fiberVal x) := by
  cases d with
  | zero => rfl
  | succ d =>
    cases d with
    | zero => rfl
    | succ d => rfl

private theorem fiberVal_mul {t : K} {d1 d2 : Nat}
    (x : FiberPiece K t d1) (y : FiberPiece K t d2) :
    toPoly1 (fiberVal (fiberMul x y)) = pMul (toPoly1 (fiberVal x)) (toPoly1 (fiberVal y)) := by
  have hcast : ∀ {n m : Nat} (h : n = m) (f : HomBiPoly K n),
      toPoly1 (fun k : Fin (m + 1) => f ⟨k.val, by omega⟩) = toPoly1 f := by
    intro n m h f; subst h; rfl
  cases d1 with
  | zero =>
    cases d2 with
    | zero =>
      dsimp only [fiberMul, fiberVal]
      exact (hcast (by omega) _).trans (toPoly1_mul _ _)
    | succ d2 =>
      cases d2 with
      | zero =>
        dsimp only [fiberMul, fiberVal, fiberSmul]
        rw [toPoly1_smul, ← pMul_const]
        congr 1
        apply poly1_ext; intro i
        dsimp only [pConst, toPoly1]
        by_cases h0 : i = 0
        · subst h0; rw [if_pos rfl, dif_pos (Nat.le_refl 0)]
        · rw [if_neg h0, dif_neg (by omega)]
      | succ d2 =>
        dsimp only [fiberMul, fiberVal]
        exact (hcast (by omega) _).trans (toPoly1_mul _ _)
  | succ d1 =>
    cases d1 with
    | zero =>
      cases d2 with
      | zero =>
        dsimp only [fiberMul, fiberVal, fiberSmul]
        rw [toPoly1_smul, ← pMul_const, pMul_comm]
        congr 1
        apply poly1_ext; intro i
        dsimp only [pConst, toPoly1]
        by_cases h0 : i = 0
        · subst h0; rw [if_pos rfl, dif_pos (Nat.le_refl 0)]
        · rw [if_neg h0, dif_neg (by omega)]
      | succ d2 =>
        cases d2 with
        | zero =>
          dsimp only [fiberMul, fiberVal]
          exact (hcast (by omega) _).trans (toPoly1_mul _ _)
        | succ d2 =>
          dsimp only [fiberMul, fiberVal]
          exact (hcast (by omega) _).trans (toPoly1_mul _ _)
    | succ d1 =>
      cases d2 with
      | zero =>
        dsimp only [fiberMul, fiberVal]
        exact (hcast (by omega) _).trans (toPoly1_mul _ _)
      | succ d2 =>
        cases d2 with
        | zero =>
          dsimp only [fiberMul, fiberVal]
          exact (hcast (by omega) _).trans (toPoly1_mul _ _)
        | succ d2 =>
          dsimp only [fiberMul, fiberVal]
          exact (hcast (by omega) _).trans (toPoly1_mul _ _)

private theorem fiberVal_inj {t : K} {d : Nat} {x y : FiberPiece K t d}
    (h : fiberVal x = fiberVal y) : x = y := by
  cases d with
  | zero => exact h
  | succ d =>
    cases d with
    | zero => exact Subtype.ext h
    | succ d => exact h

private def linearBiPoly (a b : K) : HomBiPoly K 1 :=
  fun i => if i.val = 0 then a else b

private theorem toPoly1_linearBiPoly (a b : K) :
    toPoly1 (linearBiPoly a b) = ⟨fun i => if i = 0 then a else if i = 1 then b else 0,
      ⟨2, fun i hi => by rw [if_neg (by omega), if_neg (by omega)]⟩⟩ := by
  apply poly1_ext; intro i
  dsimp only [toPoly1, linearBiPoly]
  by_cases h0 : i = 0
  · subst h0; rw [dif_pos (by omega), if_pos rfl, if_pos rfl]
  · by_cases h1 : i = 1
    · subst h1; rw [dif_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    · rw [dif_neg (by omega), if_neg h0, if_neg h1]

private theorem eval_quartic_pow (a b c d t2 : K) :
    let α := toPoly1 (linearBiPoly a b)
    let β := toPoly1 (linearBiPoly c d)
    let p0 := pMul (pMul α α) (pMul α α)
    let p1 := pMul (pMul α α) (pMul α β)
    let p2 := pMul (pMul α α) (pMul β β)
    let p3 := pMul (pMul α β) (pMul β β)
    let p4 := pMul (pMul β β) (pMul β β)
    (p0.coeff 0 + t2 * p0.coeff 2 + p0.coeff 4 = a ^ 4 + 6 * a ^ 2 * b ^ 2 * t2 + b ^ 4) ∧
    (p1.coeff 0 + t2 * p1.coeff 2 + p1.coeff 4 = a ^ 3 * c + 3 * a ^ 2 * b * d * t2 + 3 * a * b ^ 2 * c * t2 + b ^ 3 * d) ∧
    (p2.coeff 0 + t2 * p2.coeff 2 + p2.coeff 4 = a ^ 2 * c ^ 2 + a ^ 2 * d ^ 2 * t2 + 4 * a * b * c * d * t2 + b ^ 2 * c ^ 2 * t2 + b ^ 2 * d ^ 2) ∧
    (p3.coeff 0 + t2 * p3.coeff 2 + p3.coeff 4 = a * c ^ 3 + 3 * a * c * d ^ 2 * t2 + 3 * b * c ^ 2 * d * t2 + b * d ^ 3) ∧
    (p4.coeff 0 + t2 * p4.coeff 2 + p4.coeff 4 = c ^ 4 + 6 * c ^ 2 * d ^ 2 * t2 + d ^ 4) := by
  have hm0 : ∀ f g : Poly1 K, (pMul f g).coeff 0 = f.coeff 0 * g.coeff 0 := fun f g => by
    simp [pMul, finSum]
  have hm1 : ∀ f g : Poly1 K, (pMul f g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := fun f g => by
    simp [pMul, finSum]
  have hm2 : ∀ f g : Poly1 K, (pMul f g).coeff 2 =
      f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 := fun f g => by
    simp [pMul, finSum]
  have hm3 : ∀ f g : Poly1 K, (pMul f g).coeff 3 =
      f.coeff 0 * g.coeff 3 + f.coeff 1 * g.coeff 2 + f.coeff 2 * g.coeff 1 + f.coeff 3 * g.coeff 0 := fun f g => by
    simp [pMul, finSum]
  have hm4 : ∀ f g : Poly1 K, (pMul f g).coeff 4 =
      f.coeff 0 * g.coeff 4 + f.coeff 1 * g.coeff 3 + f.coeff 2 * g.coeff 2 +
      f.coeff 3 * g.coeff 1 + f.coeff 4 * g.coeff 0 := fun f g => by
    simp [pMul, finSum]
  have hl0 : ∀ u v : K, (toPoly1 (linearBiPoly u v)).coeff 0 = u := fun u v => by simp [toPoly1, linearBiPoly]
  have hl1 : ∀ u v : K, (toPoly1 (linearBiPoly u v)).coeff 1 = v := fun u v => by simp [toPoly1, linearBiPoly]
  have hl2 : ∀ u v : K, (toPoly1 (linearBiPoly u v)).coeff 2 = 0 := fun u v => by simp [toPoly1, linearBiPoly]
  have hl3 : ∀ u v : K, (toPoly1 (linearBiPoly u v)).coeff 3 = 0 := fun u v => by simp [toPoly1, linearBiPoly]
  have hl4 : ∀ u v : K, (toPoly1 (linearBiPoly u v)).coeff 4 = 0 := fun u v => by simp [toPoly1, linearBiPoly]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [hm0, hm1, hm2, hm3, hm4, hl0, hl1, hl2, hl3, hl4]; ring)

private theorem binary_quartic_IJ_invariants (a b c d t2 : K) :
    let b0 := a ^ 4 + 6 * a ^ 2 * b ^ 2 * t2 + b ^ 4
    let b1 := a ^ 3 * c + 3 * a ^ 2 * b * d * t2 + 3 * a * b ^ 2 * c * t2 + b ^ 3 * d
    let b2 := a ^ 2 * c ^ 2 + a ^ 2 * d ^ 2 * t2 + 4 * a * b * c * d * t2 + b ^ 2 * c ^ 2 * t2 + b ^ 2 * d ^ 2
    let b3 := a * c ^ 3 + 3 * a * c * d ^ 2 * t2 + 3 * b * c ^ 2 * d * t2 + b * d ^ 3
    let b4 := c ^ 4 + 6 * c ^ 2 * d ^ 2 * t2 + d ^ 4
    (b0 * b4 - 4 * b1 * b3 + 3 * b2 ^ 2 = (a * d - b * c) ^ 4 * (1 + 3 * t2 ^ 2)) ∧
    (b0 * b2 * b4 + 2 * b1 * b2 * b3 - b0 * b3 ^ 2 - b4 * b1 ^ 2 - b2 ^ 3 =
      (a * d - b * c) ^ 6 * (t2 - t2 ^ 3)) := by
  dsimp only
  constructor <;> ring

private theorem j_invariant_eq_of_iso (t1 t2 : K)
    (_ht1_0 : t1 ≠ 0) (_ht1_1 : t1 ≠ 1) (_ht1_m1 : t1 ≠ -1)
    (_ht2_0 : t2 ≠ 0) (_ht2_1 : t2 ≠ 1) (_ht2_m1 : t2 ≠ -1)
    (iso : GradedFiberIso K t1 t2) :
    (1 + 3 * t2 ^ 2) ^ 3 * (t1 - t1 ^ 3) ^ 2 = (1 + 3 * t1 ^ 2) ^ 3 * (t2 - t2 ^ 3) ^ 2 := by
  -- Step 1: Pick nonzero g1 = x^3 y in (A_{t1})_1 and its image p1 in (A_{t2})_1
  let g1 : FiberPiece K t1 1 := ⟨gen1, (inSpan4_iff t1 _).mp (gen1_inSpan4 t1)⟩
  have hg1_ne : toPoly1 (fiberVal g1) ≠ pZero := by
    intro h
    have h1 := congrArg (fun p : Poly1 K => p.coeff 1) h
    dsimp only [toPoly1, fiberVal, g1, gen1, pZero] at h1
    rw [dif_pos (by omega)] at h1
    exact one_ne_zero h1
  let p1 : Poly1 K := toPoly1 (fiberVal (iso.toEquiv 1 g1))
  have hp1_ne : p1 ≠ pZero := by
    intro h
    have hzero : iso.toEquiv 1 g1 = ⟨fun _ => 0, by dsimp only [quarticLinearForm]; ring⟩ := by
      apply fiberVal_inj
      apply toPoly1_inj
      dsimp only [p1] at h
      rw [h]
      apply poly1_ext; intro i
      dsimp only [toPoly1, fiberVal, pZero]
      by_cases hi : i ≤ 4 <;> simp [hi]
    have h0_map : iso.toEquiv 1 ⟨fun _ => 0, by dsimp only [quarticLinearForm]; ring⟩ =
        ⟨fun _ => 0, by dsimp only [quarticLinearForm]; ring⟩ := by
      have hsm := iso.map_smul 0 g1
      have hL : fiberSmul (0 : K) g1 = ⟨fun _ => 0, by dsimp only [quarticLinearForm]; ring⟩ := by
        apply fiberVal_inj; funext i; dsimp only [fiberVal, fiberSmul, homSmul]; ring
      have hR : fiberSmul (0 : K) (iso.toEquiv 1 g1) =
          ⟨fun _ => 0, by dsimp only [quarticLinearForm]; ring⟩ := by
        apply fiberVal_inj; funext i; dsimp only [fiberVal, fiberSmul, homSmul]; ring
      rw [hL, hR] at hsm; exact hsm
    have hg1_eq : g1 = ⟨fun _ => 0, by dsimp only [quarticLinearForm]; ring⟩ :=
      (iso.toEquiv 1).injective (hzero.trans h0_map.symm)
    apply hg1_ne
    rw [hg1_eq]
    apply poly1_ext; intro i
    dsimp only [toPoly1, fiberVal, pZero]
    by_cases hi : i ≤ 4 <;> simp [hi]
  -- Helper: (u * v) * (w * z) = (u * w) * (v * z)
  have hfour : ∀ u v w z : Poly1 K,
      pMul (pMul u v) (pMul w z) = pMul (pMul u w) (pMul v z) := fun u v w z => by
    calc pMul (pMul u v) (pMul w z)
        = pMul u (pMul v (pMul w z)) := pMul_assoc u v (pMul w z)
      _ = pMul u (pMul (pMul v w) z) := by rw [← pMul_assoc v w z]
      _ = pMul u (pMul (pMul w v) z) := by rw [pMul_comm v w]
      _ = pMul u (pMul w (pMul v z)) := by rw [pMul_assoc w v z]
      _ = pMul (pMul u w) (pMul v z) := (pMul_assoc u w (pMul v z)).symm
  -- Helper: fiberMul (Phi2 (h1 * g1)) (Phi2 (h2 * g1)) = fiberMul (Phi2 (h1 * h2)) (Phi1 g1 * Phi1 g1)
  have hmul_bridge : ∀ h1 h2 : HomBiPoly K 4,
      pMul (toPoly1 (iso.toEquiv 2 (homMul h1 g1.1))) (toPoly1 (iso.toEquiv 2 (homMul h2 g1.1))) =
      pMul (pMul p1 p1) (toPoly1 (iso.toEquiv 2 (homMul h1 h2))) := by
    intro h1 h2
    let g1v : HomBiPoly K 4 := fiberVal g1
    have hmul_eq : fiberMul (d1 := 2) (d2 := 2) (iso.toEquiv 2 (homMul h1 g1v)) (iso.toEquiv 2 (homMul h2 g1v)) =
        fiberMul (d1 := 2) (d2 := 2) (iso.toEquiv 2 (homMul h1 h2)) (fiberMul (d1 := 1) (d2 := 1) (iso.toEquiv 1 g1) (iso.toEquiv 1 g1)) := by
      have h1' : fiberMul (d1 := 2) (d2 := 2) (iso.toEquiv 2 (homMul h1 g1v)) (iso.toEquiv 2 (homMul h2 g1v)) =
          iso.toEquiv 4 (fiberMul (d1 := 2) (d2 := 2) (homMul h1 g1v) (homMul h2 g1v)) :=
        (iso.map_mul (d1 := 2) (d2 := 2) (homMul h1 g1v) (homMul h2 g1v)).symm
      have h2' : fiberMul (d1 := 1) (d2 := 1) (iso.toEquiv 1 g1) (iso.toEquiv 1 g1) =
          iso.toEquiv 2 (fiberMul (d1 := 1) (d2 := 1) g1 g1) :=
        (iso.map_mul (d1 := 1) (d2 := 1) g1 g1).symm
      have h3' : fiberMul (d1 := 2) (d2 := 2) (iso.toEquiv 2 (homMul h1 h2)) (iso.toEquiv 2 (fiberMul (d1 := 1) (d2 := 1) g1 g1)) =
          iso.toEquiv 4 (fiberMul (d1 := 2) (d2 := 2) (homMul h1 h2) (fiberMul (d1 := 1) (d2 := 1) g1 g1)) :=
        (iso.map_mul (d1 := 2) (d2 := 2) (homMul h1 h2) (fiberMul (d1 := 1) (d2 := 1) g1 g1)).symm
      rw [h1', h2', h3']
      congr 1
      apply fiberVal_inj; apply toPoly1_inj
      calc toPoly1 (fiberVal (fiberMul (d1 := 2) (d2 := 2) (homMul h1 g1v) (homMul h2 g1v)))
          = pMul (toPoly1 (homMul h1 g1v)) (toPoly1 (homMul h2 g1v)) :=
            fiberVal_mul (d1 := 2) (d2 := 2) (homMul h1 g1v) (homMul h2 g1v)
        _ = pMul (pMul (toPoly1 h1) (toPoly1 g1v)) (pMul (toPoly1 h2) (toPoly1 g1v)) := by
            rw [toPoly1_mul, toPoly1_mul]
        _ = pMul (pMul (toPoly1 h1) (toPoly1 h2)) (pMul (toPoly1 g1v) (toPoly1 g1v)) :=
            hfour (toPoly1 h1) (toPoly1 g1v) (toPoly1 h2) (toPoly1 g1v)
        _ = pMul (toPoly1 (homMul h1 h2)) (toPoly1 (fiberVal (fiberMul (d1 := 1) (d2 := 1) g1 g1))) := by
            rw [← toPoly1_mul, ← fiberVal_mul (d1 := 1) (d2 := 1) g1 g1]
        _ = toPoly1 (fiberVal (fiberMul (d1 := 2) (d2 := 2) (homMul h1 h2) (fiberMul (d1 := 1) (d2 := 1) g1 g1))) :=
            (fiberVal_mul (d1 := 2) (d2 := 2) (homMul h1 h2) (fiberMul (d1 := 1) (d2 := 1) g1 g1)).symm
    have hp := congrArg (fun z : FiberPiece K t2 4 => toPoly1 (fiberVal z)) hmul_eq
    have hL' : toPoly1 (fiberVal (fiberMul (d1 := 2) (d2 := 2) (iso.toEquiv 2 (homMul h1 g1v)) (iso.toEquiv 2 (homMul h2 g1v)))) =
        pMul (toPoly1 (iso.toEquiv 2 (homMul h1 g1v))) (toPoly1 (iso.toEquiv 2 (homMul h2 g1v))) :=
      fiberVal_mul (d1 := 2) (d2 := 2) (iso.toEquiv 2 (homMul h1 g1v)) (iso.toEquiv 2 (homMul h2 g1v))
    have hR' : toPoly1 (fiberVal (fiberMul (d1 := 2) (d2 := 2) (iso.toEquiv 2 (homMul h1 h2)) (fiberMul (d1 := 1) (d2 := 1) (iso.toEquiv 1 g1) (iso.toEquiv 1 g1)))) =
        pMul (toPoly1 (iso.toEquiv 2 (homMul h1 h2))) (pMul p1 p1) := by
      calc toPoly1 (fiberVal (fiberMul (d1 := 2) (d2 := 2) (iso.toEquiv 2 (homMul h1 h2)) (fiberMul (d1 := 1) (d2 := 1) (iso.toEquiv 1 g1) (iso.toEquiv 1 g1))))
          = pMul (toPoly1 (iso.toEquiv 2 (homMul h1 h2))) (toPoly1 (fiberVal (fiberMul (d1 := 1) (d2 := 1) (iso.toEquiv 1 g1) (iso.toEquiv 1 g1)))) :=
            fiberVal_mul (d1 := 2) (d2 := 2) (iso.toEquiv 2 (homMul h1 h2)) (fiberMul (d1 := 1) (d2 := 1) (iso.toEquiv 1 g1) (iso.toEquiv 1 g1))
        _ = pMul (toPoly1 (iso.toEquiv 2 (homMul h1 h2))) (pMul p1 p1) := by
            rw [fiberVal_mul (d1 := 1) (d2 := 1) (iso.toEquiv 1 g1) (iso.toEquiv 1 g1)]
    calc pMul (toPoly1 (iso.toEquiv 2 (homMul h1 g1.1))) (toPoly1 (iso.toEquiv 2 (homMul h2 g1.1)))
        = toPoly1 (fiberVal (fiberMul (d1 := 2) (d2 := 2) (iso.toEquiv 2 (homMul h1 g1v)) (iso.toEquiv 2 (homMul h2 g1v)))) := hL'.symm
      _ = toPoly1 (fiberVal (fiberMul (d1 := 2) (d2 := 2) (iso.toEquiv 2 (homMul h1 h2)) (fiberMul (d1 := 1) (d2 := 1) (iso.toEquiv 1 g1) (iso.toEquiv 1 g1)))) := hp
      _ = pMul (toPoly1 (iso.toEquiv 2 (homMul h1 h2))) (pMul p1 p1) := hR'
      _ = pMul (pMul p1 p1) (toPoly1 (iso.toEquiv 2 (homMul h1 h2))) := pMul_comm _ _
  -- Step 2: Extend iso to K[x, y]_4 -> K[x, y]_4 via Phi2(h * g1) = ext(h) * p1
  have hexist_ext : ∀ h : HomBiPoly K 4,
      ∃ h' : HomBiPoly K 4,
        toPoly1 (iso.toEquiv 2 (homMul h g1.1)) = pMul p1 (toPoly1 h') := by
    intro h
    let q : Poly1 K := toPoly1 (iso.toEquiv 2 (homMul h g1.1))
    let r : Poly1 K := toPoly1 (iso.toEquiv 2 (homMul h h))
    have hsq : pMul q q = pMul (pMul p1 p1) r := hmul_bridge h h
    have hdvd : pDvd p1 q := pSq_dvd_sq hp1_ne ⟨r, hsq⟩
    rcases hdvd with ⟨c, hc⟩
    have hc_bound : ∀ i, 4 < i → c.coeff i = 0 := by
      intro i hi
      by_contra hci
      have hc_ne : c ≠ pZero := fun h0 => hci (by rw [h0]; rfl)
      have hq_ne : q ≠ pZero := by rw [hc]; exact pMul_ne_zero hp1_ne hc_ne
      -- Also pMul c c = r since p1^2 * c^2 = q^2 = p1^2 * r
      have hcc : pMul c c = r := by
        apply pMul_left_cancel (pMul_ne_zero hp1_ne hp1_ne)
        have hL : pMul (pMul p1 p1) (pMul c c) = pMul q q := by
          rw [hc]; exact hfour p1 p1 c c
        rw [hL, hsq]
      rcases has_max_coeff c hc_ne with ⟨dc, hdc_ne, hdc_max⟩
      have hdc_ge : 5 ≤ dc := by
        by_contra hlt
        have : i ≤ dc := by
          by_contra hlt2; exact hci (hdc_max i (by omega))
        omega
      rcases pMul_lead_deg hdc_ne hdc_max hdc_ne hdc_max with ⟨_, hlead_ne, _⟩
      rw [hcc] at hlead_ne
      dsimp only [r, toPoly1] at hlead_ne
      rw [dif_neg (by omega)] at hlead_ne
      exact hlead_ne rfl
    refine ⟨fromPoly1 4 c, ?_⟩
    rw [toPoly1_fromPoly1 c hc_bound]
    exact hc
  choose ext hext using hexist_ext
  -- Properties of ext:
  -- (a) ext agrees with iso.toEquiv 1 on W_{t1}
  have hext_on_W : ∀ x : FiberPiece K t1 1, ext x.1 = (iso.toEquiv 1 x).1 := by
    intro x
    apply toPoly1_inj
    apply pMul_left_cancel hp1_ne
    rw [← hext x.1]
    have hmap : iso.toEquiv 2 (homMul x.1 g1.1) =
        fiberMul (d1 := 1) (d2 := 1) (iso.toEquiv 1 x) (iso.toEquiv 1 g1) :=
      iso.map_mul (d1 := 1) (d2 := 1) x g1
    rw [hmap]
    have hv := fiberVal_mul (d1 := 1) (d2 := 1) (iso.toEquiv 1 x) (iso.toEquiv 1 g1)
    dsimp only [p1, fiberVal] at hv ⊢
    rw [hv, pMul_comm]
  -- (b) ext is K-linear
  have hext_add : ∀ h1 h2 : HomBiPoly K 4, ext (homAdd h1 h2) = homAdd (ext h1) (ext h2) := by
    intro h1 h2
    apply toPoly1_inj
    apply pMul_left_cancel hp1_ne
    rw [toPoly1_add, pMul_add, ← hext h1, ← hext h2, ← hext (homAdd h1 h2)]
    have hmul : homMul (homAdd h1 h2) g1.1 = homAdd (homMul h1 g1.1) (homMul h2 g1.1) := by
      apply toPoly1_inj
      rw [toPoly1_mul, toPoly1_add, pAdd_mul, ← toPoly1_mul, ← toPoly1_mul, ← toPoly1_add]
    have hmap : iso.toEquiv 2 (homMul (homAdd h1 h2) g1.1) =
        homAdd (iso.toEquiv 2 (homMul h1 g1.1)) (iso.toEquiv 2 (homMul h2 g1.1)) := by
      rw [hmul]
      exact iso.map_add (d := 2) (homMul h1 g1.1) (homMul h2 g1.1)
    rw [hmap]; exact toPoly1_add _ _
  have hext_smul : ∀ (c : K) (h : HomBiPoly K 4), ext (homSmul c h) = homSmul c (ext h) := by
    intro c h
    apply toPoly1_inj
    apply pMul_left_cancel hp1_ne
    rw [toPoly1_smul, ← pMul_const, ← pMul_assoc, pMul_comm p1 (pConst c), pMul_assoc,
        ← hext h, pMul_const, ← hext (homSmul c h)]
    have hmul : homMul (homSmul c h) g1.1 = homSmul c (homMul h g1.1) :=
      funext (fun k => homMul_smul_left c h g1.1 k)
    have hmap : iso.toEquiv 2 (homMul (homSmul c h) g1.1) =
        homSmul c (iso.toEquiv 2 (homMul h g1.1)) := by
      rw [hmul]
      exact iso.map_smul (d := 2) c (homMul h g1.1)
    rw [hmap]; exact toPoly1_smul _ _
  -- (c) ext preserves degree-2 products: ext(h1) * ext(h2) = Phi2(h1 * h2)
  have hext_mul : ∀ h1 h2 : HomBiPoly K 4,
      pMul (toPoly1 (ext h1)) (toPoly1 (ext h2)) = toPoly1 (iso.toEquiv 2 (homMul h1 h2)) := by
    intro h1 h2
    apply pMul_left_cancel (pMul_ne_zero hp1_ne hp1_ne)
    calc pMul (pMul p1 p1) (pMul (toPoly1 (ext h1)) (toPoly1 (ext h2)))
        = pMul (pMul p1 (toPoly1 (ext h1))) (pMul p1 (toPoly1 (ext h2))) :=
          hfour p1 p1 (toPoly1 (ext h1)) (toPoly1 (ext h2))
      _ = pMul (toPoly1 (iso.toEquiv 2 (homMul h1 g1.1))) (toPoly1 (iso.toEquiv 2 (homMul h2 g1.1))) := by
          rw [hext h1, hext h2]
      _ = pMul (pMul p1 p1) (toPoly1 (iso.toEquiv 2 (homMul h1 h2))) := hmul_bridge h1 h2
  -- (d) ext is injective
  have hext_inj : ∀ h1 h2 : HomBiPoly K 4, ext h1 = ext h2 → h1 = h2 := by
    intro h1 h2 heq
    have hmul : iso.toEquiv 2 (homMul h1 g1.1) = iso.toEquiv 2 (homMul h2 g1.1) := by
      apply toPoly1_inj
      rw [hext h1, hext h2, heq]
    have hm2 := (iso.toEquiv 2).injective hmul
    apply toPoly1_inj
    have hp := congrArg toPoly1 hm2
    rw [toPoly1_mul, toPoly1_mul, pMul_comm _ (toPoly1 g1.1), pMul_comm _ (toPoly1 g1.1)] at hp
    exact pMul_left_cancel hg1_ne hp
  -- Step 3: Evaluate ext on the 5 basis monomials e_k = x^{4-k} y^k
  let e : Fin 5 → HomBiPoly K 4 := fun k i => if i = k then 1 else 0
  let f : Fin 5 → HomBiPoly K 4 := fun k => ext (e k)
  let pf : Fin 5 → Poly1 K := fun k => toPoly1 (f k)
  have hpf_ne : ∀ k : Fin 5, pf k ≠ pZero := by
    intro k h0
    have hek_ne : e k ≠ (fun _ => 0) := by
      intro h; have := congrFun h k; dsimp only [e] at this; rw [if_pos rfl] at this
      exact one_ne_zero this
    have hext0 : ext (fun _ => 0) = (fun _ => 0) := by
      have h := hext_smul 0 (e k)
      have h1 : homSmul (0 : K) (e k) = (fun _ => 0) := funext (fun _ => zero_mul _)
      have h2 : homSmul (0 : K) (ext (e k)) = (fun _ => 0) := funext (fun _ => zero_mul _)
      rw [h1, h2] at h; exact h
    have hfk0 : f k = (fun _ => 0) := by
      apply toPoly1_inj
      dsimp only [pf] at h0
      rw [h0]
      apply poly1_ext; intro i; dsimp only [toPoly1, pZero]
      by_cases hi : i ≤ 4 <;> simp [hi]
    exact hek_ne (hext_inj _ _ (hfk0.trans hext0.symm))
  have hmul_rel : ∀ k1 k2 l1 l2 : Fin 5, k1.val + k2.val = l1.val + l2.val →
      pMul (pf k1) (pf k2) = pMul (pf l1) (pf l2) := by
    intro k1 k2 l1 l2 hsum
    dsimp only [pf, f]
    rw [hext_mul, hext_mul]
    congr 2
    apply toPoly1_inj
    rw [toPoly1_mul, toPoly1_mul]
    apply poly1_ext; intro m
    dsimp only [pMul, toPoly1, e]
    by_cases hm : m = k1.val + k2.val
    · rw [finSum_single k1.val (by omega), finSum_single l1.val (by omega)]
      · dsimp only
        have hk1 : k1.val ≤ 4 := by omega
        have hk2 : k2.val ≤ 4 := by omega
        have hl1 : l1.val ≤ 4 := by omega
        have hl2 : l2.val ≤ 4 := by omega
        rw [dif_pos hk1, dif_pos (by show m - k1.val ≤ 4; omega),
            dif_pos hl1, dif_pos (by show m - l1.val ≤ 4; omega)]
        rw [if_pos rfl, if_pos rfl,
            if_pos (Fin.ext (by dsimp only; omega)),
            if_pos (Fin.ext (by dsimp only; omega))]
      · intro i hi
        by_cases h1 : i.val ≤ 4
        · rw [dif_pos h1, if_neg (fun h => hi (congrArg Fin.val h)), zero_mul]
        · rw [dif_neg h1, zero_mul]
      · intro i hi
        by_cases h1 : i.val ≤ 4
        · rw [dif_pos h1, if_neg (fun h => hi (congrArg Fin.val h)), zero_mul]
        · rw [dif_neg h1, zero_mul]
    · rw [finSum_zero, finSum_zero]
      · intro i
        by_cases h1 : i.val ≤ 4
        · rw [dif_pos h1]
          by_cases h2 : i.val = l1.val
          · by_cases h3 : m - i.val ≤ 4
            · rw [dif_pos h3, if_pos (Fin.ext h2), if_neg (fun h => hm (by have hv := congrArg Fin.val h; dsimp only at hv; omega)), mul_zero]
            · rw [dif_neg h3, mul_zero]
          · rw [if_neg (fun h => h2 (congrArg Fin.val h)), zero_mul]
        · rw [dif_neg h1, zero_mul]
      · intro i
        by_cases h1 : i.val ≤ 4
        · rw [dif_pos h1]
          by_cases h2 : i.val = k1.val
          · by_cases h3 : m - i.val ≤ 4
            · rw [dif_pos h3, if_pos (Fin.ext h2), if_neg (fun h => hm (by have hv := congrArg Fin.val h; dsimp only at hv; omega)), mul_zero]
            · rw [dif_neg h3, mul_zero]
          · rw [if_neg (fun h => h2 (congrArg Fin.val h)), zero_mul]
        · rw [dif_neg h1, zero_mul]
  -- Step 4: Euclidean GCD of pf 0 and pf 1 recovers linear forms α, β and scalar λ != 0
  rcases pGcd_bezout (pf 0) (pf 1) with ⟨d, u, v, ⟨α, hα⟩, ⟨β, hβ⟩, hbez⟩
  have hd_ne : d ≠ pZero := by
    intro h0; subst h0; rw [pZero_mul] at hα; exact hpf_ne 0 hα
  have hα_ne : α ≠ pZero := by
    intro h0; subst h0; rw [pMul_zero] at hα; exact hpf_ne 0 hα
  have hβ_ne : β ≠ pZero := by
    intro h0; subst h0; rw [pMul_zero] at hβ; exact hpf_ne 1 hβ
  have hcop : pAdd (pMul u α) (pMul v β) = pOne := by
    apply pMul_left_cancel hd_ne
    rw [pMul_add, pMul_one]
    have h1 : pMul d (pMul u α) = pMul u (pf 0) := by
      rw [hα, ← pMul_assoc, pMul_comm d u, pMul_assoc]
    have h2 : pMul d (pMul v β) = pMul v (pf 1) := by
      rw [hβ, ← pMul_assoc, pMul_comm d v, pMul_assoc]
    rw [h1, h2]; exact hbez
  have hstep_rel : ∀ k : Fin 4, pMul (pf ⟨k.val, by omega⟩) β = pMul (pf ⟨k.val + 1, by omega⟩) α := by
    intro k
    apply pMul_left_cancel hd_ne
    have hL : pMul d (pMul (pf ⟨k.val, by omega⟩) β) = pMul (pf ⟨k.val, by omega⟩) (pf 1) := by
      rw [hβ, ← pMul_assoc, pMul_comm d (pf ⟨k.val, by omega⟩), pMul_assoc]
    have hR : pMul d (pMul (pf ⟨k.val + 1, by omega⟩) α) = pMul (pf ⟨k.val + 1, by omega⟩) (pf 0) := by
      rw [hα, ← pMul_assoc, pMul_comm d (pf ⟨k.val + 1, by omega⟩), pMul_assoc]
    rw [hL, hR]
    exact hmul_rel ⟨k.val, by omega⟩ 1 ⟨k.val + 1, by omega⟩ 0 (by dsimp only; omega)
  have hs0 : pMul (pf 0) β = pMul (pf 1) α := hstep_rel 0
  have hs1 : pMul (pf 1) β = pMul (pf 2) α := hstep_rel 1
  have hs2 : pMul (pf 2) β = pMul (pf 3) α := hstep_rel 2
  have hs3 : pMul (pf 3) β = pMul (pf 4) α := hstep_rel 3
  let α4 := pMul (pMul α α) (pMul α α)
  let β4 := pMul (pMul β β) (pMul β β)
  have h04 : pMul (pf 0) β4 = pMul (pf 4) α4 := by
    have s0 := hs0
    have s1 := hs1
    have s2 := hs2
    have s3 := hs3
    have h1 : pMul (pf 0) (pMul β β) = pMul (pf 2) (pMul α α) := by
      rw [← pMul_assoc, s0, pMul_assoc, pMul_comm α β, ← pMul_assoc, s1, pMul_assoc]
    have h2 : pMul (pf 2) (pMul β β) = pMul (pf 4) (pMul α α) := by
      rw [← pMul_assoc, s2, pMul_assoc, pMul_comm α β, ← pMul_assoc, s3, pMul_assoc]
    dsimp only [α4, β4]
    rw [← pMul_assoc, h1, pMul_assoc, pMul_comm (pMul α α) (pMul β β), ← pMul_assoc, h2, pMul_assoc]
  rcases pCoprime_pow4 hcop with ⟨u4, v4, hcop4⟩
  have hα4_dvd : pDvd α4 (pf 0) := by
    apply pCoprime_mul_dvd hcop4
    refine ⟨pf 4, ?_⟩
    rw [pMul_comm β4 (pf 0), h04, pMul_comm]
  rcases hα4_dvd with ⟨lamP, hlamP⟩
  have hlamP_ne : lamP ≠ pZero := by
    intro h0; subst h0; rw [pMul_zero] at hlamP; exact hpf_ne 0 hlamP
  have hpf4_eq : pf 4 = pMul β4 lamP := by
    have hα4_ne : α4 ≠ pZero := pMul_ne_zero (pMul_ne_zero hα_ne hα_ne) (pMul_ne_zero hα_ne hα_ne)
    apply pMul_left_cancel hα4_ne
    rw [pMul_comm α4 (pf 4), ← h04, hlamP]
    rw [pMul_assoc, pMul_comm lamP β4, ← pMul_assoc]
  -- Degrees of α, β are <= 1, and not both 0, so lamP has degree 0!
  rcases has_max_coeff α hα_ne with ⟨dα, hdα_ne, hdα_max⟩
  rcases has_max_coeff β hβ_ne with ⟨dβ, hdβ_ne, hdβ_max⟩
  rcases has_max_coeff lamP hlamP_ne with ⟨dL, hdL_ne, hdL_max⟩
  rcases pMul_lead_deg hdα_ne hdα_max hdα_ne hdα_max with ⟨_, hα2_ne, hα2_max⟩
  rcases pMul_lead_deg hα2_ne hα2_max hα2_ne hα2_max with ⟨_, hα4_ne', hα4_max⟩
  rcases pMul_lead_deg hα4_ne' hα4_max hdL_ne hdL_max with ⟨_, hp0_ne, _⟩
  have hd0_le : dα + dα + (dα + dα) + dL ≤ 4 := by
    by_contra hgt
    rw [← hlamP] at hp0_ne
    dsimp only [pf, toPoly1] at hp0_ne
    rw [dif_neg (by omega)] at hp0_ne
    exact hp0_ne rfl
  rcases pMul_lead_deg hdβ_ne hdβ_max hdβ_ne hdβ_max with ⟨_, hβ2_ne, hβ2_max⟩
  rcases pMul_lead_deg hβ2_ne hβ2_max hβ2_ne hβ2_max with ⟨_, hβ4_ne', hβ4_max⟩
  rcases pMul_lead_deg hβ4_ne' hβ4_max hdL_ne hdL_max with ⟨_, hp4_ne, _⟩
  have hd4_le : dβ + dβ + (dβ + dβ) + dL ≤ 4 := by
    by_contra hgt
    rw [← hpf4_eq] at hp4_ne
    dsimp only [pf, toPoly1] at hp4_ne
    rw [dif_neg (by omega)] at hp4_ne
    exact hp4_ne rfl
  have hnot_both_zero : ¬(dα = 0 ∧ dβ = 0) := by
    rintro ⟨h0a, h0b⟩
    subst h0a; subst h0b
    have hαc : α = pConst (α.coeff 0) := poly1_ext (fun i => by
      dsimp only [pConst]; by_cases hi : i = 0; · subst hi; rfl
      · rw [if_neg hi]; exact hdα_max i (by omega))
    have hβc : β = pConst (β.coeff 0) := poly1_ext (fun i => by
      dsimp only [pConst]; by_cases hi : i = 0; · subst hi; rfl
      · rw [if_neg hi]; exact hdβ_max i (by omega))
    have hdep : homSmul (β.coeff 0) (f 0) = homSmul (α.coeff 0) (f 1) := by
      apply toPoly1_inj
      rw [toPoly1_smul, toPoly1_smul, ← pMul_const, ← pMul_const]
      change pMul (pConst (β.coeff 0)) (pf 0) = pMul (pConst (α.coeff 0)) (pf 1)
      rw [hα, hβ, ← hαc, ← hβc, ← pMul_assoc β d α, pMul_comm β d, pMul_assoc d β α,
          pMul_comm β α, ← pMul_assoc d α β, pMul_comm d α, pMul_assoc α d β]
    have hdep_e : homSmul (β.coeff 0) (e 0) = homSmul (α.coeff 0) (e 1) := by
      apply hext_inj
      rw [hext_smul, hext_smul]; exact hdep
    have h0 := congrFun hdep_e 0
    dsimp only [homSmul, e] at h0
    rw [if_pos rfl, if_neg (by decide), mul_one, mul_zero] at h0
    exact hdβ_ne h0
  have hdα_le : dα ≤ 1 := by omega
  have hdβ_le : dβ ≤ 1 := by omega
  have hdL_zero : dL = 0 := by omega
  -- Explicit linear forms α = a x + b y, β = c x + d' y, lamP = lam
  let a : K := α.coeff 0
  let b : K := α.coeff 1
  let c : K := β.coeff 0
  let d' : K := β.coeff 1
  let lam : K := lamP.coeff 0
  have hlam_ne : lam ≠ 0 := by dsimp only [lam]; rw [← hdL_zero]; exact hdL_ne
  have hα_eq : α = toPoly1 (linearBiPoly a b) := by
    rw [toPoly1_linearBiPoly]
    apply poly1_ext; intro i
    by_cases h0 : i = 0
    · subst h0; rfl
    · by_cases h1 : i = 1
      · subst h1; rfl
      · dsimp only; rw [if_neg h0, if_neg h1]; exact hdα_max i (by omega)
  have hβ_eq : β = toPoly1 (linearBiPoly c d') := by
    rw [toPoly1_linearBiPoly]
    apply poly1_ext; intro i
    by_cases h0 : i = 0
    · subst h0; rfl
    · by_cases h1 : i = 1
      · subst h1; rfl
      · dsimp only; rw [if_neg h0, if_neg h1]; exact hdβ_max i (by omega)
  have hlamP_eq : lamP = pConst lam := by
    apply poly1_ext; intro i
    dsimp only [pConst]
    by_cases h0 : i = 0
    · subst h0; rfl
    · rw [if_neg h0]; exact hdL_max i (by omega)
  -- Check det(M) = a * d' - b * c ≠ 0
  have hdet_ne : a * d' - b * c ≠ 0 := by
    intro hdet0
    have hdet_eq : a * d' = b * c := sub_eq_zero.mp hdet0
    -- Then d' * α = b * β and c * α = a * β
    have hrel1 : pMul (pConst d') α = pMul (pConst b) β := by
      rw [hα_eq, hβ_eq, pMul_const, pMul_const]
      apply poly1_ext; intro i
      dsimp only [pSmul, toPoly1, linearBiPoly]
      by_cases h0 : i = 0
      · subst h0; rw [dif_pos (by omega), dif_pos (by omega), if_pos rfl, if_pos rfl]; rw [mul_comm, hdet_eq, mul_comm]
      · by_cases h1 : i = 1
        · subst h1; rw [dif_pos (by omega), dif_pos (by omega), if_neg h0, if_neg h0]; ring
        · rw [dif_neg (by omega), dif_neg (by omega), mul_zero, mul_zero]
    have hrel2 : pMul (pConst c) α = pMul (pConst a) β := by
      rw [hα_eq, hβ_eq, pMul_const, pMul_const]
      apply poly1_ext; intro i
      dsimp only [pSmul, toPoly1, linearBiPoly]
      by_cases h0 : i = 0
      · subst h0; rw [dif_pos (by omega), dif_pos (by omega), if_pos rfl, if_pos rfl]; ring
      · by_cases h1 : i = 1
        · subst h1; rw [dif_pos (by omega), dif_pos (by omega), if_neg h0, if_neg h0]; rw [mul_comm c b, ← hdet_eq]
        · rw [dif_neg (by omega), dif_neg (by omega), mul_zero, mul_zero]
    -- Since α ≠ 0, either a ≠ 0 or b ≠ 0; in either case α, β are scalar multiples
    have hlin : ∀ r s : K, pMul (pConst r) α = pMul (pConst s) β → r ≠ 0 → False := by
      intro r s hrs hr
      have hdep : homSmul r (f 0) = homSmul s (f 1) := by
        apply toPoly1_inj
        rw [toPoly1_smul, toPoly1_smul, ← pMul_const, ← pMul_const]
        change pMul (pConst r) (pf 0) = pMul (pConst s) (pf 1)
        rw [hα, hβ, ← pMul_assoc, pMul_comm (pConst r) d, pMul_assoc, hrs,
            ← pMul_assoc, pMul_comm d (pConst s), pMul_assoc]
      have hdep_e : homSmul r (e 0) = homSmul s (e 1) := by
        apply hext_inj; rw [hext_smul, hext_smul]; exact hdep
      have h0 := congrFun hdep_e 0
      dsimp only [homSmul, e] at h0
      rw [if_pos rfl, if_neg (by decide), mul_one, mul_zero] at h0
      exact hr h0
    by_cases hc0 : c = 0
    · by_cases hd'0 : d' = 0
      · apply hβ_ne; rw [hβ_eq, hc0, hd'0]
        apply poly1_ext; intro i; dsimp only [toPoly1, linearBiPoly, pZero]
        by_cases hi : i ≤ 1
        · rw [dif_pos hi]; by_cases h0 : i = 0 <;> simp [h0]
        · rw [dif_neg hi]
      · exact hlin d' b hrel1 hd'0
    · exact hlin c a hrel2 hc0
  -- Express all 5 polynomials pf 0 .. pf 4 explicitly via α and β
  have hpf0 : pf 0 = pSmul lam (pMul (pMul α α) (pMul α α)) := by
    rw [hlamP, hlamP_eq, pMul_comm, pMul_const]
  have hpf1 : pf 1 = pSmul lam (pMul (pMul α α) (pMul α β)) := by
    apply pMul_left_cancel hα_ne
    rw [pMul_comm α (pf 1), ← hs0, hpf0, ← pMul_const, ← pMul_const]
    rw [pMul_assoc (pConst lam) _ β,
        ← pMul_assoc α (pConst lam) _, pMul_comm α (pConst lam), pMul_assoc (pConst lam) α _]
    congr 1
    rw [pMul_assoc (pMul α α) (pMul α α) β, pMul_assoc α α β,
        ← pMul_assoc α (pMul α α) (pMul α β), pMul_comm α (pMul α α),
        pMul_assoc (pMul α α) α (pMul α β)]
  have hpf2 : pf 2 = pSmul lam (pMul (pMul α α) (pMul β β)) := by
    apply pMul_left_cancel hα_ne
    rw [pMul_comm α (pf 2), ← hs1, hpf1, ← pMul_const, ← pMul_const]
    rw [pMul_assoc (pConst lam) _ β,
        ← pMul_assoc α (pConst lam) _, pMul_comm α (pConst lam), pMul_assoc (pConst lam) α _]
    congr 1
    rw [pMul_assoc (pMul α α) (pMul α β) β, pMul_assoc α β β,
        ← pMul_assoc α (pMul α α) (pMul β β), pMul_comm α (pMul α α),
        pMul_assoc (pMul α α) α (pMul β β)]
  have hpf3 : pf 3 = pSmul lam (pMul (pMul α β) (pMul β β)) := by
    apply pMul_left_cancel hα_ne
    rw [pMul_comm α (pf 3), ← hs2, hpf2, ← pMul_const, ← pMul_const]
    rw [pMul_assoc (pConst lam) _ β,
        ← pMul_assoc α (pConst lam) _, pMul_comm α (pConst lam), pMul_assoc (pConst lam) α _]
    congr 1
    rw [pMul_assoc α α (pMul β β), pMul_assoc α (pMul α (pMul β β)) β]
    congr 1
    rw [pMul_assoc α (pMul β β) β, pMul_comm (pMul β β) β, ← pMul_assoc α β (pMul β β)]
  have hpf4 : pf 4 = pSmul lam (pMul (pMul β β) (pMul β β)) := by
    rw [hpf4_eq, hlamP_eq, pMul_comm, pMul_const]
  -- Step 5: Hyperplane preservation: quarticLinearForm t2 (ext h) = mu * quarticLinearForm t1 h
  let mu : K := quarticLinearForm t2 (f 4)
  have hpsi : ∀ h : HomBiPoly K 4,
      quarticLinearForm t2 (ext h) = mu * quarticLinearForm t1 h := by
    intro h
    let r : K := quarticLinearForm t1 h
    let w : HomBiPoly K 4 := homAdd h (homSmul (-r) (e 4))
    have hw : quarticLinearForm t1 w = 0 := by
      dsimp only [w, quarticLinearForm, homAdd, homSmul, e, r]
      have h04 : (⟨0, by omega⟩ : Fin 5) ≠ 4 := fun h => by
        have hv : (0 : Nat) = 4 := congrArg Fin.val h; omega
      have h24 : (⟨2, by omega⟩ : Fin 5) ≠ 4 := fun h => by
        have hv : (2 : Nat) = 4 := congrArg Fin.val h; omega
      have h44 : (⟨4, by omega⟩ : Fin 5) = 4 := Fin.ext rfl
      rw [if_neg h04, if_neg h24, if_pos h44]
      ring
    have hext_w : quarticLinearForm t2 (ext w) = 0 := by
      have hW := hext_on_W ⟨w, hw⟩
      dsimp only at hW
      rw [hW]
      exact (iso.toEquiv 1 ⟨w, hw⟩).2
    have hlin : ext w = homAdd (ext h) (homSmul (-r) (f 4)) := by
      dsimp only [w, f]
      rw [hext_add, hext_smul]
    rw [hlin] at hext_w
    dsimp only [quarticLinearForm, homAdd, homSmul] at hext_w
    have hcalc : (ext h ⟨0, by omega⟩ + t2 * ext h ⟨2, by omega⟩ + ext h ⟨4, by omega⟩) -
        r * (f 4 ⟨0, by omega⟩ + t2 * f 4 ⟨2, by omega⟩ + f 4 ⟨4, by omega⟩) = 0 := by
      calc (ext h ⟨0, by omega⟩ + t2 * ext h ⟨2, by omega⟩ + ext h ⟨4, by omega⟩) -
            r * (f 4 ⟨0, by omega⟩ + t2 * f 4 ⟨2, by omega⟩ + f 4 ⟨4, by omega⟩)
          = (ext h ⟨0, by omega⟩ + -r * f 4 ⟨0, by omega⟩) +
            t2 * (ext h ⟨2, by omega⟩ + -r * f 4 ⟨2, by omega⟩) +
            (ext h ⟨4, by omega⟩ + -r * f 4 ⟨4, by omega⟩) := by ring
        _ = 0 := hext_w
    have heq := sub_eq_zero.mp hcalc
    dsimp only [quarticLinearForm, mu, r] at heq ⊢
    rw [heq, mul_comm]
  have hmu_ne : mu ≠ 0 := by
    intro hmu0
    -- Then ext (e 4) is in W_{t2}, so ext (e 4) = ext w for some w in W_{t1}, contradiction!
    have hf4_W : quarticLinearForm t2 (f 4) = 0 := hmu0
    let y : FiberPiece K t2 1 := ⟨f 4, hf4_W⟩
    let x : FiberPiece K t1 1 := (iso.toEquiv 1).symm y
    have hfx : ext x.1 = f 4 := by
      rw [hext_on_W x, (iso.toEquiv 1).apply_symm_apply]
    have hx_eq : x.1 = e 4 := hext_inj x.1 (e 4) hfx
    have hx_lf := x.2
    rw [hx_eq] at hx_lf
    dsimp only [quarticLinearForm, e] at hx_lf
    have h10 : (1 : K) = 0 := by
      calc (1 : K) = 0 + t1 * 0 + 1 := by ring
        _ = 0 := hx_lf
    exact one_ne_zero h10
  -- Step 6: Extract b0..b4 = (nu, 0, nu*t1, 0, nu) and apply I/J invariant identities!
  let nu : K := mu * lam⁻¹
  have hnu_ne : nu ≠ 0 := mul_ne_zero hmu_ne (inv_ne_zero hlam_ne)
  have hlf_val : ∀ k : Fin 5, quarticLinearForm t2 (f k) =
      (pf k).coeff 0 + t2 * (pf k).coeff 2 + (pf k).coeff 4 := fun k => by
    dsimp only [quarticLinearForm, pf, toPoly1]
    rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
  rcases eval_quartic_pow a b c d' t2 with ⟨he0, he1, he2, he3, he4⟩
  have hpsi_k : ∀ k : Fin 5,
      (pf k).coeff 0 + t2 * (pf k).coeff 2 + (pf k).coeff 4 = mu * quarticLinearForm t1 (e k) := by
    intro k
    rw [← hlf_val k]
    exact hpsi (e k)
  let b0 := a ^ 4 + 6 * a ^ 2 * b ^ 2 * t2 + b ^ 4
  let b1 := a ^ 3 * c + 3 * a ^ 2 * b * d' * t2 + 3 * a * b ^ 2 * c * t2 + b ^ 3 * d'
  let b2 := a ^ 2 * c ^ 2 + a ^ 2 * d' ^ 2 * t2 + 4 * a * b * c * d' * t2 + b ^ 2 * c ^ 2 * t2 + b ^ 2 * d' ^ 2
  let b3 := a * c ^ 3 + 3 * a * c * d' ^ 2 * t2 + 3 * b * c ^ 2 * d' * t2 + b * d' ^ 3
  let b4 := c ^ 4 + 6 * c ^ 2 * d' ^ 2 * t2 + d' ^ 4
  have hcomb : ∀ (P : Poly1 K) (val : K),
      P.coeff 0 + t2 * P.coeff 2 + P.coeff 4 = val →
      (pSmul lam P).coeff 0 + t2 * (pSmul lam P).coeff 2 + (pSmul lam P).coeff 4 = lam * val := by
    intro P val hP
    dsimp only [pSmul]
    rw [← hP]; ring
  have hq0 : quarticLinearForm t1 (e 0) = 1 := by
    change (if (0 : Fin 5) = 0 then (1 : K) else 0) + t1 * (if (2 : Fin 5) = 0 then 1 else 0) +
      (if (4 : Fin 5) = 0 then 1 else 0) = 1
    rw [if_pos rfl, if_neg (by decide), if_neg (by decide)]; ring
  have hq1 : quarticLinearForm t1 (e 1) = 0 := by
    change (if (0 : Fin 5) = 1 then (1 : K) else 0) + t1 * (if (2 : Fin 5) = 1 then 1 else 0) +
      (if (4 : Fin 5) = 1 then 1 else 0) = 0
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]; ring
  have hq2 : quarticLinearForm t1 (e 2) = t1 := by
    change (if (0 : Fin 5) = 2 then (1 : K) else 0) + t1 * (if (2 : Fin 5) = 2 then 1 else 0) +
      (if (4 : Fin 5) = 2 then 1 else 0) = t1
    rw [if_neg (by decide), if_pos rfl, if_neg (by decide)]; ring
  have hq3 : quarticLinearForm t1 (e 3) = 0 := by
    change (if (0 : Fin 5) = 3 then (1 : K) else 0) + t1 * (if (2 : Fin 5) = 3 then 1 else 0) +
      (if (4 : Fin 5) = 3 then 1 else 0) = 0
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]; ring
  have hq4 : quarticLinearForm t1 (e 4) = 1 := by
    change (if (0 : Fin 5) = 4 then (1 : K) else 0) + t1 * (if (2 : Fin 5) = 4 then 1 else 0) +
      (if (4 : Fin 5) = 4 then 1 else 0) = 1
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]; ring
  have hb0 : b0 = nu := by
    have h0 := hpsi_k 0
    rw [hpf0, hα_eq, hcomb _ b0 he0, hq0, mul_one] at h0
    dsimp only [nu]
    calc b0 = (lam * b0) * lam⁻¹ := by rw [mul_comm lam b0, mul_assoc, mul_inv_cancel₀ hlam_ne, mul_one]
      _ = mu * lam⁻¹ := by rw [h0]
  have hb1 : b1 = 0 := by
    have h1 := hpsi_k 1
    rw [hpf1, hα_eq, hβ_eq, hcomb _ b1 he1, hq1, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hlam_ne
  have hb2 : b2 = nu * t1 := by
    have h2 := hpsi_k 2
    rw [hpf2, hα_eq, hβ_eq, hcomb _ b2 he2, hq2] at h2
    dsimp only [nu]
    calc b2 = (lam * b2) * lam⁻¹ := by rw [mul_comm lam b2, mul_assoc, mul_inv_cancel₀ hlam_ne, mul_one]
      _ = (mu * t1) * lam⁻¹ := by rw [h2]
      _ = mu * lam⁻¹ * t1 := by ring
  have hb3 : b3 = 0 := by
    have h3 := hpsi_k 3
    rw [hpf3, hα_eq, hβ_eq, hcomb _ b3 he3, hq3, mul_zero] at h3
    exact (mul_eq_zero.mp h3).resolve_left hlam_ne
  have hb4 : b4 = nu := by
    have h4 := hpsi_k 4
    rw [hpf4, hβ_eq, hcomb _ b4 he4, hq4, mul_one] at h4
    dsimp only [nu]
    calc b4 = (lam * b4) * lam⁻¹ := by rw [mul_comm lam b4, mul_assoc, mul_inv_cancel₀ hlam_ne, mul_one]
      _ = mu * lam⁻¹ := by rw [h4]
  rcases binary_quartic_IJ_invariants a b c d' t2 with ⟨hI, hJ⟩
  have hI' : nu ^ 2 * (1 + 3 * t1 ^ 2) = (a * d' - b * c) ^ 4 * (1 + 3 * t2 ^ 2) := by
    calc nu ^ 2 * (1 + 3 * t1 ^ 2) = b0 * b4 - 4 * b1 * b3 + 3 * b2 ^ 2 := by
          rw [hb0, hb1, hb2, hb3, hb4]; ring
      _ = (a * d' - b * c) ^ 4 * (1 + 3 * t2 ^ 2) := hI
  have hJ' : nu ^ 3 * (t1 - t1 ^ 3) = (a * d' - b * c) ^ 6 * (t2 - t2 ^ 3) := by
    calc nu ^ 3 * (t1 - t1 ^ 3) =
          b0 * b2 * b4 + 2 * b1 * b2 * b3 - b0 * b3 ^ 2 - b4 * b1 ^ 2 - b2 ^ 3 := by
          rw [hb0, hb1, hb2, hb3, hb4]; ring
      _ = (a * d' - b * c) ^ 6 * (t2 - t2 ^ 3) := hJ
  have hscale_ne : nu ^ 6 * (a * d' - b * c) ^ 12 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 6 hnu_ne) (pow_ne_zero 12 hdet_ne)
  apply mul_left_cancel₀ hscale_ne
  calc nu ^ 6 * (a * d' - b * c) ^ 12 * ((1 + 3 * t2 ^ 2) ^ 3 * (t1 - t1 ^ 3) ^ 2)
      = ((a * d' - b * c) ^ 4 * (1 + 3 * t2 ^ 2)) ^ 3 * (nu ^ 3 * (t1 - t1 ^ 3)) ^ 2 := by ring
    _ = (nu ^ 2 * (1 + 3 * t1 ^ 2)) ^ 3 * ((a * d' - b * c) ^ 6 * (t2 - t2 ^ 3)) ^ 2 := by
          rw [← hI', hJ']
    _ = nu ^ 6 * (a * d' - b * c) ^ 12 * ((1 + 3 * t1 ^ 2) ^ 3 * (t2 - t2 ^ 3) ^ 2) := by ring

end JInvariantObstruction

-- ============================================================================
-- Section 5: Concrete failure of generic isomorphism over Q and final theorem
-- ============================================================================

section RationalNonGeneric

private def listBound : List Rat → Nat
  | [] => 2
  | q :: qs => max (q.num.natAbs + 1) (listBound qs)

private theorem listBound_ge_two (B : List Rat) : 2 ≤ listBound B := by
  induction B with
  | nil => exact Nat.le_refl 2
  | cons q qs ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

private theorem rat_natCast_num (n : Nat) : ((n : Rat).num) = (n : Int) := by
  rfl

private theorem not_mem_of_ge_listBound (B : List Rat) (M : Nat) (hM : listBound B ≤ M) :
    (M : Rat) ∉ B := by
  induction B with
  | nil => intro h; cases h
  | cons q qs ih =>
    intro hmem
    rcases List.mem_cons.mp hmem with hEq | htail
    · have hnum := congrArg Rat.num hEq
      rw [rat_natCast_num] at hnum
      have h1 : q.num.natAbs + 1 ≤ listBound (q :: qs) := Nat.le_max_left _ _
      omega
    · exact ih (Nat.le_trans (Nat.le_max_right _ _) hM) htail

private theorem rat_not_iso_2_3 : ¬ Nonempty (GradedFiberIso Rat 2 3) := by
  intro h
  have heq := j_invariant_eq_of_iso (K := Rat) 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.some
  have hL : (1 + 3 * (3 : Rat) ^ 2) ^ 3 * (2 - 2 ^ 3) ^ 2 = (790272 : Rat) := by ring
  have hR : (1 + 3 * (2 : Rat) ^ 2) ^ 3 * (3 - 3 ^ 3) ^ 2 = (1265472 : Rat) := by ring
  rw [hL, hR] at heq
  exact absurd heq (by decide)

private theorem rat_j_strict_step (s : Nat) :
    let t1 : Rat := ((s + 2 : Nat) : Rat)
    let t2 : Rat := ((s + 3 : Nat) : Rat)
    (1 + 3 * t2 ^ 2) ^ 3 * (t1 - t1 ^ 3) ^ 2 ≠ (1 + 3 * t1 ^ 2) ^ 3 * (t2 - t2 ^ 3) ^ 2 := by
  intro t1 t2 heq
  let sr : Rat := (s : Rat)
  let N : Nat :=
    475200 + 1824480 * s + 3079140 * s ^ 2 + 3002052 * s ^ 3 +
    1865325 * s ^ 4 + 766626 * s ^ 5 + 208530 * s ^ 6 +
    36216 * s ^ 7 + 3645 * s ^ 8 + 162 * s ^ 9
  have ht1 : t1 = sr + 2 := by dsimp only [t1, sr]; push_cast; ring
  have ht2 : t2 = sr + 3 := by dsimp only [t2, sr]; push_cast; ring
  have hN_cast : (N : Rat) =
      (1 + 3 * t1 ^ 2) ^ 3 * (t2 - t2 ^ 3) ^ 2 -
      (1 + 3 * t2 ^ 2) ^ 3 * (t1 - t1 ^ 3) ^ 2 := by
    dsimp only [N]
    rw [ht1, ht2]
    dsimp only [sr]
    push_cast
    ring
  rw [heq, sub_self] at hN_cast
  have hnum := congrArg Rat.num hN_cast
  rw [rat_natCast_num] at hnum
  have hpos : 0 < N := by dsimp only [N]; omega
  have hzero : (N : Int) = 0 := hnum
  omega

private theorem rat_not_generically_iso (B : List Rat) :
    ∃ t1 t2 : Rat,
      t1 ∉ B ∧ t2 ∉ B ∧
      t1 ≠ 0 ∧ t1 ≠ 1 ∧ t1 ≠ -1 ∧
      t2 ≠ 0 ∧ t2 ≠ 1 ∧ t2 ≠ -1 ∧
      ¬ Nonempty (GradedFiberIso Rat t1 t2) := by
  let s : Nat := listBound B - 2
  have hge : 2 ≤ listBound B := listBound_ge_two B
  have hs1 : listBound B ≤ s + 2 := by omega
  have hs2 : listBound B ≤ s + 3 := by omega
  let t1 : Rat := ((s + 2 : Nat) : Rat)
  let t2 : Rat := ((s + 3 : Nat) : Rat)
  have ht1_0 : t1 ≠ 0 := fun h => by
    have hn := congrArg Rat.num h; rw [rat_natCast_num] at hn; change ((s + 2 : Nat) : Int) = 0 at hn; omega
  have ht1_1 : t1 ≠ 1 := fun h => by
    have hn := congrArg Rat.num h; rw [rat_natCast_num] at hn; change ((s + 2 : Nat) : Int) = 1 at hn; omega
  have ht1_m1 : t1 ≠ -1 := fun h => by
    have hn := congrArg Rat.num h; rw [rat_natCast_num] at hn; change ((s + 2 : Nat) : Int) = -1 at hn; omega
  have ht2_0 : t2 ≠ 0 := fun h => by
    have hn := congrArg Rat.num h; rw [rat_natCast_num] at hn; change ((s + 3 : Nat) : Int) = 0 at hn; omega
  have ht2_1 : t2 ≠ 1 := fun h => by
    have hn := congrArg Rat.num h; rw [rat_natCast_num] at hn; change ((s + 3 : Nat) : Int) = 1 at hn; omega
  have ht2_m1 : t2 ≠ -1 := fun h => by
    have hn := congrArg Rat.num h; rw [rat_natCast_num] at hn; change ((s + 3 : Nat) : Int) = -1 at hn; omega
  refine ⟨t1, t2, not_mem_of_ge_listBound B (s + 2) hs1, not_mem_of_ge_listBound B (s + 3) hs2,
    ht1_0, ht1_1, ht1_m1, ht2_0, ht2_1, ht2_m1, ?_⟩
  intro hiso
  exact rat_j_strict_step s (j_invariant_eq_of_iso t1 t2 ht1_0 ht1_1 ht1_m1 ht2_0 ht2_1 ht2_m1 hiso.some)

end RationalNonGeneric

theorem main :
    (∀ (R : Type) [CommRing R] (S : MultSub R) (I : IdealSub R) (d : Nat),
      (∀ x : LocRing R S, LocIdealPow S I d x ↔ locExtPow S I d x) ∧
      Function.Bijective (canonLocGrMap S I d)) ∧
    (∀ (K : Type) [Field K] (t : K),
      (∀ f : HomBiPoly K 4, InSpan4 t f ↔ quarticLinearForm t f = 0) ∧
      (t ≠ 0 → t ≠ 1 → t ≠ -1 → ∀ h : HomBiPoly K 8, InProdSpan4 t h)) ∧
    (hsLength 1 = 11 ∧ ∀ n : Nat, 2 ≤ n → 2 * hsLength n = 16 * n ^ 2 + 4 * n) ∧
    (∀ (K : Type) [Field K] (t1 t2 : K),
      t1 ≠ 0 → t1 ≠ 1 → t1 ≠ -1 →
      t2 ≠ 0 → t2 ≠ 1 → t2 ≠ -1 →
      Nonempty (GradedFiberIso K t1 t2) →
      (1 + 3 * t2 ^ 2) ^ 3 * (t1 - t1 ^ 3) ^ 2 = (1 + 3 * t1 ^ 2) ^ 3 * (t2 - t2 ^ 3) ^ 2) ∧
    (¬ Nonempty (GradedFiberIso Rat 2 3)) ∧
    (∀ B : List Rat, ∃ t1 t2 : Rat,
      t1 ∉ B ∧ t2 ∉ B ∧
      t1 ≠ 0 ∧ t1 ≠ 1 ∧ t1 ≠ -1 ∧
      t2 ≠ 0 ∧ t2 ≠ 1 ∧ t2 ≠ -1 ∧
      ¬ Nonempty (GradedFiberIso Rat t1 t2)) := by
  refine ⟨?_, ?_, hsLength_formula, ?_, rat_not_iso_2_3, rat_not_generically_iso⟩
  · intro R _ S I d
    exact ⟨locIdealPow_iff S I d, canonLocGrMap_bijective S I d⟩
  · intro K _ t
    exact ⟨inSpan4_iff t, prod_span4_full t⟩
  · intro K _ t1 t2 ht10 ht11 ht1m1 ht20 ht21 ht2m1 ⟨iso⟩
    exact j_invariant_eq_of_iso t1 t2 ht10 ht11 ht1m1 ht20 ht21 ht2m1 iso

end OMA.P_mo_327786

theorem OMA.solution : type_of% @OMA.S_mo_327786.main := OMA.P_mo_327786.main
