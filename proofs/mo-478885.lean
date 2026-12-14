import OMAStatements.S_mo_478885

namespace OMA.P_mo_478885

open OMA.S_mo_478885

private lemma pPow_add (p u v : ℕ) : pPow p (u + v) = pPow p u * pPow p v := by
  unfold pPow
  rw [pow_add, Nat.cast_mul]

private lemma locPMap_bijective_of_bijective {p : ℕ} {M N : PadicMod p} (f : PadicHom M N)
    (hf : Function.Bijective f.toAddHom) :
    Function.Bijective (locPMap f).toAddHom := by
  constructor
  · intro a b hab
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    have hrel : locPSetoid N (f.toAddHom x.1, x.2) (f.toAddHom y.1, y.2) :=
      Quotient.exact hab
    rcases hrel with ⟨m, hm⟩
    apply Quotient.sound
    refine ⟨m, hf.1 ?_⟩
    rw [f.map_smul, f.map_smul]
    exact hm
  · intro b
    induction b using Quotient.ind with | _ y =>
    rcases hf.2 y.1 with ⟨x, hx⟩
    refine ⟨Quotient.mk (locPSetoid M) (x, y.2), ?_⟩
    exact congrArg (Quotient.mk (locPSetoid N)) (Prod.ext hx rfl)

private lemma part1_kunnethLim (p n : ℕ) (d : ℕ → ℕ) (N : ℕ → ModSys p) (P : ModSys p)
    (K : LevelKunneth n d N P) (hbij : ∀ s : ℕ, Function.Bijective (K.κ s)) :
    Function.Bijective (kunnethLim K).toAddHom ∧
    Function.Bijective (locPMap (kunnethLim K)).toAddHom := by
  have hlim : Function.Bijective (kunnethLim K).toAddHom := by
    constructor
    · intro u v huv
      funext i j
      apply Subtype.ext
      funext s
      have hs : K.κ s (fun i' j' => (u i' j').1 s) = K.κ s (fun i' j' => (v i' j').1 s) :=
        congrFun (congrArg Subtype.val huv) s
      have heq := (hbij s).1 hs
      exact congrFun (congrFun heq i) j
    · intro y
      let pre : ∀ s : ℕ, ∀ i : Fin (n + 1), Fin (d i.1) → ((N (n - i.1)).obj s).carrier :=
        fun s => Classical.choose ((hbij s).2 (y.1 s))
      have hpre : ∀ s : ℕ, K.κ s (pre s) = y.1 s :=
        fun s => Classical.choose_spec ((hbij s).2 (y.1 s))
      have hcompat : ∀ s i j, (N (n - i.1)).proj s (pre (s + 1) i j) = pre s i j := by
        intro s
        have hκ : K.κ s (fun i j => (N (n - i.1)).proj s (pre (s + 1) i j)) = K.κ s (pre s) := by
          rw [← K.compat s (pre (s + 1)), hpre (s + 1), hpre s, y.2 s]
        have heq := (hbij s).1 hκ
        intro i j
        exact congrFun (congrFun heq i) j
      refine ⟨fun i j => ⟨fun s => pre s i j, fun s => hcompat s i j⟩, ?_⟩
      apply Subtype.ext
      funext s
      exact hpre s
  exact ⟨hlim, locPMap_bijective_of_bijective (kunnethLim K) hlim⟩

private lemma part2_locP_exact_torsion (p : ℕ) (K P T : PadicMod p)
    (ι : PadicHom K P) (τ : PadicHom P T)
    (hι : Function.Injective ι.toAddHom)
    (hex : ExactAt ι τ)
    (htor : IsPPowerTorsion T) :
    Function.Bijective (locPMap ι).toAddHom := by
  constructor
  · intro a b hab
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    have hrel : locPSetoid P (ι.toAddHom x.1, x.2) (ι.toAddHom y.1, y.2) :=
      Quotient.exact hab
    rcases hrel with ⟨m, hm⟩
    apply Quotient.sound
    refine ⟨m, hι ?_⟩
    rw [ι.map_smul, ι.map_smul]
    exact hm
  · intro b
    induction b using Quotient.ind with | _ y =>
    rcases htor (τ.toAddHom y.1) with ⟨m, hm⟩
    have hτ0 : τ.toAddHom (P.smul (pPow p m) y.1) = 0 := by
      rw [τ.map_smul]
      exact hm
    rcases (hex (P.smul (pPow p m) y.1)).1 hτ0 with ⟨x, hx⟩
    refine ⟨Quotient.mk (locPSetoid K) (x, y.2 + m), ?_⟩
    apply Quotient.sound
    refine ⟨0, ?_⟩
    dsimp only
    rw [hx, ← P.mul_smul, ← pPow_add, Nat.zero_add, Nat.zero_add, Nat.add_comm y.2 m]

private lemma zeroTo_zmod_inj (p : ℕ) :
    Function.Injective (zeroToPadicHom (zmodPadicMod p)).toAddHom := by
  intro x y _
  cases x
  cases y
  rfl

private lemma zeroTo_zmod_exact (p : ℕ) :
    ExactAt (zeroToPadicHom (zmodPadicMod p)) (idPadicHom (zmodPadicMod p)) := by
  intro y
  constructor
  · intro hy
    exact ⟨PUnit.unit, hy.symm⟩
  · rintro ⟨_, hx⟩
    exact hx.symm

private lemma zmod_isPPowerTorsion (p : ℕ) : IsPPowerTorsion (zmodPadicMod p) := by
  intro x
  refine ⟨1, ?_⟩
  let x' : ZMod p := x
  change ZMod.castHom (by rw [pow_one]) (ZMod p) ((pPow p 1).1 1) * x' = 0
  have hcast : ZMod.castHom (by rw [pow_one]) (ZMod p) ((pPow p 1).1 1) = 0 := by
    change ZMod.castHom (by rw [pow_one]) (ZMod p) ((p ^ 1 : ℕ) : ZMod (p ^ 1)) = 0
    rw [map_natCast, pow_one, ZMod.natCast_self]
  rw [hcast, zero_mul]

private lemma part3_torsion_counterexample (p : ℕ) (hp : 2 ≤ p) :
    Function.Injective (zeroToPadicHom (zmodPadicMod p)).toAddHom ∧
    ExactAt (zeroToPadicHom (zmodPadicMod p)) (idPadicHom (zmodPadicMod p)) ∧
    IsPPowerTorsion (zmodPadicMod p) ∧
    ¬ Function.Surjective (zeroToPadicHom (zmodPadicMod p)).toAddHom ∧
    Function.Bijective (locPMap (zeroToPadicHom (zmodPadicMod p))).toAddHom := by
  refine ⟨zeroTo_zmod_inj p, zeroTo_zmod_exact p, zmod_isPPowerTorsion p, ?_, ?_⟩
  · intro hsurj
    rcases hsurj (1 : ZMod p) with ⟨_, h1⟩
    change (0 : ZMod p) = (1 : ZMod p) at h1
    have : Fact (1 < p) := ⟨by omega⟩
    have h01 : (0 : ZMod p) ≠ (1 : ZMod p) := zero_ne_one
    exact h01 h1
  · exact part2_locP_exact_torsion p (zeroPadicMod p) (zmodPadicMod p) (zmodPadicMod p)
      (zeroToPadicHom (zmodPadicMod p)) (idPadicHom (zmodPadicMod p))
      (zeroTo_zmod_inj p) (zeroTo_zmod_exact p) (zmod_isPPowerTorsion p)

private lemma zmod_pow_zero_eq {p : ℕ} (x y : ZMod (p ^ 0)) : x = y := by
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim x y

private lemma padicInt_cast_le {p : ℕ} (a : PadicInt p) :
    ∀ {t s : ℕ} (h : t ≤ s),
      ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ t)) (a.1 s) = a.1 t := by
  intro t s
  induction s with
  | zero =>
    intro h
    have ht : t = 0 := Nat.eq_zero_of_le_zero h
    subst ht
    exact zmod_pow_zero_eq _ _
  | succ s ih =>
    intro h
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hts : t ≤ s := Nat.lt_succ_iff.mp hlt
      have hcomp :
          (ZMod.castHom (Nat.pow_dvd_pow p hts) (ZMod (p ^ t))).comp (zmodProj p s) =
          ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ t)) := by
        unfold zmodProj
        rw [ZMod.castHom_comp]
      rw [← hcomp, RingHom.comp_apply, a.2 s, ih hts]

private lemma padicInt_dvd_val_of_zero {p : ℕ} (hp : p ≠ 0) (a : PadicInt p) {t s : ℕ}
    (hts : t ≤ s) (ht : a.1 t = 0) : p ^ t ∣ (a.1 s).val := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp⟩
  have hcast : ((a.1 s).val : ZMod (p ^ t)) = 0 := by
    have h1 := padicInt_cast_le a hts
    rw [ht] at h1
    rw [← h1]
    have h2 : ZMod.castHom (Nat.pow_dvd_pow p hts) (ZMod (p ^ t)) (((a.1 s).val : ℕ) : ZMod (p ^ s)) =
        ((a.1 s).val : ZMod (p ^ t)) := map_natCast _ _
    rw [← h2, ZMod.natCast_zmod_val]
  exact (ZMod.natCast_eq_zero_iff (a.1 s).val (p ^ t)).1 hcast

private lemma padicInt_not_dvd_val_of_ne_zero {p : ℕ} (hp : p ≠ 0) (a : PadicInt p) {t s : ℕ}
    (hts : t ≤ s) (ht : a.1 t ≠ 0) : ¬ p ^ t ∣ (a.1 s).val := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp⟩
  intro hdvd
  apply ht
  have hcast : ((a.1 s).val : ZMod (p ^ t)) = 0 :=
    (ZMod.natCast_eq_zero_iff (a.1 s).val (p ^ t)).2 hdvd
  have h1 := padicInt_cast_le a hts
  rw [← h1]
  have h2 : ZMod.castHom (Nat.pow_dvd_pow p hts) (ZMod (p ^ t)) (((a.1 s).val : ℕ) : ZMod (p ^ s)) =
      ((a.1 s).val : ZMod (p ^ t)) := map_natCast _ _
  rw [← hcast, ← h2, ZMod.natCast_zmod_val]

private lemma padicInt_no_zero_divisors {p : ℕ} (hp : Nat.Prime p) (a b : PadicInt p)
    (hab : a * b = 0) : a = 0 ∨ b = 0 := by
  classical
  by_contra h
  push Not at h
  rcases h with ⟨ha, hb⟩
  have ha_ex : ∃ s : ℕ, a.1 s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha (Subtype.ext (funext hall))
  have hb_ex : ∃ s : ℕ, b.1 s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hb (Subtype.ext (funext hall))
  let s₁ := Nat.find ha_ex
  let s₂ := Nat.find hb_ex
  have hs₁_ne : a.1 s₁ ≠ 0 := Nat.find_spec ha_ex
  have hs₂_ne : b.1 s₂ ≠ 0 := Nat.find_spec hb_ex
  have hs₁_pos : 1 ≤ s₁ := by
    by_contra h0
    have h0' : s₁ = 0 := by omega
    rw [h0'] at hs₁_ne
    exact hs₁_ne (zmod_pow_zero_eq _ _)
  have hs₂_pos : 1 ≤ s₂ := by
    by_contra h0
    have h0' : s₂ = 0 := by omega
    rw [h0'] at hs₂_ne
    exact hs₂_ne (zmod_pow_zero_eq _ _)
  have hs₁_prev : a.1 (s₁ - 1) = 0 := by
    by_contra hne
    exact Nat.find_min ha_ex (by omega) hne
  have hs₂_prev : b.1 (s₂ - 1) = 0 := by
    by_contra hne
    exact Nat.find_min hb_ex (by omega) hne
  let s := s₁ + s₂
  have hdvd_a : p ^ (s₁ - 1) ∣ (a.1 s).val :=
    padicInt_dvd_val_of_zero hp.ne_zero a (by omega) hs₁_prev
  have hndvd_a : ¬ p ^ s₁ ∣ (a.1 s).val :=
    padicInt_not_dvd_val_of_ne_zero hp.ne_zero a (by omega) hs₁_ne
  have hdvd_b : p ^ (s₂ - 1) ∣ (b.1 s).val :=
    padicInt_dvd_val_of_zero hp.ne_zero b (by omega) hs₂_prev
  have hndvd_b : ¬ p ^ s₂ ∣ (b.1 s).val :=
    padicInt_not_dvd_val_of_ne_zero hp.ne_zero b (by omega) hs₂_ne
  rcases hdvd_a with ⟨qa, hqa⟩
  rcases hdvd_b with ⟨qb, hqb⟩
  have hndvd_qa : ¬ p ∣ qa := by
    rintro ⟨r, rfl⟩
    apply hndvd_a
    refine ⟨r, ?_⟩
    have hpow : p ^ s₁ = p ^ (s₁ - 1) * p := by
      conv_lhs => rw [show s₁ = (s₁ - 1) + 1 by omega, pow_succ]
    rw [hqa, hpow, mul_assoc]
  have hndvd_qb : ¬ p ∣ qb := by
    rintro ⟨r, rfl⟩
    apply hndvd_b
    refine ⟨r, ?_⟩
    have hpow : p ^ s₂ = p ^ (s₂ - 1) * p := by
      conv_lhs => rw [show s₂ = (s₂ - 1) + 1 by omega, pow_succ]
    rw [hqb, hpow, mul_assoc]
  have hndvd_qab : ¬ p ∣ qa * qb := by
    intro hd
    rcases hp.dvd_mul.1 hd with h1 | h2
    · exact hndvd_qa h1
    · exact hndvd_qb h2
  have hab_s : a.1 s * b.1 s = 0 := congrFun (congrArg Subtype.val hab) s
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have hcast_ab : (((a.1 s).val * (b.1 s).val : ℕ) : ZMod (p ^ s)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hab_s]
  have hdvd_ab : p ^ s ∣ (a.1 s).val * (b.1 s).val :=
    (ZMod.natCast_eq_zero_iff ((a.1 s).val * (b.1 s).val) (p ^ s)).1 hcast_ab
  have hpow_split : p ^ s = p ^ (s₁ - 1 + (s₂ - 1)) * (p * p) := by
    have hs_eq : s = (s₁ - 1 + (s₂ - 1)) + 2 := by omega
    rw [hs_eq, pow_add, pow_two]
  have hprod_eq : (a.1 s).val * (b.1 s).val = p ^ (s₁ - 1 + (s₂ - 1)) * (qa * qb) := by
    rw [hqa, hqb, pow_add, mul_assoc, mul_left_comm qa (p ^ (s₂ - 1)) qb, ← mul_assoc]
  rw [hprod_eq] at hdvd_ab
  rw [hpow_split] at hdvd_ab
  have hpos_pow : 0 < p ^ (s₁ - 1 + (s₂ - 1)) := Nat.pow_pos hp.pos
  have hdvd_pp : p * p ∣ qa * qb :=
    (Nat.mul_dvd_mul_iff_left hpos_pow).1 hdvd_ab
  exact hndvd_qab (dvd_trans (dvd_mul_right p p) hdvd_pp)

private lemma pPow_ne_zero {p : ℕ} (hp : Nat.Prime p) (i : ℕ) : pPow p i ≠ 0 := by
  intro h
  have hs : ((p ^ i : ℕ) : ZMod (p ^ (i + 1))) = 0 :=
    congrFun (congrArg Subtype.val h) (i + 1)
  have hdvd : p ^ (i + 1) ∣ p ^ i :=
    (ZMod.natCast_eq_zero_iff (p ^ i) (p ^ (i + 1))).1 hs
  have hle : p ^ (i + 1) ≤ p ^ i := Nat.le_of_dvd (Nat.pow_pos hp.pos) hdvd
  have hlt : p ^ i < p ^ (i + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (Nat.pow_pos hp.pos) hp.one_lt
  omega

private lemma sum_elim_list {D : Type*} [CommRing D] (α : D) (f : ℕ → D) (i₀ i j : ℕ) :
    ∀ (L : List ((ℕ → D) × (ℕ → D))),
      ((L.map fun xy => (fun k => α * xy.1 k - f k * xy.1 i₀, xy.2)).map
        fun xy => xy.1 i * xy.2 j).sum =
      α * (L.map fun xy => xy.1 i * xy.2 j).sum -
      f i * (L.map fun xy => xy.1 i₀ * xy.2 j).sum := by
  intro L
  induction L with
  | nil => simp
  | cons xy tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [sub_mul, mul_assoc, mul_assoc, mul_add, mul_add, add_sub_add_comm]

private lemma elim_cancel_eq {D : Type*} [CommRing D] (a b c d e : D) :
    a * d - b * e = a * (b * c + d) - b * (a * c + e) := by
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_comm a b, add_sub_add_left_eq_sub]

private lemma no_low_rank_diag_aux {D : Type*} [CommRing D]
    (hdom : ∀ x y : D, x * y = 0 → x = 0 ∨ y = 0) :
    ∀ (n : ℕ) (L : List ((ℕ → D) × (ℕ → D))) (S : List ℕ) (c : ℕ → D),
      L.length = n →
      S.Nodup →
      n < S.length →
      (∀ i ∈ S, c i ≠ 0) →
      (∀ i ∈ S, ∀ j ∈ S, (L.map fun uv => uv.1 i * uv.2 j).sum = if i = j then c i else 0) →
      False := by
  classical
  intro n
  induction n with
  | zero =>
    intro L S c hL _ hlen hc hsum
    cases L with
    | nil =>
      cases S with
      | nil => simp at hlen
      | cons i₀ rest =>
        have h0 := hsum i₀ (List.mem_cons_self) i₀ (List.mem_cons_self)
        simp only [List.map_nil, List.sum_nil, if_true] at h0
        exact hc i₀ List.mem_cons_self h0.symm
    | cons _ _ => simp at hL
  | succ n ih =>
    intro L S c hL hnd hlen hc hsum
    cases L with
    | nil => simp at hL
    | cons uv rest =>
      have hrest_len : rest.length = n := by
        simp only [List.length_cons] at hL
        omega
      by_cases hall : ∀ i ∈ S, uv.1 i = 0
      · apply ih rest S c hrest_len hnd (by omega) hc
        intro i hi j hj
        have h1 := hsum i hi j hj
        simp only [List.map_cons, List.sum_cons, hall i hi, zero_mul, zero_add] at h1
        exact h1
      · push Not at hall
        rcases hall with ⟨i₀, hi₀, hui₀⟩
        let S' : List ℕ := S.erase i₀
        have hnd' : S'.Nodup := hnd.erase i₀
        have hlen' : n < S'.length := by
          have herase : S'.length = S.length - 1 := List.length_erase_of_mem hi₀
          omega
        have hmem' : ∀ i ∈ S', i ∈ S ∧ i ≠ i₀ := by
          intro i hi
          refine ⟨List.mem_of_mem_erase hi, ?_⟩
          intro heq
          subst heq
          exact hnd.not_mem_erase hi
        let rest' : List ((ℕ → D) × (ℕ → D)) :=
          rest.map fun xy => (fun k => uv.1 i₀ * xy.1 k - uv.1 k * xy.1 i₀, xy.2)
        have hrest'_len : rest'.length = n := by
          simp [rest', hrest_len]
        let c' : ℕ → D := fun i => uv.1 i₀ * c i
        have hc' : ∀ i ∈ S', c' i ≠ 0 := by
          intro i hi h0
          rcases hdom (uv.1 i₀) (c i) h0 with h1 | h2
          · exact hui₀ h1
          · exact hc i (hmem' i hi).1 h2
        have hsum' : ∀ i ∈ S', ∀ j ∈ S',
            (rest'.map fun xy => xy.1 i * xy.2 j).sum = if i = j then c' i else 0 := by
          intro i hi j hj
          have hiS := (hmem' i hi).1
          have hjS := (hmem' j hj).1
          have hji₀ : i₀ ≠ j := Ne.symm (hmem' j hj).2
          have hij := hsum i hiS j hjS
          have hi₀j := hsum i₀ hi₀ j hjS
          simp only [List.map_cons, List.sum_cons, if_neg hji₀] at hij hi₀j
          have hcomb := sum_elim_list (uv.1 i₀) uv.1 i₀ i j rest
          rw [hcomb, elim_cancel_eq (uv.1 i₀) (uv.1 i) (uv.2 j) _ _, hij, hi₀j, mul_zero, sub_zero]
          by_cases h : i = j
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h, mul_zero]
        exact ih rest' S' c' hrest'_len hnd' hlen' hc' hsum'

private def infFreeToPadic (p : ℕ) (u : InfFreeLim p) (i : ℕ) : PadicInt p :=
  ⟨fun s => (u.1 s).1 i, fun s => u.2 s i⟩

private lemma evalTensorList_eq_padic_sum (p : ℕ) (i j s : ℕ) :
    ∀ (L : List (InfFreeLim p × InfFreeLim p)),
      (((L.map (fun uv : InfFreeLim p × InfFreeLim p =>
          (infFreeToPadic p uv.1, infFreeToPadic p uv.2))).map
        (fun xy : (ℕ → PadicInt p) × (ℕ → PadicInt p) => xy.1 i * xy.2 j)).sum).1 s =
      ((evalTensorList p L).1 s).1 i j := by
  intro L
  induction L with
  | nil => rfl
  | cons uv rest ih =>
    change (infFreeToPadic p uv.1 i * infFreeToPadic p uv.2 j).1 s +
      (((rest.map (fun xy : InfFreeLim p × InfFreeLim p =>
          (infFreeToPadic p xy.1, infFreeToPadic p xy.2))).map
        (fun xy : (ℕ → PadicInt p) × (ℕ → PadicInt p) => xy.1 i * xy.2 j)).sum).1 s =
      (uv.1.1 s).1 i * (uv.2.1 s).1 j + ((evalTensorList p rest).1 s).1 i j
    rw [ih]
    rfl

private lemma part4_inf_rank_counterexample (p : ℕ) (hp : Nat.Prime p) :
    ¬ ∃ L : List (InfFreeLim p × InfFreeLim p), evalTensorList p L = diagElem p := by
  rintro ⟨L, hL⟩
  let L' : List ((ℕ → PadicInt p) × (ℕ → PadicInt p)) :=
    L.map fun uv => (infFreeToPadic p uv.1, infFreeToPadic p uv.2)
  let S : List ℕ := List.range (L.length + 1)
  have hnd : S.Nodup := List.nodup_range
  have hlen : L'.length < S.length := by
    simp [L', S]
  have hc : ∀ i ∈ S, pPow p i ≠ 0 := fun i _ => pPow_ne_zero hp i
  have hsum : ∀ i ∈ S, ∀ j ∈ S,
      (L'.map fun uv => uv.1 i * uv.2 j).sum = if i = j then pPow p i else 0 := by
    intro i _ j _
    apply Subtype.ext
    funext s
    have hLs : ((evalTensorList p L).1 s).1 i j = ((diagElem p).1 s).1 i j :=
      congrFun (congrFun (congrArg Subtype.val (congrFun (congrArg Subtype.val hL) s)) i) j
    rw [evalTensorList_eq_padic_sum p i j s L, hLs]
    change (if i = j ∧ i < s then ((p ^ i : ℕ) : ZMod (p ^ s)) else 0) =
      (if i = j then pPow p i else 0).1 s
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      by_cases his : i < s
      · rw [if_pos ⟨rfl, his⟩]
        rfl
      · rw [if_neg (fun h => his h.2)]
        change (0 : ZMod (p ^ s)) = ((p ^ i : ℕ) : ZMod (p ^ s))
        symm
        exact (ZMod.natCast_eq_zero_iff (p ^ i) (p ^ s)).2 (Nat.pow_dvd_pow p (by omega))
    · rw [if_neg (fun h => hij h.1), if_neg hij]
      rfl
  exact no_low_rank_diag_aux (padicInt_no_zero_divisors hp) L'.length L' S (pPow p) rfl hnd hlen hc hsum

private theorem main_proved : type_of% @OMA.S_mo_478885.main :=
  ⟨part1_kunnethLim, part2_locP_exact_torsion, part3_torsion_counterexample,
   part4_inf_rank_counterexample⟩

end OMA.P_mo_478885

theorem OMA.solution : type_of% @OMA.S_mo_478885.main := OMA.P_mo_478885.main_proved
