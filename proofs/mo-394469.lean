import OMAStatements.S_mo_394469
import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq

namespace OMA.S_mo_394469.Proof

private lemma phiEval_one (d : ℕ) : phiEval d 1 = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [phiEval, ih]

private lemma prodPhiEval_one (ds : List ℕ) : prodPhiEval ds 1 = listProd ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [prodPhiEval, listProd, phiEval_one, ih]

private lemma secNumEval_one (es : List ℕ) : secNumEval es 1 = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [secNumEval, ih]; ring

private lemma part1 : Part1 := by
  intro gOrd ds es Q R hQ hEq
  have h1 := hEq 1
  simp only [sub_self, zero_mul, add_zero, secNumEval_one, prodPhiEval_one] at h1
  exact_mod_cast mul_right_cancel₀ hQ h1

private lemma decomp_props (m : ℕ) :
    ∀ (ws ds : List ℕ), ValidPrimaryDegs m ws ds →
    ∀ a : List ℕ, a.length = ds.length →
      let p := decompTuple ds a
      TupleBounded ds p.2 ∧
      recombTuple ds p.1 p.2 = a ∧
      weightSum ws a % m = weightSum ws p.2 % m ∧
      ∀ q' r' : List ℕ, q'.length = ds.length → TupleBounded ds r' →
        recombTuple ds q' r' = a → q' = p.1 ∧ r' = p.2 := by
  intro ws
  induction ws with
  | nil =>
    intro ds hvalid a ha
    cases ds with
    | nil =>
      cases a with
      | nil =>
        refine ⟨trivial, rfl, rfl, ?_⟩
        intro q' r' hq' hr' _
        cases q' with
        | nil =>
          cases r' with
          | nil => exact ⟨rfl, rfl⟩
          | cons => exact False.elim hr'
        | cons => simp at hq'
      | cons => simp at ha
    | cons => exact False.elim hvalid
  | cons w ws ih =>
    intro ds hvalid a ha
    cases ds with
    | nil => exact False.elim hvalid
    | cons d ds =>
      rcases hvalid with ⟨hd, hmdw, hvalid'⟩
      cases a with
      | nil => simp at ha
      | cons x xs =>
        simp only [List.length_cons, Nat.succ.injEq] at ha
        rcases ih ds hvalid' xs ha with ⟨hb_tl, hrec_tl, hmod_tl, huniq_tl⟩
        simp only [decompTuple]
        refine ⟨⟨Nat.mod_lt x hd, hb_tl⟩, ?_, ?_, ?_⟩
        · simp only [recombTuple, Nat.div_add_mod' x d, hrec_tl]
        · simp only [weightSum]
          have hx : w * x = (x / d) * (d * w) + w * (x % d) := by
            have h1 : x = (x / d) * d + x % d := (Nat.div_add_mod' x d).symm
            conv_lhs => rw [h1]
            ring
          rw [hx, add_assoc]
          have hzero : ((x / d) * (d * w)) % m = 0 :=
            Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hmdw (x / d))
          rw [Nat.add_mod, hzero, zero_add, Nat.mod_mod]
          rw [Nat.add_mod, hmod_tl, ← Nat.add_mod]
        · intro q' r' hq' hr' hrec'
          cases q' with
          | nil => simp at hq'
          | cons q₀ qs' =>
            cases r' with
            | nil => exact False.elim hr'
            | cons r₀ rs' =>
              rcases hr' with ⟨hr₀, hrs'⟩
              simp only [List.length_cons, Nat.succ.injEq] at hq'
              simp only [recombTuple, List.cons.injEq] at hrec'
              rcases hrec' with ⟨h₀, hrec_tl'⟩
              have hq₀ : q₀ = x / d := by
                rw [← h₀, mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hr₀, add_zero]
              have hr₀' : r₀ = x % d := by
                rw [← h₀, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀]
              have htl := huniq_tl qs' rs' hq' hrs' hrec_tl'
              exact ⟨congrArg₂ List.cons hq₀ htl.1, congrArg₂ List.cons hr₀' htl.2⟩

private lemma listGcd_dvd_left (m : ℕ) (ws : List ℕ) : listGcd m ws ∣ m := by
  induction ws with
  | nil => exact dvd_refl m
  | cons w ws ih => exact dvd_trans (Nat.gcd_dvd_right w (listGcd m ws)) ih

private lemma listGcd_dvd_mem (m : ℕ) (ws : List ℕ) {w : ℕ} (hw : w ∈ ws) : listGcd m ws ∣ w := by
  induction ws with
  | nil => simp at hw
  | cons w' ws ih =>
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact Nat.gcd_dvd_left w (listGcd m ws)
    · exact dvd_trans (Nat.gcd_dvd_right w' (listGcd m ws)) (ih hw)

private lemma listGcd_pos {m : ℕ} (hm : 0 < m) (ws : List ℕ) : 0 < listGcd m ws :=
  Nat.pos_of_dvd_of_pos (listGcd_dvd_left m ws) hm

private lemma all_dvd_iff_dvd_listGcd (m r : ℕ) (ws : List ℕ) :
    (∀ w ∈ ws, m ∣ r * w) ↔ m ∣ r * listGcd m ws := by
  constructor
  · intro h
    induction ws with
    | nil => exact dvd_mul_left m r
    | cons w ws ih =>
      have hw : m ∣ r * w := h w (by simp)
      have hws : m ∣ r * listGcd m ws := ih (fun w' hw' => h w' (by simp [hw']))
      have hgcd := Nat.dvd_gcd hw hws
      rwa [Nat.gcd_mul_left] at hgcd
  · intro h w hw
    exact dvd_trans h (Nat.mul_dvd_mul_left r (listGcd_dvd_mem m ws hw))

private lemma filter_range_dvd_length (k g : ℕ) (hk : 0 < k) :
    ((List.range (k * g)).filter (fun r => decide (k ∣ r))).length = g := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.mul_succ, List.range_add, List.filter_append, List.length_append, ih]
    have hmap : ((List.range k).map (k * g + ·)).filter (fun r => decide (k ∣ r)) =
        ((List.range k).filter (fun j => decide (j = 0))).map (k * g + ·) := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro j hj
      simp only [List.mem_range] at hj
      simp only [Function.comp_apply, decide_eq_decide]
      constructor
      · intro hdiv
        rw [Nat.dvd_add_right (dvd_mul_right k g)] at hdiv
        exact Nat.eq_zero_of_dvd_of_lt hdiv hj
      · rintro rfl
        exact dvd_mul_right k g
    rw [hmap, List.length_map]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [List.range_succ_eq_map, List.filter_cons]
    simp

private lemma kernelCount_eq_listGcd {m : ℕ} (hm : 0 < m) (ws : List ℕ) :
    kernelCount m ws = listGcd m ws := by
  unfold kernelCount
  set g := listGcd m ws
  have hg_dvd : g ∣ m := listGcd_dvd_left m ws
  have hg_pos : 0 < g := listGcd_pos hm ws
  set k := m / g
  have hmk : k * g = m := Nat.div_mul_cancel hg_dvd
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hm hg_dvd) hg_pos
  have hfilt : (List.range m).filter (fun r => ws.all (fun w => decide (r * w % m = 0))) =
      (List.range (k * g)).filter (fun r => decide (k ∣ r)) := by
    rw [hmk]
    apply List.filter_congr
    intro r _
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero.symm]
    rw [all_dvd_iff_dvd_listGcd]
    show (m ∣ r * g) ↔ (k ∣ r)
    conv_lhs => rw [← hmk]
    exact Nat.mul_dvd_mul_iff_right hg_pos
  rw [hfilt, filter_range_dvd_length k g hk_pos]

private lemma part2 : Part2 := by
  intro m ws ds hm hvalid
  refine ⟨?_, kernelCount_eq_listGcd hm ws⟩
  intro a ha
  rcases decomp_props m ws ds hvalid a ha with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, ?_, h4⟩
  rw [h3]

private def countMod (m : ℕ) (ws ds : List ℕ) (c : ℕ) : ℕ :=
  ((allTuples ds).filter (fun rs => decide (weightSum ws rs % m = c % m))).length

private lemma length_filter_flatMap_map {α β γ : Type*} (L : List α) (M : List β)
    (f : α → β → γ) (p : γ → Bool) :
    ((L.flatMap (fun x => M.map (f x))).filter p).length =
      (L.map (fun x => (M.filter (fun y => p (f x y))).length)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
      List.sum_cons, ih]
    congr 1
    rw [List.filter_map, List.length_map]
    rfl

private lemma mod_add_iff_sub_mod {m a x c : ℕ} (hm : 0 < m) :
    (a + x) % m = c % m ↔ x % m = (c % m + m - a % m) % m := by
  let b := c % m + m - a % m
  have ha := Nat.mod_lt a hm
  have hb : a % m + b = c % m + m := by
    dsimp [b]
    omega
  have hc : a + b ≡ c [MOD m] := by
    calc
      a + b ≡ a % m + b [MOD m] := (Nat.mod_modEq a m).symm.add_right b
      _ = c % m + m := hb
      _ ≡ c [MOD m] := (Nat.modEq_add_modulus_iff.mpr (Nat.mod_modEq c m).symm).symm
  change (a + x ≡ c [MOD m]) ↔ (x ≡ b [MOD m])
  exact ⟨fun h => Nat.ModEq.add_left_cancel' a (h.trans hc.symm),
    fun h => (h.add_left a).trans hc⟩

private lemma dvd_sub_mod_iff {m g a c : ℕ} (hm : 0 < m) (hg : g ∣ m) :
    g ∣ (c % m + m - a % m) % m ↔ a % g = c % g := by
  let b := c % m + m - a % m
  have ha := Nat.mod_lt a hm
  have hb : b + a % m = c % m + m := by
    dsimp [b]
    omega
  have ha' : a % m ≡ a [MOD g] := Nat.mod_mod_of_dvd a hg
  have hc' : c % m ≡ c [MOD g] := Nat.mod_mod_of_dvd c hg
  have hbg : b + a ≡ c [MOD g] := by
    calc
      b + a ≡ b + a % m [MOD g] := ha'.symm.add_left b
      _ = c % m + m := hb
      _ ≡ c % m + 0 [MOD g] := (Nat.modEq_zero_iff_dvd.mpr hg).add_left _
      _ ≡ c [MOD g] := by simpa using hc'
  change g ∣ b % m ↔ _
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hg]
  change (b ≡ 0 [MOD g]) ↔ (a ≡ c [MOD g])
  constructor
  · intro h
    simpa using (h.add_right a).symm.trans hbg
  · intro h
    apply Nat.ModEq.add_right_cancel' a
    simpa using hbg.trans h.symm

private lemma filter_nodup_unique {α : Type*} (L : List α) (hL : L.Nodup) (p : α → Bool)
    (j₀ : α) (hj₀ : j₀ ∈ L) (hp : ∀ x ∈ L, p x = true ↔ x = j₀) :
    (L.filter p).length = 1 := by
  have hperm : (L.filter p).Perm [j₀] := by
    apply (List.perm_ext_iff_of_nodup (hL.filter p) (by simp)).mpr
    intro x
    simp only [List.mem_filter, List.mem_singleton]
    constructor
    · exact fun ⟨hx, hpx⟩ => (hp x hx).mp hpx
    · intro hx
      subst x
      exact ⟨hj₀, (hp j₀ hj₀).mpr rfl⟩
  exact hperm.length_eq

private lemma dvd_sub_of_mod_eq {q w₀ u v : ℕ} (hvu : v ≤ u)
    (hmod : (w₀ * u) % q = (w₀ * v) % q) : q ∣ w₀ * (u - v) := by
  rw [Nat.mul_sub_left_distrib]
  exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left w₀ hvu)).mp hmod.symm

private lemma filter_range_coprime_mul (q w₀ c₀ : ℕ) (hq : 0 < q) (hcop : Nat.Coprime w₀ q) :
    ((List.range q).filter (fun j => decide ((w₀ * j) % q = c₀ % q))).length = 1 := by
  let f : Fin q → Fin q := fun j => ⟨(w₀ * j.1) % q, Nat.mod_lt _ hq⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hmod : (w₀ * i.1) % q = (w₀ * j.1) % q := congrArg Fin.val hij
    rcases le_total j.1 i.1 with hji | hij'
    · have hq_dvd := hcop.symm.dvd_of_dvd_mul_left (dvd_sub_of_mod_eq hji hmod)
      have hzero : i.1 - j.1 = 0 := Nat.eq_zero_of_dvd_of_lt hq_dvd (by omega)
      exact Fin.ext (by omega)
    · have hq_dvd := hcop.symm.dvd_of_dvd_mul_left (dvd_sub_of_mod_eq hij' hmod.symm)
      have hzero : j.1 - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt hq_dvd (by omega)
      exact Fin.ext (by omega)
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  obtain ⟨j₀, hj₀⟩ := hbij.2 ⟨c₀ % q, Nat.mod_lt _ hq⟩
  apply filter_nodup_unique (List.range q) List.nodup_range _ j₀.1 (List.mem_range.mpr j₀.2)
  intro x hx
  rw [List.mem_range] at hx
  rw [decide_eq_true_eq]
  constructor
  · intro hmod
    have hfx : f ⟨x, hx⟩ = f j₀ := by
      apply Fin.ext
      simp only [f]
      rw [hmod]
      exact (congrArg Fin.val hj₀).symm
    exact congrArg Fin.val (hinj hfx)
  · rintro rfl
    exact congrArg Fin.val hj₀

private lemma filter_range_coprime_mul_k (q w₀ c₀ k : ℕ) (hq : 0 < q) (hcop : Nat.Coprime w₀ q) :
    ((List.range (q * k)).filter (fun r => decide ((w₀ * r) % q = c₀ % q))).length = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, List.range_add, List.filter_append, List.length_append, ih]
    have hmap : ((List.range q).map (q * k + ·)).filter (fun r => decide ((w₀ * r) % q = c₀ % q)) =
        ((List.range q).filter (fun j => decide ((w₀ * j) % q = c₀ % q))).map (q * k + ·) := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro j _
      simp only [Function.comp_apply, decide_eq_decide]
      rw [mul_add, ← mul_assoc, mul_comm w₀ q, mul_assoc, Nat.mul_add_mod]
    rw [hmap, List.length_map, filter_range_coprime_mul q w₀ c₀ hq hcop]

private lemma countMod_uniform {m : ℕ} (hm : 0 < m) :
    ∀ (ws ds : List ℕ), ValidPrimaryDegs m ws ds →
      ∃ C : ℕ, ∀ c : ℕ, countMod m ws ds c = if listGcd m ws ∣ c then C else 0 := by
  intro ws
  induction ws with
  | nil =>
    intro ds hvalid
    cases ds with
    | nil =>
      refine ⟨1, fun c => ?_⟩
      unfold countMod allTuples weightSum listGcd
      simp only [Nat.zero_mod, List.filter_cons, List.filter_nil]
      by_cases h : 0 = c % m
      · have hdvd : m ∣ c := Nat.dvd_of_mod_eq_zero h.symm
        simp [← h, hdvd]
      · have hndvd : ¬ (m ∣ c) := fun hdvd => h (Nat.mod_eq_zero_of_dvd hdvd).symm
        simp [h, hndvd]
    | cons => exact False.elim hvalid
  | cons w ws ih =>
    intro ds hvalid
    cases ds with
    | nil => exact False.elim hvalid
    | cons d ds =>
      rcases hvalid with ⟨hd, hmdw, hvalid'⟩
      obtain ⟨C', hC'⟩ := ih ds hvalid'
      set g' := listGcd m ws
      set g := Nat.gcd w g'
      have hg'_dvd : g' ∣ m := listGcd_dvd_left m ws
      have hg'_pos : 0 < g' := listGcd_pos hm ws
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right w hg'_pos
      set q := g' / g
      set w₀ := w / g
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hg'_pos (Nat.gcd_dvd_right w g')) hg_pos
      have hqg : q * g = g' := Nat.div_mul_cancel (Nat.gcd_dvd_right w g')
      have hw₀g : w₀ * g = w := Nat.div_mul_cancel (Nat.gcd_dvd_left w g')
      have hcop : Nat.Coprime w₀ q := by
        unfold Nat.Coprime
        apply Nat.mul_right_cancel hg_pos
        rw [← Nat.gcd_mul_right, hw₀g, hqg, one_mul]
      have hqd : q ∣ d := by
        have hg'dw : g' ∣ d * w := dvd_trans hg'_dvd hmdw
        rw [← hqg, ← hw₀g, ← mul_assoc] at hg'dw
        exact hcop.symm.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_right hg_pos).mp hg'dw)
      refine ⟨(d / q) * C', fun c => ?_⟩
      have hcount : countMod m (w :: ws) (d :: ds) c =
          ((List.range d).filter (fun r => decide ((w * r) % g' = c % g'))).length * C' := by
        unfold countMod allTuples
        rw [length_filter_flatMap_map]
        have hsum_eq : (List.range d).map (fun r => ((allTuples ds).filter
              (fun rs' => decide (weightSum (w :: ws) (r :: rs') % m = c % m))).length) =
            (List.range d).map (fun r => if (w * r) % g' = c % g' then C' else 0) := by
          apply List.map_congr_left
          intro r _
          have hfilt : (allTuples ds).filter (fun rs' => decide (weightSum (w :: ws) (r :: rs') % m = c % m)) =
              (allTuples ds).filter (fun rs' =>
                decide (weightSum ws rs' % m = ((c % m + m - (w * r) % m) % m) % m)) := by
            apply List.filter_congr
            intro rs' _
            apply Bool.eq_iff_iff.mpr
            change (decide ((w * r + weightSum ws rs') % m = c % m) = true) ↔
              (decide (weightSum ws rs' % m = ((c % m + m - (w * r) % m) % m) % m) = true)
            simp only [decide_eq_true_eq, Nat.mod_mod]
            exact mod_add_iff_sub_mod hm
          have hcm : ((allTuples ds).filter (fun rs' =>
                decide (weightSum ws rs' % m = ((c % m + m - (w * r) % m) % m) % m))).length =
              countMod m ws ds ((c % m + m - (w * r) % m) % m) := rfl
          rw [hfilt, hcm, hC']
          simp only [dvd_sub_mod_iff hm hg'_dvd]
        rw [hsum_eq]
        clear hsum_eq
        induction List.range d with
        | nil => simp
        | cons x xs ih_l =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih_l]
          by_cases hx : (w * x) % g' = c % g'
          · simp [hx]; ring
          · simp [hx]
      rw [hcount]
      show ((List.range d).filter (fun r => decide ((w * r) % g' = c % g'))).length * C' =
        if g ∣ c then (d / q) * C' else 0
      by_cases hgc : g ∣ c
      · rw [if_pos hgc]
        congr 1
        obtain ⟨c₀, hc₀⟩ := hgc
        have hc₀' : c₀ * g = c := (mul_comm c₀ g).trans hc₀.symm
        have hdq : q * (d / q) = d := Nat.mul_div_cancel' hqd
        have hfilt : (List.range d).filter (fun r => decide ((w * r) % g' = c % g')) =
            (List.range (q * (d / q))).filter (fun r => decide ((w₀ * r) % q = c₀ % q)) := by
          rw [hdq]
          apply List.filter_congr
          intro r _
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          conv_lhs => rw [← hw₀g, ← hqg, ← hc₀', mul_assoc, mul_comm g r, ← mul_assoc,
            Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
          exact Nat.mul_left_inj (Nat.ne_of_gt hg_pos)
        rw [hfilt, filter_range_coprime_mul_k q w₀ c₀ (d / q) hq_pos hcop]
      · rw [if_neg hgc]
        have hnil : (List.range d).filter (fun r => decide ((w * r) % g' = c % g')) = [] := by
          rw [List.filter_eq_nil_iff]
          intro r _ hdec
          rw [decide_eq_true_eq] at hdec
          have hmod_g : ((w * r) % g') % g = (c % g') % g := congrArg (· % g) hdec
          rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right w g'),
            Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right w g')] at hmod_g
          have hzero : (w * r) % g = 0 :=
            Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left w g') r)
          rw [hzero] at hmod_g
          exact hgc (Nat.dvd_of_mod_eq_zero hmod_g.symm)
        simp [hnil]

private lemma allTuples_length (ds : List ℕ) : (allTuples ds).length = listProd ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold allTuples listProd
    rw [List.length_flatMap]
    have hmap : (List.range d).map (fun r => ((allTuples ds).map (fun rs => r :: rs)).length) =
        List.replicate d (listProd ds) := by
      apply List.ext_getElem
      · simp
      · intro i _ _
        simp [ih]
    rw [hmap, List.sum_replicate, smul_eq_mul]

private lemma sum_filter_eq_length {α : Type*} (L : List α) (f : α → ℕ) (m : ℕ)
    (hf : ∀ x ∈ L, f x < m) :
    ((List.range m).map (fun c => (L.filter (fun x => decide (f x = c))).length)).sum = L.length := by
  have indicator (a : ℕ) (M : List ℕ) :
      (M.map (fun c => if a = c then 1 else 0)).sum =
        (M.filter (fun c => decide (a = c))).length := by
    induction M with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true_eq, ih]
      by_cases h : a = c <;> simp [h, Nat.add_comm]
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : f x < m := hf x (by simp)
    have htail := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    have hsplit : (List.range m).map
        (fun c => ((x :: xs).filter (fun y => decide (f y = c))).length) =
        (List.range m).map (fun c => (if f x = c then 1 else 0) +
          (xs.filter (fun y => decide (f y = c))).length) := by
      apply List.map_congr_left
      intro c _
      by_cases h : f x = c <;> simp [h, Nat.add_comm]
    rw [hsplit, List.sum_map_add, htail, indicator]
    rw [filter_nodup_unique (List.range m) List.nodup_range _ (f x) (List.mem_range.mpr hx)
      (fun c _ => by simp [eq_comm])]
    simp [Nat.add_comm]

private lemma sum_map_ite_const (L : List ℕ) (p : ℕ → Bool) (C : ℕ) :
    (L.map (fun c => if p c = true then C else 0)).sum = (L.filter p).length * C := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    cases p a <;> simp [Nat.succ_mul]; omega

private lemma part3a : ∀ (m : ℕ) (ws ds : List ℕ), 0 < m → ValidPrimaryDegs m ws ds →
    (m / listGcd m ws) * secondaryCount m ws ds = listProd ds := by
  intro m ws ds hm hvalid
  obtain ⟨C, hC⟩ := countMod_uniform hm ws ds hvalid
  have hC_sec : secondaryCount m ws ds = C := by
    change countMod m ws ds 0 = C
    rw [hC 0, if_pos (dvd_zero _)]
  rw [hC_sec]
  have hsum1 : ((List.range m).map (fun c => countMod m ws ds c)).sum = listProd ds := by
    have hmap : (List.range m).map (fun c => countMod m ws ds c) =
        (List.range m).map (fun c => ((allTuples ds).filter (fun rs => decide (weightSum ws rs % m = c))).length) := by
      apply List.map_congr_left
      intro c hc
      rw [List.mem_range] at hc
      unfold countMod
      rw [Nat.mod_eq_of_lt hc]
    rw [hmap, sum_filter_eq_length (allTuples ds) (fun rs => weightSum ws rs % m) m
      (fun rs _ => Nat.mod_lt _ hm), allTuples_length]
  have hsum2 : ((List.range m).map (fun c => countMod m ws ds c)).sum = (m / listGcd m ws) * C := by
    have hmap : (List.range m).map (fun c => countMod m ws ds c) =
        (List.range m).map (fun c => if decide (listGcd m ws ∣ c) = true then C else 0) := by
      apply List.map_congr_left
      intro c _
      rw [hC c]
      simp
    rw [hmap, sum_map_ite_const]
    set g := listGcd m ws
    have hg_pos : 0 < g := listGcd_pos hm ws
    have hmk : g * (m / g) = m := Nat.mul_div_cancel' (listGcd_dvd_left m ws)
    conv_lhs => rw [← hmk]
    rw [filter_range_dvd_length g (m / g) hg_pos]
  rw [← hsum2, hsum1]

private lemma valid_minPrimaryDegs (m : ℕ) (ws : List ℕ) (hm : 0 < m) :
    ValidPrimaryDegs m ws (minPrimaryDegs m ws) := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    refine ⟨?_, ?_, ih⟩
    · exact Nat.div_pos (Nat.gcd_le_left w hm) (Nat.gcd_pos_of_pos_left w hm)
    · have hmul : (m / Nat.gcd m w) * Nat.gcd m w = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m w)
      obtain ⟨t, ht⟩ := Nat.gcd_dvd_right m w
      refine ⟨t, ?_⟩
      change (m / Nat.gcd m w) * w = m * t
      calc
        _ = (m / Nat.gcd m w) * (Nat.gcd m w * t) :=
          congrArg (fun x => (m / Nat.gcd m w) * x) ht
        _ = _ := by rw [← mul_assoc, hmul]

private lemma listProd_minPrimaryDegs_le (m : ℕ) (ws : List ℕ) :
    listProd (minPrimaryDegs m ws) ≤ m ^ ws.length := by
  induction ws with
  | nil => simp [minPrimaryDegs, listProd]
  | cons w ws ih =>
    simp only [minPrimaryDegs, List.map_cons, listProd, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (Nat.div_le_self m _) ih

private lemma listProd_minPrimaryDegs_eq (m : ℕ) (ws : List ℕ) (h : ∀ w ∈ ws, Nat.gcd m w = 1) :
    listProd (minPrimaryDegs m ws) = m ^ ws.length := by
  induction ws with
  | nil => simp [minPrimaryDegs, listProd]
  | cons w ws ih =>
    simp only [minPrimaryDegs, List.map_cons, listProd, List.length_cons, pow_succ']
    have hh := ih (fun w' hw' => h w' (by simp [hw']))
    unfold minPrimaryDegs at hh
    rw [h w (by simp), Nat.div_one, hh]

private lemma part3 : Part3 := by
  refine ⟨part3a, fun m ws hm => valid_minPrimaryDegs m ws hm, ?_⟩
  intro m ws hm hlen hgcd
  have heq := part3a m ws (minPrimaryDegs m ws) hm (valid_minPrimaryDegs m ws hm)
  rw [hgcd, Nat.div_one] at heq
  have hpow : m ^ ws.length = m * m ^ (ws.length - 1) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
    rw [hn, Nat.succ_sub_one, pow_succ']
  constructor
  · have hle : m * secondaryCount m ws (minPrimaryDegs m ws) ≤ m * m ^ (ws.length - 1) := by
      rw [heq, ← hpow]
      exact listProd_minPrimaryDegs_le m ws
    exact Nat.le_of_mul_le_mul_left hle hm
  · intro hcop
    have heq2 : m * secondaryCount m ws (minPrimaryDegs m ws) = m * m ^ (ws.length - 1) := by
      rw [heq, ← hpow]
      exact listProd_minPrimaryDegs_eq m ws hcop
    exact Nat.mul_left_cancel hm heq2

private lemma part4 : Part4 := by
  unfold Part4
  decide

end OMA.S_mo_394469.Proof

theorem OMA.solution : type_of% @OMA.S_mo_394469.main :=
  ⟨OMA.S_mo_394469.Proof.part1,
   OMA.S_mo_394469.Proof.part2,
   OMA.S_mo_394469.Proof.part3,
   OMA.S_mo_394469.Proof.part4⟩
