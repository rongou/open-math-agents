import OMAStatements.S_mo_508360

open OMA.S_mo_508360
open Order Set
open scoped Ordinal
namespace OMA.Mo508360

private abbrev O := OmegaOne
private def z : O := ⟨0, Ordinal.omega_pos 1⟩
private abbrev Lim (a : O) := IsSuccLimit a.val

private theorem z_le (a : O) : z ≤ a := bot_le (α := Ordinal)
private theorem z_lt {a : O} (h : Lim a) : z < a := h.bot_lt

private theorem nonlimit {a : O} (hn : ¬ Lim a) (ha : z < a) :
    ∃ b : O, b < a ∧ ∀ x : O, b < x → x ≤ a → ¬ Lim x := by
  have hp : ¬ IsSuccPrelimit a.val := fun h => hn ⟨not_isMin_iff.2 ⟨0, ha⟩, h⟩
  rw [isSuccPrelimit_iff_succ_lt] at hp
  push Not at hp
  obtain ⟨b, hb, hab⟩ := hp
  refine ⟨⟨b, hb.trans a.property⟩, hb, ?_⟩
  intro x hbx hxa hx
  exact (not_lt_of_ge ((show x.val ≤ a.val from hxa).trans hab)) (hx.isSuccPrelimit.succ_lt hbx)

private def next (x : O) : O :=
  ⟨succ x.val, (Cardinal.isSuccLimit_omega 1).isSuccPrelimit.succ_lt x.property⟩

private theorem lt_next (x : O) : x < next x :=
  lt_succ x.val

private theorem next_le {x y : O} (h : x < y) : next x ≤ y :=
  succ_le_of_lt (show x.val < y.val from h)

private theorem next_lt_lim {x y : O} (hy : Lim y) (h : x < y) : next x < y :=
  hy.isSuccPrelimit.succ_lt h

private abbrev square : Ordinal.{0} := Ordinal.omega0 * Ordinal.omega0

private theorem square_countable : square < Ordinal.omega 1 := by
  rw [Cardinal.lt_omega_iff_card_lt, Ordinal.card_mul, Ordinal.card_omega0,
    Cardinal.aleph0_mul_aleph0]
  exact Cardinal.aleph0_lt_aleph_one

private def squarePoint : O := ⟨square, square_countable⟩

private def squareRung (n : ℕ) : O :=
  ⟨Ordinal.omega0 * (↑(n + 1) : Ordinal),
    ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono
      (Ordinal.natCast_lt_omega0 (n + 1))).trans square_countable⟩

private theorem square_cofinal {d : O} (h : d < squarePoint) :
    ∃ n, d < squareRung n := by
  obtain ⟨c, hc, hdc⟩ :=
    (Ordinal.lt_mul_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0).1
      (show d.val < square from h)
  obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hc
  exact ⟨m, hdc.trans ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono
    (by exact_mod_cast Nat.lt_succ_self m))⟩

private theorem square_derived (A : LimitOrdinal) (hA : A.val.val = square) :
    IsLimitOfLimits A := by
  intro d hd
  have he : A.val = squarePoint := Subtype.ext hA
  obtain ⟨n, hn⟩ := square_cofinal (he ▸ hd)
  have hlo : Lim (squareRung n) := by
    change IsSuccLimit (Ordinal.omega0 * (↑(n + 1) : Ordinal))
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0
  refine ⟨⟨squareRung n, hlo⟩, hn, ?_⟩
  rw [he]
  exact (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono
    (Ordinal.natCast_lt_omega0 _)

private theorem limit_above {r : O} {C : Set O} (hC : IsClub C) :
    IsClub {x | x ∈ C ∧ Lim x ∧ r < x} := by
  classical
  have above (x : O) : ∃ y ∈ C, x < y := by
    obtain ⟨y, hy, hx⟩ := hC.isCofinal (next x)
    exact ⟨y, hy, (lt_next x).trans_le hx⟩
  choose f hf hlt using above
  constructor
  · intro s hs hne hdir a ha
    refine ⟨hC.dirSupClosed (fun x hx => (hs hx).1) hne hdir ha, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      refine ⟨not_isMin_iff.2 ⟨0, (z_le r).trans_lt ((hs hx).2.2.trans_le (ha.1 hx))⟩,
        isSuccPrelimit_iff_succ_lt.2 ?_⟩
      intro b hb
      let B : O := ⟨b, hb.trans a.property⟩
      have ex : ∃ y ∈ s, B < y := by
        by_contra! h
        exact (not_le_of_gt hb) (ha.2 h)
      obtain ⟨y, hy, hby⟩ := ex
      exact (next_lt_lim (hs hy).2.1 hby).trans_le (ha.1 hy)
    · obtain ⟨x, hx⟩ := hne
      exact (hs hx).2.2.trans_le (ha.1 hx)
  · intro x
    let u : ℕ → O := fun n => f^[n + 1] (max r x)
    have hu (n : ℕ) : u n < u (n + 1) := by
      change f^[n + 1] (max r x) < f^[n + 1 + 1] (max r x)
      simpa only [Function.iterate_succ_apply' f (n + 1)] using hlt (u n)
    have huC (n : ℕ) : u n ∈ C := by
      change f^[n + 1] (max r x) ∈ C
      rw [Function.iterate_succ_apply']
      apply hf
    let a : O := ⟨⨆ n, (u n).val, Ordinal.iSup_lt_omega_one (fun n => (u n).property)⟩
    have hua (n : ℕ) : u n ≤ a := Ordinal.le_iSup (fun n => (u n).val) n
    have hlub : IsLUB (range u) a := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact hua n
      · intro b hb
        exact Ordinal.iSup_le fun n => hb ⟨n, rfl⟩
    have hra : r < a := (le_max_left r x).trans_lt ((hlt _).trans_le (hua 0))
    refine ⟨a, ⟨hC.dirSupClosed (range_subset_iff.2 huC) ⟨u 0, ⟨0, rfl⟩⟩
      ?_ hlub, ?_, hra⟩, (le_max_right r x).trans ((hlt _).le.trans (hua 0))⟩
    · intro v hv w hw
      rcases le_total v w with h | h
      · exact ⟨w, hw, h, le_rfl⟩
      · exact ⟨v, hv, le_rfl, h⟩
    · refine ⟨not_isMin_iff.2 ⟨0, (z_le r).trans_lt hra⟩,
        isSuccPrelimit_iff_succ_lt.2 ?_⟩
      intro b hb
      have h : ∃ n, b < (u n).val := by
        by_contra! h
        exact (not_le_of_gt hb) (Ordinal.iSup_le h)
      obtain ⟨n, hn⟩ := h
      exact (succ_le_of_lt hn).trans_lt ((show (u n).val < (u (n + 1)).val from hu n).trans_le
        (hua (n + 1)))

private noncomputable def adjustedRung (L : LadderSystem) (A : LimitOrdinal) (n : ℕ) : O := by
  classical
  exact if A.val.val = square then squareRung n
  else if IsLimitOfLimits A then L.rung A n else next (L.rung A n)

private noncomputable def adjust (L : LadderSystem) : LadderSystem := by
  classical
  refine ⟨adjustedRung L, ?_, ?_, ?_⟩
  · intro A i j hij
    by_cases h : A.val.val = square
    · simpa only [adjustedRung, if_pos h] using
        (show squareRung i < squareRung j from
          (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono
            (by exact_mod_cast Nat.succ_lt_succ hij))
    · by_cases hA : IsLimitOfLimits A
      · simpa [adjustedRung, h, hA] using L.increasing A hij
      · simpa [adjustedRung, h, hA] using
          (lt_of_le_of_lt (next_le (L.increasing A hij)) (lt_next (L.rung A j)))
  · intro A n
    by_cases h : A.val.val = square
    · simp only [adjustedRung, if_pos h]
      change (squareRung n).val < A.val.val
      rw [h]
      exact (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono
        (Ordinal.natCast_lt_omega0 _)
    · by_cases hA : IsLimitOfLimits A
      · simpa [adjustedRung, h, hA] using L.below A n
      · simpa [adjustedRung, h, hA] using next_lt_lim A.property (L.below A n)
  · intro A d hd
    by_cases h : A.val.val = square
    · have he : A.val = squarePoint := Subtype.ext h
      simpa [adjustedRung, h] using square_cofinal (he ▸ hd)
    · obtain ⟨n, hn⟩ := L.cofinal A d hd
      by_cases hA : IsLimitOfLimits A
      · exact ⟨n, by simpa [adjustedRung, h, hA] using hn⟩
      · exact ⟨n, by simpa [adjustedRung, h, hA] using hn.trans (lt_next _)⟩

private theorem adjust_conventions (L : LadderSystem) :
    NyikosLadderConventions (adjust L) := by
  constructor
  · intro A n h
    change (adjustedRung L A n).val = _
    simp [adjustedRung, h, squareRung]
  · intro A n h
    have hn : A.val.val ≠ square := fun he => h (square_derived A he)
    exact ⟨(L.rung A n).val, by
      change (adjustedRung L A n).val = _
      simp [adjustedRung, h, hn, next]⟩

private theorem adjust_guesses (L : LadderSystem) (hL : GuessesClubs L) :
    GuessesClubs (adjust L) := by
  intro C hC
  obtain ⟨A, hA⟩ := hL _ (limit_above (r := squarePoint) hC)
  have hr (n : ℕ) : L.rung A n ∈ C ∧ Lim (L.rung A n) ∧ squarePoint < L.rung A n :=
    hA ⟨n, rfl⟩
  have hlim : IsLimitOfLimits A := by
    intro d hd
    obtain ⟨n, hn⟩ := L.cofinal A d hd
    exact ⟨⟨L.rung A n, (hr n).2.1⟩, hn, L.below A n⟩
  have hne : A.val.val ≠ square :=
    ne_of_gt ((hr 0).2.2.trans (L.below A 0) : squarePoint < A.val)
  refine ⟨A, ?_⟩
  rintro _ ⟨n, rfl⟩
  change adjustedRung L A n ∈ C
  simpa [adjustedRung, hne, hlim] using (hr n).1

private abbrev Chart := O → ℝ
private abbrev Family (a : O) := ∀ b : O, b < a → Chart

private def Agree (f g : Chart) (b : O) : Prop :=
  ∃ d : O, d < b ∧ ∀ x : O, d < x → x ≤ b → f x - g x = f b - g b

private def Jump (f g : Chart) (b w : O) : Prop :=
  f b - g b - (f w - g w) = 1

private def Lower (L : LadderSystem) (a : LimitOrdinal) (d : O) : Prop :=
  d = z ∨ d ∈ range (L.rung a)

private structure Valid (L : LadderSystem) (a : O) (f : Chart) (F : Family a) : Prop where
  agree : ∀ b (h : b < a), Lim b → Agree f (F b h) b
  jump : ∀ (ha : Lim a) b (h : b < a) (hb : Lim b) d,
    Lower L ⟨a, ha⟩ d → d < b →
    ∃ n, d < L.rung ⟨b, hb⟩ n ∧ Jump f (F b h) b (L.rung ⟨b, hb⟩ n)

private structure Segment (L : LadderSystem) (a : O) (F : Family a)
    (d t : O) (f : Chart) : Prop where
  agree : ∀ b (h : b < a), Lim b → d < b → b ≤ t →
    ∃ e : O, d ≤ e ∧ e < b ∧ ∀ x : O, e < x → x ≤ b →
      f x - F b h x = f b - F b h b
  jump : ∀ b (h : b < a) (hb : Lim b), d < b → b ≤ t →
    ∃ n, d < L.rung ⟨b, hb⟩ n ∧ Jump f (F b h) b (L.rung ⟨b, hb⟩ n)

private theorem segment (L : LadderSystem) (a : O) (F : Family a)
    (hf : ∀ t (h : t < a), Valid L t (F t h) (fun b hb => F b (hb.trans h)))
    (d t : O) (ht : t < a) : ∃ f, Segment L a F d t f := by
  classical
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    by_cases hdt : d < t
    · by_cases hl : Lim t
      · let T : LimitOrdinal := ⟨t, hl⟩
        obtain ⟨k, hk⟩ := L.cofinal T d hdt
        let u := L.rung T k
        let v := L.rung T (k + 1)
        have hdu : d < u := hk
        have huv : u < v := L.increasing T (Nat.lt_succ_self k)
        have hvt : v < t := L.below T (k + 1)
        have hut := huv.trans hvt
        obtain ⟨g, hg⟩ := ih u hut (hut.trans ht)
        let f : Chart := fun x => if x ≤ u then g x else
          F t ht x - (if x ≤ v then 1 else 0)
        refine ⟨f, ?_, ?_⟩
        · intro b hba hb hdb hbt
          by_cases hbu : b ≤ u
          · obtain ⟨e, hde, heb, he⟩ := hg.agree b hba hb hdb hbu
            exact ⟨e, hde, heb, fun x hex hxb => by
              simpa [f, hbu, hxb.trans hbu] using he x hex hxb⟩
          · have hub := lt_of_not_ge hbu
            obtain ⟨e, heb, he⟩ : Agree (F t ht) (F b hba) b := by
              rcases hbt.eq_or_lt with rfl | h
              · exact ⟨u, hut, fun x _ _ => by simp⟩
              · exact (hf t ht).agree b h hb
            let l := if b ≤ v then u else v
            have hlb : l < b := by
              by_cases hvb : b ≤ v
              · simpa [l, hvb] using hub
              · simpa [l, hvb] using lt_of_not_ge hvb
            have hul : u ≤ l := by
              by_cases hvb : b ≤ v <;> simp [l, hvb, huv.le]
            refine ⟨max l e, hdu.le.trans (hul.trans (le_max_left _ _)),
              max_lt hlb heb, ?_⟩
            intro x hmx hxb
            have hlx := lt_of_le_of_lt (le_max_left l e) hmx
            have hux := hul.trans_lt hlx
            have hxv : (x ≤ v) ↔ (b ≤ v) := by
              by_cases hvb : b ≤ v
              · exact iff_of_true (hxb.trans hvb) hvb
              · have hvx : v < x := by simpa [l, hvb] using hlx
                exact iff_of_false (not_le_of_gt hvx) hvb
            have heq := he x (lt_of_le_of_lt (le_max_right l e) hmx) hxb
            simp only [f, if_neg hbu, if_neg (not_le_of_gt hux), hxv]
            linarith
        · intro b hba hb hdb hbt
          by_cases hbu : b ≤ u
          · obtain ⟨n, hn, hj⟩ := hg.jump b hba hb hdb hbu
            exact ⟨n, hn, by
              simpa [Jump, f, hbu, (L.below ⟨b, hb⟩ n).le.trans hbu] using hj⟩
          · have hub := lt_of_not_ge hbu
            rcases hbt.eq_or_lt with rfl | hbt
            · refine ⟨k + 1, hdu.trans huv, ?_⟩
              change Jump f (F b hba) b v
              simp [Jump, f, hbu, not_le_of_gt hvt, not_le_of_gt huv]
            · by_cases hbv : b ≤ v
              · obtain ⟨n, hn, hj⟩ :=
                  (hf t ht).jump hl b hbt hb u (Or.inr ⟨k, rfl⟩) hub
                refine ⟨n, hdu.trans hn, ?_⟩
                have hwv := (L.below ⟨b, hb⟩ n).le.trans hbv
                simp only [Jump, f, hbu, hbv, if_true, not_le_of_gt hn, if_false, hwv]
                unfold Jump at hj
                linarith
              · obtain ⟨n, hn, hj⟩ :=
                  (hf t ht).jump hl b hbt hb v (Or.inr ⟨k + 1, rfl⟩) (lt_of_not_ge hbv)
                refine ⟨n, hdu.trans (huv.trans hn), ?_⟩
                simpa [Jump, f, hbu, hbv, not_le_of_gt (huv.trans hn), not_le_of_gt hn] using hj
      · obtain ⟨u, hut, hu⟩ := nonlimit hl ((z_le d).trans_lt hdt)
        obtain ⟨g, hg⟩ := ih u hut (hut.trans ht)
        exact ⟨g,
          fun b h hb hdb hbt => hg.agree b h hb hdb
            (le_of_not_gt fun h => hu b h hbt hb),
          fun b h hb hdb hbt => hg.jump b h hb hdb
            (le_of_not_gt fun h => hu b h hbt hb)⟩
    · exact ⟨fun _ => 0,
        fun b _ _ hdb hbt => (hdt (hdb.trans_le hbt)).elim,
        fun b _ _ hdb hbt => (hdt (hdb.trans_le hbt)).elim⟩

private def leftEnd (L : LadderSystem) (A : LimitOrdinal) : ℕ → O
  | 0 => z
  | n + 1 => L.rung A n

private theorem index_gap (L : LadderSystem) (A : LimitOrdinal) {x : O} (hx : x < A.val)
    {n : ℕ} (hl : leftEnd L A n < x) (hr : x ≤ L.rung A n) :
    Nat.find (show ∃ i, x ≤ L.rung A i from
      let ⟨i, hi⟩ := L.cofinal A x hx
      ⟨i, hi.le⟩) = n := by
  let ex : ∃ i, x ≤ L.rung A i := ⟨n, hr⟩
  change Nat.find ex = n
  apply le_antisymm (Nat.find_min' ex hr)
  by_contra! h
  cases n with
  | zero => omega
  | succ n =>
    have h' : Nat.find ex ≤ n := by omega
    exact (not_le_of_gt hl) ((Nat.find_spec ex).trans ((L.increasing A).monotone h'))


private theorem endpoint (L : LadderSystem) (A : LimitOrdinal) {b : O}
    (hb : z < b) (hba : b < A.val) :
    ∃ n, leftEnd L A n < b ∧ b ≤ L.rung A n := by
  classical
  have ex : ∃ n, b ≤ L.rung A n := by
    obtain ⟨n, hn⟩ := L.cofinal A b hba
    exact ⟨n, hn.le⟩
  let n := Nat.find ex
  refine ⟨n, ?_, Nat.find_spec ex⟩
  cases h : n with
  | zero => exact hb
  | succ k =>
    exact lt_of_not_ge (Nat.find_min ex (show k < n by omega))

private theorem extend (L : LadderSystem) (a : O) (F : Family a)
    (hf : ∀ t (h : t < a), Valid L t (F t h) (fun b hb => F b (hb.trans h))) :
    ∃ f, Valid L a f F := by
  classical
  by_cases ha : Lim a
  · let A : LimitOrdinal := ⟨a, ha⟩
    choose g hg using fun n => segment L a F hf (leftEnd L A n)
      (L.rung A n) (L.below A n)
    have ex : ∀ x : O, x < a → ∃ n, x ≤ L.rung A n := by
      intro x hx
      obtain ⟨n, hn⟩ := L.cofinal A x hx
      exact ⟨n, hn.le⟩
    let f : Chart := fun x => if h : x < a then g (Nat.find (ex x h)) x else 0
    have eqg {x : O} {n : ℕ} (hl : leftEnd L A n < x) (hr : x ≤ L.rung A n) :
        f x = g n x := by
      have hx : x < a := hr.trans_lt (L.below A n)
      simp only [f, dif_pos hx, index_gap L A hx hl hr]
    refine ⟨f, ?_, ?_⟩
    · intro b hba hb
      obtain ⟨n, hl, hr⟩ := endpoint L A (z_lt hb) hba
      obtain ⟨e, he, heb, hloc⟩ := (hg n).agree b hba hb hl hr
      exact ⟨e, heb, fun x hex hxb => by
        rw [eqg (he.trans_lt hex) (hxb.trans hr), eqg hl hr]
        exact hloc x hex hxb⟩
    · intro _ b hba hb d hd hdb
      obtain ⟨n, hl, hr⟩ := endpoint L A (z_lt hb) hba
      have hdl : d ≤ leftEnd L A n := by
        rcases hd with rfl | ⟨j, rfl⟩
        · exact z_le _
        · have hj : j < n := by
            by_contra! h
            exact (not_le_of_gt hdb) (hr.trans ((L.increasing A).monotone h))
          cases n with
          | zero => omega
          | succ n => exact (L.increasing A).monotone (by omega)
      obtain ⟨k, hk, hj⟩ := (hg n).jump b hba hb hl hr
      exact ⟨k, hdl.trans_lt hk, by
        unfold Jump at *
        rw [eqg hl hr, eqg hk ((L.below ⟨b, hb⟩ k).le.trans hr)]
        exact hj⟩
  · by_cases hz : z < a
    · obtain ⟨t, hta, hne⟩ := nonlimit ha hz
      obtain ⟨f, h⟩ := segment L a F hf z t hta
      refine ⟨f, ?_, fun h _ _ _ _ _ _ => (ha h).elim⟩
      intro b hba hb
      obtain ⟨e, _, he, hloc⟩ := h.agree b hba hb (z_lt hb)
        (le_of_not_gt fun h => hne b h hba.le hb)
      exact ⟨e, he, hloc⟩
    · exact ⟨fun _ => 0, fun b h _ => (hz ((z_le b).trans_lt h)).elim,
        fun h _ _ _ _ _ _ => (ha h).elim⟩

private noncomputable def charts (L : LadderSystem) : O → Chart := by
  classical
  exact wellFounded_lt.fix fun a F =>
    if h : ∀ t (ht : t < a), Valid L t (F t ht) (fun b hb => F b (hb.trans ht))
    then (extend L a F h).choose else fun _ => 0

private theorem charts_valid (L : LadderSystem) (a : O) :
    Valid L a (charts L a) (fun b _ => charts L b) := by
  classical
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    nth_rw 1 [charts, WellFounded.fix_eq]
    change Valid L a
      (if h : ∀ t (ht : t < a), Valid L t (charts L t) (fun b _ => charts L b)
       then (extend L a (fun b _ => charts L b) h).choose else fun _ => 0)
      (fun b _ => charts L b)
    rw [dif_pos ih]
    exact (extend L a (fun b _ => charts L b) ih).choose_spec

private abbrev Ray := LongRayWithZero
private abbrev fiber (p : Ray) : O := (ofLex p).1
private abbrev frac (p : Ray) : ℝ := (ofLex p).2.val
private abbrev point (b : O) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) : Ray :=
  toLex (b, ⟨r, hr, hr'⟩)

private local instance : OrderTopology Ray := ⟨rfl⟩

private theorem point_lt (p q : Ray) :
    p < q ↔ fiber p < fiber q ∨ fiber p = fiber q ∧ frac p < frac q :=
  Prod.Lex.toLex_lt_toLex

private theorem point_eq (p q : Ray) (h : fiber p = fiber q) (hr : frac p = frac q) :
    p = q := by
  apply ofLex.injective
  exact Prod.ext h (Subtype.ext hr)

private theorem fiber_mono {p q : Ray} (h : p ≤ q) : fiber p ≤ fiber q := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · rcases (point_lt p q).1 h with h | ⟨h, _⟩
    · exact h.le
    · exact h.le

private theorem fiber_lt_of_lt_ord {p : Ray} {b : O} (h : p < ordinalPoint b) :
    fiber p < b := by
  rcases (point_lt _ _).1 h with h | ⟨_, h⟩
  · exact h
  · exact False.elim ((not_lt_of_ge (ofLex p).2.property.1) h)

private noncomputable def step (b : O) (p : Ray) : ℝ :=
  if fiber p < b then 0 else if b < fiber p then 1 else frac p

private theorem step_continuous (b : O) : Continuous (step b) := by
  have hn (p : Ray) : 0 ≤ step b p := by
    unfold step
    split_ifs
    · rfl
    · exact zero_le_one
    · exact (ofLex p).2.property.1
  have hl (p : Ray) : step b p ≤ 1 := by
    unfold step
    split_ifs
    · exact zero_le_one
    · rfl
    · exact (ofLex p).2.property.2.le
  rw [OrderTopology.topology_eq_generate_intervals (α := ℝ)]
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨r, rfl | rfl⟩
  · by_cases hr : r < 0
    · have h : step b ⁻¹' Ioi r = univ := by
        ext p
        exact iff_of_true (hr.trans_le (hn p)) (mem_univ p)
      rw [h]; exact isOpen_univ
    · by_cases h1 : r < 1
      · have h : step b ⁻¹' Ioi r = Ioi (point b r (le_of_not_gt hr) h1) := by
          ext p
          simp only [mem_preimage, mem_Ioi, point_lt]
          change r < step b p ↔ b < fiber p ∨ b = fiber p ∧ r < frac p
          rcases lt_trichotomy (fiber p) b with hp | rfl' | hp
          · simp [step, hp, not_lt_of_ge hp.le, hp.ne', hr]
          · simp [step, rfl']
          · simp [step, hp, not_lt_of_ge hp.le, h1]
        rw [h]; exact isOpen_Ioi
      · have h : step b ⁻¹' Ioi r = ∅ := by
          ext p
          exact iff_of_false (not_lt_of_ge ((hl p).trans (le_of_not_gt h1))) (fun h => h)
        rw [h]; exact isOpen_empty
  · by_cases hr : 0 < r
    · rcases lt_trichotomy r 1 with h1 | h1 | h1
      · have h : step b ⁻¹' Iio r = Iio (point b r hr.le h1) := by
          ext p
          simp only [mem_preimage, mem_Iio, point_lt]
          change step b p < r ↔ fiber p < b ∨ fiber p = b ∧ frac p < r
          rcases lt_trichotomy (fiber p) b with hp | he | hp
          · simp [step, hp, hr]
          · simp [step, he]
          · simp [step, hp, not_lt_of_ge hp.le, hp.ne', not_lt_of_ge h1.le]
        rw [h]; exact isOpen_Iio
      · subst r
        have h : step b ⁻¹' Iio 1 = Iio (ordinalPoint (next b)) := by
          ext p
          simp only [mem_preimage, mem_Iio]
          constructor
          · intro hp
            have hh : fiber p ≤ b := by
              by_contra! h
              simp [step, h, not_lt_of_ge h.le] at hp
            exact (point_lt _ _).2 (Or.inl (hh.trans_lt (lt_next b)))
          · intro hp
            have hh : fiber p ≤ b := le_of_not_gt fun h =>
              (not_lt_of_ge (next_le h)) (fiber_lt_of_lt_ord hp)
            rcases hh.eq_or_lt with he | he
            · simpa [step, he] using (ofLex p).2.property.2
            · simp [step, he]
        rw [h]; exact isOpen_Iio
      · have h : step b ⁻¹' Iio r = univ := by
          ext p
          exact iff_of_true ((hl p).trans_lt h1) (mem_univ p)
        rw [h]; exact isOpen_univ
    · have h : step b ⁻¹' Iio r = ∅ := by
        ext p
        exact iff_of_false (not_lt_of_ge ((le_of_not_gt hr).trans (hn p))) (fun h => h)
      rw [h]; exact isOpen_empty

private def interp (f : Chart) (p : Ray) : ℝ :=
  f (fiber p) + frac p * (f (next (fiber p)) - f (fiber p))

private theorem interp_ord (f : Chart) (b : O) : interp f (ordinalPoint b) = f b := by
  change f b + 0 * (f (next b) - f b) = f b
  ring

private theorem predecessor {b : O} (hb : z < b) (hl : ¬ Lim b) :
    ∃ c : O, next c = b := by
  have h : ¬ IsSuccPrelimit b.val := fun h => hl ⟨not_isMin_iff.2 ⟨0, hb⟩, h⟩
  obtain ⟨c, hc⟩ := not_isSuccPrelimit_iff_mem_range_succ.1 h
  refine ⟨⟨c, (lt_succ c).trans_le ?_ |>.trans b.property⟩, Subtype.ext hc⟩
  exact hc.le

private theorem fiber_eq_between {p : Ray} {b : O}
    (hl : ordinalPoint b ≤ p) (hr : p < ordinalPoint (next b)) : fiber p = b := by
  apply (fiber_mono hl).antisymm'
  exact le_of_not_gt fun h => (not_lt_of_ge (next_le h)) (fiber_lt_of_lt_ord hr)

private theorem interp_continuous (f : Chart) (B : O)
    (hf : ∀ b : O, b ≤ B → Lim b → ∃ d : O, d < b ∧
      ∀ x : O, d < x → x ≤ b → f x = f b) :
    ContinuousOn (interp f) (chartDomain B) := by
  intro p hp
  let b := fiber p
  have hpB : b ≤ B := hp.2
  have hpn : p < ordinalPoint (next b) := (point_lt _ _).2 (Or.inl (lt_next b))
  have hs (c : O) : Continuous (step c) := step_continuous c
  apply ContinuousAt.continuousWithinAt
  by_cases hr : 0 < frac p
  · have hbp : ordinalPoint b < p := (point_lt _ _).2 (Or.inr ⟨rfl, hr⟩)
    let g : Ray → ℝ := fun q => f b + step b q * (f (next b) - f b)
    have hg : Continuous g := continuous_const.add ((hs b).mul continuous_const)
    apply hg.continuousAt.congr
    filter_upwards [isOpen_Ioo.mem_nhds (show p ∈ Ioo (ordinalPoint b) _ from ⟨hbp, hpn⟩)]
      with q hq
    have he := fiber_eq_between hq.1.le hq.2
    simp [g, interp, step, he]
  · have he : p = ordinalPoint b :=
      point_eq _ _ rfl (le_antisymm (le_of_not_gt hr) (ofLex p).2.property.1)
    have hbz : z < b := fiber_lt_of_lt_ord (he ▸ hp.1)
    by_cases hlim : Lim b
    · obtain ⟨d, hdb, hd⟩ := hf b hpB hlim
      have hleft : ordinalPoint (next d) < p := (point_lt _ _).2
        (Or.inl (next_lt_lim hlim hdb))
      let g : Ray → ℝ := fun q => f b + step b q * (f (next b) - f b)
      have hg : Continuous g := continuous_const.add ((hs b).mul continuous_const)
      apply hg.continuousAt.congr
      filter_upwards [isOpen_Ioo.mem_nhds
        (show p ∈ Ioo (ordinalPoint (next d)) _ from ⟨hleft, hpn⟩)] with q hq
      by_cases hqb : fiber q < b
      · have hdx : d < fiber q := (lt_next d).trans_le (fiber_mono hq.1.le)
        have h1 := hd _ hdx hqb.le
        have h2 := hd _ (hdx.trans (lt_next _)) (next_le hqb)
        simp [g, interp, step, hqb, h1, h2]
      · have hq' := fiber_eq_between
          (show ordinalPoint b ≤ q from le_of_not_gt fun h => hqb (fiber_lt_of_lt_ord h))
          hq.2
        simp [g, interp, step, hq']
    · obtain ⟨c, hc⟩ := predecessor hbz hlim
      have hcb : c < b := hc ▸ lt_next c
      have hleft : ordinalPoint c < p := (point_lt _ _).2 (Or.inl hcb)
      let g : Ray → ℝ := fun q => f c + step c q * (f b - f c) +
        step b q * (f (next b) - f b)
      have hg : Continuous g :=
        (continuous_const.add ((hs c).mul continuous_const)).add ((hs b).mul continuous_const)
      apply hg.continuousAt.congr
      filter_upwards [isOpen_Ioo.mem_nhds (show p ∈ Ioo (ordinalPoint c) _ from ⟨hleft, hpn⟩)]
        with q hq
      by_cases hqb : fiber q < b
      · have hx : fiber q = c := fiber_eq_between hq.1.le (hc ▸ (point_lt _ _).2 (Or.inl hqb))
        simp [g, step, interp, hx, hc, hcb]
      · have hx := fiber_eq_between
          (show ordinalPoint b ≤ q from le_of_not_gt fun h => hqb (fiber_lt_of_lt_ord h))
          hq.2
        simp [g, step, interp, hx, hcb, not_lt_of_ge hcb.le]

private noncomputable def arcs (L : LadderSystem) (a : O) (p : Ray) : S_mo_508360.Circle :=
  ((interp (charts L a) p : ℝ) : S_mo_508360.Circle)

private theorem arcs_compatible (L : LadderSystem) : CompatibleArcs (arcs L) := by
  intro a B hBa
  let f : Chart := fun x => charts L a x - charts L B x
  have hc : ContinuousOn (interp f) (chartDomain B) := by
    apply interp_continuous
    intro b hbB hb
    obtain ⟨d, hdb, hd⟩ := (charts_valid L a).agree b (hbB.trans_lt hBa) hb
    have hB : Agree (charts L B) (charts L b) b := by
      rcases hbB.eq_or_lt with rfl | h
      · exact ⟨d, hdb, fun x _ _ => by simp⟩
      · exact (charts_valid L B).agree b h hb
    obtain ⟨e, heb, he⟩ := hB
    refine ⟨max d e, max_lt hdb heb, ?_⟩
    intro x hxm hxb
    have h1 := hd x ((le_max_left d e).trans_lt hxm) hxb
    have h2 := he x ((le_max_right d e).trans_lt hxm) hxb
    dsimp [f]
    linarith
  refine ((AddCircle.continuous_mk' (2 * Real.pi)).comp_continuousOn hc).congr ?_
  intro p _
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))
  change q (interp (charts L a) p) - q (interp (charts L B) p) = q (interp f p)
  rw [← map_sub]
  apply congrArg q
  unfold interp f
  ring

private theorem jolt_at_rung (L : LadderSystem) (A B : LimitOrdinal) (hBA : B.val < A.val)
    (n : ℕ) (hz : z < L.rung B n)
    (hj : Jump (charts L A.val) (charts L B.val) B.val (L.rung B n)) :
    Jolts (arcs L) A.val B.val (ordinalPoint (L.rung B n)) := by
  refine ⟨hBA, (point_lt _ _).2 (Or.inl hz),
    ((point_lt (ordinalPoint (L.rung B n)) (ordinalPoint B.val)).2
      (Or.inl (L.below B n))).le, ?_⟩
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))
  change q (interp (charts L B.val) (ordinalPoint (L.rung B n))) +
    (q (interp (charts L A.val) (ordinalPoint B.val)) -
      q (interp (charts L B.val) (ordinalPoint B.val))) =
    q (interp (charts L A.val) (ordinalPoint (L.rung B n))) + q 1
  simp only [interp_ord, ← map_add, ← map_sub]
  apply congrArg q
  unfold Jump at hj
  linarith

private theorem leftEnd_lower (L : LadderSystem) (A : LimitOrdinal) (n : ℕ) :
    Lower L A (leftEnd L A n) := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ⟨n, rfl⟩

private theorem arcs_jolts (L : LadderSystem) : NyikosJolts L (arcs L) := by
  classical
  constructor
  · intro A _ B hB
    have ex (n : ℕ) : ∃ i, leftEnd L A i < (B n).val ∧ (B n).val ≤ L.rung A i :=
      endpoint L A (z_lt (B n).property) (hB.1 n)
    choose i hi hright using ex
    have hex (n : ℕ) : ∃ k, leftEnd L A (i n) < L.rung (B n) k ∧
        Jump (charts L A.val) (charts L (B n).val) (B n).val (L.rung (B n) k) :=
      (charts_valid L A.val).jump A.property _ (hB.1 n) (B n).property _
        (leftEnd_lower L A (i n)) (hi n)
    choose k hk hj using hex
    refine ⟨k, ⟨fun n => (L.below (B n) (k n)).trans (hB.1 n), ?_⟩, ?_⟩
    · intro d hd
      obtain ⟨j, hj'⟩ := L.cofinal A d hd
      obtain ⟨N, hN⟩ := hB.2 _ (L.below A j)
      refine ⟨N, fun n hn => ?_⟩
      have hji : j < i n := by
        by_contra! h
        exact (not_le_of_gt (hN n hn)) ((hright n).trans ((L.increasing A).monotone h))
      have hle : L.rung A j ≤ leftEnd L A (i n) := by
        cases h : i n with
        | zero => omega
        | succ m => exact (L.increasing A).monotone (by omega)
      exact hj'.trans (hle.trans_lt (hk n))
    · intro n
      exact jolt_at_rung L A (B n) (hB.1 n) (k n) ((z_le _).trans_lt (hk n)) (hj n)
  · intro A B k _ hleft hright
    have hBA := hright.trans_lt (L.below A (k + 1))
    obtain ⟨n, hn, hj⟩ := (charts_valid L A.val).jump A.property B.val hBA B.property _
      (Or.inr ⟨k, rfl⟩) hleft
    exact ⟨ordinalPoint (L.rung B n), (point_lt _ _).2 (Or.inl hn),
      (point_lt _ _).2 (Or.inl (L.below B n)),
      jolt_at_rung L A B hBA n ((z_le _).trans_lt hn) hj⟩

end OMA.Mo508360

open OMA.Mo508360

theorem OMA.solution : type_of% @OMA.S_mo_508360.main := by
  rintro ⟨L, hL⟩
  exact ⟨adjust L, arcs (adjust L), adjust_guesses L hL, adjust_conventions L,
    arcs_compatible (adjust L), arcs_jolts (adjust L)⟩
