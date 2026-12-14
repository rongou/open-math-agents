import OMAStatements.S_mo_169260

namespace OMA.P_mo_169260

open Filter OMA.S_mo_169260

section FilteredGroups

variable {V W : Type} [Group V] [Group W]

private lemma antitone_le (F : NormalFiltration V) {i j : ℕ} (h : i ≤ j) :
    F.val j ≤ F.val i := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (F.antitone _).trans ih

private lemma map_antitone_le (L : V →* W) (F : NormalFiltration V) {i j : ℕ} (h : i ≤ j) :
    Subgroup.map L (F.val j) ≤ Subgroup.map L (F.val i) :=
  Subgroup.map_mono (antitone_le F h)

private lemma conj_mem (F : NormalFiltration V) {j : ℕ} {a : V} (ha : a ∈ F.val j) (g : V) :
    g * a * g⁻¹ ∈ F.val j :=
  (F.normal j).conj_mem a ha g

private lemma conj_inv_mem (F : NormalFiltration V) {j : ℕ} {a : V} (ha : a ∈ F.val j) (g : V) :
    g⁻¹ * a * g ∈ F.val j := by
  have := (F.normal j).conj_mem a ha g⁻¹
  simpa using this

private lemma map_conj_mem (L : V →* W) (F : NormalFiltration V) {j : ℕ} {w : W}
    (hw : w ∈ Subgroup.map L (F.val j)) (g : V) :
    L g * w * (L g)⁻¹ ∈ Subgroup.map L (F.val j) := by
  rcases hw with ⟨a, ha, rfl⟩
  refine ⟨g * a * g⁻¹, conj_mem F ha g, ?_⟩
  simp

private lemma map_conj_inv_mem (L : V →* W) (F : NormalFiltration V) {j : ℕ} {w : W}
    (hw : w ∈ Subgroup.map L (F.val j)) (g : V) :
    (L g)⁻¹ * w * L g ∈ Subgroup.map L (F.val j) := by
  have := map_conj_mem L F hw g⁻¹
  simpa using this

private lemma comm_mem_right (F : NormalFiltration V) {j : ℕ} {a b : V}
    (ha : a ∈ F.val 0) (hb : b ∈ F.val j) :
    b * a * b⁻¹ * a⁻¹ ∈ F.val (j + 1) := by
  have h := (F.val (j + 1)).inv_mem (F.comm_le j a ha b hb)
  simpa [mul_assoc] using h

private lemma higherOrder_mem_self {L : V →* W} {F : NormalFiltration V} {H : V → W}
    (hH : IsHigherOrder L F H) {j : ℕ} {v : V} (hv : v ∈ F.val j) :
    H v ∈ Subgroup.map L (F.val (j + 1)) := by
  have h := hH.2 1 (F.val 0).one_mem j v hv
  simpa [hH.1] using h

/-! ### Part 1a: Quasi-good order-by-order solution -/

private noncomputable def quasiGoodSeqFrom (L : V →* W) (F : NormalFiltration V) (H : V → W)
    (hH : IsHigherOrder L F H) (v : V) (i : ℕ) (hv : v ∈ F.val i) :
    (n : ℕ) → { u : V //
      u ∈ F.val 0 ∧
      L u * H u * (L v)⁻¹ ∈ Subgroup.map L (F.val (i + n + 1)) ∧
      u * v⁻¹ ∈ F.val (i + 1) }
  | 0 =>
    ⟨v, antitone_le F (Nat.zero_le i) hv,
      by
        have hHv : H v ∈ Subgroup.map L (F.val (i + 1)) := higherOrder_mem_self hH hv
        simpa [Nat.add_zero] using map_conj_mem L F hHv v,
      by simp [(F.val (i + 1)).one_mem]⟩
  | n + 1 =>
    let prev := quasiGoodSeqFrom L F H hH v i hv n
    let u := prev.1
    let hu0 : u ∈ F.val 0 := prev.2.1
    let hw : L u * H u * (L v)⁻¹ ∈ Subgroup.map L (F.val (i + n + 1)) := prev.2.2.1
    let huv : u * v⁻¹ ∈ F.val (i + 1) := prev.2.2.2
    let hwinv : (L u * H u * (L v)⁻¹)⁻¹ ∈ Subgroup.map L (F.val (i + n + 1)) :=
      (Subgroup.map L (F.val (i + n + 1))).inv_mem hw
    let z : V := Classical.choose hwinv
    let hz_mem : z ∈ F.val (i + n + 1) := (Classical.choose_spec hwinv).1
    let hz_eq : L z = (L u * H u * (L v)⁻¹)⁻¹ := (Classical.choose_spec hwinv).2
    ⟨z * u,
      (F.val 0).mul_mem (antitone_le F (Nat.zero_le _) hz_mem) hu0,
      by
        have hstep_eq :
            L (z * u) * H (z * u) * (L v)⁻¹ =
              L v * ((H u)⁻¹ * H (u * (u⁻¹ * z * u))) * (L v)⁻¹ := by
          have hzu : u * (u⁻¹ * z * u) = z * u := by group
          rw [hzu, map_mul, hz_eq]
          group
        rw [hstep_eq]
        have hconj : u⁻¹ * z * u ∈ F.val (i + n + 1) := conj_inv_mem F hz_mem u
        have hHO : (H u)⁻¹ * H (u * (u⁻¹ * z * u)) ∈ Subgroup.map L (F.val (i + n + 2)) :=
          hH.2 u hu0 (i + n + 1) (u⁻¹ * z * u) hconj
        exact map_conj_mem L F hHO v,
      by
        have hzu : z * u * v⁻¹ = z * (u * v⁻¹) := by group
        rw [hzu]
        exact (F.val (i + 1)).mul_mem
          (antitone_le F (by omega : i + 1 ≤ i + n + 1) hz_mem) huv⟩

private lemma quasiGoodSeqFrom_step (L : V →* W) (F : NormalFiltration V) (H : V → W)
    (hH : IsHigherOrder L F H) (v : V) (i : ℕ) (hv : v ∈ F.val i) (n : ℕ) :
    (quasiGoodSeqFrom L F H hH v i hv (n + 1)).1 *
      (quasiGoodSeqFrom L F H hH v i hv n).1⁻¹ ∈ F.val (i + n + 1) := by
  dsimp [quasiGoodSeqFrom]
  set prev := quasiGoodSeqFrom L F H hH v i hv n
  set hwinv := (Subgroup.map L (F.val (i + n + 1))).inv_mem prev.2.2.1
  have hmul : Classical.choose hwinv * prev.1 * prev.1⁻¹ = Classical.choose hwinv := by group
  rw [hmul]
  exact (Classical.choose_spec hwinv).1

private lemma exists_quasiGoodOBO (L : V →* W) (F : NormalFiltration V) (H : V → W)
    (hSep : IsSeparated F) (hH : IsHigherOrder L F H) :
    ∃ y, IsQuasiGoodOBOSolution L F H y := by
  classical
  have hmax : ∀ v : V, v ∈ F.val 0 → v ≠ 1 → ∃ i : ℕ, v ∈ F.val i ∧ ∀ j, v ∈ F.val j → j ≤ i := by
    intro v hv0 hv1
    have hnotall : ∃ k, v ∉ F.val k := by
      by_contra hall
      push Not at hall
      exact hv1 (hSep v hall)
    let k := Nat.find hnotall
    have hk_not : v ∉ F.val k := Nat.find_spec hnotall
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0] at hk_not
      exact hk_not hv0
    refine ⟨k - 1, ?_, ?_⟩
    · have hlt : k - 1 < k := Nat.sub_lt hk_pos Nat.one_pos
      exact Classical.byContradiction fun h => Nat.find_min hnotall hlt h
    · intro j hvj
      by_contra hgt
      have hkj : k ≤ j := by omega
      exact hk_not (antitone_le F hkj hvj)
  let y : ℕ → V → V := fun n v =>
    if hv : v ∈ F.val 0 ∧ v ≠ 1 then
      let i := Classical.choose (hmax v hv.1 hv.2)
      let hi := (Classical.choose_spec (hmax v hv.1 hv.2)).1
      (quasiGoodSeqFrom L F H hH v i hi n).1
    else 1
  refine ⟨y, ?_, ?_, ?_, ?_, ?_⟩
  · intro n v hv0
    dsimp [y]
    split_ifs with hv
    · exact (quasiGoodSeqFrom L F H hH v _ _ n).2.1
    · exact (F.val 0).one_mem
  · intro n
    simp [y]
  · intro n v hv0
    dsimp [y]
    split_ifs with hv
    · set i := Classical.choose (hmax v hv.1 hv.2)
      set hi := (Classical.choose_spec (hmax v hv.1 hv.2)).1
      exact antitone_le F (by omega : n ≤ i + n + 1) (quasiGoodSeqFrom_step L F H hH v i hi n)
    · simp [(F.val n).one_mem]
  · intro n v hv0
    dsimp [y]
    split_ifs with hv
    · set i := Classical.choose (hmax v hv.1 hv.2)
      set hi := (Classical.choose_spec (hmax v hv.1 hv.2)).1
      exact map_antitone_le L F (by omega : n ≤ i + n + 1)
        (quasiGoodSeqFrom L F H hH v i hi n).2.2.1
    · have hv1 : v = 1 := by
        by_contra hne
        exact hv ⟨hv0, hne⟩
      subst hv1
      simp [hH.1, (Subgroup.map L (F.val n)).one_mem]
  · intro n j v hvj
    have hv0 : v ∈ F.val 0 := antitone_le F (Nat.zero_le j) hvj
    dsimp [y]
    split_ifs with hv
    · set i := Classical.choose (hmax v hv.1 hv.2)
      set hi := (Classical.choose_spec (hmax v hv.1 hv.2)).1
      have hji : j ≤ i := (Classical.choose_spec (hmax v hv.1 hv.2)).2 j hvj
      exact antitone_le F (by omega : j + 1 ≤ i + 1)
        (quasiGoodSeqFrom L F H hH v i hi n).2.2.2
    · have hv1 : v = 1 := by
        by_contra hne
        exact hv ⟨hv0, hne⟩
      subst hv1
      simp [(F.val (j + 1)).one_mem]

/-! ### Part 1b: Good order-by-order solution with a filtered section -/

private noncomputable def sectionExt (L : V →* W) (T : L.range →* V) (w : W) : V :=
  by
    classical
    exact if hw : w ∈ L.range then T ⟨w, hw⟩ else 1

private lemma sectionExt_apply {L : V →* W} {T : L.range →* V} {w : W} (hw : w ∈ L.range) :
    sectionExt L T w = T ⟨w, hw⟩ := by
  classical
  simp [sectionExt, hw]

private lemma sectionExt_one (L : V →* W) (T : L.range →* V) :
    sectionExt L T 1 = 1 := by
  rw [sectionExt_apply L.range.one_mem]
  exact T.map_one

private lemma sectionExt_right_inv {L : V →* W} {T : L.range →* V}
    (hLT : ∀ w : L.range, L (T w) = w.1) {w : W} (hw : w ∈ L.range) :
    L (sectionExt L T w) = w := by
  rw [sectionExt_apply hw]
  exact hLT ⟨w, hw⟩

private lemma sectionExt_mul {L : V →* W} {T : L.range →* V} {w₁ w₂ : W}
    (hw₁ : w₁ ∈ L.range) (hw₂ : w₂ ∈ L.range) :
    sectionExt L T (w₁ * w₂) = sectionExt L T w₁ * sectionExt L T w₂ := by
  rw [sectionExt_apply (L.range.mul_mem hw₁ hw₂), sectionExt_apply hw₁, sectionExt_apply hw₂]
  exact T.map_mul ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩

private lemma sectionExt_inv {L : V →* W} {T : L.range →* V} {w : W}
    (hw : w ∈ L.range) :
    sectionExt L T w⁻¹ = (sectionExt L T w)⁻¹ := by
  rw [sectionExt_apply (L.range.inv_mem hw), sectionExt_apply hw]
  exact T.map_inv ⟨w, hw⟩

private lemma sectionExt_mem {L : V →* W} {F : NormalFiltration V} {T : L.range →* V}
    (hTF : ∀ j (w : L.range), w.1 ∈ Subgroup.map L (F.val j) → T w ∈ F.val j)
    {j : ℕ} {w : W} (hw : w ∈ Subgroup.map L (F.val j)) :
    sectionExt L T w ∈ F.val j := by
  have hwr : w ∈ L.range := by
    rcases hw with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  rw [sectionExt_apply hwr]
  exact hTF j ⟨w, hwr⟩ hw

private noncomputable def goodIter (L : V →* W) (T : L.range →* V) (H : V → W) : ℕ → V → V
  | 0, v => v
  | n + 1, v =>
      let y := goodIter L T H n v
      sectionExt L T ((L y * H y * (L v)⁻¹)⁻¹) * y

private lemma goodIter_one (L : V →* W) (T : L.range →* V) (H : V → W) (hH1 : H 1 = 1) :
    ∀ n, goodIter L T H n 1 = 1
  | 0 => rfl
  | n + 1 => by
      simp [goodIter, goodIter_one L T H hH1 n, hH1, sectionExt_one]

private lemma goodIter_invariant (L : V →* W) (F : NormalFiltration V) (T : L.range →* V)
    (H : V → W)
    (hLT : ∀ w : L.range, L (T w) = w.1)
    (hTF : ∀ j (w : L.range), w.1 ∈ Subgroup.map L (F.val j) → T w ∈ F.val j)
    (hH : IsHigherOrder L F H) :
    ∀ n, ∀ v ∈ F.val 0,
      goodIter L T H n v ∈ F.val 0 ∧
      L (goodIter L T H n v) * H (goodIter L T H n v) * (L v)⁻¹ ∈
        Subgroup.map L (F.val (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro v hv0
    refine ⟨hv0, ?_⟩
    exact map_conj_mem L F (higherOrder_mem_self hH hv0) v
  | succ n ih =>
    intro v hv0
    obtain ⟨hy0, hres⟩ := ih v hv0
    set y := goodIter L T H n v
    set w := L y * H y * (L v)⁻¹
    have hwinv_map : w⁻¹ ∈ Subgroup.map L (F.val (n + 1)) :=
      (Subgroup.map L (F.val (n + 1))).inv_mem hres
    have hwinv_range : w⁻¹ ∈ L.range := by
      rcases hwinv_map with ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    set z := sectionExt L T w⁻¹
    have hz_mem : z ∈ F.val (n + 1) := sectionExt_mem hTF hwinv_map
    have hz_L : L z = w⁻¹ := sectionExt_right_inv hLT hwinv_range
    refine ⟨(F.val 0).mul_mem (antitone_le F (Nat.zero_le _) hz_mem) hy0, ?_⟩
    change L (z * y) * H (z * y) * (L v)⁻¹ ∈ Subgroup.map L (F.val (n + 2))
    have hstep_eq :
        L (z * y) * H (z * y) * (L v)⁻¹ =
          L v * ((H y)⁻¹ * H (y * (y⁻¹ * z * y))) * (L v)⁻¹ := by
      have hzy : y * (y⁻¹ * z * y) = z * y := by group
      rw [hzy, map_mul, hz_L]
      dsimp [w]
      group
    rw [hstep_eq]
    have hconj : y⁻¹ * z * y ∈ F.val (n + 1) := conj_inv_mem F hz_mem y
    have hHO := hH.2 y hy0 (n + 1) (y⁻¹ * z * y) hconj
    exact map_conj_mem L F hHO v

private lemma goodIter_good (L : V →* W) (F : NormalFiltration V) (T : L.range →* V)
    (H : V → W)
    (hLT : ∀ w : L.range, L (T w) = w.1)
    (hTF : ∀ j (w : L.range), w.1 ∈ Subgroup.map L (F.val j) → T w ∈ F.val j)
    (hH : IsHigherOrder L F H) :
    ∀ n j, ∀ v ∈ F.val 0, ∀ d ∈ F.val j,
      goodIter L T H n (v * d) * d⁻¹ * (goodIter L T H n v)⁻¹ ∈ F.val (j + 1) := by
  intro n
  induction n with
  | zero =>
    intro j v _ d _
    dsimp [goodIter]
    have : v * d * d⁻¹ * v⁻¹ = 1 := by group
    rw [this]
    exact (F.val (j + 1)).one_mem
  | succ n ih =>
    intro j v hv0 d hdj
    have hvd0 : v * d ∈ F.val 0 := (F.val 0).mul_mem hv0 (antitone_le F (Nat.zero_le j) hdj)
    obtain ⟨hyv0, hres_v⟩ := goodIter_invariant L F T H hLT hTF hH n v hv0
    obtain ⟨hyvd0, hres_vd⟩ := goodIter_invariant L F T H hLT hTF hH n (v * d) hvd0
    set yv := goodIter L T H n v
    set yvd := goodIter L T H n (v * d)
    set wv := L yv * H yv * (L v)⁻¹
    set wvd := L yvd * H yvd * (L (v * d))⁻¹
    set zv := sectionExt L T wv⁻¹
    set zvd := sectionExt L T wvd⁻¹
    have hu : yvd * d⁻¹ * yv⁻¹ ∈ F.val (j + 1) := ih j v hv0 d hdj
    -- Decompose y_{n+1}(vd) d⁻¹ y_{n+1}(v)⁻¹ = (zvd * zv⁻¹) * (zv * u * zv⁻¹)
    have hdecomp :
        (zvd * yvd) * d⁻¹ * (zv * yv)⁻¹ =
          (zvd * zv⁻¹) * (zv * (yvd * d⁻¹ * yv⁻¹) * zv⁻¹) := by group
    change (zvd * yvd) * d⁻¹ * (zv * yv)⁻¹ ∈ F.val (j + 1)
    rw [hdecomp]
    refine (F.val (j + 1)).mul_mem ?_ (conj_mem F hu zv)
    -- Show zvd * zv⁻¹ ∈ F (j + 1) by showing wvd⁻¹ * wv ∈ L(F (j + 1))
    have hwv_range : wv ∈ L.range := by
      rcases hres_v with ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    have hwvd_range : wvd ∈ L.range := by
      rcases hres_vd with ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    have hz_eq : zvd * zv⁻¹ = sectionExt L T (wvd⁻¹ * wv) := by
      dsimp [zvd, zv]
      rw [← sectionExt_inv (L.range.inv_mem hwv_range), inv_inv,
        ← sectionExt_mul (L.range.inv_mem hwvd_range) hwv_range]
    rw [hz_eq]
    apply sectionExt_mem hTF
    -- Show wvd⁻¹ * wv ∈ L(F (j + 1))
    have hconj_iff : wvd⁻¹ * wv =
        L v * (L d * (H yvd)⁻¹ * L (yvd⁻¹ * yv) * H yv) * (L v)⁻¹ := by
      dsimp [wvd, wv]
      simp only [map_mul, map_inv]
      group
    rw [hconj_iff]
    apply map_conj_mem L F
    -- Establish (H yv)⁻¹ * H yvd ∈ L(F (j + 1))
    have hy_diff : yv⁻¹ * yvd ∈ F.val j := by
      have h1 : yv⁻¹ * yvd = (yv⁻¹ * (yvd * d⁻¹ * yv⁻¹) * yv) * d := by group
      rw [h1]
      exact (F.val j).mul_mem (antitone_le F (Nat.le_succ j) (conj_inv_mem F hu yv)) hdj
    have hHdiff : (H yv)⁻¹ * H yvd ∈ Subgroup.map L (F.val (j + 1)) := by
      have hEq : yv * (yv⁻¹ * yvd) = yvd := by group
      have := hH.2 yv hyv0 j (yv⁻¹ * yvd) hy_diff
      rwa [hEq] at this
    have hβ : (H yvd)⁻¹ * H yv ∈ Subgroup.map L (F.val (j + 1)) := by
      have := (Subgroup.map L (F.val (j + 1))).inv_mem hHdiff
      simpa [mul_assoc] using this
    -- Establish L d * L (yvd⁻¹ * yv) ∈ L(F (j + 1))
    have hα : L d * L (yvd⁻¹ * yv) ∈ Subgroup.map L (F.val (j + 1)) := by
      have hinner : d * (yvd⁻¹ * yv) ∈ F.val (j + 1) := by
        have h1 : d * (yvd⁻¹ * yv) =
            d * (yvd⁻¹ * (yvd * d⁻¹ * yv⁻¹)⁻¹ * yvd) * d⁻¹ := by group
        rw [h1]
        exact conj_mem F (conj_inv_mem F ((F.val (j + 1)).inv_mem hu) yvd) d
      rw [← map_mul]
      exact ⟨d * (yvd⁻¹ * yv), hinner, rfl⟩
    -- Note H yv ∈ L(F 1) ≤ L(F 0)
    have hHyv_mem : H yv ∈ Subgroup.map L (F.val 0) :=
      map_antitone_le L F (Nat.zero_le 1) (higherOrder_mem_self hH hyv0)
    rcases hHyv_mem with ⟨a, ha0, ha_eq⟩
    -- Rewrite L d * (H yvd)⁻¹ * L (yvd⁻¹ * yv) * H yv using β = (H yvd)⁻¹ * H yv and α = L d * L(yvd⁻¹ * yv)
    have hmid :
        L d * (H yvd)⁻¹ * L (yvd⁻¹ * yv) * H yv =
          (L d * ((H yvd)⁻¹ * H yv) * (L d)⁻¹) *
          (L d * (L a)⁻¹ * (L d)⁻¹ * L a) *
          ((L a)⁻¹ * (L d * L (yvd⁻¹ * yv)) * L a) := by
      rw [ha_eq]
      group
    rw [hmid]
    refine (Subgroup.map L (F.val (j + 1))).mul_mem
      ((Subgroup.map L (F.val (j + 1))).mul_mem ?_ ?_) ?_
    · exact map_conj_mem L F hβ d
    · have hcomm : d * a⁻¹ * d⁻¹ * a ∈ F.val (j + 1) := by
        have := comm_mem_right F ((F.val 0).inv_mem ha0) hdj
        simpa [mul_assoc] using this
      refine ⟨d * a⁻¹ * d⁻¹ * a, hcomm, ?_⟩
      simp
    · exact map_conj_inv_mem L F hα a

private lemma exists_goodOBO (L : V →* W) (F : NormalFiltration V) (H : V → W)
    (hSec : HasFilteredSection L F) (hH : IsHigherOrder L F H) :
    ∃ y, IsGoodOBOSolution L F H y := by
  rcases hSec with ⟨T, hLT, hTF⟩
  refine ⟨goodIter L T H, ?_, ?_, ?_, ?_, ?_⟩
  · intro n v hv0
    exact (goodIter_invariant L F T H hLT hTF hH n v hv0).1
  · exact goodIter_one L T H hH.1
  · intro n v hv0
    obtain ⟨_, hres⟩ := goodIter_invariant L F T H hLT hTF hH n v hv0
    have hwinv : (L (goodIter L T H n v) * H (goodIter L T H n v) * (L v)⁻¹)⁻¹ ∈
        Subgroup.map L (F.val (n + 1)) :=
      (Subgroup.map L (F.val (n + 1))).inv_mem hres
    dsimp [goodIter]
    have hmul :
        sectionExt L T (L (goodIter L T H n v) * H (goodIter L T H n v) * (L v)⁻¹)⁻¹ *
          goodIter L T H n v * (goodIter L T H n v)⁻¹ =
        sectionExt L T (L (goodIter L T H n v) * H (goodIter L T H n v) * (L v)⁻¹)⁻¹ := by
      group
    rw [hmul]
    exact antitone_le F (Nat.le_succ n) (sectionExt_mem hTF hwinv)
  · intro n v hv0
    exact map_antitone_le L F (Nat.le_succ n)
      (goodIter_invariant L F T H hLT hTF hH n v hv0).2
  · exact goodIter_good L F T H hLT hTF hH

/-! ### Part 1c: Necessity (good OBO solution implies higher-order) -/

private lemma dense_of_good (F : NormalFiltration V) (f : V → V)
    (_hf0 : ∀ v ∈ F.val 0, f v ∈ F.val 0)
    (hf1 : f 1 = 1)
    (hfgood : ∀ k, ∀ v ∈ F.val 0, ∀ d ∈ F.val k, f (v * d) * d⁻¹ * (f v)⁻¹ ∈ F.val (k + 1)) :
    ∀ x ∈ F.val 0, ∀ m : ℕ, ∃ v ∈ F.val 0, f v * x⁻¹ ∈ F.val m := by
  intro x hx0 m
  induction m with
  | zero =>
    refine ⟨1, (F.val 0).one_mem, ?_⟩
    simpa [hf1] using (F.val 0).inv_mem hx0
  | succ m ih =>
    rcases ih with ⟨v, hv0, he⟩
    set e := f v * x⁻¹
    set δ := v⁻¹ * e⁻¹ * v
    have hδm : δ ∈ F.val m := conj_inv_mem F ((F.val m).inv_mem he) v
    have hv'0 : v * δ ∈ F.val 0 := (F.val 0).mul_mem hv0 (antitone_le F (Nat.zero_le m) hδm)
    refine ⟨v * δ, hv'0, ?_⟩
    have hr : f (v * δ) * δ⁻¹ * (f v)⁻¹ ∈ F.val (m + 1) := hfgood m v hv0 δ hδm
    have hcomm : e * (x * v⁻¹) * e⁻¹ * (x * v⁻¹)⁻¹ ∈ F.val (m + 1) :=
      comm_mem_right F ((F.val 0).mul_mem hx0 ((F.val 0).inv_mem hv0)) he
    have hprod : f (v * δ) * x⁻¹ =
        (f (v * δ) * δ⁻¹ * (f v)⁻¹) * (e * (x * v⁻¹) * e⁻¹ * (x * v⁻¹)⁻¹) := by
      dsimp [e, δ]
      group
    rw [hprod]
    exact (F.val (m + 1)).mul_mem hr hcomm

private lemma diff_mem_of_good (F : NormalFiltration V) (f : V → V)
    (hfgood : ∀ k, ∀ v ∈ F.val 0, ∀ d ∈ F.val k, f (v * d) * d⁻¹ * (f v)⁻¹ ∈ F.val (k + 1))
    {v v' : V} (hv0 : v ∈ F.val 0) (hv'0 : v' ∈ F.val 0) {j : ℕ}
    (himg : (f v)⁻¹ * f v' ∈ F.val j) :
    v⁻¹ * v' ∈ F.val j := by
  have hstep : ∀ k ≤ j, v⁻¹ * v' ∈ F.val k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact (F.val 0).mul_mem ((F.val 0).inv_mem hv0) hv'0
    | succ k ih =>
      intro hkj
      have hδk : v⁻¹ * v' ∈ F.val k := ih (Nat.le_of_succ_le hkj)
      have hgood := hfgood k v hv0 (v⁻¹ * v') hδk
      have hvδ : v * (v⁻¹ * v') = v' := by group
      rw [hvδ] at hgood
      have hconj : (f v)⁻¹ * (f v' * (v⁻¹ * v')⁻¹ * (f v)⁻¹) * f v ∈ F.val (k + 1) :=
        conj_inv_mem F hgood (f v)
      have hsimp : (f v)⁻¹ * (f v' * (v⁻¹ * v')⁻¹ * (f v)⁻¹) * f v =
          ((f v)⁻¹ * f v') * (v⁻¹ * v')⁻¹ := by group
      rw [hsimp] at hconj
      have himg_k : (f v)⁻¹ * f v' ∈ F.val (k + 1) := antitone_le F hkj himg
      have hinv : (v⁻¹ * v')⁻¹ ∈ F.val (k + 1) := by
        have hmul := (F.val (k + 1)).mul_mem ((F.val (k + 1)).inv_mem himg_k) hconj
        have hEq : ((f v)⁻¹ * f v')⁻¹ * ((f v)⁻¹ * f v' * (v⁻¹ * v')⁻¹) = (v⁻¹ * v')⁻¹ := by
          group
        rwa [hEq] at hmul
      simpa using (F.val (k + 1)).inv_mem hinv
  exact hstep j le_rfl

private lemma higherOrder_of_goodOBO (L : V →* W) (F : NormalFiltration V) (H : V → W)
    (hH1 : H 1 = 1) (hComp : IsCompatible L F H) (hOBO : ∃ y, IsGoodOBOSolution L F H y) :
    IsHigherOrder L F H := by
  refine ⟨hH1, ?_⟩
  rcases hComp with ⟨N, hNtend, hNprop⟩
  rcases hOBO with ⟨y, hy0, hy1, _, hyres, hygood⟩
  intro z hz0 j d hdj
  have hev : ∀ᶠ m in atTop, j + 1 ≤ N m := hNtend.eventually (eventually_ge_atTop (j + 1))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨M, hM⟩
  let n : ℕ := max (j + 1) M
  have hnj : j + 1 ≤ n := le_max_left _ _
  have hNge : j + 1 ≤ N (n + 1) := hM (n + 1) (le_trans (le_max_right _ _) (Nat.le_succ _))
  set f := y n
  have hf0 : ∀ v ∈ F.val 0, f v ∈ F.val 0 := hy0 n
  have hf1 : f 1 = 1 := hy1 n
  have hfgood : ∀ k, ∀ v ∈ F.val 0, ∀ δ ∈ F.val k,
      f (v * δ) * δ⁻¹ * (f v)⁻¹ ∈ F.val (k + 1) := hygood n
  have hzd0 : z * d ∈ F.val 0 := (F.val 0).mul_mem hz0 (antitone_le F (Nat.zero_le j) hdj)
  rcases dense_of_good F f hf0 hf1 hfgood z hz0 (n + 1) with ⟨v, hv0, hv_close⟩
  rcases dense_of_good F f hf0 hf1 hfgood (z * d) hzd0 (n + 1) with ⟨v', hv'0, hv'_close⟩
  -- Write z = f v * e₁ and z * d = f v' * e₂ with e₁, e₂ ∈ F (n + 1)
  set e₁ := (f v)⁻¹ * z
  set e₂ := (f v')⁻¹ * (z * d)
  have he₁ : e₁ ∈ F.val (n + 1) := by
    have h1 : e₁ = (f v)⁻¹ * (f v * z⁻¹)⁻¹ * f v := by dsimp [e₁]; group
    rw [h1]
    exact conj_inv_mem F ((F.val (n + 1)).inv_mem hv_close) (f v)
  have he₂ : e₂ ∈ F.val (n + 1) := by
    have h2 : e₂ = (f v')⁻¹ * (f v' * (z * d)⁻¹)⁻¹ * f v' := by dsimp [e₂]; group
    rw [h2]
    exact conj_inv_mem F ((F.val (n + 1)).inv_mem hv'_close) (f v')
  -- Show δ := v⁻¹ * v' ∈ F j
  have himg_j : (f v)⁻¹ * f v' ∈ F.val j := by
    have h1 : (f v)⁻¹ * f v' = e₁ * d * e₂⁻¹ := by dsimp [e₁, e₂]; group
    rw [h1]
    exact (F.val j).mul_mem
      ((F.val j).mul_mem (antitone_le F (by omega : j ≤ n + 1) he₁) hdj)
      ((F.val j).inv_mem (antitone_le F (by omega : j ≤ n + 1) he₂))
  set δ := v⁻¹ * v'
  have hδj : δ ∈ F.val j := diff_mem_of_good F f hfgood hv0 hv'0 himg_j
  -- Compatibility bounds
  have hα₁ : (H (f v))⁻¹ * H z ∈ Subgroup.map L (F.val (j + 1)) := by
    have hEq : f v * e₁ = z := by dsimp [e₁]; group
    have h := hNprop (f v) (hf0 v hv0) (n + 1) e₁ he₁
    rw [hEq] at h
    exact map_antitone_le L F hNge h
  have hα₂ : (H (f v'))⁻¹ * H (z * d) ∈ Subgroup.map L (F.val (j + 1)) := by
    have hEq : f v' * e₂ = z * d := by dsimp [e₂]; group
    have h := hNprop (f v') (hf0 v' hv'0) (n + 1) e₂ he₂
    rw [hEq] at h
    exact map_antitone_le L F hNge h
  -- OBO residual bounds
  have hβ₁ : L (f v) * H (f v) * (L v)⁻¹ ∈ Subgroup.map L (F.val (j + 1)) :=
    map_antitone_le L F hnj (hyres n v hv0)
  have hβ₂ : L (f v') * H (f v') * (L v')⁻¹ ∈ Subgroup.map L (F.val (j + 1)) :=
    map_antitone_le L F hnj (hyres n v' hv'0)
  -- Core element v⁻¹ * f v * (f v')⁻¹ * v' ∈ F (j + 1)
  have hcore : v⁻¹ * f v * (f v')⁻¹ * v' ∈ F.val (j + 1) := by
    have hr : f (v * δ) * δ⁻¹ * (f v)⁻¹ ∈ F.val (j + 1) := hfgood j v hv0 δ hδj
    have hvδ : v * δ = v' := by dsimp [δ]; group
    rw [hvδ] at hr
    have h1 : v⁻¹ * f v * (f v')⁻¹ * v' =
        ((v⁻¹ * f v) * δ⁻¹ * (v⁻¹ * f v)⁻¹ * (δ⁻¹)⁻¹) *
          (v'⁻¹ * (f v' * δ⁻¹ * (f v)⁻¹)⁻¹ * v') := by
      dsimp [δ]
      group
    rw [h1]
    refine (F.val (j + 1)).mul_mem ?_ (conj_inv_mem F ((F.val (j + 1)).inv_mem hr) v')
    exact F.comm_le j (v⁻¹ * f v)
      ((F.val 0).mul_mem ((F.val 0).inv_mem hv0) (hf0 v hv0))
      δ⁻¹ ((F.val j).inv_mem hδj)
  -- Assemble (H z)⁻¹ * H (z * d) from α₁, β₁, hcore, β₂, α₂
  have hdecomp :
      (H z)⁻¹ * H (z * d) =
        ((H (f v))⁻¹ * H z)⁻¹ *
        ((L v)⁻¹ * (L (f v) * H (f v) * (L v)⁻¹)⁻¹ * L v) *
        L (v⁻¹ * f v * (f v')⁻¹ * v') *
        ((L v')⁻¹ * (L (f v') * H (f v') * (L v')⁻¹) * L v') *
        ((H (f v'))⁻¹ * H (z * d)) := by
    simp only [map_mul, map_inv]
    group
  rw [hdecomp]
  set G := Subgroup.map L (F.val (j + 1))
  refine G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem ?_ ?_) ?_) ?_) ?_
  · exact G.inv_mem hα₁
  · exact map_conj_inv_mem L F (G.inv_mem hβ₁) v
  · exact ⟨v⁻¹ * f v * (f v')⁻¹ * v', hcore, rfl⟩
  · exact map_conj_inv_mem L F hβ₂ v'
  · exact hα₂

/-! ### Part 1d: Exact solutions in the complete case -/

private lemma limit_of_OBO (L : V →* W) (F : NormalFiltration V) (H : V → W)
    (hComp : IsFilteredComplete F) (hImgSep : IsImageSeparated L F)
    (hH : IsHigherOrder L F H)
    (y : ℕ → V → V)
    (hy0 : ∀ n, ∀ v ∈ F.val 0, y n v ∈ F.val 0)
    (hy1 : ∀ n, y n 1 = 1)
    (hyCauchy : ∀ n, ∀ v ∈ F.val 0, y (n + 1) v * (y n v)⁻¹ ∈ F.val n)
    (hyRes : ∀ n, ∀ v ∈ F.val 0, L (y n v) * H (y n v) * (L v)⁻¹ ∈ Subgroup.map L (F.val n)) :
    ∃ yLim : V → V,
      (∀ v ∈ F.val 0, ∀ k, ∃ N, ∀ n ≥ N, yLim v * (y n v)⁻¹ ∈ F.val k) ∧
      (∀ v ∈ F.val 0, yLim v ∈ F.val 0) ∧
      yLim 1 = 1 ∧
      (∀ v ∈ F.val 0, L (yLim v) * H (yLim v) = L v) := by
  classical
  let yLim : V → V := fun v =>
    if hv : v ∈ F.val 0 then
      Classical.choose (hComp.2 (fun n => y n v) (fun n => hyCauchy n v hv))
    else 1
  have hconv : ∀ v ∈ F.val 0, ∀ k, ∃ N, ∀ n ≥ N, yLim v * (y n v)⁻¹ ∈ F.val k := by
    intro v hv0 k
    dsimp [yLim]
    rw [dif_pos hv0]
    exact Classical.choose_spec (hComp.2 (fun n => y n v) (fun n => hyCauchy n v hv0)) k
  have hyLim0 : ∀ v ∈ F.val 0, yLim v ∈ F.val 0 := by
    intro v hv0
    rcases hconv v hv0 0 with ⟨N, hN⟩
    have h1 : yLim v * (y N v)⁻¹ ∈ F.val 0 := hN N le_rfl
    have hmul := (F.val 0).mul_mem h1 (hy0 N v hv0)
    simpa [mul_assoc] using hmul
  have hyLim1 : yLim 1 = 1 := by
    apply hComp.1
    intro k
    rcases hconv 1 (F.val 0).one_mem k with ⟨N, hN⟩
    have h := hN N le_rfl
    simpa [hy1 N] using h
  have hsolve : ∀ v ∈ F.val 0, L (yLim v) * H (yLim v) = L v := by
    intro v hv0
    have hres_one : L (yLim v) * H (yLim v) * (L v)⁻¹ = 1 := by
      apply hImgSep
      intro k
      rcases hconv v hv0 k with ⟨N, hN⟩
      let n := max N k
      have hnN : N ≤ n := le_max_left _ _
      have hnk : k ≤ n := le_max_right _ _
      have hclose : yLim v * (y n v)⁻¹ ∈ F.val k := hN n hnN
      have hδ : (y n v)⁻¹ * yLim v ∈ F.val k := by
        have h1 : (y n v)⁻¹ * yLim v = (y n v)⁻¹ * (yLim v * (y n v)⁻¹) * y n v := by group
        rw [h1]
        exact conj_inv_mem F hclose (y n v)
      have hHdiff : (H (y n v))⁻¹ * H (yLim v) ∈ Subgroup.map L (F.val (k + 1)) := by
        have hEq : y n v * ((y n v)⁻¹ * yLim v) = yLim v := by group
        have := hH.2 (y n v) (hy0 n v hv0) k ((y n v)⁻¹ * yLim v) hδ
        rwa [hEq] at this
      have hres_k : L (y n v) * H (y n v) * (L v)⁻¹ ∈ Subgroup.map L (F.val k) :=
        map_antitone_le L F hnk (hyRes n v hv0)
      have hdecomp :
          L (yLim v) * H (yLim v) * (L v)⁻¹ =
            L (yLim v * (y n v)⁻¹) *
            (L (y n v) * H (y n v) * (L v)⁻¹) *
            (L v * ((H (y n v))⁻¹ * H (yLim v)) * (L v)⁻¹) := by
        simp only [map_mul, map_inv]
        group
      rw [hdecomp]
      set G := Subgroup.map L (F.val k)
      refine G.mul_mem (G.mul_mem ?_ hres_k) ?_
      · exact ⟨yLim v * (y n v)⁻¹, hclose, rfl⟩
      · exact map_conj_mem L F (map_antitone_le L F (Nat.le_succ k) hHdiff) v
    calc
      L (yLim v) * H (yLim v) = (L (yLim v) * H (yLim v) * (L v)⁻¹) * L v := by group
      _ = 1 * L v := by rw [hres_one]
      _ = L v := one_mul _
  exact ⟨yLim, hconv, hyLim0, hyLim1, hsolve⟩

private lemma exists_quasiGoodSolution (L : V →* W) (F : NormalFiltration V) (H : V → W)
    (hComp : IsFilteredComplete F) (hImgSep : IsImageSeparated L F)
    (hH : IsHigherOrder L F H) :
    ∃ y, IsQuasiGoodSolution L F H y := by
  rcases exists_quasiGoodOBO L F H hComp.1 hH with ⟨y, hy0, hy1, hyC, hyR, hyQG⟩
  rcases limit_of_OBO L F H hComp hImgSep hH y hy0 hy1 hyC hyR with
    ⟨yLim, hconv, hyLim0, hyLim1, hsolve⟩
  refine ⟨yLim, hyLim0, hyLim1, hsolve, ?_⟩
  intro j v hvj
  have hv0 : v ∈ F.val 0 := antitone_le F (Nat.zero_le j) hvj
  rcases hconv v hv0 (j + 1) with ⟨N, hN⟩
  have h1 : yLim v * (y N v)⁻¹ ∈ F.val (j + 1) := hN N le_rfl
  have h2 : y N v * v⁻¹ ∈ F.val (j + 1) := hyQG N j v hvj
  have hmul : yLim v * v⁻¹ = (yLim v * (y N v)⁻¹) * (y N v * v⁻¹) := by group
  rw [hmul]
  exact (F.val (j + 1)).mul_mem h1 h2

private lemma exists_goodSolution (L : V →* W) (F : NormalFiltration V) (H : V → W)
    (hComp : IsFilteredComplete F) (hImgSep : IsImageSeparated L F)
    (hH : IsHigherOrder L F H) (hSec : HasFilteredSection L F) :
    ∃ y, IsGoodSolution L F H y := by
  rcases exists_goodOBO L F H hSec hH with ⟨y, hy0, hy1, hyC, hyR, hyG⟩
  rcases limit_of_OBO L F H hComp hImgSep hH y hy0 hy1 hyC hyR with
    ⟨yLim, hconv, hyLim0, hyLim1, hsolve⟩
  refine ⟨yLim, hyLim0, hyLim1, hsolve, ?_⟩
  intro j v hv0 d hdj
  have hvd0 : v * d ∈ F.val 0 := (F.val 0).mul_mem hv0 (antitone_le F (Nat.zero_le j) hdj)
  rcases hconv (v * d) hvd0 (j + 1) with ⟨N₁, hN₁⟩
  rcases hconv v hv0 (j + 1) with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have h1 : yLim (v * d) * (y N (v * d))⁻¹ ∈ F.val (j + 1) := hN₁ N (le_max_left _ _)
  have h2 : y N (v * d) * d⁻¹ * (y N v)⁻¹ ∈ F.val (j + 1) := hyG N j v hv0 d hdj
  have h3 : (yLim v * (y N v)⁻¹)⁻¹ ∈ F.val (j + 1) :=
    (F.val (j + 1)).inv_mem (hN₂ N (le_max_right _ _))
  have hmul : yLim (v * d) * d⁻¹ * (yLim v)⁻¹ =
      (yLim (v * d) * (y N (v * d))⁻¹) *
      (y N (v * d) * d⁻¹ * (y N v)⁻¹) *
      (yLim v * (y N v)⁻¹)⁻¹ := by group
  rw [hmul]
  exact (F.val (j + 1)).mul_mem ((F.val (j + 1)).mul_mem h1 h2) h3

end FilteredGroups

/-! ### Part 2: Application to `H(x, y) + y₀ x₀^m + y₁ x₁^m + p = 0` over `R[[x₀, x₁]]` -/

section PowerSeriesApp

variable {R : Type} [CommRing R]

private lemma degree_fin2 (d : Fin 2 →₀ ℕ) :
    Finsupp.degree d = d 0 + d 1 := by
  change ∑ i ∈ d.support, d i = d 0 + d 1
  rw [Finset.sum_subset (Finset.subset_univ d.support) (by simp), Fin.sum_univ_two]

private lemma coeff_eq_zero_of_nat_le_order {f : MvPowerSeries (Fin 2) R} {n : ℕ}
    (hf : (n : ℕ∞) ≤ f.order) {d : Fin 2 →₀ ℕ} (hd : d 0 + d 1 < n) :
    f.coeff d = 0 := by
  apply MvPowerSeries.coeff_of_lt_order
  rw [degree_fin2]
  exact lt_of_lt_of_le (Nat.cast_lt.mpr hd) hf

private lemma nat_le_order_iff {f : MvPowerSeries (Fin 2) R} {n : ℕ} :
    (n : ℕ∞) ≤ f.order ↔ ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < n → f.coeff d = 0 := by
  constructor
  · intro hf d hd
    exact coeff_eq_zero_of_nat_le_order hf hd
  · intro h
    apply MvPowerSeries.nat_le_order
    intro d hd
    rw [degree_fin2] at hd
    exact h d hd

private lemma nat_le_order_sub {f g : MvPowerSeries (Fin 2) R} {n : ℕ}
    (hf : (n : ℕ∞) ≤ f.order) (hg : (n : ℕ∞) ≤ g.order) :
    (n : ℕ∞) ≤ (f - g).order := by
  rw [sub_eq_add_neg]
  calc
    (n : ℕ∞) ≤ min f.order (-g).order := by
      rw [MvPowerSeries.order_neg]
      exact le_min hf hg
    _ ≤ (f + -g).order := MvPowerSeries.min_order_le_add

private lemma nat_le_order_add {f g : MvPowerSeries (Fin 2) R} {n : ℕ}
    (hf : (n : ℕ∞) ≤ f.order) (hg : (n : ℕ∞) ≤ g.order) :
    (n : ℕ∞) ≤ (f + g).order := by
  calc
    (n : ℕ∞) ≤ min f.order g.order := le_min hf hg
    _ ≤ (f + g).order := MvPowerSeries.min_order_le_add

private lemma nat_le_order_mul {f g : MvPowerSeries (Fin 2) R} {a b : ℕ}
    (hf : (a : ℕ∞) ≤ f.order) (hg : (b : ℕ∞) ≤ g.order) :
    ((a + b : ℕ) : ℕ∞) ≤ (f * g).order := by
  calc
    ((a + b : ℕ) : ℕ∞) = (a : ℕ∞) + (b : ℕ∞) := Nat.cast_add a b
    _ ≤ f.order + g.order := add_le_add hf hg
    _ ≤ (f * g).order := MvPowerSeries.le_order_mul

private lemma nat_le_order_pow {f : MvPowerSeries (Fin 2) R} {a : ℕ} (k : ℕ)
    (hf : (a : ℕ∞) ≤ f.order) :
    ((k * a : ℕ) : ℕ∞) ≤ (f ^ k).order := by
  calc
    ((k * a : ℕ) : ℕ∞) = k • (a : ℕ∞) := by simp [nsmul_eq_mul]
    _ ≤ k • f.order := nsmul_le_nsmul_right hf k
    _ ≤ (f ^ k).order := MvPowerSeries.le_order_pow k

private lemma nat_le_order_sum {ι : Type*} (s : Finset ι)
    (g : ι → MvPowerSeries (Fin 2) R) (n : ℕ)
    (hg : ∀ i ∈ s, (n : ℕ∞) ≤ (g i).order) :
    (n : ℕ∞) ≤ (∑ i ∈ s, g i).order := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPowerSeries.order_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact nat_le_order_add (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma order_X_pow (i : Fin 2) (m : ℕ) :
    (m : ℕ∞) ≤ ((MvPowerSeries.X i : MvPowerSeries (Fin 2) R) ^ m).order := by
  have h1 : (1 : ℕ∞) ≤ (MvPowerSeries.X i : MvPowerSeries (Fin 2) R).order := by
    rw [MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]
    simp
  simpa using nat_le_order_pow m h1

private lemma constantCoeff_eq_zero_of_one_le_order {f : MvPowerSeries (Fin 2) R} {k : ℕ}
    (hk : 1 ≤ k) (hf : (k : ℕ∞) ≤ f.order) :
    MvPowerSeries.constantCoeff f = 0 := by
  rw [← MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]
  exact le_trans (Nat.cast_le.mpr hk) hf

private lemma hasSubst_of_order_ge_one (y : Fin 2 → MvPowerSeries (Fin 2) R)
    (hy : ∀ i : Fin 2, (1 : ℕ∞) ≤ (y i).order) :
    MvPowerSeries.HasSubst (Sum.elim (MvPowerSeries.X (R := R)) y) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  cases s with
  | inl i => simp
  | inr i => exact constantCoeff_eq_zero_of_one_le_order le_rfl (hy i)

private lemma coeff_mul_X_pow (f : MvPowerSeries (Fin 2) R) (i : Fin 2) (m : ℕ)
    (e : Fin 2 →₀ ℕ) :
    (f * (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) ^ m).coeff e =
      if m ≤ e i then f.coeff (e - Finsupp.single i m) else 0 := by
  have hpow : (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) ^ m =
      MvPowerSeries.monomial (Finsupp.single i m) (1 : R) := by
    rw [MvPowerSeries.X_pow_eq]
  simp only [hpow, MvPowerSeries.coeff_mul_monomial, Finsupp.single_le_iff, mul_one]

private lemma split_into_L (m j : ℕ) (g : MvPowerSeries (Fin 2) R)
    (hg : ((2 * m + j + 1 : ℕ) : ℕ∞) ≤ g.order) :
    ∃ y : Fin 2 → MvPowerSeries (Fin 2) R,
      (∀ i : Fin 2, ((m + j + 1 : ℕ) : ℕ∞) ≤ (y i).order) ∧
      y 0 * (MvPowerSeries.X (0 : Fin 2)) ^ m +
        y 1 * (MvPowerSeries.X (1 : Fin 2)) ^ m = g := by
  let y0 : MvPowerSeries (Fin 2) R :=
    fun d => g.coeff (d + Finsupp.single 0 m)
  let y1 : MvPowerSeries (Fin 2) R :=
    fun d => if d 0 < m then g.coeff (d + Finsupp.single 1 m) else 0
  refine ⟨Fin.cases y0 (fun _ => y1), ?_, ?_⟩
  · intro i
    fin_cases i
    · rw [nat_le_order_iff]
      intro d hd
      change g.coeff (d + Finsupp.single 0 m) = 0
      apply coeff_eq_zero_of_nat_le_order hg
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      omega
    · rw [nat_le_order_iff]
      intro d hd
      change (if d 0 < m then g.coeff (d + Finsupp.single 1 m) else 0) = 0
      split_ifs
      · apply coeff_eq_zero_of_nat_le_order hg
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        omega
      · rfl
  · apply MvPowerSeries.ext
    intro e
    change (y0 * MvPowerSeries.X 0 ^ m + y1 * MvPowerSeries.X 1 ^ m).coeff e = g.coeff e
    rw [map_add, coeff_mul_X_pow, coeff_mul_X_pow]
    by_cases h0 : m ≤ e 0
    · have hnotlt : ¬ (e - Finsupp.single (1 : Fin 2) m) 0 < m := by
        simp only [Finsupp.coe_tsub, Pi.sub_apply,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.sub_zero]
        omega
      have hsub0 : e - Finsupp.single (0 : Fin 2) m + Finsupp.single (0 : Fin 2) m = e :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h0)
      rw [if_pos h0]
      have hy0e : y0.coeff (e - Finsupp.single (0 : Fin 2) m) = g.coeff e := by
        change g.coeff (e - Finsupp.single (0 : Fin 2) m + Finsupp.single (0 : Fin 2) m) = g.coeff e
        rw [hsub0]
      have hy1e : y1.coeff (e - Finsupp.single (1 : Fin 2) m) = 0 := by
        change (if (e - Finsupp.single (1 : Fin 2) m) 0 < m then _ else 0) = 0
        exact if_neg hnotlt
      rw [hy0e, hy1e, ite_self, add_zero]
    · have hlt0 : e 0 < m := Nat.lt_of_not_ge h0
      rw [if_neg h0, zero_add]
      by_cases h1 : m ≤ e 1
      · have hlt0' : (e - Finsupp.single (1 : Fin 2) m) 0 < m := by
          simp only [Finsupp.coe_tsub, Pi.sub_apply,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.sub_zero]
          exact hlt0
        have hsub1 : e - Finsupp.single (1 : Fin 2) m + Finsupp.single (1 : Fin 2) m = e :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)
        rw [if_pos h1]
        change (if (e - Finsupp.single (1 : Fin 2) m) 0 < m then
          g.coeff (e - Finsupp.single (1 : Fin 2) m + Finsupp.single (1 : Fin 2) m) else 0) =
            g.coeff e
        rw [if_pos hlt0', hsub1]
      · rw [if_neg h1]
        symm
        apply coeff_eq_zero_of_nat_le_order hg
        omega

private lemma order_pow_sub_pow {a b : MvPowerSeries (Fin 2) R} {p q : ℕ}
    (ha : (p : ℕ∞) ≤ a.order) (hb : (p : ℕ∞) ≤ b.order)
    (hdiff : (q : ℕ∞) ≤ (a - b).order) (k : ℕ) (hk : 1 ≤ k) :
    ((q + (k - 1) * p : ℕ) : ℕ∞) ≤ (a ^ k - b ^ k).order := by
  have hfac : a ^ k - b ^ k = (a - b) * ∑ r ∈ Finset.range k, a ^ r * b ^ (k - 1 - r) := by
    rw [mul_comm, geom_sum₂_mul]
  rw [hfac]
  apply nat_le_order_mul hdiff
  apply nat_le_order_sum
  intro r hr
  have hrlt : r < k := Finset.mem_range.mp hr
  have hsum : r * p + (k - 1 - r) * p = (k - 1) * p := by
    rw [← add_mul]
    congr 1
    omega
  rw [← hsum]
  exact nat_le_order_mul (nat_le_order_pow r ha) (nat_le_order_pow (k - 1 - r) hb)

private lemma order_prod_sub_prod_quad {y Δ : Fin 2 → MvPowerSeries (Fin 2) R} {m j : ℕ}
    (hy : ∀ i, ((m + 1 : ℕ) : ℕ∞) ≤ (y i).order)
    (hΔ : ∀ i, ((m + j + 1 : ℕ) : ℕ∞) ≤ (Δ i).order)
    (k0 k1 : ℕ) (hk : 2 ≤ k0 + k1) :
    ((2 * m + j + 2 : ℕ) : ℕ∞) ≤
      ((y 0 + Δ 0) ^ k0 * (y 1 + Δ 1) ^ k1 - y 0 ^ k0 * y 1 ^ k1).order := by
  have hyΔ : ∀ i, ((m + 1 : ℕ) : ℕ∞) ≤ (y i + Δ i).order := fun i =>
    nat_le_order_add (hy i) (le_trans (Nat.cast_le.mpr (by omega)) (hΔ i))
  have hsplit :
      (y 0 + Δ 0) ^ k0 * (y 1 + Δ 1) ^ k1 - y 0 ^ k0 * y 1 ^ k1 =
        ((y 0 + Δ 0) ^ k0 - y 0 ^ k0) * (y 1 + Δ 1) ^ k1 +
        y 0 ^ k0 * ((y 1 + Δ 1) ^ k1 - y 1 ^ k1) := by ring
  rw [hsplit]
  apply nat_le_order_add
  · by_cases hk0 : k0 = 0
    · simp [hk0, MvPowerSeries.order_zero]
    · have hk0_pos : 1 ≤ k0 := Nat.one_le_iff_ne_zero.mpr hk0
      have h1 := order_pow_sub_pow (hyΔ 0) (hy 0)
        (by rw [add_sub_cancel_left]; exact hΔ 0) k0 hk0_pos
      have h2 := nat_le_order_pow k1 (hyΔ 1)
      have h3 := nat_le_order_mul h1 h2
      refine le_trans ?_ h3
      apply Nat.cast_le.mpr
      have hge : 1 ≤ (k0 - 1) + k1 := by omega
      have hmul : (k0 - 1) * (m + 1) + k1 * (m + 1) = ((k0 - 1) + k1) * (m + 1) :=
        (add_mul _ _ _).symm
      nlinarith
  · by_cases hk1 : k1 = 0
    · simp [hk1, MvPowerSeries.order_zero]
    · have hk1_pos : 1 ≤ k1 := Nat.one_le_iff_ne_zero.mpr hk1
      have h1 := nat_le_order_pow k0 (hy 0)
      have h2 := order_pow_sub_pow (hyΔ 1) (hy 1)
        (by rw [add_sub_cancel_left]; exact hΔ 1) k1 hk1_pos
      have h3 := nat_le_order_mul h1 h2
      refine le_trans ?_ h3
      apply Nat.cast_le.mpr
      have hge : 1 ≤ k0 + (k1 - 1) := by omega
      have hmul : k0 * (m + 1) + (k1 - 1) * (m + 1) = (k0 + (k1 - 1)) * (m + 1) :=
        (add_mul _ _ _).symm
      nlinarith

private lemma subst_quad_zero {H : MvPowerSeries (Fin 2 ⊕ Fin 2) R}
    (hH : IsAtLeastQuadraticInY H) :
    MvPowerSeries.subst (Sum.elim (MvPowerSeries.X (R := R)) (0 : Fin 2 → MvPowerSeries (Fin 2) R))
      H = 0 := by
  have hsub : MvPowerSeries.HasSubst
      (Sum.elim (MvPowerSeries.X (R := R)) (0 : Fin 2 → MvPowerSeries (Fin 2) R)) :=
    hasSubst_of_order_ge_one 0 (fun _ => by simp [MvPowerSeries.order_zero])
  ext e
  rw [MvPowerSeries.coeff_subst hsub H e, map_zero]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  by_cases hd : d (Sum.inr 0) + d (Sum.inr 1) < 2
  · rw [hH d hd, zero_smul]
  · have hpos : 0 < d (Sum.inr 0) ∨ 0 < d (Sum.inr 1) := by omega
    have hprod0 : (d.prod fun s k =>
        (Sum.elim (MvPowerSeries.X (R := R)) (0 : Fin 2 → MvPowerSeries (Fin 2) R) s) ^ k) = 0 := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rw [Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]
      rcases hpos with h0 | h1
      · simp [zero_pow (Nat.ne_of_gt h0)]
      · simp [zero_pow (Nat.ne_of_gt h1)]
    rw [hprod0, map_zero, smul_zero]

private lemma order_subst_quad_sub {H : MvPowerSeries (Fin 2 ⊕ Fin 2) R}
    (hH : IsAtLeastQuadraticInY H) {m j : ℕ}
    {y Δ : Fin 2 → MvPowerSeries (Fin 2) R}
    (hy : ∀ i, ((m + 1 : ℕ) : ℕ∞) ≤ (y i).order)
    (hΔ : ∀ i, ((m + j + 1 : ℕ) : ℕ∞) ≤ (Δ i).order) :
    ((2 * m + j + 2 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.subst (Sum.elim MvPowerSeries.X (y + Δ)) H -
        MvPowerSeries.subst (Sum.elim MvPowerSeries.X y) H).order := by
  have hy1 : ∀ i, (1 : ℕ∞) ≤ (y i).order := fun i =>
    le_trans (Nat.cast_le.mpr (by omega)) (hy i)
  have hyΔ1 : ∀ i, (1 : ℕ∞) ≤ ((y + Δ) i).order := fun i =>
    nat_le_order_add (hy1 i) (le_trans (Nat.cast_le.mpr (by omega)) (hΔ i))
  have hsub1 := hasSubst_of_order_ge_one y hy1
  have hsub2 := hasSubst_of_order_ge_one (y + Δ) hyΔ1
  rw [nat_le_order_iff]
  intro e he
  rw [map_sub, MvPowerSeries.coeff_subst hsub2 H e, MvPowerSeries.coeff_subst hsub1 H e,
    sub_eq_zero]
  congr 1
  ext d
  by_cases hd : d (Sum.inr 0) + d (Sum.inr 1) < 2
  · rw [hH d hd, zero_smul, zero_smul]
  · congr 1
    have hk : 2 ≤ d (Sum.inr 0) + d (Sum.inr 1) := Nat.le_of_not_lt hd
    have hprod_eq : ∀ a : Fin 2 → MvPowerSeries (Fin 2) R,
        (d.prod fun s k => (Sum.elim (MvPowerSeries.X (R := R)) a s) ^ k) =
          (MvPowerSeries.X (0 : Fin 2) ^ d (Sum.inl 0) *
            MvPowerSeries.X (1 : Fin 2) ^ d (Sum.inl 1)) *
          (a 0 ^ d (Sum.inr 0) * a 1 ^ d (Sum.inr 1)) := by
      intro a
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type,
        Fin.prod_univ_two, Fin.prod_univ_two]
      rfl
    rw [hprod_eq (y + Δ), hprod_eq y]
    rw [← sub_eq_zero, ← map_sub]
    have hfac :
        (MvPowerSeries.X (0 : Fin 2) ^ d (Sum.inl 0) *
          MvPowerSeries.X (1 : Fin 2) ^ d (Sum.inl 1)) *
          ((y + Δ) 0 ^ d (Sum.inr 0) * (y + Δ) 1 ^ d (Sum.inr 1)) -
        (MvPowerSeries.X (0 : Fin 2) ^ d (Sum.inl 0) *
          MvPowerSeries.X (1 : Fin 2) ^ d (Sum.inl 1)) *
          (y 0 ^ d (Sum.inr 0) * y 1 ^ d (Sum.inr 1)) =
        (MvPowerSeries.X (0 : Fin 2) ^ d (Sum.inl 0) *
          MvPowerSeries.X (1 : Fin 2) ^ d (Sum.inl 1)) *
          ((y 0 + Δ 0) ^ d (Sum.inr 0) * (y 1 + Δ 1) ^ d (Sum.inr 1) -
            y 0 ^ d (Sum.inr 0) * y 1 ^ d (Sum.inr 1)) := by
      simp only [Pi.add_apply]
      ring
    rw [hfac]
    apply coeff_eq_zero_of_nat_le_order _ he
    have hord := order_prod_sub_prod_quad hy hΔ (d (Sum.inr 0)) (d (Sum.inr 1)) hk
    have h0 : ((0 : ℕ) : ℕ∞) ≤
        (MvPowerSeries.X (0 : Fin 2) ^ d (Sum.inl 0) *
          MvPowerSeries.X (1 : Fin 2) ^ d (Sum.inl 1) : MvPowerSeries (Fin 2) R).order :=
      bot_le
    simpa using nat_le_order_mul h0 hord

private lemma solve_benchmark_equation (m : ℕ)
    (H : MvPowerSeries (Fin 2 ⊕ Fin 2) R) (p : MvPowerSeries (Fin 2) R)
    (hH : IsAtLeastQuadraticInY H)
    (hp : ((2 * m + 1 : ℕ) : ℕ∞) ≤ p.order) :
    ∃ y : Fin 2 → MvPowerSeries (Fin 2) R,
      (∀ i : Fin 2, ((m + 1 : ℕ) : ℕ∞) ≤ (y i).order) ∧
      MvPowerSeries.subst (Sum.elim MvPowerSeries.X y) H +
        y 0 * (MvPowerSeries.X (0 : Fin 2)) ^ m +
        y 1 * (MvPowerSeries.X (1 : Fin 2)) ^ m + p = 0 := by
  let L : Multiplicative (Fin 2 → MvPowerSeries (Fin 2) R) →*
      Multiplicative (MvPowerSeries (Fin 2) R) :=
    { toFun := fun y => Multiplicative.ofAdd
        (Multiplicative.toAdd y 0 * (MvPowerSeries.X (0 : Fin 2)) ^ m +
          Multiplicative.toAdd y 1 * (MvPowerSeries.X (1 : Fin 2)) ^ m)
      map_one' := by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
        congr 1
        simp
      map_mul' := fun a b => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
        congr 1
        simp only [toAdd_mul, toAdd_ofAdd, Pi.add_apply]
        ring }
  let F : NormalFiltration (Multiplicative (Fin 2 → MvPowerSeries (Fin 2) R)) :=
    { val := fun j =>
        { carrier := { y | ∀ i : Fin 2, ((m + j + 1 : ℕ) : ℕ∞) ≤
            (Multiplicative.toAdd y i).order }
          one_mem' := fun _ => by simp [MvPowerSeries.order_zero]
          mul_mem' := fun ha hb i => nat_le_order_add (ha i) (hb i)
          inv_mem' := fun ha i => by
            rw [toAdd_inv, Pi.neg_apply, MvPowerSeries.order_neg]
            exact ha i }
      antitone := fun j y hy i => le_trans (Nat.cast_le.mpr (by omega)) (hy i)
      normal := fun j => Subgroup.normal_of_isMulCommutative _
      comm_le := fun j a _ b _ => by
        have h1 : a * b * a⁻¹ * b⁻¹ = 1 := by
          rw [mul_comm a b, mul_assoc b a a⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
        rw [h1]
        exact fun _ => by simp [MvPowerSeries.order_zero] }
  let Hmap : Multiplicative (Fin 2 → MvPowerSeries (Fin 2) R) →
      Multiplicative (MvPowerSeries (Fin 2) R) := fun y =>
    Multiplicative.ofAdd (MvPowerSeries.subst (Sum.elim MvPowerSeries.X (Multiplicative.toAdd y)) H)
  have hSep : IsSeparated F := by
    intro x hx
    apply Multiplicative.toAdd.injective
    ext i d
    have h := hx (d 0 + d 1) i
    exact coeff_eq_zero_of_nat_le_order h (by omega)
  have hComp : IsFilteredComplete F := by
    refine ⟨hSep, ?_⟩
    intro s hs
    let x : Multiplicative (Fin 2 → MvPowerSeries (Fin 2) R) :=
      Multiplicative.ofAdd (fun i d => (Multiplicative.toAdd (s (d 0 + d 1)) i).coeff d)
    have hstab : ∀ i : Fin 2, ∀ d : Fin 2 →₀ ℕ, ∀ n : ℕ, d 0 + d 1 ≤ n →
        (Multiplicative.toAdd (s n) i).coeff d =
          (Multiplicative.toAdd (s (d 0 + d 1)) i).coeff d := by
      intro i d n hle
      induction n, hle using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have hstep : ((m + k + 1 : ℕ) : ℕ∞) ≤
            (Multiplicative.toAdd (s (k + 1) * (s k)⁻¹) i).order := hs k i
        have hsub : (Multiplicative.toAdd (s (k + 1)) i - Multiplicative.toAdd (s k) i).coeff d =
            0 := by
          apply coeff_eq_zero_of_nat_le_order _ (by omega : d 0 + d 1 < m + k + 1)
          rw [sub_eq_add_neg]
          simpa only [toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply] using hstep
        rw [map_sub, sub_eq_zero] at hsub
        rw [hsub, ih]
    refine ⟨x, ?_⟩
    intro k
    refine ⟨m + k + 1, ?_⟩
    intro n hn i
    change ((m + k + 1 : ℕ) : ℕ∞) ≤ (Multiplicative.toAdd (x * (s n)⁻¹) i).order
    rw [toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, nat_le_order_iff]
    intro d hd
    rw [map_sub, sub_eq_zero]
    have hxd : (Multiplicative.toAdd x i).coeff d =
        (Multiplicative.toAdd (s (d 0 + d 1)) i).coeff d := rfl
    rw [hxd]
    exact (hstab i d n (by omega)).symm
  have hImgSep : IsImageSeparated L F := by
    intro w hw
    apply Multiplicative.toAdd.injective
    ext d
    rcases hw (d 0 + d 1) with ⟨y, hy, rfl⟩
    have hord : ((2 * m + (d 0 + d 1) + 1 : ℕ) : ℕ∞) ≤ (Multiplicative.toAdd (L y)).order := by
      have h0 : ((2 * m + (d 0 + d 1) + 1 : ℕ) : ℕ∞) ≤
          (Multiplicative.toAdd y 0 * (MvPowerSeries.X (0 : Fin 2)) ^ m).order := by
        have h := nat_le_order_mul (hy 0) (order_X_pow (R := R) 0 m)
        exact le_trans (Nat.cast_le.mpr (by omega)) h
      have h1 : ((2 * m + (d 0 + d 1) + 1 : ℕ) : ℕ∞) ≤
          (Multiplicative.toAdd y 1 * (MvPowerSeries.X (1 : Fin 2)) ^ m).order := by
        have h := nat_le_order_mul (hy 1) (order_X_pow (R := R) 1 m)
        exact le_trans (Nat.cast_le.mpr (by omega)) h
      exact nat_le_order_add h0 h1
    exact coeff_eq_zero_of_nat_le_order hord (by omega)
  have hHO : IsHigherOrder L F Hmap := by
    refine ⟨?_, ?_⟩
    · show Multiplicative.ofAdd _ = 1
      change Multiplicative.ofAdd
        (MvPowerSeries.subst (Sum.elim MvPowerSeries.X (0 : Fin 2 → MvPowerSeries (Fin 2) R)) H) =
        Multiplicative.ofAdd 0
      rw [subst_quad_zero hH]
    · intro y hy0 j d hdj
      have hord : ((2 * m + (j + 1) + 1 : ℕ) : ℕ∞) ≤
          (MvPowerSeries.subst
              (Sum.elim MvPowerSeries.X (Multiplicative.toAdd y + Multiplicative.toAdd d)) H -
            MvPowerSeries.subst
              (Sum.elim MvPowerSeries.X (Multiplicative.toAdd y)) H).order := by
        simpa [Nat.add_assoc] using order_subst_quad_sub hH hy0 hdj
      rcases split_into_L m (j + 1) _ hord with ⟨u, hu, hu_eq⟩
      refine ⟨Multiplicative.ofAdd u, hu, ?_⟩
      apply Multiplicative.toAdd.injective
      change u 0 * (MvPowerSeries.X (0 : Fin 2)) ^ m + u 1 * (MvPowerSeries.X (1 : Fin 2)) ^ m =
        -(MvPowerSeries.subst (Sum.elim MvPowerSeries.X (Multiplicative.toAdd y)) H) +
          MvPowerSeries.subst
            (Sum.elim MvPowerSeries.X (Multiplicative.toAdd y + Multiplicative.toAdd d)) H
      rw [hu_eq, neg_add_eq_sub]
  rcases exists_quasiGoodSolution L F Hmap hComp hImgSep hHO with ⟨ySol, hySol0, _, hySolve, _⟩
  have hnegp : ((2 * m + 0 + 1 : ℕ) : ℕ∞) ≤ (-p).order := by
    rw [MvPowerSeries.order_neg]
    simpa using hp
  rcases split_into_L m 0 (-p) hnegp with ⟨v0, hv0_ord, hv0_eq⟩
  have hv0_mem : Multiplicative.ofAdd v0 ∈ F.val 0 := fun i => by
    simpa using hv0_ord i
  let yFinal : Fin 2 → MvPowerSeries (Fin 2) R :=
    Multiplicative.toAdd (ySol (Multiplicative.ofAdd v0))
  refine ⟨yFinal, ?_, ?_⟩
  · intro i
    simpa [F, yFinal] using hySol0 (Multiplicative.ofAdd v0) hv0_mem i
  · have hEq := congrArg Multiplicative.toAdd (hySolve (Multiplicative.ofAdd v0) hv0_mem)
    have hEq' :
        (yFinal 0 * (MvPowerSeries.X (0 : Fin 2)) ^ m +
          yFinal 1 * (MvPowerSeries.X (1 : Fin 2)) ^ m) +
        MvPowerSeries.subst (Sum.elim MvPowerSeries.X yFinal) H = -p := by
      have hL : Multiplicative.toAdd (L (Multiplicative.ofAdd v0)) = -p := hv0_eq
      rw [hL] at hEq
      have hLHS :
          Multiplicative.toAdd (L (ySol (Multiplicative.ofAdd v0)) *
            Hmap (ySol (Multiplicative.ofAdd v0))) =
          (yFinal 0 * (MvPowerSeries.X (0 : Fin 2)) ^ m +
            yFinal 1 * (MvPowerSeries.X (1 : Fin 2)) ^ m) +
          MvPowerSeries.subst (Sum.elim MvPowerSeries.X yFinal) H := by
        rw [toAdd_mul]
        rfl
      rw [← hLHS]
      exact hEq
    linear_combination hEq'

end PowerSeriesApp

/-! ### Part 3: Strictness beyond Tougeron's condition for `m ≥ 3` -/

section TougeronStrictness

private lemma exists_outside_tougeron {R : Type} [CommRing R] [Nontrivial R] (m : ℕ) (hm : 3 ≤ m) :
    ∃ p : MvPowerSeries (Fin 2) R,
      ((2 * m + 1 : ℕ) : ℕ∞) ≤ p.order ∧
      p ∉ (Ideal.span {(MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) ^ m,
        (MvPowerSeries.X (1 : Fin 2)) ^ m}) ^ 2 := by
  let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 (2 * m - 1) + Finsupp.single 1 2
  let p : MvPowerSeries (Fin 2) R := MvPowerSeries.monomial e0 (1 : R)
  refine ⟨p, ?_, ?_⟩
  · rw [MvPowerSeries.order_monomial_of_ne_zero (one_ne_zero (α := R)), degree_fin2]
    have hdeg : e0 0 + e0 1 = 2 * m + 1 := by
      simp only [e0, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      omega
    rw [hdeg]
  · let S : Ideal (MvPowerSeries (Fin 2) R) :=
      { carrier := { g | ∀ e : Fin 2 →₀ ℕ, e 0 < 2 * m → e 1 < m → g.coeff e = 0 }
        zero_mem' := fun _ _ _ => map_zero _
        add_mem' := fun {a b} ha hb e h0 h1 => by
          rw [map_add, ha e h0 h1, hb e h0 h1, add_zero]
        smul_mem' := fun c {g} hg e h0 h1 => by
          change (c * g).coeff e = 0
          rw [MvPowerSeries.coeff_mul]
          apply Finset.sum_eq_zero
          intro x hx
          have hsum : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have hx20 : x.2 0 < 2 * m := by
            have : x.1 0 + x.2 0 = e 0 := by rw [← hsum]; rfl
            omega
          have hx21 : x.2 1 < m := by
            have : x.1 1 + x.2 1 = e 1 := by rw [← hsum]; rfl
            omega
          rw [hg x.2 hx20 hx21, mul_zero] }
    have hle : (Ideal.span {(MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) ^ m,
        (MvPowerSeries.X (1 : Fin 2)) ^ m}) ^ 2 ≤ S := by
      rw [sq, Ideal.span_mul_span, Ideal.span_le]
      rintro g ⟨a, ha, b, hb, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      intro e h0 h1
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> dsimp only
      · rw [← pow_add, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, if_neg]
        intro heq
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        simp at this
        omega
      · rw [coeff_mul_X_pow, if_neg (by omega)]
      · rw [mul_comm, coeff_mul_X_pow, if_neg (by omega)]
      · rw [coeff_mul_X_pow, if_neg (by omega)]
    intro hp_mem
    have hpS := hle hp_mem e0
      (by
        simp only [e0, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        omega)
      (by
        simp only [e0, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        omega)
    have hcoeff : p.coeff e0 = 1 := by
      simp [p]
    rw [hcoeff] at hpS
    exact one_ne_zero hpS

end TougeronStrictness

end OMA.P_mo_169260

theorem OMA.solution : type_of% @OMA.S_mo_169260.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V W _ _ L F H
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_169260.exists_quasiGoodOBO L F H
    · exact OMA.P_mo_169260.exists_goodOBO L F H
    · exact OMA.P_mo_169260.higherOrder_of_goodOBO L F H
    · intro hComp hImgSep hH
      exact ⟨OMA.P_mo_169260.exists_quasiGoodSolution L F H hComp hImgSep hH,
        OMA.P_mo_169260.exists_goodSolution L F H hComp hImgSep hH⟩
  · intro R _ m H p hH hp
    exact OMA.P_mo_169260.solve_benchmark_equation m H p hH hp
  · intro R _ _ m hm
    exact OMA.P_mo_169260.exists_outside_tougeron m hm
