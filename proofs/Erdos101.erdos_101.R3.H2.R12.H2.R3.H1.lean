import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R3

/-! Ordered block extraction for a dense family of four-point lines. -/
open EuclideanGeometry
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R3_H2_R12

private lemma project_rank (T : Finset ℝ²) :
    ∃ (f : ℝ² →ₗ[ℝ] ℝ) (r : ℝ² → ℕ),
      Set.InjOn r T ∧ (∀ p ∈ T, r p < T.card) ∧
      ∀ p ∈ T, ∀ q ∈ T, r p < r q → f p < f q := by
  classical
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun e : ↥T.offDiag => e.val.1 - e.val.2)
    (fun e => sub_ne_zero.mpr (Finset.mem_offDiag.mp e.property).2.2)
  have inj : Set.InjOn f T := by
    intro p hp q hq he
    by_contra hn
    exact hf ⟨(p,q), Finset.mem_offDiag.mpr ⟨hp,hq,hn⟩⟩ (by simp [map_sub, he])
  let S := T.image f
  let iso := S.orderIsoOfFin (Finset.card_image_of_injOn inj)
  let r (p : ℝ²) := if h : f p ∈ S then ((iso.symm ⟨f p,h⟩).val) else 0
  have hr (p) (hp : p ∈ T) : r p = (iso.symm ⟨f p, Finset.mem_image_of_mem f hp⟩).val :=
    dif_pos (Finset.mem_image_of_mem f hp)
  refine ⟨f,r,?_,?_,?_⟩
  · intro p hp q hq he
    rw [hr p hp, hr q hq] at he
    exact inj hp hq (congrArg Subtype.val (iso.symm.injective (Fin.ext he)))
  · intro p hp
    rw [hr p hp]
    exact Fin.isLt _
  · intro p hp q hq hlt
    rw [hr p hp, hr q hq] at hlt
    exact iso.symm.lt_iff_lt.mp (show _ < _ from hlt)

private lemma popular {α β : Type*} [Fintype β] [Nonempty β] [DecidableEq β] (S : Finset α) (g : α → β) :
    ∃ b, S.card ≤ Fintype.card β * (S.filter fun a => g a = b).card := by
  classical
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ
    (fun b => (S.filter fun a => g a = b).card) Finset.univ_nonempty
  refine ⟨b, ?_⟩
  calc
    S.card = ∑ i : β, (S.filter fun a => g a = i).card := by
      simpa using (Finset.sum_card_fiberwise_eq_card_filter S Finset.univ g).symm
    _ ≤ ∑ _i : β, (S.filter fun a => g a = b).card :=
      Finset.sum_le_sum fun i hi => hb i hi
    _ = _ := by simp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3.H1 := by
  classical
  intro s hs
  let m := 8*s
  have hm : 0 < m := by dsimp [m]; omega
  let : NeZero m := ⟨hm.ne'⟩
  refine ⟨4*s*m^4, m, ?_⟩
  intro T A hsize hA hd
  obtain ⟨f,r,hinj,hr,hord⟩ := project_rank T
  let w := T.card / m + 1
  have hw : 0 < w := Nat.succ_pos _
  have cover : T.card < m*w := by
    dsimp [w]
    have := Nat.mod_lt T.card hm
    have := Nat.mod_add_div T.card m
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have budget : 4*s*w ≤ T.card := by
    have h := Nat.div_mul_le_self T.card m
    dsimp [m] at h hsize
    dsimp [w,m]
    nlinarith
  let P (L : ↥A) := T.filter fun p => p ∈ L.val
  have hP (L : ↥A) : (P L).card = 4 := four_points (hA _ L.property)
  have hI (L : ↥A) : Set.InjOn r (P L) :=
    hinj.mono (Finset.filter_subset _ _)
  let rank (L : ↥A) := ((P L).image r).orderEmbOfFin
    ((Finset.card_image_of_injOn (hI L)).trans (hP L))
  have rex (L : ↥A) (i : Fin 4) : ∃ p ∈ P L, r p = rank L i :=
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ _ _)
  choose p hp hpr using rex
  have pt (L : ↥A) i : p L i ∈ T := (Finset.mem_filter.mp (hp L i)).1
  have pl (L : ↥A) i : p L i ∈ L.val := (Finset.mem_filter.mp (hp L i)).2
  have rlt (L : ↥A) i : rank L i < T.card := hpr L i ▸ hr _ (pt L i)
  let pat (L : ↥A) (i : Fin 4) : Fin m := ⟨rank L i / w,
    (Nat.div_lt_iff_lt_mul hw).mpr ((rlt L i).trans cover)⟩
  have uniq {L K : ↥A} {i j a b : Fin 4} (hne : i ≠ j)
      (h : rank L i = rank K a) (h' : rank L j = rank K b) : L = K := by
    have e := hinj (pt L i) (pt K a) ((hpr L i).trans (h.trans (hpr K a).symm))
    have e' := hinj (pt L j) (pt K b) ((hpr L j).trans (h'.trans (hpr K b).symm))
    have ne : p L i ≠ p L j := fun eq => hne ((rank L).injective
      ((hpr L i).symm.trans ((congrArg r eq).trans (hpr L j))))
    apply Subtype.ext
    exact (line_through (hA _ L.property) (pl L i) (pl L j) ne).symm.trans
      (line_through (hA _ K.property) (e ▸ pl K a) (e' ▸ pl K b) ne)
  let good := Finset.univ.filter fun L : ↥A => StrictMono (pat L)
  let bad := Finset.univ.filter fun L : ↥A => ¬ StrictMono (pat L)
  have collide (L : ↥bad) : ∃ i j, i < j ∧ pat L.val i = pat L.val j := by
    have h := (Finset.mem_filter.mp L.property).2
    change ¬ ∀ ⦃i j⦄, i < j → pat L.val i < pat L.val j at h
    push Not at h
    obtain ⟨i,j,hij,hji⟩ := h
    exact ⟨i,j,hij,le_antisymm (Nat.div_le_div_right ((rank L.val).monotone hij.le)) hji⟩
  choose i j hij heq using collide
  let code (L : ↥bad) : Fin T.card × Fin w :=
    (⟨rank L.val (i L), rlt _ _⟩, ⟨rank L.val (j L) % w, Nat.mod_lt _ hw⟩)
  have hbad : bad.card ≤ T.card*w := by
    have hc : Function.Injective code := by
      intro L K eq
      have e := congrArg (fun x : Fin T.card × Fin w => x.1.val) eq
      have e' := congrArg (fun x : Fin T.card × Fin w => x.2.val) eq
      change rank L.val (i L) = rank K.val (i K) at e
      change rank L.val (j L) % w = rank K.val (j K) % w at e'
      apply Subtype.ext
      apply uniq (hij L).ne e
      have d := congrArg Fin.val (heq L)
      have d' := congrArg Fin.val (heq K)
      change rank L.val (i L) / w = rank L.val (j L) / w at d
      change rank K.val (i K) / w = rank K.val (j K) / w at d'
      have hh := d.symm.trans ((congrArg (· / w) e).trans d')
      exact (Nat.mod_add_div _ w).symm.trans (by rw [e', hh, Nat.mod_add_div])
    simpa using Fintype.card_le_of_injective code hc
  have split : good.card + bad.card = A.card := by
    simpa [good,bad] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ↥A)) (fun L => StrictMono (pat L))
  have many : T.card^2 ≤ 4*s*good.card := by
    have h := Nat.mul_le_mul_left (4*s) hbad
    have h' := Nat.mul_le_mul_left T.card budget
    rw [← split] at hd
    nlinarith
  obtain ⟨b,hb⟩ := popular good pat
  let G := good.filter fun L => pat L = b
  change good.card ≤ Fintype.card (Fin 4 → Fin m) * G.card at hb
  simp only [Fintype.card_fun, Fintype.card_fin] at hb
  have gpos : G.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have : G.card = 0 := by omega
    rw [this, Nat.mul_zero] at hb
    have : good.card = 0 := by omega
    rw [this, Nat.mul_zero] at many
    nlinarith
  obtain ⟨L,hL⟩ := gpos
  obtain ⟨hl,he⟩ := Finset.mem_filter.mp hL
  have mono : StrictMono b := he ▸ (Finset.mem_filter.mp hl).2
  let U (i : Fin 4) := T.filter fun x => r x / w = (b i).val
  refine ⟨f,U,fun _ => Finset.filter_subset _ _, ?_, ?_⟩
  · intro i j lt x hx y hy
    obtain ⟨xt, ex⟩ := Finset.mem_filter.mp hx
    obtain ⟨yt, ey⟩ := Finset.mem_filter.mp hy
    apply hord _ xt _ yt
    by_contra! rev
    have h := Nat.div_le_div_right (c := w) rev
    rw [ex,ey] at h
    exact (not_le_of_gt (mono lt)) h
  · have ub {K : ↥A} (hk : K ∈ G) (i) : p K i ∈ U i := by
      apply Finset.mem_filter.mpr
      refine ⟨pt _ _, ?_⟩
      rw [hpr]
      exact congrArg Fin.val (congrFun (Finset.mem_filter.mp hk).2 i)
    apply (many.trans (Nat.mul_le_mul_left _ hb)).trans
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card_of_injOn (fun K : ↥A => (p K 0, p K 3))
    · intro K hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ub hk 0,ub hk 3⟩,
        K.val,K.property,pl K 0,pl K 3,⟨_,ub hk 1,pl K 1⟩,⟨_,ub hk 2,pl K 2⟩⟩
    · intro K _ J _ eq
      apply uniq (i := 0) (j := 3) (a := 0) (b := 3) (by decide)
      · simpa only [← hpr] using congrArg (fun x : ℝ² × ℝ² => r x.1) eq
      · simpa only [← hpr] using congrArg (fun x : ℝ² × ℝ² => r x.2) eq
