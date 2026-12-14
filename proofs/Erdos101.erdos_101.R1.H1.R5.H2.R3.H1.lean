import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3
import Mathlib
/-! Ordered block extraction for @bennybuoy. Trace counting follows #88169 and @DPS0340. Rank partition and loss bound from #70040.H1. -/
open EuclideanGeometry Finset
open scoped Classical
private def Group881 : Prop :=
∀ k : ℕ, ∀ P : Fin k → Finset ℝ², ∀ S T : Finset ℝ², ∀ F : Finset (Finset ℝ²),
    F.Nonempty → (∀ i, P i ⊆ S) → (∀ p ∈ S, ∃ i, p ∈ P i) →
    (∀ i j : Fin k, i < j → ∀ p ∈ P i, ∀ q ∈ P j, p 0 < q 0) →
    (∀ e ∈ F, e ⊆ S ∧ e.card = 4 ∧ (e ∩ T).Nonempty) →
    (∀ e ∈ F, ∀ i, (e ∩ P i).card ≤ 1) →
    (∀ e ∈ F, ∀ f ∈ F, e ≠ f → (e ∩ f).card ≤ 1) →
    ∃ A B C D : Finset ℝ², A ⊆ T ∧ B ⊆ S ∧ C ⊆ S ∧ D ⊆ S ∧
      [A, B, C, D].Nodup ∧
      (∀ U ∈ [A, B, C, D], ∀ V ∈ [A, B, C, D], U ≠ V →
        (∀ u ∈ U, ∀ v ∈ V, u 0 < v 0) ∨ (∀ u ∈ U, ∀ v ∈ V, v 0 < u 0)) ∧
      F.card ≤ k ^ 4 * ((A ×ˢ B).filter (fun ab => ∃ u ∈ C, ∃ v ∈ D,
        {ab.1, ab.2, u, v} ∈ F)).card
private def Traces881 : Prop :=
∀ τ : ℝ, 0 < τ → ∀ S T : Finset ℝ², T ⊆ S →
    NonCollinearFor 5 (S : Set ℝ²) → τ * S.card ≤ T.card →
    (∀ p ∈ T, ∃ Ls : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ Ls.card ∧
      ∀ L ∈ Ls, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ E : Finset (Finset ℝ²), (τ ^ 2 / 4) * S.card ^ 2 ≤ E.card ∧
      (∀ e ∈ E, e ⊆ S ∧ e.card = 4 ∧ (e ∩ T).Nonempty) ∧
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) ∧
      ∀ e ∈ E, Collinear ℝ (e : Set ℝ²)
private lemma line_eq_of_two_pts {S : Finset ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q)
    (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma card_inter_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_filter, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private theorem traces : Traces881 := by
  classical
  intro τ hτ S T hTS _ hsize hstars
  let F := (four_lines_finite S).toFinset.filter
    (fun L => ∃ p ∈ T, p ∈ L)
  let tr (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have valid {L} (hL : L ∈ F) : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL).1
  have four {L} (hL : L ∈ F) : (tr L).card = 4 := card_inter_eq_four (valid hL)
  have unique {L M} (hL : L ∈ F) (hM : M ∈ F)
      (h : 1 < (tr L ∩ tr M).card) : L = M := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h
    exact line_eq_of_two_pts (valid hL) (valid hM) hpq
      (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hq).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).2
  refine ⟨F.image tr, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · have degree (p) (hp : p ∈ T) :
          τ * S.card ≤ ((F.filter (fun L => p ∈ L)).card : ℝ) := by
        obtain ⟨A, hA, ha⟩ := hstars p hp
        apply hA.trans
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro L hL
        obtain ⟨hi, hv⟩ := ha L hL
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(four_lines_finite S).mem_toFinset.mpr hv, p, hp, hi⟩, hi⟩
      have upper : (∑ p ∈ T, (F.filter (fun L => p ∈ L)).card) ≤ 4 * F.card := by
        calc
          _ = ∑ L ∈ F, (T.filter (fun p => p ∈ L)).card :=
            (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)).symm
          _ ≤ ∑ _L ∈ F, 4 := Finset.sum_le_sum fun L hL =>
            (Finset.card_le_card (Finset.filter_subset_filter _ hTS)).trans (four hL).le
          _ = _ := by simp [mul_comm]
      have bound : (∑ p ∈ T, ((F.filter (fun L => p ∈ L)).card : ℝ)) ≤ 4 * F.card := by
        exact_mod_cast upper
      have lower := Finset.sum_le_sum degree
      simp only [Finset.sum_const, nsmul_eq_mul] at lower
      nlinarith only [mul_le_mul_of_nonneg_right hsize (show 0 ≤ τ * S.card by positivity),
        lower, bound]
    · intro L hL M hM he
      apply unique hL hM
      rw [← he, Finset.inter_self, four hL]
      decide
  · rintro _ he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨p, hp, hi⟩ := (Finset.mem_filter.mp hL).2
    exact ⟨Finset.filter_subset _ _, four hL,
      p, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hTS hp, hi⟩, hp⟩⟩
  · intro e he f hf hne
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hf
    exact le_of_not_gt fun h => hne (congrArg tr (unique hL hM h))
  · intro e he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a, _, b, _, _, h⟩ := (valid hL).1
    have col : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
      rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
      refine ⟨b -ᵥ a, fun x hx => ?_⟩
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
    rw [h] at col
    exact col.subset fun x hx => (Finset.mem_filter.mp hx).2
private theorem axis {α : Type} (T : Finset α) (u : α → ℝ) (m : ℕ) (hm : 0 < m)
    (hn : 0 < T.card) : ∃ b : α → Fin m,
    (∀ p ∈ T, ∀ q ∈ T, b p < b q → u p < u q) ∧
    ∀ p ∈ T, (T.filter (fun q => u q < u p ∧ b q = b p)).card ≤ T.card / m + 1 := by
  classical
  let below := fun p => T.filter (fun q => u q < u p)
  let rk := fun p => (below p).card
  have mono {p q} (h : u p ≤ u q) : below p ⊆ below q :=
    fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans_le h⟩
  have lt (p) (hp : p ∈ T) : rk p < T.card := by
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,?_⟩)
    exact fun eq => (lt_irrefl (u p)) (mem_filter.mp (eq.symm ▸ hp : p ∈ T.filter (fun q => u q < u p))).2
  let b : α → Fin m := fun p => if hp : p ∈ T then
    ⟨rk p*m/T.card,(Nat.div_lt_iff_lt_mul hn).mpr (by rw [Nat.mul_comm m T.card]; exact Nat.mul_lt_mul_of_pos_right (lt p hp) hm)⟩
    else ⟨0,hm⟩
  have val p (hp : p ∈ T) : (b p).val = rk p*m/T.card := by simp [b,hp]
  refine ⟨b,?_,?_⟩
  · intro p hp q hq h
    by_contra! fail
    have le := Nat.div_le_div_right (c := T.card) (Nat.mul_le_mul_right m (card_le_card (mono fail)))
    exact (not_le_of_gt h) (by simpa only [Fin.le_def,val p hp,val q hq,rk] using le)
  · intro p hp
    let F := T.filter (fun q => u q < u p ∧ b q = b p)
    by_cases hF : F.Nonempty
    swap
    · change F.card ≤ _
      simp [not_nonempty_iff_eq_empty.mp hF]
    obtain ⟨q,hq,minq⟩ := F.exists_min_image u hF
    have hqT := (mem_filter.mp hq).1
    have hqp := (mem_filter.mp hq).2
    have sub : F ⊆ below p \ below q := by
      intro z hz
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩,
        fun h => (not_lt_of_ge (minq z hz)) (mem_filter.mp h).2⟩
    have diff := card_le_card sub
    rw [card_sdiff_of_subset (mono hqp.1.le)] at diff
    change F.card ≤ rk p - rk q at diff
    have same : rk p*m/T.card = rk q*m/T.card := by rw [←val p hp,←val q hqT,hqp.2]
    have upper := Nat.lt_mul_div_succ (rk p*m) hn
    have lower := Nat.div_mul_le_self (rk q*m) T.card
    rw [same] at upper
    have hr : rk q ≤ rk p := card_le_card (mono hqp.1.le)
    have small : (rk p-rk q)*m ≤ T.card := by
      rw [Nat.sub_mul, tsub_le_iff_right]; nlinarith only [upper,lower]
    exact diff.trans ((Nat.le_div_iff_mul_le hm).mpr small |>.trans (Nat.le_succ _))

private theorem badCount {α ι : Type} (T : Finset α) (I : Finset ι) (edge : ι → Finset α)
    (u : α → ℝ) (m : ℕ) (b : α → Fin m) (C : ℕ)
    (sub : ∀ l ∈ I, edge l ⊆ T)
    (inj : ∀ l ∈ I, Set.InjOn u (edge l))
    (lin : ∀ l ∈ I, ∀ t ∈ I, ∀ p ∈ edge l, ∀ q ∈ edge l, p ≠ q → p ∈ edge t → q ∈ edge t → l=t)
    (cap : ∀ p ∈ T, (T.filter (fun q => u q < u p ∧ b q = b p)).card ≤ C) :
    (I.filter (fun l => ¬ Set.InjOn b (edge l))).card ≤ T.card*C := by
  classical
  let bad := I.filter (fun l => ¬ Set.InjOn b (edge l))
  let rows := fun p => (T.filter (fun q => u q < u p ∧ b q = b p)).image (Prod.mk p)
  have wit (l : bad) : ∃ pq ∈ T.biUnion rows, pq.1 ∈ edge l.val ∧ pq.2 ∈ edge l.val ∧ pq.1 ≠ pq.2 := by
    obtain ⟨hl,hbad⟩ := mem_filter.mp l.prop
    rw [Set.InjOn] at hbad
    push Not at hbad
    obtain ⟨p,hp,q,hq,beq,ne⟩ := hbad
    have pack {p q} (hp : p ∈ edge l.val) (hq : q ∈ edge l.val) (lt : u q < u p) (eq : b q = b p) :
        (p,q) ∈ T.biUnion rows := mem_biUnion.mpr ⟨p,sub _ hl hp,mem_image.mpr
          ⟨q,mem_filter.mpr ⟨sub _ hl hq,lt,eq⟩,rfl⟩⟩
    rcases lt_or_gt_of_ne (fun eq => ne (inj _ hl hp hq eq)) with lt|lt
    · exact ⟨(q,p),pack hq hp lt beq,hq,hp,ne.symm⟩
    · exact ⟨(p,q),pack hp hq lt beq.symm,hp,hq,ne⟩
  choose pair mem h using wit
  have unique : Function.Injective pair := by
    intro l t eq
    exact Subtype.ext (lin _ (mem_filter.mp l.prop).1 _ (mem_filter.mp t.prop).1 _ (h l).1 _
      (h l).2.1 (h l).2.2 (eq ▸ (h t).1) (eq ▸ (h t).2.1))
  have le := card_le_card_of_injOn (s := bad.attach) (t := T.biUnion rows) pair
    (fun l _ => mem l) unique.injOn
  exact (by simpa using le : bad.card ≤ _).trans
    (card_biUnion_le_card_mul _ _ _ (fun p hp => card_image_le.trans (cap p hp)))
open Finset EuclideanGeometry
open scoped Classical
private theorem assemble (group : Group881) : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3.H1 := by
  classical
  intro τ hτ
  let ρ := τ^2/4
  have hr : 0 < ρ := by dsimp [ρ]; positivity
  let m := ⌈8/ρ⌉₊+1
  have hm : 0 < m := Nat.zero_lt_succ _
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have scale : 8 ≤ ρ*(m:ℝ) := by
    have c : 8/ρ ≤ (m:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    simpa [mul_comm] using (div_le_iff₀ hr).mp c
  refine ⟨ρ/2/(m:ℝ)^4,by positivity,m,?_⟩
  intro S T hn ts hx nc large stars
  obtain ⟨E,den,edge,lin,col⟩ := traces τ hτ S T ts nc large stars
  have spos : 0 < S.card := hm.trans_le hn
  obtain ⟨b,sep,row⟩ := axis S (fun p : ℝ² => p 0) m hm spos
  let bad := E.filter fun (e : Finset ℝ²) => ¬ Set.InjOn b (e : Set ℝ²)
  let G := SDiff.sdiff E bad
  have sub : G ⊆ E := sdiff_subset
  have count := badCount S E id (fun p : ℝ² => p 0) m b (S.card/m+1)
    (fun e he => (edge e he).1)
    (fun e he _ hp _ hq eq => hx _ ((edge e he).1 hp) _ ((edge e he).1 hq) eq)
    (by
      intro e he f hf p hp q hq ne hp' hq'
      by_contra neq
      have low := lin e he f hf neq
      have hi : 1 < (e ∩ f).card := Finset.one_lt_card.mpr ⟨p,mem_inter.mpr ⟨hp,hp'⟩,q,mem_inter.mpr ⟨hq,hq'⟩,ne⟩
      omega) row
  change bad.card ≤ _ at count
  have eq := card_sdiff_add_card_eq_card (filter_subset _ E : bad ⊆ E)
  change G.card+bad.card=E.card at eq
  have loss : (S.card/m+1)*m ≤ 2*S.card := by
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self S.card m
    omega
  have mult := Nat.mul_le_mul_right m count
  have lim := Nat.mul_le_mul_left S.card loss
  have total : E.card*m ≤ G.card*m+2*S.card^2 := by nlinarith only [mult,lim,congrArg (fun x => x*m) eq]
  have tr : (E.card:ℝ)*m ≤ (G.card:ℝ)*m+2*(S.card:ℝ)^2 := by exact_mod_cast total
  have dg : ρ/2*(S.card:ℝ)^2 ≤ G.card := by
    apply le_of_mul_le_mul_right _ hmr
    change ρ*(S.card:ℝ)^2 ≤ E.card at den
    nlinarith only [tr,mul_le_mul_of_nonneg_right den hmr.le,mul_le_mul_of_nonneg_right scale (sq_nonneg (S.card:ℝ))]
  let P (i : Fin m) := S.filter fun p => b p = i
  have gp : G.Nonempty := card_pos.mp (by exact_mod_cast lt_of_lt_of_le (by positivity : 0 < ρ/2*(S.card:ℝ)^2) dg)
  obtain ⟨A,B,C,D,ha,hb,hc,hd,nd,ord,num⟩ := group m P S T G gp
    (fun _ => filter_subset ..) (fun p hp => ⟨b p,mem_filter.mpr ⟨hp,rfl⟩⟩)
    (fun _ _ lt p hp q hq => sep p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (by simpa [(mem_filter.mp hp).2,(mem_filter.mp hq).2] using lt))
    (fun e he => edge e (sub he)) (by
      intro e he i
      apply Finset.card_le_one.mpr
      intro p hp q hq
      have inj : Set.InjOn b (e : Set ℝ²) := by
        by_contra h
        exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨sub he,h⟩)
      exact inj (mem_inter.mp hp).1 (mem_inter.mp hq).1 ((mem_filter.mp (mem_inter.mp hp).2).2.trans (mem_filter.mp (mem_inter.mp hq).2).2.symm))
    (fun e he f hf => lin e (sub he) f (sub hf))
  refine ⟨A,B,C,D,ha,hb,hc,hd,nd,ord,?_⟩
  have le := Finset.card_le_card (s := (A ×ˢ B).filter (fun ab => ∃ u ∈ C, ∃ v ∈ D, {ab.1,ab.2,u,v} ∈ G))
    (t := (A ×ˢ B).filter (fun ab => ∃ u ∈ C, ∃ v ∈ D, Collinear ℝ ({ab.1,ab.2,u,v} : Set ℝ²))) (by
      intro ab hab
      obtain ⟨hp,u,hu,v,hv,h⟩ := mem_filter.mp hab
      exact mem_filter.mpr ⟨hp,u,hu,v,hv,by simpa using col _ (sub h)⟩)
  have upper := num.trans (Nat.mul_le_mul_left _ le)
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos hmr 4)]
  exact dg.trans (by simpa [mul_comm] using (Nat.cast_le (α := ℝ)).mpr upper)

private theorem groupResult : Group881 := by
  classical
  intro k P S T F hF hPS cover sep ok trans lin
  have enum (e : F) : ∃ v : Fin 4 → ℝ², Function.Injective v ∧
      (∀ i, v i ∈ e.val) ∧ v 0 ∈ T := by
    obtain ⟨_,hc,w,hw⟩ := ok e.val e.prop
    let a := Finset.equivFinOfCardEq hc
    let t : e.val := ⟨w,(mem_inter.mp hw).1⟩
    let g := (Equiv.swap 0 (a t)).trans a.symm
    refine ⟨fun i => (g i).val, Subtype.val_injective.comp g.injective, fun i => (g i).prop, ?_⟩
    simpa [g,Equiv.swap_apply_left,t] using (mem_inter.mp hw).2
  choose v vi ve vt using enum
  choose pat memP using fun (e : F) (i : Fin 4) => cover _ ((ok _ e.prop).1 (ve e i))
  let G := fun (y : Fin 4 → Fin k) => univ.filter (fun e : F => pat e = y)
  obtain ⟨e₁,he₁⟩ := hF
  have un : (univ : Finset (Fin 4 → Fin k)).Nonempty := ⟨pat ⟨e₁,he₁⟩,mem_univ _⟩
  obtain ⟨y,_,maxy⟩ := exists_max_image univ (fun y => (G y).card) un
  have size : F.card ≤ k^4 * (G y).card := calc
    F.card = ∑ a, (G a).card := by
      simpa [G] using (sum_card_fiberwise_eq_card_filter (univ : Finset F) univ pat).symm
    _ ≤ ∑ _ : Fin 4 → Fin k, (G y).card := sum_le_sum maxy
    _ = _ := by simp
  have pos : (G y).Nonempty := card_pos.mp (by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at size
    exact (notMem_empty e₁) (size ▸ he₁))
  obtain ⟨e₀,he₀⟩ := pos
  let Q := fun (i : Fin 4) => (G y).image (fun e => v e i)
  have ent {e : F} (he : e ∈ G y) (i) : v e i ∈ Q i := mem_image.mpr ⟨e,he,rfl⟩
  have incl (i) : Q i ⊆ P (y i) := by
    rintro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    rw [← congrFun (mem_filter.mp he).2 i]
    exact memP e i
  have yi : Function.Injective y := by
    intro i j hij
    apply vi e₀
    apply card_le_one_iff.mp (trans _ e₀.prop (y i))
    · exact mem_inter.mpr ⟨ve _ _, incl _ (ent he₀ i)⟩
    · exact mem_inter.mpr ⟨ve _ _, hij ▸ incl _ (ent he₀ j)⟩
  have rel (i j : Fin 4) (h : y i < y j) :
      ∀ p ∈ Q i, ∀ q ∈ Q j, p 0 < q 0 := fun p hp q hq =>
    sep _ _ h p (incl _ hp) q (incl _ hq)
  have Qi : Function.Injective Q := by
    intro i j eq
    by_contra ne
    have h := ent he₀ i
    have h' : v e₀ i ∈ Q j := eq ▸ h
    rcases lt_or_gt_of_ne (yi.ne ne) with a|a
    · exact (lt_irrefl _) (rel i j a _ h _ h')
    · exact (lt_irrefl _) (rel j i a _ h' _ h)
  have indices {W} (hw : W ∈ [Q 0,Q 1,Q 2,Q 3]) : ∃ i, W = Q i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with h|h|h|h
    exacts [⟨0,h⟩,⟨1,h⟩,⟨2,h⟩,⟨3,h⟩]
  refine ⟨Q 0,Q 1,Q 2,Q 3,?_,(incl 1).trans (hPS _),(incl 2).trans (hPS _),
    (incl 3).trans (hPS _),?_,?_,size.trans (Nat.mul_le_mul_left _ ?_)⟩
  · intro p hp
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    exact vt e
  · simp [List.nodup_cons,Qi.eq_iff]
  · intro U hu V hv hn
    obtain ⟨i,rfl⟩ := indices hu
    obtain ⟨j,rfl⟩ := indices hv
    exact (lt_or_gt_of_ne (yi.ne (fun h => hn (congrArg Q h)))).imp (rel i j) (fun h u hu v hv => rel j i h v hv u hu)
  · apply card_le_card_of_injOn (fun e : F => (v e 0,v e 1))
    · intro e he
      refine mem_filter.mpr ⟨mem_product.mpr ⟨ent he 0,ent he 1⟩,v e 2,ent he 2,v e 3,ent he 3,?_⟩
      have sub : {v e 0,v e 1,v e 2,v e 3} ⊆ e.val := by
        intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with h|h|h|h <;> subst p <;> apply ve
      have card4 : ({v e 0,v e 1,v e 2,v e 3} : Finset _).card = 4 := by
        simp [card_insert_of_notMem, (vi e).eq_iff]
      rw [eq_of_subset_of_card_le sub (by rw [card4,(ok _ e.prop).2.1])]
      exact e.prop
    · intro e he f hf eq
      by_contra hn
      have h : v e 0 ∈ e.val ∩ f.val → v e 1 ∈ e.val ∩ f.val → v e 0 = v e 1 := card_le_one_iff.mp (lin _ e.prop _ f.prop (fun h => hn (Subtype.ext h)))
      have h0 : v e 0 = v f 0 := congrArg Prod.fst eq
      have h1 : v e 1 = v f 1 := congrArg Prod.snd eq
      exact (vi e).ne (by decide : (0 : Fin 4) ≠ 1) (h
        (mem_inter.mpr ⟨ve e 0, h0.symm ▸ ve f 0⟩) (mem_inter.mpr ⟨ve e 1, h1.symm ▸ ve f 1⟩))



theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3.H1 := assemble groupResult
