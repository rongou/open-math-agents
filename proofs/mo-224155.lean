import OMAStatements.S_mo_224155
import Mathlib

-- Problem: mo-224155
-- Upstream: https://mathoverflow.net/questions/224155
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_224155

open OMA.S_mo_224155
open scoped IsMulCommutative

theorem power_of_support {n p : ℕ} (hn : n ≠ 0)
    (hs : n.primeFactors ⊆ {p}) : n = p ^ n.factorization p := by
  apply Nat.eq_pow_of_factorization_eq_single hn
  ext x
  by_cases hx : x = p
  · subst x
    simp
  · rw [Finsupp.single_eq_of_ne hx]
    by_contra hne
    have hh : x ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hne
    rw [Nat.support_factorization] at hh
    exact hx (Finset.mem_singleton.mp (hs hh))

theorem pgroup_of_support {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hs : (Nat.card G).primeFactors ⊆ {p}) : IsPGroup p G :=
  IsPGroup.of_card (power_of_support Nat.card_pos.ne' hs)

theorem solvable_has {G : Type*} [Group G] [Nontrivial G] [Group.IsSolvable G] :
    HasNontrivialNormalAbelianSubgroup G := by
  classical
  have h := Group.IsSolvable.solvable (G := G)
  have hn : Nat.find h ≠ 0 := by
    intro he
    have hh := Nat.find_spec h
    rw [he, derivedSeries_zero] at hh
    exact top_ne_bot hh
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨derivedSeries G n, derivedSeries_normal _ _, ?_, ?_⟩
  · intro hb
    have hh := Nat.find_min' h hb
    omega
  · have hh := Nat.find_spec h
    rw [he, derivedSeries_succ] at hh
    have hc := (Subgroup.commutator_self_eq_bot_iff.mp hh)
    intro x hx y hy
    exact congrArg Subtype.val ((isMulCommutative_iff.mp hc) ⟨x, hx⟩ ⟨y, hy⟩)

theorem centerless_two {G : Type*} [Group G] [Fintype G]
    (hcard : 1 < Fintype.card G) (hc : IsCenterless G) :
    2 ≤ (primeDivisors G).card := by
  classical
  by_contra! hl
  have hh : (primeDivisors G).Nonempty := Nat.nonempty_primeFactors.mpr hcard
  obtain ⟨p, hp⟩ := hh
  have he : primeDivisors G = {p} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => by
      by_contra hqp
      have hs : {q, p} ⊆ primeDivisors G := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hq
        · exact hp
      have := Finset.card_le_card hs
      simp [hqp] at this
      omega⟩
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hpG : IsPGroup p G := pgroup_of_support (by
    rw [Nat.card_eq_fintype_card]
    change primeDivisors G ⊆ {p}
    rw [he])
  exact (ne_of_gt hpG.bot_lt_center) hc

theorem normal_sylow_has {G : Type*} [Group G] [Fintype G] {p : ℕ}
    (hp : p ∈ primeDivisors G) (hs : HasNormalSylow p G) :
    HasNontrivialNormalAbelianSubgroup G := by
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨P, hP⟩ := hs
  have : (P : Subgroup G).Normal := hP
  have hd : p ∣ Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.dvd_of_mem_primeFactors hp
  have : Nontrivial P := (P : Subgroup G).nontrivial_iff_ne_bot.mpr (P.ne_bot_of_dvd_card hd)
  let Z : Subgroup P := Subgroup.center P
  have hz : Z ≠ ⊥ := ne_of_gt P.isPGroup'.bot_lt_center
  refine ⟨Z.map (P : Subgroup G).subtype, inferInstance, ?_, ?_⟩
  · intro h
    apply hz
    apply (Subgroup.map_injective (P : Subgroup G).subtype_injective)
    simpa using h
  · rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    exact congrArg Subtype.val ((Subgroup.mem_center_iff.mp ha b).symm)

theorem tower {G : Type*} [Group G] [Fintype G] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : primeDivisors G = {p, q, r}) (R : Sylow r G) [(R : Subgroup G).Normal]
    (hs : HasNormalSylow q (G ⧸ (R : Subgroup G))) :
    Group.IsSolvable G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨Q, hQ⟩ := hs
  have : (Q : Subgroup (G ⧸ (R : Subgroup G))).Normal := hQ
  have : Group.IsNilpotent R := R.isPGroup'.isNilpotent
  have : Group.IsNilpotent Q := Q.isPGroup'.isNilpotent
  apply (Group.isSolvable_iff_subgroup_quotient (R : Subgroup G)).mpr
  refine ⟨inferInstance, (Group.isSolvable_iff_subgroup_quotient (Q : Subgroup (G ⧸ (R : Subgroup G)))).mpr ⟨inferInstance, ?_⟩⟩
  have hdiv : (Q : Subgroup (G ⧸ (R : Subgroup G))).index ∣ (R : Subgroup G).index := by
    rw [Subgroup.index_eq_card (H := (R : Subgroup G))]
    exact Subgroup.index_dvd_card _
  have hdivG := hdiv.trans (Subgroup.index_dvd_card (R : Subgroup G))
  have hrn : ¬ r ∣ (Q : Subgroup (G ⧸ (R : Subgroup G))).index := fun hd => R.not_dvd_index (hd.trans hdiv)
  have hqn : ¬ q ∣ (Q : Subgroup (G ⧸ (R : Subgroup G))).index := Q.not_dvd_index
  have hpg : IsPGroup p ((G ⧸ (R : Subgroup G)) ⧸ (Q : Subgroup (G ⧸ (R : Subgroup G)))) := by
    apply pgroup_of_support
    rw [← Subgroup.index_eq_card]
    intro x hx
    have hxG := Nat.primeFactors_mono hdivG Nat.card_pos.ne' hx
    rw [Nat.card_eq_fintype_card] at hxG
    change x ∈ primeDivisors G at hxG
    rw [h] at hxG
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxG ⊢
    rcases hxG with rfl | rfl | rfl
    · rfl
    · exact (hqn (Nat.dvd_of_mem_primeFactors hx)).elim
    · exact (hrn (Nat.dvd_of_mem_primeFactors hx)).elim
  have := hpg.isNilpotent
  infer_instance


theorem squarefree_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) : Squarefree (p * q * r) := by
  have hpq' := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hpr := (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne
  have hqr' := (Nat.coprime_primes hq hr).mpr hqr.ne
  refine (Nat.squarefree_mul (hpr.mul_left hqr')).mpr ⟨?_, hr.squarefree⟩
  exact (Nat.squarefree_mul hpq').mpr ⟨hp.squarefree, hq.squarefree⟩

theorem minFac_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) : (p * q * r).minFac = p := by
  have hpos : p * q * r > 1 :=
    hp.one_lt.trans_le (Nat.le_of_dvd (mul_pos (mul_pos hp.pos hq.pos) hr.pos) ⟨q * r, by ring⟩)
  have hm := Nat.minFac_prime hpos.ne'
  have hd := Nat.minFac_dvd (p * q * r)
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hp.two_le ⟨q * r, by ring⟩
  · rcases (hm.dvd_mul.mp hd) with h | h
    · rcases hm.dvd_mul.mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hm hp).mp h]
      · rw [(Nat.prime_dvd_prime_iff_eq hm hq).mp h]
        exact hpq.le
    · rw [(Nat.prime_dvd_prime_iff_eq hm hr).mp h]
      exact (hpq.trans hqr).le

theorem largest_sylow {G : Type*} [Group G] [Finite G] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hcard : Nat.card G = p * q * r) : HasNormalSylow r G := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  have : IsZGroup G := IsZGroup.of_squarefree (by rw [hcard]; exact squarefree_three hp hq hr hpq hqr)
  let P : Sylow p G := default
  have hmin : (Nat.card G).minFac = p := by rw [hcard]; exact minFac_three hp hq hr hpq hqr
  have hc : IsCyclic P := inferInstance
  let f := MonoidHom.transferSylow P (hc.normalizer_le_centralizer hmin)
  let K := f.ker
  have hcomp : K.IsComplement' (P : Subgroup G) := hc.isComplement' hmin
  have hp_card : Nat.card P = p := by
    rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      Nat.factorization_mul hp.ne_zero hq.ne_zero]
    simp [hp.factorization, hq.factorization, hr.factorization,
      hpq.ne, (hpq.trans hqr).ne]
  have hk : Nat.card K = q * r := by
    have he := (P : Subgroup G).index_mul_card
    rw [hcomp.index_eq_card, hp_card, hcard] at he
    exact Nat.eq_of_mul_eq_mul_right hp.pos (by simpa [mul_assoc, mul_comm, mul_left_comm] using he)
  let R : Sylow r K := default
  have hr_card : Nat.card R = r := by
    rw [R.card_eq_multiplicity, hk, Nat.factorization_mul hq.ne_zero hr.ne_zero]
    simp [hq.factorization, hr.factorization, hqr.ne.symm]
  have hr_index : (R : Subgroup K).index = q := by
    have he := (R : Subgroup K).index_mul_card
    rw [hr_card, hk] at he
    exact Nat.eq_of_mul_eq_mul_right hr.pos he
  have hnr : Nat.card (Sylow r K) = 1 := by
    have hd := R.card_dvd_index
    rw [hr_index] at hd
    rcases (Nat.dvd_prime hq).mp hd with h | h
    · exact h
    · have hm := card_sylow_modEq_one r K
      rw [h] at hm
      change q % r = 1 % r at hm
      rw [Nat.mod_eq_of_lt hqr, Nat.mod_eq_of_lt hr.one_lt] at hm
      exact (hq.ne_one hm).elim
  have : Subsingleton (Sylow r K) := (Nat.card_eq_one_iff_unique.mp hnr).1
  have : (R : Subgroup K).Characteristic := inferInstance
  have : K.Normal := inferInstance
  let S := (R : Subgroup K).map K.subtype
  have : S.Normal := inferInstance
  have hS : Nat.card S = r := by
    rw [← Nat.card_congr (Subgroup.equivMapOfInjective (R : Subgroup K) K.subtype K.subtype_injective).toEquiv]
    exact hr_card
  have hmult : Nat.card S = r ^ (Nat.card G).factorization r := by
    rw [hS, hcard, Nat.factorization_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      Nat.factorization_mul hp.ne_zero hq.ne_zero]
    simp [hp.factorization, hq.factorization, hr.factorization,
      hqr.ne.symm, (hpq.trans hqr).ne.symm]
  refine ⟨Sylow.ofCard S hmult, ?_⟩
  rw [Sylow.coe_ofCard]
  infer_instance

theorem squarefree_result {G : Type*} [Group G] [Fintype G] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hcard : Fintype.card G = p * q * r) :
    HasNormalSylow r G ∧ HasNontrivialNormalAbelianSubgroup G ∧ Group.IsSolvable G := by
  have hn : Nat.card G = p * q * r := by rwa [Nat.card_eq_fintype_card]
  have hs := largest_sylow hp hq hr hpq hqr hn
  have : IsZGroup G := IsZGroup.of_squarefree (by rw [hn]; exact squarefree_three hp hq hr hpq hqr)
  refine ⟨hs, normal_sylow_has ?_ hs, inferInstance⟩
  exact Nat.mem_primeFactors.mpr ⟨hr, by rw [hcard]; exact dvd_mul_left _ _, by rw [hcard]; exact mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩


theorem centerless_pi {G : Type*} [Group G] {ι : Type*}
    (h : IsCenterless G) : IsCenterless (ι → G) := by
  unfold IsCenterless at *
  rw [Subgroup.center_pi]
  simp [h, Subgroup.pi_bot]

theorem centerless_prod {G H : Type*} [Group G] [Group H]
    (hg : IsCenterless G) (hh : IsCenterless H) : IsCenterless (G × H) := by
  unfold IsCenterless at *
  rw [Subgroup.center_prod, hg, hh, Subgroup.bot_prod_bot]

theorem solvable_pi {G : Type*} [Group G] {ι : Type*} [Group.IsSolvable G] :
    Group.IsSolvable (ι → G) := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  refine ⟨n, (Subgroup.eq_bot_iff_forall _).mpr ?_⟩
  intro x hx
  funext i
  have he := map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom (fun _ : ι => G) i) n
  have hm : x i ∈ derivedSeries G n := he ⟨x, hx, rfl⟩
  rw [hn] at hm
  exact Subgroup.mem_bot.mp hm

theorem no_abelian_pi {G : Type*} [Group G] {ι : Type*}
    (h : ¬ HasNontrivialNormalAbelianSubgroup G) :
    ¬ HasNontrivialNormalAbelianSubgroup (ι → G) := by
  rintro ⟨N, hN, hne, hcomm⟩
  apply hne
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  funext i
  let f := Pi.evalMonoidHom (fun _ : ι => G) i
  have hf : Function.Surjective f := fun y => ⟨fun _ => y, rfl⟩
  have he : N.map f = ⊥ := by
    by_contra he
    apply h
    refine ⟨N.map f, hN.map f hf, he, ?_⟩
    rintro a ⟨a', ha, rfl⟩ b ⟨b', hb, rfl⟩
    rw [← map_mul, ← map_mul, hcomm a' ha b' hb]
  have hm : f x ∈ N.map f := ⟨x, hx, rfl⟩
  rw [he] at hm
  exact Subgroup.mem_bot.mp hm

theorem has_prod {G H : Type*} [Group G] [Group H]
    (h : HasNontrivialNormalAbelianSubgroup G) : HasNontrivialNormalAbelianSubgroup (G × H) := by
  obtain ⟨N, hN, hne, hcomm⟩ := h
  refine ⟨N.prod (⊥ : Subgroup H), inferInstance, ?_, ?_⟩
  · intro he
    apply hne
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    have hm : (x, (1 : H)) ∈ N.prod (⊥ : Subgroup H) :=
      ⟨hx, Subgroup.one_mem _⟩
    rw [he] at hm
    exact congrArg Prod.fst (Subgroup.mem_bot.mp hm)
  · intro x hx y hy
    obtain ⟨hx, hx'⟩ := Subgroup.mem_prod.mp hx
    obtain ⟨hy, hy'⟩ := Subgroup.mem_prod.mp hy
    exact Prod.ext (hcomm x.1 hx y.1 hy) (by
      change x.2 * y.2 = y.2 * x.2
      rw [Subgroup.mem_bot.mp hx', Subgroup.mem_bot.mp hy'])

theorem a5_no_abelian : ¬ HasNontrivialNormalAbelianSubgroup (alternatingGroup (Fin 5)) := by
  rintro ⟨N, hN, hne, hc⟩
  have he := hN.eq_bot_or_eq_top.resolve_left hne
  have hcomm : IsMulCommutative (alternatingGroup (Fin 5)) :=
    isMulCommutative_iff.mpr fun x y => hc x (by rw [he]; trivial) y (by rw [he]; trivial)
  have hh := alternatingGroup.isMulCommutative_iff_card_le_three.mp hcomm
  norm_num at hh

theorem a5_centerless : IsCenterless (alternatingGroup (Fin 5)) :=
  alternatingGroup.center_eq_bot (by simp)

theorem a5_card : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  rw [card_alternatingGroup]
  decide

theorem d15_centerless : IsCenterless (DihedralGroup 15) :=
  DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide)

theorem d15_card : Fintype.card (DihedralGroup 15) = 30 := by
  rw [DihedralGroup.card]

theorem d15_solvable : Group.IsSolvable (DihedralGroup 15) := by
  have hs := squarefree_result (G := DihedralGroup 15) (p := 2) (q := 3) (r := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) d15_card
  exact hs.2.2

theorem examples (k : ℕ) (hk : 1 ≤ k) :
    (∃ (G : Type) (_ : Group G) (_ : Fintype G),
          Fintype.card G = 30 ^ k ∧
          primeDivisors G = {2, 3, 5} ∧
          IsCenterless G ∧
          Group.IsSolvable G ∧
          HasNontrivialNormalAbelianSubgroup G) ∧
      (∃ (G : Type) (_ : Group G) (_ : Fintype G),
          Fintype.card G = 60 ^ k ∧
          primeDivisors G = {2, 3, 5} ∧
          IsCenterless G ∧
          ¬ Group.IsSolvable G ∧
          ¬ HasNontrivialNormalAbelianSubgroup G) ∧
      (∃ (G : Type) (_ : Group G) (_ : Fintype G),
          Fintype.card G = 30 * 60 ^ k ∧
          primeDivisors G = {2, 3, 5} ∧
          IsCenterless G ∧
          ¬ Group.IsSolvable G ∧
          HasNontrivialNormalAbelianSubgroup G) := by
  classical
  have hk0 : k ≠ 0 := by omega
  have hd : Group.IsSolvable (DihedralGroup 15) := d15_solvable
  have hD : Fintype.card (Fin k → DihedralGroup 15) = 30 ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, d15_card]
  have hA : Fintype.card (Fin k → alternatingGroup (Fin 5)) = 60 ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, a5_card]
  have hDsol : Group.IsSolvable (Fin k → DihedralGroup 15) := solvable_pi
  have hDnt : Nontrivial (Fin k → DihedralGroup 15) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [hD]; exact one_lt_pow₀ (by decide) hk0)
  have hAnt : Nontrivial (Fin k → alternatingGroup (Fin 5)) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [hA]; exact one_lt_pow₀ (by decide) hk0)
  have hAno := no_abelian_pi (ι := Fin k) a5_no_abelian
  have hAns : ¬ Group.IsSolvable (Fin k → alternatingGroup (Fin 5)) := fun h => hAno solvable_has
  have hf30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
    rw [show (30 : ℕ) = 2 * (3 * 5) by rfl,
      Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
    decide
  have hf60 : (60 : ℕ).primeFactors = {2, 3, 5} := by
    rw [show (60 : ℕ) = 2 * 30 by rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, hf30]
    decide
  have hDpf : (30 ^ k).primeFactors = {2, 3, 5} := by
    rw [Nat.primeFactors_pow _ hk0, hf30]
  have hApf : (60 ^ k).primeFactors = {2, 3, 5} := by
    rw [Nat.primeFactors_pow _ hk0, hf60]
  refine ⟨⟨Fin k → DihedralGroup 15, inferInstance, inferInstance, hD, ?_, centerless_pi d15_centerless, hDsol, solvable_has⟩,
    ⟨Fin k → alternatingGroup (Fin 5), inferInstance, inferInstance, hA, ?_, centerless_pi a5_centerless, hAns, hAno⟩,
    ⟨DihedralGroup 15 × (Fin k → alternatingGroup (Fin 5)), inferInstance, inferInstance, ?_, ?_,
      centerless_prod d15_centerless (centerless_pi a5_centerless), ?_, ?_⟩⟩
  · unfold primeDivisors; rw [hD, hDpf]
  · unfold primeDivisors; rw [hA, hApf]
  · rw [Fintype.card_prod, d15_card, hA]
  · unfold primeDivisors
    rw [Fintype.card_prod, d15_card, hA, Nat.primeFactors_mul (by decide) (pow_ne_zero _ (by decide)), hApf, hf30]
    exact Finset.union_idempotent _
  · intro hs
    apply hAns
    exact Group.isSolvable_of_surjective (f := MonoidHom.snd (DihedralGroup 15) (Fin k → alternatingGroup (Fin 5)))
      (fun y => ⟨(1, y), rfl⟩)
  · have : Nontrivial (DihedralGroup 15) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [d15_card]; decide)
    exact has_prod (H := Fin k → alternatingGroup (Fin 5)) solvable_has

end OMA.Aux_mo_224155

theorem OMA.solution : type_of% @OMA.S_mo_224155.main := by
  open OMA.Aux_mo_224155 OMA.S_mo_224155 in
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, examples⟩
  · intro G _ _ hcard hs
    have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hcard
    exact solvable_has
  · intro G _ _ hcard hc
    exact centerless_two hcard hc
  · intro G _ _ r hr hs
    exact normal_sylow_has hr hs
  · intro G _ _ p q r hp hq hr _ _ _ he R hR hn
    exact ⟨tower hp hq hr he R hn, normal_sylow_has (by rw [he]; simp) ⟨R, hR⟩⟩
  · intro G _ _ p q r hp hq hr hpq hqr hcard
    exact squarefree_result hp hq hr hpq hqr hcard
