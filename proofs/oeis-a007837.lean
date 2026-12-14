import OMAStatements.S_oeis_a007837
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

namespace OMA.P_oeis_a007837

open OMA.S_oeis_a007837

/-! ### Type-parametric set partitions with distinct block sizes -/

private def q0 (α : Type*) [Fintype α] [DecidableEq α] (P : Finset (Finset α)) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
  (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
  (P.biUnion id = Finset.univ) ∧
  (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁.card = B₂.card → B₁ = B₂)

private noncomputable def q1 (α : Type*) [Fintype α] [DecidableEq α] :
    Finset (Finset (Finset α)) :=
  open Classical in
  Finset.univ.filter (q0 α)

private def q2 {α β : Type*} [DecidableEq β] (e : α ≃ β) (P : Finset (Finset α)) :
    Finset (Finset β) :=
  P.image (fun B => B.map e.toEmbedding)

private lemma q3 {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (e₁ : α ≃ β) (e₂ : β ≃ γ) (P : Finset (Finset α)) :
    q2 e₂ (q2 e₁ P) = q2 (e₁.trans e₂) P := by
  unfold q2
  rw [Finset.image_image]
  apply Finset.image_congr
  intro B _
  ext z
  simp only [Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨e₁ a, ⟨a, ha, rfl⟩, rfl⟩

private lemma q4 {α : Type*} [DecidableEq α] (P : Finset (Finset α)) :
    q2 (Equiv.refl α) P = P := by
  unfold q2
  ext B
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨B', hB', rfl⟩
    convert hB'
    ext x; simp
  · intro hB
    refine ⟨B, hB, ?_⟩
    ext x; simp

private lemma q5 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (P : Finset (Finset α)) :
    q2 e.symm (q2 e P) = P := by
  rw [q3, Equiv.self_trans_symm, q4]

private lemma q6 {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {P : Finset (Finset α)} (hP : q0 α P) :
    q0 β (q2 e P) := by
  obtain ⟨hne, hdisj, hunion, hcard⟩ := hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
    exact (hne B₀ hB₀).map
  · intro B₁ hB₁ B₂ hB₂ hne12
    rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
    have hA12 : A₁ ≠ A₂ := fun h => hne12 (by rw [h])
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_map.mp hy1 with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_map.mp hy2 with ⟨x₂, hx₂, heq⟩
    have hx : x₁ = x₂ := e.injective heq.symm
    subst hx
    exact Finset.disjoint_left.mp (hdisj A₁ hA₁ A₂ hA₂ hA12) hx₁ hx₂
  · ext y
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    have hmem : e.symm y ∈ P.biUnion id := by rw [hunion]; exact Finset.mem_univ _
    rcases Finset.mem_biUnion.mp hmem with ⟨A, hA, hx⟩
    exact ⟨A.map e.toEmbedding, Finset.mem_image_of_mem _ hA, Finset.mem_map.mpr ⟨e.symm y, hx, by simp⟩⟩
  · intro B₁ hB₁ B₂ hB₂ hce
    rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
    simp only [Finset.card_map] at hce
    rw [hcard A₁ hA₁ A₂ hA₂ hce]

private lemma q7 {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (q1 α).card = (q1 β).card := by
  classical
  apply Finset.card_bij (fun P _ => q2 e P)
  · intro P hP
    simp only [q1, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    exact q6 e hP
  · intro P₁ _ P₂ _ heq
    have := congrArg (q2 e.symm) heq
    rwa [q5, q5] at this
  · intro Q hQ
    simp only [q1, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    refine ⟨q2 e.symm Q, ?_, ?_⟩
    · simp only [q1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact q6 e.symm hQ
    · rw [q3, Equiv.symm_trans_self, q4]

private lemma q8 (n M : ℕ) [NeZero M] :
    a007837 (n * M) = (q1 (Fin n × ZMod M)).card := by
  classical
  have h1 : a007837 (n * M) = (q1 (Fin (n * M))).card := by
    unfold a007837 q1
    congr 1
  rw [h1]
  have hcard : Fintype.card (Fin (n * M)) = Fintype.card (Fin n × ZMod M) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, ZMod.card M]
  exact q7 (Fintype.equivOfCardEq hcard)

/-! ### Cyclic group action on `Fin n × ZMod (p ^ k)` -/

private def q9 (n M : ℕ) [NeZero M] : (Fin n × ZMod M) ≃ (Fin n × ZMod M) where
  toFun z := (z.1, z.2 + 1)
  invFun z := (z.1, z.2 - 1)
  left_inv z := by simp
  right_inv z := by simp

private def q10 (n M : ℕ) [NeZero M] (P : Finset (Finset (Fin n × ZMod M))) :
    Finset (Finset (Fin n × ZMod M)) :=
  q2 (q9 n M) P

private lemma q11 (n M : ℕ) [NeZero M] (r : ℕ)
    (P : Finset (Finset (Fin n × ZMod M))) :
    (q10 n M)^[r] P = P.image (fun B => B.image (fun z => (z.1, z.2 + (r : ZMod M)))) := by
  induction r generalizing P with
  | zero =>
    ext B
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, add_zero, Finset.mem_image]
    constructor
    · intro hB; refine ⟨B, hB, ?_⟩; ext z; simp
    · rintro ⟨B', hB', rfl⟩; convert hB'; ext z; simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, q10, q2, Finset.image_image]
    apply Finset.image_congr
    intro B _
    ext z
    simp only [Function.comp_apply, Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by simp [q9, add_assoc]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(u.1, u.2 + (r : ZMod M)), ⟨u, hu, rfl⟩, by simp [q9, add_assoc]⟩

private lemma q12 (n M : ℕ) [NeZero M]
    (P : Finset (Finset (Fin n × ZMod M))) :
    (q10 n M)^[M] P = P := by
  rw [q11, ZMod.natCast_self]
  ext B
  simp only [add_zero, Finset.mem_image]
  constructor
  · rintro ⟨B', hB', rfl⟩; convert hB'; ext z; simp
  · intro hB; exact ⟨B, hB, by ext z; simp⟩

private lemma q13 (n M : ℕ) [NeZero M] : Function.Injective (q10 n M) := by
  intro P₁ P₂ h
  have := congrArg (q2 (q9 n M).symm) h
  unfold q10 at this
  rwa [q5, q5] at this

private lemma q14 (n M : ℕ) [NeZero M]
    {P : Finset (Finset (Fin n × ZMod M))} (hP : P ∈ q1 (Fin n × ZMod M)) :
    q10 n M P ∈ q1 (Fin n × ZMod M) := by
  classical
  simp only [q1, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
  exact q6 (q9 n M) hP

private lemma q15 (n M : ℕ) [NeZero M] (r : ℕ)
    {P : Finset (Finset (Fin n × ZMod M))} (hP : P ∈ q1 (Fin n × ZMod M)) :
    (q10 n M)^[r] P ∈ q1 (Fin n × ZMod M) := by
  induction r with
  | zero => exact hP
  | succ r ih => rw [Function.iterate_succ_apply']; exact q14 n M ih

/-! ### Part A: Non-fixed points partition into orbits of size `p ^ k` -/

private lemma q16 (p n k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    letI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    p ^ k ∣ ((q1 (Fin n × ZMod (p ^ k))).filter
      (fun P => (q10 n (p ^ k))^[p ^ (k - 1)] P ≠ P)).card := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  set M := p ^ k
  set f := q10 n M
  set NonFix := (q1 (Fin n × ZMod M)).filter (fun P => f^[p ^ (k - 1)] P ≠ P)
  let orb (P : Finset (Finset (Fin n × ZMod M))) : Finset (Finset (Finset (Fin n × ZMod M))) :=
    (Finset.range M).image (fun r => f^[r] P)
  have hf_M : ∀ P, f^[M] P = P := q12 n M
  have hf_inj : Function.Injective f := q13 n M
  have hmem_orb : ∀ P ∈ NonFix, ∀ r, f^[r] P ∈ NonFix := by
    intro P hP r
    simp only [NonFix, Finset.mem_filter] at hP ⊢
    refine ⟨q15 n M r hP.1, ?_⟩
    intro heq
    have hcomm : f^[p ^ (k - 1)] (f^[r] P) = f^[r] (f^[p ^ (k - 1)] P) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
    rw [hcomm] at heq
    exact hP.2 ((hf_inj.iterate r) heq)
  have horb_card : ∀ P ∈ NonFix, (orb P).card = M := by
    intro P hP
    simp only [NonFix, Finset.mem_filter] at hP
    unfold orb
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    by_contra hne
    have hdiff_per : ∀ a b : ℕ, a < b → b < M → f^[a] P = f^[b] P → False := by
      intro a b hab hbM heq'
      have hper_diff : f^[b - a] P = P := by
        have h1 : f^[a] (f^[b - a] P) = f^[a] P := by
          rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]
          exact heq'.symm
        exact (hf_inj.iterate a) h1
      set d := Function.minimalPeriod f P
      have hd_r : d ∣ b - a := Function.IsPeriodicPt.minimalPeriod_dvd hper_diff
      have hd_M : d ∣ p ^ k := Function.IsPeriodicPt.minimalPeriod_dvd (hf_M P)
      obtain ⟨j, hjk, hdj⟩ := (Nat.dvd_prime_pow hp).mp hd_M
      have hj_lt : j < k := by
        by_contra hge
        have hjk' : j = k := by omega
        rw [hjk'] at hdj
        rw [hdj] at hd_r
        have hle := Nat.le_of_dvd (by omega) hd_r
        omega
      have hd_prev : d ∣ p ^ (k - 1) := by
        rw [hdj]; exact Nat.pow_dvd_pow p (by omega)
      rcases hd_prev with ⟨m, hm⟩
      have hfix : f^[p ^ (k - 1)] P = P := by
        rw [hm]
        have hdp : f^[d] P = P := Function.isPeriodicPt_minimalPeriod f P
        clear hm hd_r hd_M hdj hj_lt
        induction m with
        | zero => simp
        | succ m ihm => rw [Nat.mul_succ, Function.iterate_add_apply, hdp, ihm]
      exact hP.2 hfix
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdiff_per r₁ r₂ hlt hr₂ heq
    · exact hdiff_per r₂ r₁ hgt hr₁ heq.symm
  have horb_eq_of_mem : ∀ P ∈ NonFix, ∀ Q ∈ orb P, orb Q = orb P := by
    intro P _ Q hQ
    rcases Finset.mem_image.mp hQ with ⟨r, _, rfl⟩
    ext X
    simp only [orb, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨s, _, rfl⟩
      refine ⟨(s + r) % M, Nat.mod_lt _ (pow_pos hp.pos k), ?_⟩
      rw [← Function.iterate_add_apply]
      have hdiv : s + r = (s + r) % M + M * ((s + r) / M) := by
        have := Nat.div_add_mod (s + r) M; omega
      conv_rhs => rw [hdiv, Function.iterate_add_apply]
      have hM_mul : ∀ t, f^[M * t] P = P := fun t => by
        induction t with
        | zero => simp
        | succ t iht => rw [Nat.mul_succ, Function.iterate_add_apply, hf_M, iht]
      rw [hM_mul]
    · rintro ⟨s, hs, rfl⟩
      set t := (s + M - r % M) % M
      refine ⟨t, Nat.mod_lt _ (pow_pos hp.pos k), ?_⟩
      rw [← Function.iterate_add_apply]
      have hMpos : 0 < M := pow_pos hp.pos k
      have hmod : (t + r) % M = s % M := by
        have hrlt : r % M < M := Nat.mod_lt r hMpos
        have h1 : (t + r) % M = (t + r % M) % M := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        dsimp only [t]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s + M - r % M + r % M = s + M by omega,
            Nat.add_mod_right]
      have h1 : f^[t + r] P = f^[(t + r) % M] P := by
        have hdiv : t + r = (t + r) % M + M * ((t + r) / M) := by
          have := Nat.div_add_mod (t + r) M; omega
        have hM_mul : ∀ q, f^[M * q] P = P := fun q => by
          induction q with
          | zero => simp
          | succ q ihq => rw [Nat.mul_succ, Function.iterate_add_apply, hf_M, ihq]
        conv_lhs => rw [hdiv]
        rw [Function.iterate_add_apply, hM_mul]
      rw [h1, hmod, Nat.mod_eq_of_lt hs]
  have hcover : (NonFix.image orb).biUnion id = NonFix := by
    ext X
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, hX⟩
      rcases Finset.mem_image.mp hX with ⟨r, _, rfl⟩
      exact hmem_orb P hP r
    · intro hX
      refine ⟨orb X, ⟨X, hX, rfl⟩, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (pow_pos hp.pos k), rfl⟩⟩
  have hcard_eq : NonFix.card = ∑ O ∈ NonFix.image orb, O.card := by
    have hcard_biu : ∀ (S : Finset (Finset (Finset (Finset (Fin n × ZMod M))))),
        (∀ O₁ ∈ S, ∀ O₂ ∈ S, O₁ ≠ O₂ → Disjoint O₁ O₂) →
        (S.biUnion id).card = ∑ O ∈ S, O.card := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hdisj
        rw [Finset.biUnion_insert, Finset.sum_insert ha, id_eq]
        have hda : Disjoint a (s.biUnion id) := by
          rw [Finset.disjoint_biUnion_right]
          intro b hb
          exact hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
            (fun h => ha (h ▸ hb))
        rw [Finset.card_union_of_disjoint hda]
        congr 1
        exact ih (fun O₁ h1 O₂ h2 => hdisj O₁ (Finset.mem_insert_of_mem h1) O₂ (Finset.mem_insert_of_mem h2))
    conv_lhs => rw [← hcover]
    apply hcard_biu
    intro O₁ hO₁ O₂ hO₂ hne
    rcases Finset.mem_image.mp hO₁ with ⟨P₁, hP₁, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨P₂, hP₂, rfl⟩
    rw [Finset.disjoint_left]
    intro Q hQ₁ hQ₂
    have heq1 := horb_eq_of_mem P₁ hP₁ Q hQ₁
    have heq2 := horb_eq_of_mem P₂ hP₂ Q hQ₂
    exact hne (heq1.symm.trans heq2)
  have hsum : ∑ O ∈ NonFix.image orb, O.card = (NonFix.image orb).card * M := by
    have hconst : ∀ O ∈ NonFix.image orb, O.card = M := by
      intro O hO
      rcases Finset.mem_image.mp hO with ⟨P, hP, rfl⟩
      exact horb_card P hP
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  rw [hcard_eq, hsum]
  exact dvd_mul_left M _

/-! ### Part B: Fixed points of `q10^[p^(k-1)]` biject with `q1 (Fin n × ZMod (p^(k-1)))` -/

private lemma q17 (p n k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    letI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    letI : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
    ((q1 (Fin n × ZMod (p ^ k))).filter
      (fun P => (q10 n (p ^ k))^[p ^ (k - 1)] P = P)).card =
      (q1 (Fin n × ZMod (p ^ (k - 1)))).card := by
  classical
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
  set M := p ^ k
  set M' := p ^ (k - 1)
  have hM_eq : M = M' * p := by
    show p ^ k = p ^ (k - 1) * p
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hdvd : M' ∣ M := ⟨p, hM_eq⟩
  let projZ : ZMod M →+* ZMod M' := ZMod.castHom hdvd (ZMod M')
  let π : Fin n × ZMod M → Fin n × ZMod M' := fun z => (z.1, projZ z.2)
  have hπ_shift : ∀ z : Fin n × ZMod M, π (z.1, z.2 + (M' : ZMod M)) = π z := by
    intro z
    simp only [π, map_add, map_natCast, ZMod.natCast_self, add_zero]
  have hπ_surj : Function.Surjective π := by
    intro ⟨i, y⟩
    refine ⟨(i, (y.val : ZMod M)), ?_⟩
    simp only [π, map_natCast, ZMod.natCast_zmod_val]
  have hπ_fiber_eq : ∀ z₁ z₂ : Fin n × ZMod M,
      π z₁ = π z₂ ↔ ∃ t : ℕ, t < p ∧ z₂ = (z₁.1, z₁.2 + ((t * M' : ℕ) : ZMod M)) := by
    intro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
    simp only [π, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hx⟩
      have hdiff : projZ (x₂ - x₁) = 0 := by rw [map_sub, hx, sub_self]
      have hval : ((x₂ - x₁).val : ZMod M') = 0 := by
        rw [← map_natCast projZ, ZMod.natCast_zmod_val]; exact hdiff
      have hM'_dvd : M' ∣ (x₂ - x₁).val := (ZMod.natCast_eq_zero_iff _ M').mp hval
      rcases hM'_dvd with ⟨t, ht⟩
      have ht_lt : t < p := by
        have hlt : (x₂ - x₁).val < M := ZMod.val_lt (x₂ - x₁)
        rw [ht, hM_eq] at hlt
        exact lt_of_mul_lt_mul_left hlt (Nat.zero_le M')
      refine ⟨t, ht_lt, rfl, ?_⟩
      have hcast : ((t * M' : ℕ) : ZMod M) = x₂ - x₁ := by
        rw [mul_comm, ← ht, ZMod.natCast_zmod_val]
      rw [hcast]; ring
    · rintro ⟨t, _, rfl, hx⟩
      refine ⟨rfl, ?_⟩
      rw [hx, map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  have hfiber_card : ∀ y : Fin n × ZMod M', (Finset.univ.filter (fun z => π z = y)).card = p := by
    intro y
    obtain ⟨z₀, rfl⟩ := hπ_surj y
    have hbij : (Finset.univ.filter (fun z => π z = π z₀)).card = (Finset.range p).card := by
      symm
      apply Finset.card_bij (fun t _ => (z₀.1, z₀.2 + ((t * M' : ℕ) : ZMod M)))
      · intro t ht
        rw [Finset.mem_range] at ht
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ((hπ_fiber_eq z₀ _).mpr ⟨t, ht, rfl⟩).symm⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_range] at ht₁ ht₂
        have hx : z₀.2 + ((t₁ * M' : ℕ) : ZMod M) = z₀.2 + ((t₂ * M' : ℕ) : ZMod M) :=
          congrArg Prod.snd heq
        have hcast : ((t₁ * M' : ℕ) : ZMod M) = ((t₂ * M' : ℕ) : ZMod M) := add_left_cancel hx
        have hmod : t₁ * M' ≡ t₂ * M' [MOD M] := (ZMod.natCast_eq_natCast_iff _ _ M).mp hcast
        have hlt1 : t₁ * M' < M := by rw [hM_eq, mul_comm M' p]; exact Nat.mul_lt_mul_of_pos_right ht₁ (pow_pos hp.pos _)
        have hlt2 : t₂ * M' < M := by rw [hM_eq, mul_comm M' p]; exact Nat.mul_lt_mul_of_pos_right ht₂ (pow_pos hp.pos _)
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmod
      · intro z hz
        rw [Finset.mem_filter] at hz
        obtain ⟨t, ht, hzeq⟩ := (hπ_fiber_eq z₀ z).mp hz.2.symm
        exact ⟨t, Finset.mem_range.mpr ht, hzeq.symm⟩
    rw [hbij, Finset.card_range]
  -- Preimage of any B' ⊆ Fin n × ZMod M' has cardinality p * B'.card
  let liftB (B' : Finset (Fin n × ZMod M')) : Finset (Fin n × ZMod M) :=
    Finset.univ.filter (fun z => π z ∈ B')
  have hliftB_card : ∀ B' : Finset (Fin n × ZMod M'), (liftB B').card = B'.card * p := by
    intro B'
    have hdecomp : liftB B' = B'.biUnion (fun y => Finset.univ.filter (fun z => π z = y)) := by
      ext z; simp [liftB]
    rw [hdecomp, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun y _ => hfiber_card y), Finset.sum_const, smul_eq_mul]
    · intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_filter] at hz1 hz2
      exact hne (hz1.2.symm.trans hz2.2)
  have hliftB_image : ∀ B' : Finset (Fin n × ZMod M'), (liftB B').image π = B' := by
    intro B'
    ext y
    simp only [Finset.mem_image, liftB, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy; obtain ⟨z, rfl⟩ := hπ_surj y; exact ⟨z, hy, rfl⟩
  let liftP (Q : Finset (Finset (Fin n × ZMod M'))) : Finset (Finset (Fin n × ZMod M)) :=
    Q.image liftB
  symm
  apply Finset.card_bij (fun Q _ => liftP Q)
  · -- liftP maps q1 M' into Fix
    intro Q hQ
    simp only [q1, Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
    obtain ⟨hne, hdisj, hunion, hcard⟩ := hQ
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro B hB
        rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
        obtain ⟨y, hy⟩ := hne B' hB'
        obtain ⟨z, rfl⟩ := hπ_surj y
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      · intro B₁ hB₁ B₂ hB₂ hne12
        rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
        rcases Finset.mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
        have hA12 : A₁ ≠ A₂ := fun h => hne12 (by rw [h])
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [liftB, Finset.mem_filter] at hz1 hz2
        exact Finset.disjoint_left.mp (hdisj A₁ hA₁ A₂ hA₂ hA12) hz1.2 hz2.2
      · ext z
        simp only [liftP, Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
        have hm : π z ∈ Q.biUnion id := by rw [hunion]; exact Finset.mem_univ _
        rcases Finset.mem_biUnion.mp hm with ⟨B', hB', hπz⟩
        exact ⟨liftB B', ⟨B', hB', rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπz⟩⟩
      · intro B₁ hB₁ B₂ hB₂ hce
        rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
        rcases Finset.mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
        rw [hliftB_card, hliftB_card] at hce
        have hAeq : A₁.card = A₂.card := Nat.eq_of_mul_eq_mul_right hp.pos hce
        rw [hcard A₁ hA₁ A₂ hA₂ hAeq]
    · -- Fixed by q10^[M']
      rw [q11]
      unfold liftP
      rw [Finset.image_image]
      apply Finset.image_congr
      intro B' _
      ext z
      simp only [Function.comp_apply, Finset.mem_image, liftB, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rwa [hπ_shift]
      · intro hz
        refine ⟨(z.1, z.2 - (M' : ZMod M)), ?_, by simp [M']⟩
        have h1 : π (z.1, z.2 - (M' : ZMod M)) = π z := by
          have := hπ_shift (z.1, z.2 - (M' : ZMod M))
          simpa using this.symm
        rwa [h1]
  · -- liftP is injective
    intro Q₁ _ Q₂ _ heq
    ext B'
    have h1 : liftB B' ∈ liftP Q₁ ↔ liftB B' ∈ liftP Q₂ := by rw [heq]
    simp only [liftP, Finset.mem_image] at h1
    constructor
    · intro hB'
      rcases h1.mp ⟨B', hB', rfl⟩ with ⟨A', hA', hAe⟩
      have := congrArg (fun B => B.image π) hAe
      rw [hliftB_image, hliftB_image] at this
      rwa [← this]
    · intro hB'
      rcases h1.mpr ⟨B', hB', rfl⟩ with ⟨A', hA', hAe⟩
      have := congrArg (fun B => B.image π) hAe
      rw [hliftB_image, hliftB_image] at this
      rwa [← this]
  · -- liftP is surjective onto Fix
    intro P hP
    simp only [q1, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    obtain ⟨⟨hne, hdisj, hunion, hcard⟩, hfix⟩ := hP
    -- First show every block B ∈ P is fixed setwise by z ↦ (z.1, z.2 + M')
    have hB_inv : ∀ B ∈ P, ∀ z ∈ B, (z.1, z.2 + (M' : ZMod M)) ∈ B := by
      intro B hB
      set B' := B.image (fun z : Fin n × ZMod M => (z.1, z.2 + (M' : ZMod M)))
      have hB'_mem : B' ∈ P := by
        rw [← hfix, q11]
        exact Finset.mem_image_of_mem _ hB
      have hB'_card : B'.card = B.card := by
        apply Finset.card_image_of_injective
        rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (add_right_cancel h.2)
      have hB'_eq : B' = B := hcard B' hB'_mem B hB hB'_card
      intro z hz
      rw [← hB'_eq]
      exact Finset.mem_image_of_mem _ hz
    have hB_inv_t : ∀ B ∈ P, ∀ t : ℕ, ∀ z ∈ B, (z.1, z.2 + ((t * M' : ℕ) : ZMod M)) ∈ B := by
      intro B hB t
      induction t with
      | zero => intro z hz; simpa using hz
      | succ t iht =>
        intro z hz
        have h1 := hB_inv B hB _ (iht z hz)
        have heq : (z.1, z.2 + ((t * M' : ℕ) : ZMod M) + (M' : ZMod M)) =
            (z.1, z.2 + (((t + 1) * M' : ℕ) : ZMod M)) := by
          ext
          · rfl
          · push_cast; ring
        rwa [← heq]
    have hB_lift : ∀ B ∈ P, liftB (B.image π) = B := by
      intro B hB
      ext z
      simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨w, hw, hπeq⟩
        obtain ⟨t, _, rfl⟩ := (hπ_fiber_eq w z).mp hπeq
        exact hB_inv_t B hB t w hw
      · intro hz; exact ⟨z, hz, rfl⟩
    refine ⟨P.image (fun B => B.image π), ?_, ?_⟩
    · simp only [q1, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro B' hB'
        rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
        exact (hne B hB).image π
      · intro B₁' hB₁' B₂' hB₂' hne12
        rcases Finset.mem_image.mp hB₁' with ⟨B₁, hB₁, rfl⟩
        rcases Finset.mem_image.mp hB₂' with ⟨B₂, hB₂, rfl⟩
        have hB12 : B₁ ≠ B₂ := fun h => hne12 (by rw [h])
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy1 with ⟨z₁, hz₁, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨z₂, hz₂, hπeq⟩
        obtain ⟨t, _, rfl⟩ := (hπ_fiber_eq z₂ z₁).mp hπeq
        have hz₁_in_B₂ := hB_inv_t B₂ hB₂ t z₂ hz₂
        exact Finset.disjoint_left.mp (hdisj B₁ hB₁ B₂ hB₂ hB12) hz₁ hz₁_in_B₂
      · ext y
        simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
        obtain ⟨z, rfl⟩ := hπ_surj y
        have hm : z ∈ P.biUnion id := by rw [hunion]; exact Finset.mem_univ _
        rcases Finset.mem_biUnion.mp hm with ⟨B, hB, hz⟩
        exact ⟨B.image π, ⟨B, hB, rfl⟩, Finset.mem_image_of_mem _ hz⟩
      · intro B₁' hB₁' B₂' hB₂' hce
        rcases Finset.mem_image.mp hB₁' with ⟨B₁, hB₁, rfl⟩
        rcases Finset.mem_image.mp hB₂' with ⟨B₂, hB₂, rfl⟩
        have hc1 : B₁.card = (B₁.image π).card * p := by
          conv_lhs => rw [← hB_lift B₁ hB₁]
          exact hliftB_card _
        have hc2 : B₂.card = (B₂.image π).card * p := by
          conv_lhs => rw [← hB_lift B₂ hB₂]
          exact hliftB_card _
        have hBeq : B₁ = B₂ := hcard B₁ hB₁ B₂ hB₂ (by rw [hc1, hc2, hce])
        rw [hBeq]
    · unfold liftP
      rw [Finset.image_image]
      ext B
      simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨A, hA, rfl⟩
        rwa [hB_lift A hA]
      · intro hB
        exact ⟨B, hB, hB_lift B hB⟩

private lemma q18 :
    ∀ (p n k : ℕ), p.Prime → 1 ≤ n → 1 ≤ k →
      a007837 (n * p ^ k) ≡ a007837 (n * p ^ (k - 1)) [MOD p ^ k] := by
  classical
  intro p n k hp _ hk
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
  rw [q8 n (p ^ k), q8 n (p ^ (k - 1))]
  have hsplit := Finset.card_filter_add_card_filter_not (s := q1 (Fin n × ZMod (p ^ k)))
    (p := fun P => (q10 n (p ^ k))^[p ^ (k - 1)] P = P)
  have hfix := q17 p n k hp hk
  have hdvd := q16 p n k hp hk
  rcases hdvd with ⟨q, hq⟩
  rw [← hsplit, hfix, hq]
  rw [Nat.ModEq, Nat.add_mul_mod_self_left]

end OMA.P_oeis_a007837

theorem OMA.solution : type_of% @OMA.S_oeis_a007837.main :=
  OMA.P_oeis_a007837.q18
