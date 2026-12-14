import OMAStatements.S_mo_489485

open OMA.S_mo_489485

private lemma conjFn_mul {G K : Type} [Group G] (N : Subgroup G) [N.Normal]
    (a b : G) (θ : N → K) :
    conjFn N (a * b) θ = conjFn N a (conjFn N b θ) := by
  funext n
  simp only [conjFn, mul_inv_rev, mul_assoc]

private lemma conjFn_one {G K : Type} [Group G] (N : Subgroup G) [N.Normal]
    (θ : N → K) :
    conjFn N 1 θ = θ := by
  funext n
  simp [conjFn]

private lemma stabilizer_card_eq {G Ω : Type} [Group G] [MulAction G Ω]
    {ω₀ ω : Ω} {g : G} (hg : g • ω₀ = ω) :
    Nat.card (MulAction.stabilizer G ω) = Nat.card (MulAction.stabilizer G ω₀) := by
  refine (Nat.card_congr ?_).symm
  refine
    { toFun := fun x => ⟨g * x.1 * g⁻¹, by
        change (g * x.1 * g⁻¹) • ω = ω
        rw [← hg, mul_smul, mul_smul, inv_smul_smul, x.2]⟩
      invFun := fun y => ⟨g⁻¹ * y.1 * g, by
        change (g⁻¹ * y.1 * g) • ω₀ = ω₀
        rw [mul_smul, mul_smul, hg, y.2, ← hg, inv_smul_smul]⟩
      left_inv := fun x => Subtype.ext (by simp [mul_assoc])
      right_inv := fun y => Subtype.ext (by simp [mul_assoc]) }

private lemma card_eq_stabilizer_index {G Ω : Type} [Group G] [Fintype G]
    [MulAction G Ω] [Fintype Ω] [MulAction.IsPretransitive G Ω] (ω₀ : Ω) :
    Fintype.card Ω = (MulAction.stabilizer G ω₀).index := by
  have horb : MulAction.orbit G ω₀ = Set.univ := by
    ext ω
    simp only [Set.mem_univ, iff_true]
    exact MulAction.exists_smul_eq G ω₀ ω
  have e1 : Ω ≃ MulAction.orbit G ω₀ :=
    (Equiv.Set.univ Ω).symm.trans (Equiv.setCongr horb.symm)
  have e2 : Ω ≃ G ⧸ MulAction.stabilizer G ω₀ :=
    e1.trans (MulAction.orbitEquivQuotientStabilizer G ω₀)
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e2, Subgroup.index_eq_card]

private lemma card_mul_relIndex_eq {G : Type} [Group G] [Fintype G]
    {H K : Subgroup G} (hHK : H ≤ K) :
    Nat.card H * H.relIndex K = Nat.card K := by
  have e : H.subgroupOf K ≃ H :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hHK x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Subgroup.relIndex, Subgroup.card_mul_index]

private lemma charInner_conj {G K : Type} [Group G] [Field K]
    (N : Subgroup G) [N.Normal] [Fintype N] (g : G) (α β : N → K) :
    charInner N (conjFn N g α) (conjFn N g β) = charInner N α β := by
  unfold charInner
  congr 1
  let e : N ≃ N :=
    { toFun := fun n => ⟨g⁻¹ * n.1 * g, Subgroup.Normal.conj_mem' ‹N.Normal› n.1 n.2 g⟩
      invFun := fun n => ⟨g * n.1 * g⁻¹, Subgroup.Normal.conj_mem ‹N.Normal› n.1 n.2 g⟩
      left_inv := fun n => Subtype.ext (by simp [mul_assoc])
      right_inv := fun n => Subtype.ext (by simp [mul_assoc]) }
  refine Fintype.sum_equiv e _ _ fun n => ?_
  have hinv : e n⁻¹ = (e n)⁻¹ := by
    apply Subtype.ext
    change g⁻¹ * n.1⁻¹ * g = (g⁻¹ * n.1 * g)⁻¹
    simp [mul_inv_rev, mul_assoc]
  change α (e n) * β (e n⁻¹) = α (e n) * β (e n)⁻¹
  rw [hinv]

private lemma charInner_comm {G K : Type} [Group G] [Field K]
    (N : Subgroup G) [Fintype N] (α β : N → K) :
    charInner N α β = charInner N β α := by
  unfold charInner
  congr 1
  refine Fintype.sum_equiv (Equiv.inv N) _ _ fun n => ?_
  simp [mul_comm]

private lemma charInner_sum_left {G K ι : Type} [Group G] [Field K]
    (N : Subgroup G) [Fintype N] (s : Finset ι) (m : ι → K) (f : ι → N → K) (β : N → K) :
    charInner N (fun n => ∑ i ∈ s, m i * f i n) β =
      ∑ i ∈ s, m i * charInner N (f i) β := by
  unfold charInner
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  ac_rfl

private lemma orbit_card_eq_inertia_index {G K : Type} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] (θ₀ : N → K) (O : Finset (N → K))
    (hO : ∀ θ : N → K, θ ∈ O ↔ ∃ g : G, θ = conjFn N g θ₀) :
    O.card = (inertiaSubgroup N θ₀).index := by
  let T := inertiaSubgroup N θ₀
  let toO : G ⧸ T → {θ : N → K // θ ∈ O} :=
    fun q => Quotient.liftOn' q (fun g : G => (⟨conjFn N g θ₀, (hO _).2 ⟨g, rfl⟩⟩ : {θ // θ ∈ O}))
      (fun a b hab => by
        apply Subtype.ext
        have hmem : a⁻¹ * b ∈ T := QuotientGroup.leftRel_apply.mp hab
        have hfix : conjFn N (a⁻¹ * b) θ₀ = θ₀ := hmem
        have h1 : conjFn N b θ₀ = conjFn N a (conjFn N (a⁻¹ * b) θ₀) := by
          rw [← conjFn_mul, mul_inv_cancel_left]
        dsimp only
        rw [h1, hfix])
  have hbij : Function.Bijective toO := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂' x y (fun a b h => ?_) hxy
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      change conjFn N (a⁻¹ * b) θ₀ = θ₀
      have hval : conjFn N a θ₀ = conjFn N b θ₀ := congrArg Subtype.val h
      rw [conjFn_mul, ← hval, ← conjFn_mul, inv_mul_cancel, conjFn_one]
    · rintro ⟨θ, hθ⟩
      rcases (hO θ).1 hθ with ⟨g, rfl⟩
      exact ⟨(g : G ⧸ T), rfl⟩
  have e : G ⧸ T ≃ {θ : N → K // θ ∈ O} := Equiv.ofBijective toO hbij
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr e,
    Subgroup.index_eq_card]

theorem OMA.solution : type_of% @OMA.S_mo_489485.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G Ω _ _ _ _ _ ω₀
    have hcard : Fintype.card Ω = (MulAction.stabilizer G ω₀).index :=
      card_eq_stabilizer_index ω₀
    refine ⟨fun ω => ?_, hcard, fun m d hm hd => ?_⟩
    · rcases MulAction.exists_smul_eq G ω₀ ω with ⟨g, hg⟩
      exact stabilizer_card_eq hg
    · have hm_const : ∀ ω : Ω, m ω = m ω₀ := fun ω => by
        rcases MulAction.exists_smul_eq G ω₀ ω with ⟨g, rfl⟩
        exact hm g ω₀
      have hd_const : ∀ ω : Ω, d ω = d ω₀ := fun ω => by
        rcases MulAction.exists_smul_eq G ω₀ ω with ⟨g, rfl⟩
        exact hd g ω₀
      refine ⟨hm_const, hd_const, ?_⟩
      have hsum : ∑ ω : Ω, m ω * d ω = ∑ _ω : Ω, m ω₀ * d ω₀ :=
        Finset.sum_congr rfl fun ω _ => by rw [hm_const ω, hd_const ω]
      rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, hcard]
  · intro G Ω _ _ _ _ _ I hI ω₀
    have hI_card : ∀ ω : Ω, Nat.card (I ω) = Nat.card (I ω₀) := fun ω => by
      rcases MulAction.exists_smul_eq G ω₀ ω with ⟨g, hg⟩
      refine (Nat.card_congr ?_).symm
      refine
        { toFun := fun x => ⟨g * x.1 * g⁻¹, by rw [← hg]; exact (hI.2 g ω₀ x.1).1 x.2⟩
          invFun := fun y => ⟨g⁻¹ * y.1 * g, by
            have hy : g * (g⁻¹ * y.1 * g) * g⁻¹ ∈ I (g • ω₀) := by
              rw [hg]
              simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
              exact y.2
            exact (hI.2 g ω₀ _).2 hy⟩
          left_inv := fun x => Subtype.ext (by simp [mul_assoc])
          right_inv := fun y => Subtype.ext (by simp [mul_assoc]) }
    have hrel : ∀ ω : Ω,
        (I ω).relIndex (MulAction.stabilizer G ω) =
          (I ω₀).relIndex (MulAction.stabilizer G ω₀) := fun ω => by
      rcases MulAction.exists_smul_eq G ω₀ ω with ⟨g, hg⟩
      have h1 := card_mul_relIndex_eq (hI.1 ω)
      have h0 := card_mul_relIndex_eq (hI.1 ω₀)
      rw [hI_card ω, stabilizer_card_eq hg, ← h0] at h1
      have hpos : 0 < Nat.card (I ω₀) := Nat.card_pos
      exact Nat.eq_of_mul_eq_mul_left hpos h1
    refine ⟨hI_card, hrel, ?_⟩
    rw [card_mul_relIndex_eq (hI.1 ω₀), card_eq_stabilizer_index (G := G) ω₀,
      Subgroup.card_mul_index, Nat.card_eq_fintype_card]
  · intro G K _ _ _ N _ _
    refine ⟨charInner_conj N, fun g α => ?_, ?_⟩
    · change α ⟨g⁻¹ * 1 * g, _⟩ = α 1
      congr 1
      exact Subtype.ext (by simp)
    · intro _ χ θ₀ O m hχ hθ₀ hO horth hdecomp
      have hNle : N ≤ inertiaSubgroup N θ₀ := by
        intro n hn
        change conjFn N n θ₀ = θ₀
        funext x
        exact hθ₀ ⟨n, hn⟩ x
      have hχ_conj : ∀ g : G, conjFn N g (fun n : N => χ n.1) = (fun n : N => χ n.1) := by
        intro g
        funext n
        exact hχ g n.1
      have hm_eq : ∀ θ ∈ O, m θ = charInner N (fun n : N => χ n.1) θ₀ := by
        intro θ hθ
        have hinner : charInner N (fun n : N => χ n.1) θ = m θ := by
          have hfn : (fun n : N => χ n.1) = (fun n : N => ∑ ψ ∈ O, m ψ * ψ n) :=
            funext hdecomp
          rw [hfn, charInner_sum_left]
          have hsum : ∑ ψ ∈ O, m ψ * charInner N ψ θ =
              ∑ ψ ∈ O, if ψ = θ then m ψ else 0 := by
            refine Finset.sum_congr rfl fun ψ hψ => ?_
            rw [horth ψ hψ θ hθ]
            split_ifs <;> simp
          rw [hsum, Finset.sum_ite_eq' O θ m, if_pos hθ]
        rcases (hO θ).1 hθ with ⟨g, rfl⟩
        have hc := charInner_conj N g (fun n : N => χ n.1) θ₀
        rw [hχ_conj g] at hc
        rw [← hinner, hc]
      have hOcard : O.card = (inertiaSubgroup N θ₀).index :=
        orbit_card_eq_inertia_index N θ₀ O hO
      have hdeg : χ 1 = charInner N (fun n : N => χ n.1) θ₀ * θ₀ 1 *
          ((inertiaSubgroup N θ₀).index : K) := by
        have h1 := hdecomp 1
        change χ 1 = ∑ θ ∈ O, m θ * θ 1 at h1
        rw [h1]
        have hsum : ∑ θ ∈ O, m θ * θ 1 =
            ∑ _θ ∈ O, charInner N (fun n : N => χ n.1) θ₀ * θ₀ 1 := by
          refine Finset.sum_congr rfl fun θ hθ => ?_
          rw [hm_eq θ hθ]
          rcases (hO θ).1 hθ with ⟨g, rfl⟩
          congr 1
          change θ₀ ⟨g⁻¹ * 1 * g, _⟩ = θ₀ 1
          congr 1
          exact Subtype.ext (by simp)
        rw [hsum, Finset.sum_const, nsmul_eq_mul, hOcard, mul_comm]
      have hnorm : charInner N (fun n : N => χ n.1) (fun n : N => χ n.1) =
          ((inertiaSubgroup N θ₀).index : K) *
            (charInner N (fun n : N => χ n.1) θ₀) ^ 2 := by
        have hfn : (fun n : N => χ n.1) = (fun n : N => ∑ θ ∈ O, m θ * θ n) :=
          funext hdecomp
        have hstep := charInner_sum_left N O m (fun θ => θ) (fun n : N => χ n.1)
        rw [← hfn] at hstep
        rw [hstep]
        have hsum : ∑ θ ∈ O, m θ * charInner N θ (fun n : N => χ n.1) =
            ∑ _θ ∈ O, (charInner N (fun n : N => χ n.1) θ₀) ^ 2 := by
          refine Finset.sum_congr rfl fun θ hθ => ?_
          rw [hm_eq θ hθ, charInner_comm N θ]
          rcases (hO θ).1 hθ with ⟨g, rfl⟩
          have hc := charInner_conj N g (fun n : N => χ n.1) θ₀
          rw [hχ_conj g] at hc
          rw [hc, sq]
        rw [hsum, Finset.sum_const, nsmul_eq_mul, hOcard]
      have htower : N.index = N.relIndex (inertiaSubgroup N θ₀) * O.card := by
        rw [hOcard, Subgroup.relIndex_mul_index hNle]
      exact ⟨hNle, hm_eq, hOcard, hdeg, hnorm, htower⟩
