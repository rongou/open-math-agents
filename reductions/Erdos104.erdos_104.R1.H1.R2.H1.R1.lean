import OMAReductions.R_Erdos104_erdos_104_R1_H1_R2

-- Reduction Erdos104.erdos_104.R1.H1.R2.H1.R1 of step Erdos104.erdos_104.R1.H1.R2.H1
-- Credit: @pRizz

/-! A cubic family of supported triples concentrates on one unit circle.
The ordinary circles through its pairs have centers at sums of the corresponding
unit vectors. Control the resulting triples for points inside the circle and for
points in the exterior annulus. -/

open EuclideanGeometry Finset
open scoped EuclideanGeometry BigOperators Classical
open OMA.R_Erdos104_erdos_104_R1_H1_R2

namespace OMA.R_Erdos104_erdos_104_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    ∀ A X : Finset ℝ², A.card ≤ n → X.card ≤ n →
      (∀ a ∈ A, ‖a‖ = 1) → (∀ x ∈ X, ‖x‖ < 1) →
      (((A.offDiag ×ˢ X).filter fun z =>
        dist z.2 (z.1.1 + z.1.2) = 1).card : ℝ) ≤ ε * (n : ℝ)^2

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    ∀ A X : Finset ℝ², A.card ≤ n → X.card ≤ n →
      (∀ a ∈ A, ‖a‖ = 1) → (∀ x ∈ X, 1 < ‖x‖ ∧ ‖x‖ ≤ 3) →
      (((A.offDiag ×ˢ X).filter fun z =>
        dist z.2 (z.1.1 + z.1.2) = 1).card : ℝ) ≤ ε * (n : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos104_erdos_104_R1_H1_R2.H1 := by
  intro hi ho
  classical

  let fibre (F : Finset (Finset ℝ²)) (D : (Sphere ℝ²) → Finset ℝ²) (s : (Sphere ℝ²)) : Finset (Finset ℝ²) :=
    F.filter fun t => t ⊆ D s

  have pair_budget (Q : Finset ℝ²) (R : Finset (Sphere ℝ²)) (D : (Sphere ℝ²) → Finset ℝ²)
      (hD : ∀ s ∈ R, D s ⊆ Q)
      (hpairs : ∀ x ∈ Q.offDiag,
        (R.filter fun s => x.1 ∈ D s ∧ x.2 ∈ D s).card ≤ 2) :
      (∑ s ∈ R, (D s).offDiag.card) ≤ 2*Q.card^2 := by
    have hrow : ∀ s ∈ R, (D s).offDiag =
        Q.offDiag.filter (fun p => p.1 ∈ D s ∧ p.2 ∈ D s) := by
      intro s hs
      ext p
      simp only [mem_offDiag,mem_filter]
      have ha := hD s hs (x := p.1)
      have hb := hD s hs (x := p.2)
      tauto
    rw [sum_congr rfl fun s hs => congrArg Finset.card (hrow s hs)]
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    calc
      _ ≤ ∑ _x ∈ Q.offDiag, 2 := sum_le_sum hpairs
      _ = 2*Q.offDiag.card := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (by rw [offDiag_card,pow_two]; exact Nat.sub_le _ _)

  have choose3_le_mass (m : Nat) :
      m.choose 3 ≤ m*(m*(m-1)) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose m 3
    have hExp : m.descFactorial 3 = m*(m-1)*(m-2) := by
      simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero]
      ring
    rw [hExp, show Nat.factorial 3 = 6 by decide] at h
    have ht : 6*m.choose 3 ≤ m*(m*(m-1)) := by
      calc
        _ = m*(m-1)*(m-2) := h.symm
        _ ≤ m*(m-1)*m := Nat.mul_le_mul_left _ (Nat.sub_le m 2)
        _ = _ := by ring
    omega

  have fibre_le_mass (F : Finset (Finset ℝ²)) (D : (Sphere ℝ²) → Finset ℝ²) (s : (Sphere ℝ²))
      (hF : ∀ t ∈ F, t.card = 3) :
      (fibre F D s).card ≤ (D s).card * (D s).offDiag.card := by
    have hsub : fibre F D s ⊆ (D s).powersetCard 3 := by
      intro t ht
      obtain ⟨htF,hsub⟩ := mem_filter.mp ht
      exact mem_powersetCard.mpr ⟨hsub,hF t htF⟩
    calc
      _ ≤ ((D s).powersetCard 3).card := card_le_card hsub
      _ = (D s).card.choose 3 := card_powersetCard _ _
      _ ≤ _ := by
        rw [offDiag_card, ← show (D s).card*((D s).card-1) =
          (D s).card*(D s).card-(D s).card by rw [Nat.mul_sub_left_distrib,mul_one]]
        exact choose3_le_mass _

  /- A circle must carry many of the actual supplied triples, not just many vertices. -/
  have popular_fibre {Q : Finset ℝ²} {R : Finset (Sphere ℝ²)} {F : Finset (Finset ℝ²)}
      {D : (Sphere ℝ²) → Finset ℝ²} {γ : ℝ} (hγ : 0 < γ) (hQ : 0 < Q.card)
      (hD : ∀ s ∈ R, D s ⊆ Q ∧ 4 ≤ (D s).card)
      (hpairs : ∀ x ∈ Q.offDiag,
        (R.filter fun s => x.1 ∈ D s ∧ x.2 ∈ D s).card ≤ 2)
      (hF : ∀ t ∈ F, t.card = 3 ∧ ∃ s ∈ R, t ⊆ D s)
      (hmass : γ*(Q.card:ℝ)^3 ≤ F.card) :
      ∃ s ∈ R, γ^3/256*(Q.card:ℝ)^3 ≤ (fibre F D s).card := by
    let n : ℝ := Q.card
    let κ := γ/4
    let β := γ*κ^2/16
    let big := R.filter (fun s => κ*n ≤ ((D s).card:ℝ))
    let little := R.filter (fun s => ¬κ*n ≤ ((D s).card:ℝ))
    let f (s : (Sphere ℝ²)) : ℝ := (fibre F D s).card
    let e (s : (Sphere ℝ²)) : ℝ := (D s).offDiag.card
    have hn : 0 < n := by
      dsimp [n]
      exact_mod_cast hQ
    have hκ : 0 < κ := by dsimp [κ]; positivity
    have hbudget : ∑ s ∈ R, e s ≤ 2*n^2 := by
      dsimp [e,n]
      exact_mod_cast pair_budget Q R D (fun s hs => (hD s hs).1) hpairs
    have hcover : F.card ≤ ∑ s ∈ R, f s := by
      have sub : F ⊆ R.biUnion (fibre F D) := by
        intro t ht
        obtain ⟨s,hs,hsub⟩ := (hF t ht).2
        exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨ht,hsub⟩⟩
      dsimp [f]
      exact_mod_cast (card_le_card sub).trans Finset.card_biUnion_le
    have hf (s : (Sphere ℝ²)) : f s ≤ ((D s).card:ℝ)*e s := by
      dsimp [f,e]
      exact_mod_cast fibre_le_mass F D s (fun t ht => (hF t ht).1)
    have he (s : (Sphere ℝ²)) : 0 ≤ e s := by dsimp [e]; positivity
    have hsmall : ∑ s ∈ little, f s ≤ γ/2*n^3 := by
      calc
        _ ≤ ∑ s ∈ little, (κ*n)*e s := by
          apply sum_le_sum
          intro s hs
          exact (hf s).trans (mul_le_mul_of_nonneg_right
            (le_of_lt (lt_of_not_ge (mem_filter.mp hs).2)) (he s))
        _ = (κ*n)*∑ s ∈ little, e s := (mul_sum _ _ _).symm
        _ ≤ (κ*n)*(2*n^2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun s _ _ => he s)).trans hbudget
        _ = _ := by dsimp [κ]; ring
    have hbig_point (s : (Sphere ℝ²)) (hs : s ∈ big) : (κ*n)^2/2 ≤ e s := by
      obtain ⟨hsR,hm⟩ := mem_filter.mp hs
      have h4 : (4:ℝ) ≤ (D s).card := by exact_mod_cast (hD s hsR).2
      have heq : e s = ((D s).card:ℝ)*(((D s).card:ℝ)-1) := by
        dsimp [e]
        rw [offDiag_card, ← show (D s).card*((D s).card-1) =
          (D s).card*(D s).card-(D s).card by rw [Nat.mul_sub_left_distrib,mul_one], Nat.cast_mul,
          Nat.cast_sub (by exact_mod_cast (show (1:ℝ) ≤ (D s).card by linarith)),Nat.cast_one]
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ κ*n) hm 2
      rw [heq]
      nlinarith only [hpow,h4,mul_nonneg (show (0:ℝ) ≤ (D s).card by positivity)
        (show (0:ℝ) ≤ ((D s).card:ℝ)-2 by linarith)]
    have hbig_bound : (κ^2/2) * (big.card:ℝ) ≤ 2 := by
      have hsum : ∑ s ∈ big, ((κ*n)^2/2) ≤ 2*n^2 :=
        (sum_le_sum hbig_point).trans
          ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s _ _ => he s)).trans hbudget)
      simp only [sum_const,nsmul_eq_mul] at hsum
      have hm : (n^2)*((κ^2/2)*(big.card:ℝ)) ≤ n^2*2 := by
        calc
          _ = (big.card:ℝ)*((κ*n)^2/2) := by ring
          _ ≤ _ := by simpa only [mul_comm] using hsum
      exact le_of_mul_le_mul_left hm (by positivity)
    have hβ : β = γ^3/256 := by dsimp [β,κ]; ring
    rw [← hβ]
    by_contra! hall
    have hlarge : ∑ s ∈ big, f s ≤ γ/4*n^3 := by
      calc
        _ ≤ ∑ _s ∈ big, β*n^3 := sum_le_sum (fun s hs => (hall s (mem_filter.mp hs).1).le)
        _ = (big.card:ℝ)*(β*n^3) := by rw [sum_const,nsmul_eq_mul]
        _ = ((κ^2/2)*(big.card:ℝ))*(γ/8*n^3) := by dsimp [β]; ring
        _ ≤ 2*(γ/8*n^3) := mul_le_mul_of_nonneg_right hbig_bound (by positivity)
        _ = _ := by ring
    have hsum : (∑ s ∈ big, f s) + ∑ s ∈ little, f s = ∑ s ∈ R, f s :=
      sum_filter_add_sum_filter_not R (fun s => κ*n ≤ ((D s).card:ℝ)) f
    change γ*n^3 ≤ (F.card:ℝ) at hmass
    have hp : 0 < γ*n^3 := by positivity
    linarith only [hmass,hcover,hsmall,hlarge,hsum,hp]

  let onCircle (Q : Finset ℝ²) (s : (Sphere ℝ²)) : Finset ℝ² :=
    Q.filter fun p => p ∈ s

  let intersection (Q : Finset ℝ²) (s t : (Sphere ℝ²)) : Finset ℝ² :=
    Q.filter fun p => p ∈ s ∧ p ∈ t

  let crossing (Q : Finset ℝ²) (T : Finset (Sphere ℝ²)) (s : (Sphere ℝ²)) : Finset (Sphere ℝ²) :=
    T.filter fun t => t ≠ s ∧ 2 ≤ (intersection Q s t).card

  have intersection_card_le_two (Q : Finset ℝ²) {s t : (Sphere ℝ²)} (hne : s ≠ t)
      (hs : s.radius=1) (ht : t.radius=1) : (intersection Q s t).card ≤ 2 := by
    obtain ⟨F,hF,hcover⟩ := exists_two_candidates s.center t.center 1 1
    have hcent : s.center ≠ t.center := fun he => hne (Sphere.ext he (hs.trans ht.symm))
    refine (card_le_card ?_).trans hF
    intro p hp
    obtain ⟨_,hps,hpt⟩ := mem_filter.mp hp
    exact hcover hcent p ((mem_sphere.mp hps).trans hs) ((mem_sphere.mp hpt).trans ht)

  have fibres_at_most_crossing_mul (Q : Finset ℝ²) (T : Finset (Sphere ℝ²))
      (F : Finset (Finset ℝ²)) (s : (Sphere ℝ²)) (hs : s.radius=1)
      (hT : ∀ t ∈ T, t.radius=1)
      (hF : ∀ t ∈ F, t.card=3)
      (hshadow : ∀ t ∈ F, (¬ ∃ c ∈ T, ∀ p ∈ t, p ∈ c) ∧
        (∀ u ∈ t, ∀ v ∈ t, u ≠ v → ∃ c ∈ T, u ∈ c ∧ v ∈ c)) :
      (fibre F (onCircle Q) s).card ≤ (crossing Q T s).card*Q.card := by
    have hmap : ∀ t ∈ fibre F (onCircle Q) s, ∃ c w,
        c ∈ crossing Q T s ∧ w ∈ Q ∧ t = insert w (intersection Q s c) := by
      intro t ht
      obtain ⟨htF,hts⟩ := mem_filter.mp ht
      obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp
        (by rw [hF t htF]; decide)
      obtain ⟨c,hc,huc,hvc⟩ := (hshadow t htF).2 u hu v hv huv
      have hne : c ≠ s := by
        intro he
        subst c
        exact (hshadow t htF).1 ⟨s,hc,fun p hp => (mem_filter.mp (hts hp)).2⟩
      have hpair : ({u,v} : Finset ℝ²) ⊆ intersection Q s c := by
        intro p hp
        have hm := mem_insert.mp hp
        rcases hm with rfl | he
        · obtain ⟨huQ,hus⟩ := mem_filter.mp (hts hu)
          exact mem_filter.mpr ⟨huQ,hus,huc⟩
        · have h := mem_singleton.mp he
          subst p
          obtain ⟨hvQ,hvs⟩ := mem_filter.mp (hts hv)
          exact mem_filter.mpr ⟨hvQ,hvs,hvc⟩
      have hi : ({u,v} : Finset ℝ²) = intersection Q s c :=
        eq_of_subset_of_card_le hpair
          (by simpa [huv] using intersection_card_le_two Q hne.symm hs (hT c hc))
      have hci : c ∈ crossing Q T s := by
        refine mem_filter.mpr ⟨hc,hne,?_⟩
        rw [← hi]
        simp [huv]
      have hsub : insert w ({u,v}:Finset ℝ²) ⊆ t := by
        intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact hw
        · exact hu
        · exact hv
      have ht_eq : insert w ({u,v}:Finset ℝ²) = t :=
        eq_of_subset_of_card_le hsub (by simp [hF t htF,huv,Ne.symm huw,Ne.symm hvw])
      rw [hi] at ht_eq
      exact ⟨c,w,hci,(mem_filter.mp (hts hw)).1,ht_eq.symm⟩
    choose! c w hc hw he using hmap
    have hcard : (fibre F (onCircle Q) s).card ≤ ((crossing Q T s) ×ˢ Q).card := by
      apply card_le_card_of_injOn (fun t => (c t,w t))
      · intro t ht
        exact mem_product.mpr ⟨hc t ht,hw t ht⟩
      · intro t ht u hu h
        have h₁ : c t = c u := congrArg Prod.fst h
        have h₂ : w t = w u := congrArg Prod.snd h
        rw [he t ht,he u hu,h₁,h₂]
    simpa using hcard

  have reflected_center {s t : (Sphere ℝ²)} {p q : ℝ²}
      (hs : s.radius=1) (ht : t.radius=1) (hst : s≠t)
      (hpq : p≠q) (hdiam : dist p q < 2)
      (hps : p ∈ s) (hqs : q ∈ s) (hpt : p ∈ t) (hqt : q ∈ t) :
      t.center = p+q-s.center := by
    let A : (Sphere ℝ²) := ⟨p,1⟩
    let B : (Sphere ℝ²) := ⟨q,1⟩
    let v := p+q-s.center
    have hAB : A≠B := fun he => hpq (congrArg Sphere.center he)
    have hsA : s.center ∈ A := mem_sphere'.mpr ((mem_sphere.mp hps).trans hs)
    have hsB : s.center ∈ B := mem_sphere'.mpr ((mem_sphere.mp hqs).trans hs)
    have htA : t.center ∈ A := mem_sphere'.mpr ((mem_sphere.mp hpt).trans ht)
    have htB : t.center ∈ B := mem_sphere'.mpr ((mem_sphere.mp hqt).trans ht)
    have hvA : v ∈ A := by
      apply mem_sphere'.mpr
      change dist p v = 1
      rw [dist_eq_norm,show p-v=s.center-q by dsimp [v]; abel,← dist_eq_norm,dist_comm]
      exact (mem_sphere.mp hqs).trans hs
    have hvB : v ∈ B := by
      apply mem_sphere'.mpr
      change dist q v = 1
      rw [dist_eq_norm,show q-v=s.center-p by dsimp [v]; abel,← dist_eq_norm,dist_comm]
      exact (mem_sphere.mp hps).trans hs
    have hsv : s.center ≠ v := by
      intro he
      have he' : p+q = s.center+s.center := sub_eq_iff_eq_add.mp he.symm
      have hq : q = s.center+s.center-p := by
        apply eq_sub_iff_add_eq.mpr
        simpa only [add_comm q p] using he'
      have hv : p-q = (2:ℝ) • (p-s.center) := by rw [hq,two_smul]; abel
      have hn : ‖p-s.center‖ = 1 := by
        rw [← dist_eq_norm]
        exact (mem_sphere.mp hps).trans hs
      have h2 : dist p q = 2 := by
        rw [dist_eq_norm,hv,norm_smul,hn,mul_one]
        norm_num
      exact (ne_of_lt hdiam) h2
    rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      (V := ℝ²) (by simp) hAB hsv hsA hvA htA hsB hvB htB with h | h
    · exact (hst (Sphere.ext h.symm (hs.trans ht.symm))).elim
    · exact h

  let twoOnEstimate : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ Q : Finset ℝ², N ≤ Q.card →
      ∀ s : (Sphere ℝ²), s.radius=1 → ∀ T : Finset (Sphere ℝ²),
        (∀ t ∈ T, t.radius=1 ∧ (onCircle Q t).card=3 ∧
          ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ t → b ∈ t → dist a b < 2) →
        ((crossing Q T s).card:ℝ) ≤ ε*(Q.card:ℝ)^2

  have h1_of_twoOnEstimate (estimate : twoOnEstimate) :
      OMA.R_Erdos104_erdos_104_R1_H1_R2.H1 := by
    intro _ γ _ hγ
    let ε := γ^3/512
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨N,hN⟩ := estimate ε hε
    refine ⟨max 1 N,?_⟩
    intro Q hQ _ T hT _ _ hbad
    obtain ⟨_,F,hFsub,hFcard,hF⟩ := hbad
    have hQ1 : 1 ≤ Q.card := (le_max_left _ _).trans hQ
    have hQN : N ≤ Q.card := (le_max_right _ _).trans hQ
    have hfin : ({s : (Sphere ℝ²) | s.radius=1 ∧ 4 ≤ (onCircle Q s).card}).Finite :=
      (rich_circles_finite Q).subset (fun _ hs => ⟨hs.1,(by decide : 3≤4).trans hs.2⟩)
    let R := hfin.toFinset
    have hD : ∀ s ∈ R, onCircle Q s ⊆ Q ∧ 4 ≤ (onCircle Q s).card :=
      fun s hs => ⟨filter_subset _ _,(hfin.mem_toFinset.mp hs).2⟩
    have hb : ∀ x ∈ Q.offDiag,
        (R.filter fun s => x.1 ∈ onCircle Q s ∧ x.2 ∈ onCircle Q s).card ≤ 2 := by
      intro x hx
      obtain ⟨hfin',hcount⟩ := pair_circles_finite (mem_offDiag.mp hx).2.2
      have sub : (↑(R.filter fun s => x.1 ∈ onCircle Q s ∧ x.2 ∈ onCircle Q s) : Set (Sphere ℝ²)) ⊆
          {s : (Sphere ℝ²) | s.radius=1 ∧ x.1∈s ∧ x.2∈s} := by
        intro s hs
        obtain ⟨hsR,h₁,h₂⟩ := mem_filter.mp hs
        exact ⟨(hfin.mem_toFinset.mp hsR).1,(mem_filter.mp h₁).2,(mem_filter.mp h₂).2⟩
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard sub hfin').trans hcount
    have hcover : ∀ t ∈ F, t.card=3 ∧ ∃ s ∈ R, t ⊆ onCircle Q s := by
      intro t ht
      obtain ⟨hq,hcard⟩ := mem_powersetCard.mp (hFsub ht)
      obtain ⟨s,hs,hpts,h4⟩ := (hF t ht).2.2
      exact ⟨hcard,s,hfin.mem_toFinset.mpr ⟨hs,h4⟩,
        fun p hp => mem_filter.mpr ⟨hq hp,hpts p hp⟩⟩
    obtain ⟨s,hs,hpop⟩ := popular_fibre hγ (by omega : 0<Q.card) hD hb hcover hFcard
    have hsr := (hfin.mem_toFinset.mp hs).1
    have hT' : ∀ t ∈ T, t.radius=1 ∧ (onCircle Q t).card=3 ∧
        ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ t → b ∈ t → dist a b < 2 := by
      intro t ht
      obtain ⟨hr,h3,hN⟩ := hT t ht
      exact ⟨hr,(contacts_card Q t).trans h3,hN⟩
    have hcross := hN Q hQN s hsr T hT'
    have hinj := fibres_at_most_crossing_mul Q T F s hsr
        (fun t ht => (hT t ht).1) (fun t ht => (hcover t ht).1)
        (fun t ht => ⟨(hF t ht).1,(hF t ht).2.1⟩)
    have hreal : (fibre F (onCircle Q) s).card ≤
        (crossing Q T s).card * (Q.card:ℝ) := by exact_mod_cast hinj
    have hQp : 0 < (Q.card:ℝ) := by exact_mod_cast (show 0<Q.card by omega)
    have hprod := mul_le_mul_of_nonneg_right hcross hQp.le
    have hpos : 0 < γ^3*(Q.card:ℝ)^3 := by positivity
    dsimp [ε] at hprod
    nlinarith only [hpop,hreal,hprod,hpos]

  let sumHits (A X : Finset ℝ²) : Finset ((ℝ² × ℝ²) × ℝ²) :=
    (A.offDiag ×ˢ X).filter fun z => dist z.2 (z.1.1+z.1.2)=1

  let offCircleSumEstimate : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∀ A X : Finset ℝ², A.card ≤ n → X.card ≤ n →
        (∀ a ∈ A, ‖a‖=1) → (∀ x ∈ X, ‖x‖ ≠ 1) →
        ((sumHits A X).card:ℝ) ≤ ε*(n:ℝ)^2

  let centeredOn (Q : Finset ℝ²) (s : (Sphere ℝ²)) :=
    (onCircle Q s).image (fun p => p-s.center)

  let centeredOff (Q : Finset ℝ²) (s : (Sphere ℝ²)) :=
    (Q.filter fun p => p ∉ s).image (fun p => p-s.center)

  have crossing_to_sumHits (Q : Finset ℝ²) (T : Finset (Sphere ℝ²)) (s : (Sphere ℝ²)) (hs : s.radius=1)
      (hT : ∀ t ∈ T, t.radius=1 ∧ (onCircle Q t).card=3 ∧
        ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ t → b ∈ t → dist a b < 2) :
      (crossing Q T s).card ≤ (sumHits (centeredOn Q s) (centeredOff Q s)).card := by
    have hmap : ∀ t ∈ crossing Q T s, ∃ a b x,
        ((a,b),x) ∈ sumHits (centeredOn Q s) (centeredOff Q s) ∧
        t.center = a+b+s.center := by
      intro t htc
      obtain ⟨ht,hne,h2⟩ := mem_filter.mp htc
      obtain ⟨hr,h3,hdiam⟩ := hT t ht
      obtain ⟨p,q,hp,hq,hpq⟩ := one_lt_card_iff.mp (by omega : 1 < (intersection Q s t).card)
      obtain ⟨hpQ,hps,hpt⟩ := mem_filter.mp hp
      obtain ⟨hqQ,hqs,hqt⟩ := mem_filter.mp hq
      have hcen := reflected_center hs hr hne.symm hpq (hdiam p hpQ q hqQ hpq hpt hqt)
        hps hqs hpt hqt
      have hthird : ∃ x ∈ Q, x ∈ t ∧ x ∉ s := by
        by_contra! hbad
        have sub : onCircle Q t ⊆ intersection Q s t := by
          intro x hx
          obtain ⟨hxQ,hxt⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨hxQ,hbad x hxQ hxt,hxt⟩
        have hh := (card_le_card sub).trans (intersection_card_le_two Q hne.symm hs hr)
        omega
      obtain ⟨x,hxQ,hxt,hxs⟩ := hthird
      let a := p-s.center
      let b := q-s.center
      let z := x-s.center
      have ha : a ∈ centeredOn Q s := mem_image.mpr ⟨p,mem_filter.mpr ⟨hpQ,hps⟩,rfl⟩
      have hb : b ∈ centeredOn Q s := mem_image.mpr ⟨q,mem_filter.mpr ⟨hqQ,hqs⟩,rfl⟩
      have hz : z ∈ centeredOff Q s := mem_image.mpr ⟨x,mem_filter.mpr ⟨hxQ,hxs⟩,rfl⟩
      have hab : a≠b := by
        intro h
        exact hpq (sub_left_injective h)
      have hsub : a+b=t.center-s.center := by rw [hcen]; dsimp [a,b]; abel
      have hdist : dist z (a+b) = 1 := by
        rw [hsub]
        change dist (x-s.center) (t.center-s.center)=1
        rw [dist_sub_right]
        exact (mem_sphere.mp hxt).trans hr
      refine ⟨a,b,z,mem_filter.mpr ⟨mem_product.mpr ⟨mem_offDiag.mpr ⟨ha,hb,hab⟩,hz⟩,hdist⟩,?_⟩
      rw [hsub]
      abel
    choose! a b x hhit hcenter using hmap
    apply card_le_card_of_injOn (fun t => ((a t,b t),x t))
    · exact fun t ht => hhit t ht
    · intro t ht u hu h
      have ha : a t = a u := congrArg (fun z : (ℝ²×ℝ²)×ℝ² => z.1.1) h
      have hb : b t = b u := congrArg (fun z : (ℝ²×ℝ²)×ℝ² => z.1.2) h
      apply Sphere.ext
      · rw [hcenter t ht,hcenter u hu,ha,hb]
      · exact (hT t (mem_filter.mp ht).1).1.trans (hT u (mem_filter.mp hu).1).1.symm

  have twoOnEstimate_of_offCircleSum (estimate : offCircleSumEstimate) : twoOnEstimate := by
    intro ε hε
    obtain ⟨N,hN⟩ := estimate ε hε
    refine ⟨N,?_⟩
    intro Q hQ s hs T hT
    have hA : (centeredOn Q s).card ≤ Q.card := by
      exact card_image_le.trans (card_filter_le _ _)
    have hX : (centeredOff Q s).card ≤ Q.card := by
      exact card_image_le.trans (card_filter_le _ _)
    have hA' : ∀ a ∈ centeredOn Q s, ‖a‖=1 := by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      rw [← dist_eq_norm]
      exact (mem_sphere.mp (mem_filter.mp hp).2).trans hs
    have hX' : ∀ x ∈ centeredOff Q s, ‖x‖ ≠ 1 := by
      intro x hx hn
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      apply (mem_filter.mp hp).2
      exact mem_sphere.mpr ((dist_eq_norm _ _).trans (hn.trans hs.symm))
    have hcross := crossing_to_sumHits Q T s hs hT
    exact (by exact_mod_cast hcross : ((crossing Q T s).card:ℝ) ≤
      (sumHits (centeredOn Q s) (centeredOff Q s)).card).trans
        (hN Q.card hQ _ _ hA hX hA' hX')

  have h1_of_offCircleSum (estimate : offCircleSumEstimate) :
      OMA.R_Erdos104_erdos_104_R1_H1_R2.H1 :=
    h1_of_twoOnEstimate (twoOnEstimate_of_offCircleSum estimate)

  let innerEstimate : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∀ A X : Finset ℝ², A.card ≤ n → X.card ≤ n →
        (∀ a ∈ A, ‖a‖ = 1) → (∀ x ∈ X, ‖x‖ < 1) →
        ((sumHits A X).card : ℝ) ≤ ε * (n : ℝ)^2

  let outerEstimate : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∀ A X : Finset ℝ², A.card ≤ n → X.card ≤ n →
        (∀ a ∈ A, ‖a‖ = 1) → (∀ x ∈ X, 1 < ‖x‖ ∧ ‖x‖ ≤ 3) →
        ((sumHits A X).card : ℝ) ≤ ε * (n : ℝ)^2

  have offCircleSum_of_radial (hi : innerEstimate) (ho : outerEstimate) :
      offCircleSumEstimate := by
    intro ε hε
    obtain ⟨Ni, hNi⟩ := hi (ε/2) (by positivity)
    obtain ⟨No, hNo⟩ := ho (ε/2) (by positivity)
    refine ⟨max Ni No, ?_⟩
    intro n hn A X hA hX hunit hoff
    let Xi := X.filter fun x => ‖x‖ < 1
    let Xo := X.filter fun x => 1 < ‖x‖ ∧ ‖x‖ ≤ 3
    have hcover : sumHits A X ⊆ sumHits A Xi ∪ sumHits A Xo := by
      rintro ⟨⟨a,b⟩,x⟩ hz
      obtain ⟨hmem, hhit⟩ := mem_filter.mp hz
      obtain ⟨hab, hx⟩ := mem_product.mp hmem
      obtain ⟨ha, hb, _⟩ := mem_offDiag.mp hab
      by_cases hxi : ‖x‖ < 1
      · exact mem_union.mpr (Or.inl (mem_filter.mpr
          ⟨mem_product.mpr ⟨hab, mem_filter.mpr ⟨hx,hxi⟩⟩, hhit⟩))
      have hxlo : 1 < ‖x‖ :=
        lt_of_le_of_ne (le_of_not_gt hxi) (Ne.symm (hoff x hx))
      have hsub : ‖x-(a+b)‖ = 1 := (dist_eq_norm _ _).symm.trans hhit
      have htri := norm_add_le (x-(a+b)) (a+b)
      rw [sub_add_cancel, hsub] at htri
      have hsum := norm_add_le a b
      rw [hunit a ha, hunit b hb] at hsum
      have hxhi : ‖x‖ ≤ 3 := by linarith
      exact mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨mem_product.mpr ⟨hab, mem_filter.mpr ⟨hx,hxlo,hxhi⟩⟩, hhit⟩))
    have hii := hNi n ((le_max_left _ _).trans hn) A Xi hA
      ((card_filter_le _ _).trans hX) hunit (fun _ hx => (mem_filter.mp hx).2)
    have hoo := hNo n ((le_max_right _ _).trans hn) A Xo hA
      ((card_filter_le _ _).trans hX) hunit (fun _ hx => (mem_filter.mp hx).2)
    have hcard := (card_le_card hcover).trans (card_union_le _ _)
    calc
      _ ≤ ((sumHits A Xi).card : ℝ) + ((sumHits A Xo).card : ℝ) := by exact_mod_cast hcard
      _ ≤ ε * (n : ℝ)^2 := by linarith

  have h1_of_radial (hi : innerEstimate) (ho : outerEstimate) :
      OMA.R_Erdos104_erdos_104_R1_H1_R2.H1 :=
    h1_of_offCircleSum (offCircleSum_of_radial hi ho)

  exact h1_of_radial hi ho

end OMA.R_Erdos104_erdos_104_R1_H1_R2_H1_R1
