import OMAReductions.R_mo_348211_R1

-- Credit: @zxcipo753
-- Wang, Weighted Geometric Mean, Minimum Mediated Set, and Optimal Simple
-- Second-Order Cone Representation, Theorem 3.11 and Algorithm 4.1.
-- The incidence determinant argument supplies the lower bound for exact cardinality.

open Finset Matrix OMA.S_mo_348211

private def entry (u c : ℤ) : ℤ := if u = c then 1 else 0

private lemma row_sum (n : ℕ) (c : Fin n ↪ ℤ) (u : ℤ) (i : Fin n) (h : c i = u) :
    ∑ j : Fin n, entry u (c j) = 1 := by
  subst u
  rw [Fintype.sum_eq_single i]
  · simp [entry]
  · intro j hj
    have hn : c i ≠ c j := fun e => hj (c.injective e.symm)
    simp [entry, hn]

private lemma incidence_det_bound (n : ℕ) (u v : Fin n → ℤ) (c : Fin n ↪ ℤ) :
    |(of (fun i j => entry (u i) (c j) - entry (v i) (c j))).det| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      of (fun i j => entry (u i) (c j) - entry (v i) (c j))
    change |M.det| ≤ 1
    by_cases h : ∀ i, (∃ j, c j = u i) ∧ (∃ j, c j = v i)
    · have hv : M *ᵥ (fun _ => (1 : ℤ)) = 0 := by
        funext i
        obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h i
        simp [Matrix.mulVec, dotProduct, M, sum_sub_distrib, row_sum _ _ _ _ ha,
          row_sum _ _ _ _ hb]
      rw [Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, by intro he; simpa using congrFun he 0, hv⟩]
      norm_num
    have hsparse (i : Fin (n+1)) (s : Fin (n+1))
        (hs : ∀ j, j ≠ s → M i j = 0) (ha : |M i s| ≤ 1) : |M.det| ≤ 1 := by
      rw [Matrix.det_succ_row M i, Fintype.sum_eq_single s]
      · simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hsub : |(M.submatrix i.succAbove s.succAbove).det| ≤ 1 :=
          ih (u ∘ i.succAbove) (v ∘ i.succAbove)
            ⟨c ∘ s.succAbove, c.injective.comp Fin.succAbove_right_injective⟩
        calc
          _ ≤ (1 : ℤ) * 1 := mul_le_mul ha hsub (abs_nonneg _) zero_le_one
          _ = _ := by norm_num
      · intro j hj
        simp [hs j hj]
    simp only [not_forall] at h
    obtain ⟨i, hi⟩ := h
    rcases not_and_or.mp hi with hl | hr
    · have hl' (j : Fin (n+1)) : entry (u i) (c j) = 0 :=
        if_neg (fun e => hl ⟨j,e.symm⟩)
      by_cases hz : ∃ j, c j = v i
      · obtain ⟨s,hs⟩ := hz
        apply hsparse i s
        · intro j hj
          have hne : v i ≠ c j := fun e => hj (c.injective (e.symm.trans hs.symm))
          change entry (u i) (c j) - entry (v i) (c j) = 0
          rw [hl', entry, if_neg hne, sub_zero]
        · change |entry (u i) (c s) - entry (v i) (c s)| ≤ 1
          rw [hl', entry, if_pos hs.symm]
          norm_num
      · have hz' (j : Fin (n+1)) : entry (v i) (c j) = 0 :=
          if_neg (fun e => hz ⟨j,e.symm⟩)
        apply hsparse i 0
        · intro j _
          change entry (u i) (c j) - entry (v i) (c j) = 0
          simp [hl', hz']
        · change |entry (u i) (c 0) - entry (v i) (c 0)| ≤ 1
          simp [hl', hz']
    · have hr' (j : Fin (n+1)) : entry (v i) (c j) = 0 :=
        if_neg (fun e => hr ⟨j,e.symm⟩)
      by_cases hz : ∃ j, c j = u i
      · obtain ⟨s,hs⟩ := hz
        apply hsparse i s
        · intro j hj
          have hne : u i ≠ c j := fun e => hj (c.injective (e.symm.trans hs.symm))
          change entry (u i) (c j) - entry (v i) (c j) = 0
          rw [hr', entry, if_neg hne, sub_zero]
        · change |entry (u i) (c s) - entry (v i) (c s)| ≤ 1
          rw [hr', entry, if_pos hs.symm]
          norm_num
      · have hz' (j : Fin (n+1)) : entry (u i) (c j) = 0 :=
          if_neg (fun e => hz ⟨j,e.symm⟩)
        apply hsparse i 0
        · intro j _
          change entry (u i) (c j) - entry (v i) (c j) = 0
          simp [hr', hz']
        · change |entry (u i) (c 0) - entry (v i) (c 0)| ≤ 1
          simp [hr', hz']

private def midpointMatrix {n : ℕ} (c : Fin n ↪ ℤ) (u v : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => 2 * entry (c i) (c j) - entry (u i) (c j) - entry (v i) (c j)

private lemma midpoint_det_bound {n : ℕ} (c : Fin n ↪ ℤ) (u v : Fin n → ℤ) :
    |(midpointMatrix c u v).det| ≤ (2 : ℤ)^n := by
  let L : Matrix (Fin n) (Fin n) ℤ := of (fun i j => entry (c i) (c j) - entry (u i) (c j))
  let R : Matrix (Fin n) (Fin n) ℤ := of (fun i j => entry (c i) (c j) - entry (v i) (c j))
  have heq : midpointMatrix c u v = L + R := by ext i j; simp [midpointMatrix, L, R]; ring
  rw [heq]
  have h := (Matrix.detRowAlternating (n := Fin n) (R := ℤ)).toMultilinearMap.map_add_univ L R
  change (L+R).det = ∑ s : Finset (Fin n), (of (s.piecewise L R)).det at h
  rw [h]
  calc
    _ ≤ ∑ s : Finset (Fin n), |(of (s.piecewise L R)).det| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Finset (Fin n), (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro s _
      have hi : of (s.piecewise L R) =
          of (fun i j => entry (c i) (c j) - entry (s.piecewise u v i) (c j)) := by
        ext i j
        by_cases hm : i ∈ s <;> simp [Finset.piecewise, hm, L, R]
      rw [hi]
      exact incidence_det_bound n c _ _
    _ = (2 : ℤ)^n := by simp

private lemma weighted_entry {n : ℕ} (c : Fin n ↪ ℤ) (w : Fin n → ℤ) (x : ℤ)
    (i : Fin n) (hx : c i = x) : ∑ j : Fin n, entry x (c j) * w j = w i := by
  subst x
  rw [Fintype.sum_eq_single i]
  · simp [entry]
  · intro j hj
    have hn : c i ≠ c j := fun e => hj (c.injective e.symm)
    simp [entry, hn]

private lemma weighted_entry_zero {n : ℕ} (c : Fin n ↪ ℤ) (w : Fin n → ℤ) (x : ℤ)
    (hx : ¬ ∃ i, c i = x) : ∑ j : Fin n, entry x (c j) * w j = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have hne : x ≠ c j := fun e => hx ⟨j,e.symm⟩
  simp [entry, hne]

private lemma midpoint_mulVec {n : ℕ} (c : Fin n ↪ ℤ) (w u v : Fin n → ℤ) (i : Fin n) :
    (midpointMatrix c u v *ᵥ w) i =
      2 * w i - (∑ j : Fin n, entry (u i) (c j) * w j) -
      (∑ j : Fin n, entry (v i) (c j) * w j) := by
  simp only [Matrix.mulVec, dotProduct, midpointMatrix, of_apply, sub_mul, mul_assoc,
    sum_sub_distrib, ← Finset.mul_sum, weighted_entry c w _ i rfl]

private lemma abs_weighted_entry_le {n : ℕ} (c : Fin n ↪ ℤ) (w : Fin n → ℤ) (x m : ℤ)
    (hm : 0 ≤ m) (h : ∀ i, |w i| ≤ m) : |∑ j : Fin n, entry x (c j) * w j| ≤ m := by
  by_cases hx : ∃ i, c i = x
  · obtain ⟨i,hi⟩ := hx
    rw [weighted_entry c w x i hi]
    exact h i
  · rw [weighted_entry_zero c w x hx, abs_zero]
    exact hm

private lemma midpoint_nonsing {n : ℕ} (c : Fin n ↪ ℤ) (u v : Fin n → ℤ)
    (hu : ∀ i, u i < c i) : (midpointMatrix c u v).det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw, heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hnonzero : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨i0, hi0⟩ := hnonzero
  obtain ⟨i1, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun i => |w i|) ⟨i0, Finset.mem_univ i0⟩
  let m := |w i1|
  have hm : 0 < m := (abs_pos.mpr hi0).trans_le (hmax i0 (Finset.mem_univ _))
  have ha : ∀ i, |w i| ≤ m := fun i => hmax i (Finset.mem_univ i)
  let I := (Finset.univ : Finset (Fin n)).filter (fun i => |w i| = m)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image I c
    ⟨i1, by simp [I,m]⟩
  have hwi : |w i| = m := (Finset.mem_filter.mp hi).2
  have hrow := congrFun heq i
  rw [midpoint_mulVec] at hrow
  change 2 * w i - _ - _ = 0 at hrow
  have hcoeff : 2 * w i =
      (∑ j : Fin n, entry (u i) (c j) * w j) + (∑ j : Fin n, entry (v i) (c j) * w j) := by omega
  have habs := abs_add_le (∑ j : Fin n, entry (u i) (c j) * w j)
    (∑ j : Fin n, entry (v i) (c j) * w j)
  rw [← hcoeff, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2), hwi] at habs
  have hleft : |∑ j : Fin n, entry (u i) (c j) * w j| = m := by
    have h₁ := abs_weighted_entry_le c w (u i) m hm.le ha
    have h₂ := abs_weighted_entry_le c w (v i) m hm.le ha
    omega
  by_cases hz : ∃ j, c j = u i
  · obtain ⟨j,hj⟩ := hz
    rw [weighted_entry c w _ j hj] at hleft
    have hjI : j ∈ I := by simp [I,hleft]
    exact (lt_irrefl (c i)) ((hmin j hjI).trans_lt (hj ▸ hu i))
  · rw [weighted_entry_zero c w _ hz, abs_zero] at hleft
    omega

private lemma mediated_lower : OMA.R_mo_348211_R1.H2 := by
  classical
  intro p q hq hqp hcop m hm
  obtain ⟨A, ⟨hzero, hp, hspan, hmid⟩, hmem, hc⟩ := hm
  let B := (A.erase 0).erase (p : ℤ)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hB : B.card + 2 = m := by
    have h1 := Finset.card_erase_add_one hzero
    have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hp0,hp⟩)
    dsimp [B]
    omega
  let e := B.equivFin
  let c : Fin B.card ↪ ℤ := ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective⟩
  have hequiv (z : ℤ) : (∃ i, c i = z) ↔ z ∈ B := by
    constructor
    · rintro ⟨i,rfl⟩
      exact (e.symm i).property
    · intro hz
      exact ⟨e ⟨z,hz⟩, by simp [c]⟩
  have hmid' (i : Fin B.card) : ∃ y z : ℤ,
      y ∈ A ∧ z ∈ A ∧ y < c i ∧ y + z = 2 * c i := by
    have hi := (hequiv (c i)).mp ⟨i,rfl⟩
    simp only [B, Finset.mem_erase] at hi
    obtain ⟨y,hy,z,hz,hne,he⟩ := hmid _ hi.2.2 hi.2.1 hi.1
    rcases lt_or_gt_of_ne hne with hyz | hzy
    · exact ⟨y,z,hy,hz,by omega,he⟩
    · exact ⟨z,y,hz,hy,by omega,by omega⟩
  choose u v hu hv hlu hsum using hmid'
  let M := midpointMatrix c u v
  have hnz : M.det ≠ 0 := midpoint_nonsing c u v hlu
  have hcq : (q : ℤ) ∈ B := by simp [B, hmem, hqp.ne, hq.ne']
  obtain ⟨iq,hiq⟩ := (hequiv q).mpr hcq
  have hdiff (z : ℤ) (hz : z ∈ A) :
      (p : ℤ) ∣ z - (∑ j : Fin B.card, entry z (c j) * c j) := by
    by_cases h : ∃ j, c j = z
    · obtain ⟨j,hj⟩ := h
      rw [weighted_entry c c z j hj, hj, sub_self]
      simp
    · have hzB := mt (hequiv z).mpr h
      rw [weighted_entry_zero c c z h, sub_zero]
      by_cases h0 : z = 0
      · simp [h0]
      · have hzp : z = (p : ℤ) := by simpa [B,hz,h0] using hzB
        simp [hzp]
  have hMv (i : Fin B.card) : (p : ℤ) ∣ (M *ᵥ c) i := by
    rw [midpoint_mulVec]
    rw [← hsum i]
    have eq : (u i + v i) - (∑ j : Fin B.card, entry (u i) (c j) * c j) -
        (∑ j : Fin B.card, entry (v i) (c j) * c j) =
        (u i - (∑ j : Fin B.card, entry (u i) (c j) * c j)) +
        (v i - (∑ j : Fin B.card, entry (v i) (c j) * c j)) := by ring
    rw [eq]
    exact dvd_add (hdiff _ (hu i)) (hdiff _ (hv i))
  have hAdj : (p : ℤ) ∣ (M.adjugate *ᵥ (M *ᵥ c)) iq := by
    change (p : ℤ) ∣ ∑ j : Fin B.card, M.adjugate iq j * (M *ᵥ c) j
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right (hMv i) _
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hAdj
  change (p : ℤ) ∣ M.det * c iq at hAdj
  rw [hiq] at hAdj
  have hpdiv : p ∣ M.det.natAbs := hcop.symm.dvd_of_dvd_mul_right (by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hAdj)
  have hbound : p ≤ 2 ^ B.card := by
    refine (Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hpdiv).trans ?_
    exact_mod_cast (by simpa [Int.natCast_natAbs] using midpoint_det_bound c u v :
      (M.det.natAbs : ℤ) ≤ (2 : ℤ)^B.card)
  have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hbound
  omega

/-- In a partial construction the distinguished point may be used as a parent
before its own midpoint equation has been established. -/
private def partialSet (p q : ℤ) (A : Finset ℤ) : Prop :=
  (∀ t ∈ A, 0 ≤ t ∧ t ≤ p) ∧
  ∀ t ∈ A, t ≠ 0 → t ≠ p →
    ∃ y ∈ insert q A, ∃ z ∈ insert q A, y ≠ z ∧ y + z = 2 * t

private def outside (A : Finset ℤ) (w : ℕ) (x : ℤ) : ℕ := if x ∈ A then 0 else w

private lemma add_midpoint {p q x y : ℤ} {A : Finset ℤ}
    (hq : 0 ≤ q ∧ q ≤ p) (hA : partialSet p q A)
    (hx : x ∈ insert q A) (hy : y ∈ insert q A) (hne : x ≠ y) (hpar : (2 : ℤ) ∣ x + y) :
    partialSet p q (insert ((x + y) / 2) A) := by
  have hxy (z : ℤ) (hz : z ∈ insert q A) : 0 ≤ z ∧ z ≤ p := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hq
    · exact hA.1 _ hz
  constructor
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · obtain ⟨hx0,hxp⟩ := hxy x hx
      obtain ⟨hy0,hyp⟩ := hxy y hy
      omega
    · exact hA.1 _ ht
  · intro t ht h0 hp
    have sub : insert q A ⊆ insert q (insert ((x + y) / 2) A) :=
      Finset.insert_subset_insert _ (Finset.subset_insert _ _)
    rcases Finset.mem_insert.mp ht with rfl | hm
    · exact ⟨x,sub hx,y,sub hy,hne,by omega⟩
    · obtain ⟨u,hu,v,hv,hd,he⟩ := hA.2 _ hm h0 hp
      exact ⟨u,sub hu,v,sub hv,hd,he⟩

/-- One dyadic step on a pair of odd weights. The mass at points outside `A`
never exceeds half of its previous value. -/
private lemma odd_step (p q : ℤ) (hq : 0 ≤ q ∧ q ≤ p) (n : ℕ)
    (A : Finset ℤ) (hA : partialSet p q A) (a b d : ℕ) (x y z : ℤ)
    (hx : x ∈ insert q A) (hy : y ∈ insert q A) (hz : z ∈ insert q A)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hd : d % 2 = 0) (hab : a ≤ b)
    (hcount : a + b + d = 2^(n+1))
    (hmean : (a : ℤ)*x + (b : ℤ)*y + (d : ℤ)*z = (2 : ℤ)^(n+1)*q)
    (hsmall : outside A a x + outside A b y + outside A d z < 2^(n+1)) :
    ∃ (B : Finset ℤ) (t : ℤ), A ⊆ B ∧ B.card ≤ A.card + 1 ∧ partialSet p q B ∧
      t ∈ insert q B ∧ y ∈ insert q B ∧ z ∈ insert q B ∧
      a + (b-a)/2 + d/2 = 2^n ∧
      (a : ℤ)*t + (((b-a)/2 : ℕ) : ℤ)*y + ((d/2 : ℕ) : ℤ)*z = (2 : ℤ)^n*q ∧
      outside B a t + outside B ((b-a)/2) y + outside B (d/2) z < 2^n := by
  have hax : (a : ℤ) ≡ (1 : ℤ) [ZMOD 2] := by exact_mod_cast ha
  have hby : (b : ℤ) ≡ (1 : ℤ) [ZMOD 2] := by exact_mod_cast hb
  have hdz : (d : ℤ) ≡ (0 : ℤ) [ZMOD 2] := by exact_mod_cast hd
  have hzero : (2 : ℤ)^(n+1)*q ≡ 0 [ZMOD 2] := by
    apply Int.modEq_zero_iff_dvd.mpr
    rw [pow_succ',mul_assoc]
    exact dvd_mul_right _ _
  have hmod := ((hax.mul_right x).add (hby.mul_right y)).add (hdz.mul_right z)
  rw [hmean,one_mul,one_mul,zero_mul,add_zero] at hmod
  have hpar := Int.modEq_zero_iff_dvd.mp (hmod.symm.trans hzero)
  let t := (x+y)/2
  have ht : 2*t = x+y := by dsimp [t]; omega
  have hb' : (2 : ℤ) * (((b-a)/2 : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := by
    rw [← Nat.cast_sub hab]
    exact_mod_cast (show 2 * ((b - a)/2) = b - a by omega)
  have hd' : (2 : ℤ) * ((d/2 : ℕ) : ℤ) = d := by
    exact_mod_cast (show 2*(d/2)=d by omega)
  have hnew : (a : ℤ)*t + (((b-a)/2 : ℕ) : ℤ)*y + ((d/2 : ℕ) : ℤ)*z = (2 : ℤ)^n*q := by
    rw [pow_succ',mul_assoc] at hmean
    have he : 2*((a : ℤ)*t + (((b-a)/2 : ℕ) : ℤ)*y + ((d/2 : ℕ) : ℤ)*z) =
        2*((2 : ℤ)^n*q) := by linear_combination (a : ℤ)*ht + y*hb' + z*hd' + hmean
    omega
  rw [pow_succ'] at hcount hsmall
  have hn : a + (b-a)/2 + d/2 = 2^n := by omega
  by_cases hxy : x = y
  · have htx : t = x := by omega
    refine ⟨A,t,subset_rfl,by omega,hA,by simpa [htx] using hx,hy,hz,hn,hnew,?_⟩
    subst y
    rw [htx]
    by_cases hxa : x ∈ A <;> by_cases hza : z ∈ A <;>
      simp [outside,hxa,hza] at hsmall ⊢ <;> omega
  · let B := insert t A
    have hsub : A ⊆ B := Finset.subset_insert _ _
    have hsub' : insert q A ⊆ insert q B := Finset.insert_subset_insert _ hsub
    refine ⟨B,t,hsub,Finset.card_insert_le _ _,add_midpoint hq hA hx hy hxy hpar,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      hsub' hy,hsub' hz,hn,hnew,?_⟩
    · have htB : t ∈ B := Finset.mem_insert_self _ _
      have h0 (k : ℕ) (u : ℤ) : outside B k u ≤ outside A k u := by
        by_cases hh : u ∈ A
        · simp [outside,hh,hsub hh]
        · simp [outside,hh]; split <;> omega
      have hhalf (k : ℕ) (u : ℤ) : outside A (k/2) u = outside A k u / 2 := by
        unfold outside
        split <;> simp
      have hy0 := h0 ((b-a)/2) y
      have hz0 := h0 (d/2) z
      rw [hhalf] at hy0 hz0
      have hmon : outside A (b-a) y ≤ outside A b y := by
        unfold outside
        split <;> omega
      rw [outside,if_pos htB,zero_add]
      omega

private lemma halve_or_pair (p q : ℤ) (hq : 0 ≤ q ∧ q ≤ p) (n : ℕ)
    (A : Finset ℤ) (hA : partialSet p q A) (a b d : ℕ) (x y z : ℤ)
    (hx : x ∈ insert q A) (hy : y ∈ insert q A) (hz : z ∈ insert q A)
    (hcount : a + b + d = 2^(n+1))
    (hmean : (a : ℤ)*x + (b : ℤ)*y + (d : ℤ)*z = (2 : ℤ)^(n+1)*q)
    (hsmall : outside A a x + outside A b y + outside A d z < 2^(n+1)) :
    ∃ (B : Finset ℤ) (a' b' d' : ℕ) (x' y' z' : ℤ),
      A ⊆ B ∧ B.card ≤ A.card + 1 ∧ partialSet p q B ∧
      x' ∈ insert q B ∧ y' ∈ insert q B ∧ z' ∈ insert q B ∧
      a' + b' + d' = 2^n ∧
      (a' : ℤ)*x' + (b' : ℤ)*y' + (d' : ℤ)*z' = (2 : ℤ)^n*q ∧
      outside B a' x' + outside B b' y' + outside B d' z' < 2^n := by
  have hp := hcount
  rw [pow_succ'] at hp
  have pair (a b d : ℕ) (x y z : ℤ) (hx : x ∈ insert q A) (hy : y ∈ insert q A)
      (hz : z ∈ insert q A) (ha : a % 2 = 1) (hb : b % 2 = 1) (hd : d % 2 = 0)
      (hc : a+b+d=2^(n+1))
      (hm : (a : ℤ)*x + (b : ℤ)*y + (d : ℤ)*z = (2 : ℤ)^(n+1)*q)
      (hs : outside A a x + outside A b y + outside A d z < 2^(n+1)) :
      ∃ (B : Finset ℤ) (a' b' d' : ℕ) (x' y' z' : ℤ),
        A ⊆ B ∧ B.card ≤ A.card + 1 ∧ partialSet p q B ∧
        x' ∈ insert q B ∧ y' ∈ insert q B ∧ z' ∈ insert q B ∧
        a' + b' + d' = 2^n ∧
        (a' : ℤ)*x' + (b' : ℤ)*y' + (d' : ℤ)*z' = (2 : ℤ)^n*q ∧
        outside B a' x' + outside B b' y' + outside B d' z' < 2^n := by
    rcases le_total a b with hab | hba
    · obtain ⟨B,t,h⟩ := odd_step p q hq n A hA a b d x y z hx hy hz ha hb hd hab hc hm hs
      exact ⟨B,a,(b-a)/2,d/2,t,y,z,h⟩
    · obtain ⟨B,t,h⟩ := odd_step p q hq n A hA b a d y x z hy hx hz hb ha hd hba
        (by simpa only [add_comm b a] using hc)
        (by simpa only [add_comm ((b : ℤ)*y) ((a : ℤ)*x)] using hm)
        (by simpa only [add_comm (outside A b y) (outside A a x)] using hs)
      exact ⟨B,b,(a-b)/2,d/2,t,x,z,h⟩
  by_cases ha : a%2=0
  · by_cases hb : b%2=0
    · have hd : d%2=0 := by omega
      have ha' : (2 : ℤ)*((a/2 : ℕ) : ℤ) = a := by exact_mod_cast (show 2*(a/2)=a by omega)
      have hb' : (2 : ℤ)*((b/2 : ℕ) : ℤ) = b := by exact_mod_cast (show 2*(b/2)=b by omega)
      have hd' : (2 : ℤ)*((d/2 : ℕ) : ℤ) = d := by exact_mod_cast (show 2*(d/2)=d by omega)
      refine ⟨A,a/2,b/2,d/2,x,y,z,subset_rfl,by omega,hA,hx,hy,hz,by omega,?_,?_⟩
      · rw [pow_succ',mul_assoc] at hmean
        have he : 2*(((a/2 : ℕ) : ℤ)*x + ((b/2 : ℕ) : ℤ)*y + ((d/2 : ℕ) : ℤ)*z) =
            2*((2 : ℤ)^n*q) := by linear_combination x*ha' + y*hb' + z*hd' + hmean
        omega
      · rw [pow_succ'] at hsmall
        by_cases hxa : x ∈ A <;> by_cases hya : y ∈ A <;> by_cases hza : z ∈ A <;>
          simp [outside,hxa,hya,hza] at hsmall ⊢ <;> omega
    · exact pair b d a y z x hy hz hx (by omega) (by omega) ha
        (by simpa [add_assoc,add_left_comm,add_comm] using hcount)
        (by simpa [add_assoc,add_left_comm,add_comm] using hmean)
        (by simpa [add_assoc,add_left_comm,add_comm] using hsmall)
  · by_cases hb : b%2=0
    · exact pair a d b x z y hx hz hy (by omega) (by omega) hb
        (by simpa [add_assoc,add_left_comm,add_comm] using hcount)
        (by simpa [add_assoc,add_left_comm,add_comm] using hmean)
        (by simpa [add_assoc,add_left_comm,add_comm] using hsmall)
    · exact pair a b d x y z hx hy hz (by omega) (by omega) (by omega) hcount hmean hsmall

private lemma finish_construction (p q : ℤ) (hq : 0 ≤ q ∧ q ≤ p) (n : ℕ)
    (A : Finset ℤ) (hA : partialSet p q A) (a b d : ℕ) (x y z : ℤ)
    (hx : x ∈ insert q A) (hy : y ∈ insert q A) (hz : z ∈ insert q A)
    (hcount : a + b + d = 2^n)
    (hmean : (a : ℤ)*x + (b : ℤ)*y + (d : ℤ)*z = (2 : ℤ)^n*q)
    (hsmall : outside A a x + outside A b y + outside A d z < 2^n) :
    ∃ B : Finset ℤ, A ⊆ B ∧ B.card ≤ A.card + n ∧ partialSet p q B ∧ q ∈ B := by
  induction n generalizing A a b d x y z with
  | zero =>
    simp only [pow_zero,one_mul] at hcount hmean hsmall
    refine ⟨A,subset_rfl,by simp,hA,?_⟩
    have hcases : (a=1 ∧ b=0 ∧ d=0) ∨ (a=0 ∧ b=1 ∧ d=0) ∨ (a=0 ∧ b=0 ∧ d=1) := by omega
    rcases hcases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · have he : x = q := by simpa using hmean
      by_contra hn
      simp [outside,he,hn] at hsmall
    · have he : y = q := by simpa using hmean
      by_contra hn
      simp [outside,he,hn] at hsmall
    · have he : z = q := by simpa using hmean
      by_contra hn
      simp [outside,he,hn] at hsmall
  | succ n ih =>
    obtain ⟨B,a',b',d',x',y',z',hsub,hcard,hB,hx',hy',hz',hc',hm',hs'⟩ :=
      halve_or_pair p q hq n A hA a b d x y z hx hy hz hcount hmean hsmall
    obtain ⟨C,hsub',hcard',hC,hqC⟩ := ih B hB a' b' d' x' y' z' hx' hy' hz' hc' hm' hs'
    exact ⟨C,hsub.trans hsub',by omega,hC,hqC⟩

theorem OMA.solution : OMA.R_mo_348211_R1.H1 := by
  classical
  intro p q hq hqp hc
  let n := Nat.clog 2 p
  let A : Finset ℤ := {0, (p : ℤ)}
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hqp' : (q : ℤ) ≠ (p : ℤ) := by exact_mod_cast hqp.ne
  have hqm : (q : ℤ) ∉ A := by simp [A,hq.ne',hqp']
  have hpA : (p : ℤ) ∈ A := by simp [A]
  have h0A : (0 : ℤ) ∈ A := by simp [A]
  have hcard : A.card = 2 := by simp [A,hp0.symm]
  have hA : partialSet (p : ℤ) (q : ℤ) A := by
    refine ⟨?_,?_⟩
    · intro x hx
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    · intro x hx h0 hp
      simp [A,h0,hp] at hx
  have hp2 : p ≤ 2^n := Nat.le_pow_clog (by decide : 1 < 2) p
  have hr : (q : ℤ)*(p : ℤ) + ((p-q : ℕ) : ℤ)*0 + ((2^n-p : ℕ) : ℤ)*(q : ℤ) = (2 : ℤ)^n*(q : ℤ) := by
    push_cast [Nat.cast_sub hp2]; ring
  obtain ⟨B,hsub,hBcard,hB,hqB⟩ := finish_construction (p : ℤ) (q : ℤ)
    ⟨by positivity,by exact_mod_cast hqp.le⟩ n A hA q (p-q) (2^n-p) p 0 q
    (Finset.mem_insert_of_mem hpA) (Finset.mem_insert_of_mem h0A) (Finset.mem_insert_self _ _)
    (by omega) hr (by simp [outside,hpA,h0A,hqm]; omega)
  have hmed : Mediated (p : ℤ) B := by
    refine ⟨hsub h0A,hsub hpA,hB.1,?_⟩
    simpa [Finset.insert_eq_of_mem hqB] using hB.2
  have hlow := mediated_lower p q hq hqp hc B.card ⟨B,hmed,hqB,rfl⟩
  exact ⟨B,hmed,hqB,by omega⟩
