import OMAReductions.R_oeis_a005809_R1_H2_R1

open scoped BigOperators

private lemma sum_sq_zmod_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (∑ x : ZMod p, x ^ 2) = 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ (2 : ZMod p) h2ne
  have hsum : (∑ x : ZMod p, (2 * x) ^ 2) = ∑ x : ZMod p, x ^ 2 :=
    Equiv.sum_comp e (fun x : ZMod p => x ^ 2)
  have hmul : (4 : ZMod p) * (∑ x : ZMod p, x ^ 2) = ∑ x : ZMod p, x ^ 2 := by
    calc
      (4 : ZMod p) * (∑ x : ZMod p, x ^ 2)
          = ∑ x : ZMod p, (4 : ZMod p) * x ^ 2 := Finset.mul_sum _ _ _
      _ = ∑ x : ZMod p, (2 * x) ^ 2 := by
            apply Finset.sum_congr rfl
            intro x _
            ring
      _ = ∑ x : ZMod p, x ^ 2 := hsum
  have h3 : (3 : ZMod p) * (∑ x : ZMod p, x ^ 2) = 0 := by
    have h4 : (4 : ZMod p) = 3 + 1 := by ring
    rw [h4, add_mul, one_mul] at hmul
    exact add_right_cancel (by rw [hmul, zero_add])
  exact (mul_eq_zero.mp h3).resolve_left h3ne

private lemma sum_inv_sq_half_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (∑ r ∈ Finset.Icc 1 ((p - 1) / 2), ((r : ZMod p) ^ 2)⁻¹) = 0 := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  let invEquiv : ZMod p ≃ ZMod p :=
    { toFun := fun x => x⁻¹
      invFun := fun x => x⁻¹
      left_inv := inv_inv
      right_inv := inv_inv }
  have hsum_inv : (∑ x : ZMod p, (x ^ 2)⁻¹) = 0 := by
    calc
      (∑ x : ZMod p, (x ^ 2)⁻¹)
          = ∑ x : ZMod p, (invEquiv x) ^ 2 := by
              apply Finset.sum_congr rfl
              intro x _
              exact (inv_pow x 2).symm
      _ = ∑ x : ZMod p, x ^ 2 := Equiv.sum_comp invEquiv (fun x : ZMod p => x ^ 2)
      _ = 0 := sum_sq_zmod_eq_zero hp3
  have hrange : (∑ r ∈ Finset.range p, ((r : ZMod p) ^ 2)⁻¹) = ∑ x : ZMod p, (x ^ 2)⁻¹ := by
    refine Finset.sum_nbij (fun r : ℕ => (r : ZMod p)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha' : a < p := Finset.mem_range.mp ha
      have hb' : b < p := Finset.mem_range.mp hb
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  have hzero : (∑ r ∈ Finset.range p, ((r : ZMod p) ^ 2)⁻¹) =
      ∑ r ∈ Finset.Ico 1 p, ((r : ZMod p) ^ 2)⁻¹ := by
    have hset : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
    rw [hset, Finset.sum_insert hnot]
    simp
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  let h : ℕ := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by dsimp [h]; omega
  have hunion : Finset.Ico 1 p = Finset.Icc 1 h ∪ Finset.Ico (h + 1) p := by
    ext r; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Ico (h + 1) p) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2
    omega
  have hsym : (∑ r ∈ Finset.Ico (h + 1) p, ((r : ZMod p) ^ 2)⁻¹) =
      ∑ r ∈ Finset.Icc 1 h, ((r : ZMod p) ^ 2)⁻¹ := by
    symm
    refine Finset.sum_nbij (fun r => p - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Icc, Finset.mem_Ico] at hr ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_Ico] at hy
      exact ⟨p - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro r hr
      have hrp : r ≤ p := by simp only [Finset.mem_Icc] at hr; omega
      have hcast : ((p - r : ℕ) : ZMod p) = -(r : ZMod p) := by
        rw [Nat.cast_sub hrp, ZMod.natCast_self, zero_sub]
      rw [hcast, neg_sq]
  have htwo : (2 : ZMod p) * (∑ r ∈ Finset.Icc 1 h, ((r : ZMod p) ^ 2)⁻¹) = 0 := by
    calc
      (2 : ZMod p) * (∑ r ∈ Finset.Icc 1 h, ((r : ZMod p) ^ 2)⁻¹)
          = (∑ r ∈ Finset.Icc 1 h, ((r : ZMod p) ^ 2)⁻¹) +
              ∑ r ∈ Finset.Icc 1 h, ((r : ZMod p) ^ 2)⁻¹ := two_mul _
      _ = (∑ r ∈ Finset.Icc 1 h, ((r : ZMod p) ^ 2)⁻¹) +
              ∑ r ∈ Finset.Ico (h + 1) p, ((r : ZMod p) ^ 2)⁻¹ := by rw [hsym]
      _ = ∑ r ∈ Finset.Ico 1 p, ((r : ZMod p) ^ 2)⁻¹ := by
            rw [hunion, Finset.sum_union hdisj]
      _ = ∑ r ∈ Finset.range p, ((r : ZMod p) ^ 2)⁻¹ := hzero.symm
      _ = ∑ x : ZMod p, (x ^ 2)⁻¹ := hrange
      _ = 0 := hsum_inv
  exact (mul_eq_zero.mp htwo).resolve_left h2ne

private lemma prod_add_of_sq_zero {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (u : ι → R) (c : R) (hc : c ^ 2 = 0) :
    (∏ i ∈ s, (u i + c)) = (∏ i ∈ s, u i) + c * ∑ i ∈ s, ∏ j ∈ s.erase i, u j := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Finset.sum_insert ha,
      Finset.erase_insert ha]
    have hsum :
        (∑ i ∈ s, ∏ j ∈ (insert a s).erase i, u j) =
          u a * ∑ i ∈ s, ∏ j ∈ s.erase i, u j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    rw [hsum]
    have hcc : c * c = 0 := by simpa [sq] using hc
    calc
      (u a + c) * ((∏ i ∈ s, u i) + c * ∑ i ∈ s, ∏ j ∈ s.erase i, u j)
          = u a * (∏ i ∈ s, u i) +
            c * ((∏ i ∈ s, u i) + u a * ∑ i ∈ s, ∏ j ∈ s.erase i, u j) +
            (c * c) * ∑ i ∈ s, ∏ j ∈ s.erase i, u j := by ring
      _ = u a * (∏ i ∈ s, u i) +
            c * ((∏ i ∈ s, u i) + u a * ∑ i ∈ s, ∏ j ∈ s.erase i, u j) := by
            rw [hcc, zero_mul, add_zero]

private def blockProd (p m : ℕ) : ℕ :=
  ∏ r ∈ Finset.Ico 1 p, (m * p + r)

private lemma blockProd_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (m : ℕ) :
    blockProd p m ≡ blockProd p 0 [MOD p ^ 3] := by
  have : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  let h : ℕ := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by dsimp [h]; omega
  have hpair (k : ℕ) :
      blockProd p k = ∏ r ∈ Finset.Icc 1 h, ((k * p + r) * (k * p + (p - r))) := by
    unfold blockProd
    have hunion : Finset.Ico 1 p = Finset.Icc 1 h ∪ Finset.Ico (h + 1) p := by
      ext r; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Ico (h + 1) p) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2
      omega
    rw [hunion, Finset.prod_union hdisj, Finset.prod_mul_distrib]
    congr 1
    symm
    refine Finset.prod_nbij (fun r => p - r) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr; simp only [Finset.mem_Icc, Finset.mem_Ico] at hr ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_Ico] at hy
      exact ⟨p - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
  have hfactor (r : ℕ) (hr : r ≤ p) :
      (m * p + r) * (m * p + (p - r)) = r * (p - r) + m * (m + 1) * p ^ 2 := by
    zify [hr]
    ring
  let S : ℕ := ∑ r ∈ Finset.Icc 1 h, ∏ s ∈ (Finset.Icc 1 h).erase r, (s * (p - s))
  have hS_dvd : p ∣ S := by
    rw [← ZMod.natCast_eq_zero_iff]
    let P : ZMod p := ∏ s ∈ Finset.Icc 1 h, -((s : ZMod p) ^ 2)
    have hterm (s : ℕ) (hs : s ∈ Finset.Icc 1 h) :
        ((s * (p - s) : ℕ) : ZMod p) = -((s : ZMod p) ^ 2) := by
      have hsp : s ≤ p := by simp only [Finset.mem_Icc] at hs; omega
      rw [Nat.cast_mul, Nat.cast_sub hsp, ZMod.natCast_self, zero_sub]
      ring
    have hS_eq : ((S : ℕ) : ZMod p) = (-P) * ∑ r ∈ Finset.Icc 1 h, ((r : ZMod p) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      dsimp only [S]
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hrp : 1 ≤ r ∧ r < p := by simp only [Finset.mem_Icc] at hr; omega
      have hrne : (r : ZMod p) ≠ 0 := by
        intro hz
        have hdvd := (ZMod.natCast_eq_zero_iff r p).mp hz
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      have hsqne : (r : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hrne
      have hprod_eq :
          ((∏ s ∈ (Finset.Icc 1 h).erase r, (s * (p - s)) : ℕ) : ZMod p) =
            ∏ s ∈ (Finset.Icc 1 h).erase r, -((s : ZMod p) ^ 2) := by
        rw [Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro s hs
        exact hterm s (Finset.mem_of_mem_erase hs)
      rw [hprod_eq]
      have hmulP : -((r : ZMod p) ^ 2) * (∏ s ∈ (Finset.Icc 1 h).erase r, -((s : ZMod p) ^ 2)) = P :=
        Finset.mul_prod_erase (Finset.Icc 1 h) (fun s => -((s : ZMod p) ^ 2)) hr
      have hneg : ((r : ZMod p) ^ 2) * (∏ s ∈ (Finset.Icc 1 h).erase r, -((s : ZMod p) ^ 2)) = -P := by
        rw [← hmulP]; ring
      calc
        (∏ s ∈ (Finset.Icc 1 h).erase r, -((s : ZMod p) ^ 2))
            = ((r : ZMod p) ^ 2)⁻¹ * (((r : ZMod p) ^ 2) *
                ∏ s ∈ (Finset.Icc 1 h).erase r, -((s : ZMod p) ^ 2)) := by
              rw [inv_mul_cancel_left₀ hsqne]
        _ = ((r : ZMod p) ^ 2)⁻¹ * (-P) := by rw [hneg]
        _ = (-P) * ((r : ZMod p) ^ 2)⁻¹ := mul_comm _ _
    rw [hS_eq, sum_inv_sq_half_eq_zero hp3, mul_zero]
  rw [← ZMod.natCast_eq_natCast_iff]
  have hm_eq : blockProd p m =
      ∏ r ∈ Finset.Icc 1 h, (r * (p - r) + m * (m + 1) * p ^ 2) := by
    rw [hpair m]
    apply Finset.prod_congr rfl
    intro r hr
    exact hfactor r (by simp only [Finset.mem_Icc] at hr; omega)
  have h0_eq : blockProd p 0 = ∏ r ∈ Finset.Icc 1 h, (r * (p - r)) := by
    rw [hpair 0]
    apply Finset.prod_congr rfl
    intro r _
    simp
  rw [hm_eq, h0_eq]
  have hp3_zero : ((p : ZMod (p ^ 3)) ^ 3) = 0 := by
    have hz : ((p ^ 3 : ℕ) : ZMod (p ^ 3)) = 0 := ZMod.natCast_self (p ^ 3)
    simpa only [Nat.cast_pow] using hz
  let c : ZMod (p ^ 3) := ((m * (m + 1) * p ^ 2 : ℕ) : ZMod (p ^ 3))
  have hc2 : c ^ 2 = 0 := by
    have : c ^ 2 = ((m * (m + 1)) : ZMod (p ^ 3)) ^ 2 * ((p : ZMod (p ^ 3)) ^ 3) * (p : ZMod (p ^ 3)) := by
      dsimp only [c]
      push_cast
      ring
    rw [this, hp3_zero, mul_zero, zero_mul]
  have hexp := prod_add_of_sq_zero (Finset.Icc 1 h)
    (fun r => ((r * (p - r) : ℕ) : ZMod (p ^ 3))) c hc2
  have hlhs : ((∏ r ∈ Finset.Icc 1 h, (r * (p - r) + m * (m + 1) * p ^ 2) : ℕ) : ZMod (p ^ 3)) =
      ∏ r ∈ Finset.Icc 1 h, (((r * (p - r) : ℕ) : ZMod (p ^ 3)) + c) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro r _
    rw [Nat.cast_add]
  rw [hlhs, hexp, Nat.cast_prod]
  obtain ⟨q, hSq⟩ := hS_dvd
  have hsum_cast :
      (∑ r ∈ Finset.Icc 1 h, ∏ s ∈ (Finset.Icc 1 h).erase r, ((s * (p - s) : ℕ) : ZMod (p ^ 3))) =
        ((S : ℕ) : ZMod (p ^ 3)) := by
    dsimp only [S]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Nat.cast_prod]
  rw [hsum_cast, hSq]
  have hcS : c * ((p * q : ℕ) : ZMod (p ^ 3)) = 0 := by
    have : c * ((p * q : ℕ) : ZMod (p ^ 3)) =
        ((m * (m + 1)) : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) ^ 3) := by
      dsimp only [c]
      push_cast
      ring
    rw [this, hp3_zero, mul_zero]
  rw [hcS, add_zero]

private lemma factorial_mul_eq (p n : ℕ) (hp : 0 < p) :
    (n * p).factorial = p ^ n * n.factorial * ∏ m ∈ Finset.range n, blockProd p m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ((n + 1) * p).factorial =
        (n * p).factorial * (blockProd p n * ((n + 1) * p)) := by
      have hprod (k : ℕ) : k.factorial = ∏ i ∈ Finset.Ico 1 (k + 1), i := by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Nat.factorial_succ, Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1), ihk,
            Nat.mul_comm]
      rw [hprod ((n + 1) * p), hprod (n * p)]
      have htop : (n + 1) * p = n * p + p := by ring
      rw [htop]
      have hsplit : Finset.Ico 1 (n * p + p + 1) =
          Finset.Ico 1 (n * p + 1) ∪ Finset.Ico (n * p + 1) (n * p + p + 1) := by
        ext i; simp only [Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj :
          Disjoint (Finset.Ico 1 (n * p + 1)) (Finset.Ico (n * p + 1) (n * p + p + 1)) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_Ico] at h1 h2
        omega
      rw [hsplit, Finset.prod_union hdisj]
      congr 1
      rw [Finset.prod_Ico_succ_top (by omega : n * p + 1 ≤ n * p + p)]
      congr 1
      unfold blockProd
      symm
      refine Finset.prod_nbij (fun r => n * p + r) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
      · intro a _ b _ hab; exact Nat.add_left_cancel hab
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_Ico] at hy
        exact ⟨y - n * p, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    rw [hstep, ih, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
    ring

private lemma choose_mul_prime_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (b c : ℕ) :
    Nat.choose ((b + c) * p) (b * p) ≡ Nat.choose (b + c) b [MOD p ^ 3] := by
  have hfac_eq :
      Nat.choose ((b + c) * p) (b * p) * (b * p).factorial * (c * p).factorial =
        ((b + c) * p).factorial := by
    have hle : b * p ≤ (b + c) * p := Nat.mul_le_mul_right p (Nat.le_add_right b c)
    have hsub : (b + c) * p - b * p = c * p := by
      rw [Nat.add_mul, Nat.add_sub_cancel_left]
    rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial hle
  have hfac_small :
      Nat.choose (b + c) b * b.factorial * c.factorial = (b + c).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right b c)
    rwa [Nat.add_sub_cancel_left] at h
  have hsplit_prod :
      (∏ m ∈ Finset.range (b + c), blockProd p m) =
        (∏ m ∈ Finset.range b, blockProd p m) * (∏ m ∈ Finset.range c, blockProd p (b + m)) :=
    Finset.prod_range_add (blockProd p) b c
  have hcommon_pos :
      0 < p ^ (b + c) * b.factorial * c.factorial * (∏ m ∈ Finset.range b, blockProd p m) := by
    apply Nat.mul_pos
    · apply Nat.mul_pos
      · apply Nat.mul_pos (pow_pos hp.pos _) (Nat.factorial_pos b)
      · exact Nat.factorial_pos c
    · apply Finset.prod_pos
      intro m _
      unfold blockProd
      apply Finset.prod_pos
      intro r hr
      simp only [Finset.mem_Ico] at hr
      omega
  have hid :
      Nat.choose ((b + c) * p) (b * p) * (∏ m ∈ Finset.range c, blockProd p m) =
        Nat.choose (b + c) b * (∏ m ∈ Finset.range c, blockProd p (b + m)) := by
    apply Nat.eq_of_mul_eq_mul_left hcommon_pos
    have h1 := factorial_mul_eq p (b + c) hp.pos
    have h2 := factorial_mul_eq p b hp.pos
    have h3 := factorial_mul_eq p c hp.pos
    calc
      (p ^ (b + c) * b.factorial * c.factorial * ∏ m ∈ Finset.range b, blockProd p m) *
          (Nat.choose ((b + c) * p) (b * p) * ∏ m ∈ Finset.range c, blockProd p m)
          = Nat.choose ((b + c) * p) (b * p) *
              (p ^ b * b.factorial * ∏ m ∈ Finset.range b, blockProd p m) *
              (p ^ c * c.factorial * ∏ m ∈ Finset.range c, blockProd p m) := by
            rw [pow_add]; ring
      _ = Nat.choose ((b + c) * p) (b * p) * (b * p).factorial * (c * p).factorial := by
            rw [← h2, ← h3]
      _ = ((b + c) * p).factorial := hfac_eq
      _ = p ^ (b + c) * (b + c).factorial * ∏ m ∈ Finset.range (b + c), blockProd p m := h1
      _ = p ^ (b + c) * (Nat.choose (b + c) b * b.factorial * c.factorial) *
            ((∏ m ∈ Finset.range b, blockProd p m) *
              ∏ m ∈ Finset.range c, blockProd p (b + m)) := by
            rw [← hfac_small, hsplit_prod]
      _ = (p ^ (b + c) * b.factorial * c.factorial * ∏ m ∈ Finset.range b, blockProd p m) *
            (Nat.choose (b + c) b * ∏ m ∈ Finset.range c, blockProd p (b + m)) := by ring
  have hprod_mod :
      (∏ m ∈ Finset.range c, blockProd p (b + m)) ≡
        (∏ m ∈ Finset.range c, blockProd p m) [MOD p ^ 3] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_prod, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro m _
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((blockProd_modEq hp hp3 (b + m)).trans (blockProd_modEq hp hp3 m).symm)
  have hcop : Nat.Coprime (∏ m ∈ Finset.range c, blockProd p m) (p ^ 3) := by
    apply Nat.Coprime.pow_right 3
    apply Nat.Coprime.prod_left
    intro m _
    unfold blockProd
    apply Nat.Coprime.prod_left
    intro r hr
    simp only [Finset.mem_Ico] at hr
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    have hr_dvd : p ∣ r := (Nat.dvd_add_right (dvd_mul_left p m)).mp hdvd
    have hle := Nat.le_of_dvd (by omega) hr_dvd
    omega
  have hmul_mod :
      Nat.choose ((b + c) * p) (b * p) * (∏ m ∈ Finset.range c, blockProd p m) ≡
        Nat.choose (b + c) b * (∏ m ∈ Finset.range c, blockProd p m) [MOD p ^ 3] := by
    rw [hid]
    exact Nat.ModEq.mul_left _ hprod_mod
  exact Nat.ModEq.cancel_right_of_coprime hcop.symm hmul_mod

private lemma choose_3_mul_pow_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (r : ℕ) :
    ∀ e : ℕ, Nat.choose (3 * (r * p ^ e)) (r * p ^ e) ≡ Nat.choose (3 * r) r [MOD p ^ 3]
  | 0 => by simp; rfl
  | e + 1 => by
    have hstep :
        Nat.choose (3 * (r * p ^ (e + 1))) (r * p ^ (e + 1)) ≡
          Nat.choose (3 * (r * p ^ e)) (r * p ^ e) [MOD p ^ 3] := by
      have h1 : 3 * (r * p ^ (e + 1)) = (r * p ^ e + 2 * (r * p ^ e)) * p := by
        rw [pow_succ]; ring
      have h2 : r * p ^ (e + 1) = (r * p ^ e) * p := by
        rw [pow_succ]; ring
      have h3 : 3 * (r * p ^ e) = r * p ^ e + 2 * (r * p ^ e) := by ring
      rw [h1, h2, h3]
      exact choose_mul_prime_modEq hp hp3 (r * p ^ e) (2 * (r * p ^ e))
    exact hstep.trans (choose_3_mul_pow_modEq hp hp3 r e)

theorem OMA.solution : OMA.R_oeis_a005809_R1_H2_R1.H2 := by
  intro n hmod p hp hp3 e r hn
  have hpn : p ∣ n := by
    rw [hn, pow_succ]
    exact ⟨r * p ^ e, by ring⟩
  have hp3n3 : p ^ 3 ∣ n ^ 3 := pow_dvd_pow_of_dvd hpn 3
  have hmod_p3 : Nat.choose (3 * n) n ≡ 3 [MOD p ^ 3] :=
    Nat.ModEq.of_dvd hp3n3 hmod
  have hred : Nat.choose (3 * n) n ≡ Nat.choose (3 * r) r [MOD p ^ 3] := by
    rw [hn]
    exact choose_3_mul_pow_modEq hp hp3 r (e + 1)
  exact hred.symm.trans hmod_p3
