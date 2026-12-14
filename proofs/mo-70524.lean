import OMAStatements.S_mo_70524

open scoped BigOperators

namespace OMA.LeeProof

open OMA.S_mo_70524 Finset

private abbrev A (k : ℕ) := Fin (2*k+3)

private def dist {k : ℕ} (x y : A k) : ℕ :=
  min (x-y).val (y-x).val

private lemma dist_comm {k : ℕ} (x y : A k) : dist x y = dist y x := min_comm _ _

private lemma dist_move {k : ℕ} (x y z : A k) :
    dist (x-z) (y-z) = dist x y := by
  simp [dist, sub_sub_sub_cancel_right]

private lemma word_dist {k n : ℕ} (x y : Word k n) :
    leeDist x y = ∑ i, dist (x i) (y i) := by
  unfold leeDist
  apply sum_congr rfl
  intro i _
  simp only [dist, Fin.val_sub]
  congr 2 <;> have hx := (x i).isLt <;> have hy := (y i).isLt <;> omega

private lemma word_comm {k n : ℕ} (x y : Word k n) : leeDist x y = leeDist y x := by
  simp only [word_dist, dist_comm (x _) (y _)]

private lemma word_self {k n : ℕ} (x : Word k n) : leeDist x x = 0 := by
  simp [word_dist, dist]

private lemma word_move {k n : ℕ} (x y z : Word k n) :
    leeDist (x-z) (y-z) = leeDist x y := by
  simp only [word_dist, Pi.sub_apply, dist_move]

private def mark {k : ℕ} (x t : A k) : ℝ :=
  if (t-x).val < k+1 then 1 else 0

private lemma mark_move {k : ℕ} (x t z : A k) :
    mark (x-z) (t-z) = mark x t := by
  simp [mark, sub_sub_sub_cancel_right]

private lemma interval_sum (k a : ℕ) :
    (∑ t : A k, if a ≤ t.val ∧ t.val < k+1 then (1:ℝ) else 0) = ((k+1-a : ℕ) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if a ≤ t ∧ t < k+1 then (1:ℝ) else 0),
    ← Finset.sum_filter]
  have h : ((range (2*k+3)).filter fun t => a ≤ t ∧ t < k+1) = Ico a (k+1) := by
    ext t
    simp only [mem_filter, mem_range, Finset.mem_Ico]
    omega
  rw [h, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]

private lemma mark_small {k : ℕ} (a : A k) (ha : a.val ≤ k+1) (t : A k) :
    ((t-a).val < k+1 ∧ t.val < k+1) ↔ a.val ≤ t.val ∧ t.val < k+1 := by
  have ht := t.isLt
  have hv := Fin.coe_int_sub_eq_ite t a
  split at hv <;> omega

private lemma mark_zero_pair {k : ℕ} (a : A k) (ha : a.val ≤ k+1) :
    ∑ t : A k, mark a t * mark 0 t = ((k : ℝ)+1) - (dist a 0 : ℝ) := by
  have hd : dist a 0 = a.val := by
    unfold dist
    rw [sub_zero, min_eq_left]
    have hv := Fin.coe_int_sub_eq_ite (0 : A k) a
    simp only [Fin.val_zero] at hv
    split at hv <;> omega
  have he (t : A k) :
      mark a t * mark 0 t = if a.val ≤ t.val ∧ t.val < k+1 then 1 else 0 := by
    simp only [mark, sub_zero, ← mark_small a ha t]
    split_ifs <;> simp_all
  rw [sum_congr rfl (fun t _ => he t), interval_sum, hd, Nat.cast_sub ha]
  push_cast
  ring

private lemma dist_small {k : ℕ} (x y : A k) :
    (x-y).val ≤ k+1 ∨ (y-x).val ≤ k+1 := by
  have h₁ := Fin.coe_int_sub_eq_ite x y
  have h₂ := Fin.coe_int_sub_eq_ite y x
  split at h₁ <;> split at h₂ <;> omega

private lemma mark_pair {k : ℕ} (x y : A k) :
    ∑ t : A k, mark x t * mark y t = ((k : ℝ)+1) - (dist x y : ℝ) := by
  have h (a b : A k) (hab : (a-b).val ≤ k+1) :
      ∑ t : A k, mark a t * mark b t = ((k : ℝ)+1) - (dist a b : ℝ) := by
    calc
      _ = ∑ t : A k, mark (a-b) t * mark 0 t := by
        refine Fintype.sum_equiv (Equiv.subRight b) _ _ fun t => ?_
        change mark a t * mark b t = mark (a-b) (t-b) * mark 0 (t-b)
        rw [← mark_move a t b, ← mark_move b t b, sub_self b]
      _ = _ := by
        have e := dist_move a b b
        rw [sub_self] at e
        simpa only [e] using mark_zero_pair (a-b) hab
  rcases dist_small x y with hxy | hyx
  · exact h x y hxy
  · simpa only [mul_comm (mark y _) (mark x _), dist_comm y x] using h y x hyx

private lemma mark_sum {k : ℕ} (x : A k) : ∑ t : A k, mark x t = (k : ℝ)+1 := by
  have h (t : A k) : mark x t * mark x t = mark x t := by
    unfold mark
    split <;> simp
  simpa only [h, dist, sub_self, min_self, Fin.val_zero, Nat.cast_zero, sub_zero]
    using mark_pair x x

private noncomputable def coord {k n : ℕ} (x : Word k n) (j : Fin n × A k) : ℝ :=
  mark (x j.1) j.2 - ((k : ℝ)+1)/(2*(k : ℝ)+3)

private lemma coord_dot {k n : ℕ} (x y : Word k n) :
    ∑ j : Fin n × A k, coord x j * coord y j =
      (n : ℝ) * meanDist k - (leeDist x y : ℝ) := by
  have h (a b : A k) :
      ∑ t : A k, (mark a t - ((k : ℝ)+1)/(2*(k : ℝ)+3)) *
          (mark b t - ((k : ℝ)+1)/(2*(k : ℝ)+3)) =
        meanDist k - (dist a b : ℝ) := by
    let p : ℝ := ((k : ℝ)+1)/(2*(k : ℝ)+3)
    change ∑ t : A k, (mark a t - p) * (mark b t - p) = _
    have he (t : A k) : (mark a t - p) * (mark b t - p) =
        mark a t * mark b t - mark a t * p - mark b t * p + p*p := by ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, mark_pair, mark_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hq : (2*(k : ℝ)+3) ≠ 0 := by positivity
    dsimp [p, meanDist]
    field_simp
    ring
  simp only [Fintype.sum_prod_type, coord, h, word_dist, Nat.cast_sum, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private def ball {k n : ℕ} (z : Word k n) (r : ℕ) : Finset (Word k n) :=
  univ.filter fun x => leeDist x z ≤ r

private lemma mem_ball {k n r : ℕ} {x z : Word k n} :
    x ∈ ball z r ↔ leeDist x z ≤ r := by simp [ball]

private lemma ball_card {k n : ℕ} (z : Word k n) (r : ℕ) :
    (ball z r).card = ballSize k n r := by
  change (ball z r).card = (ball (0 : Word k n) r).card
  apply Finset.card_equiv (Equiv.subRight z)
  intro x
  have e := word_move x z z
  rw [sub_self] at e
  simp only [mem_ball, Equiv.subRight_apply, e]

private lemma word_card (k n : ℕ) :
    (univ : Finset (Word k n)).card = (2*k+3)^n := by
  simp [Word]

private lemma gilbert (k n d : ℕ) (hd : 0 < d) :
    ∃ C : Finset (Word k n), separated d C ∧
      (2*k+3)^n ≤ C.card * ballSize k n (d-1) := by
  classical
  let F := (univ : Finset (Finset (Word k n))).filter (separated d)
  have hF : F.Nonempty := ⟨∅, by simp [F, separated]⟩
  obtain ⟨C, hC, hmax⟩ := F.exists_max_image Finset.card hF
  have hsep : separated d C := (mem_filter.mp hC).2
  refine ⟨C, hsep, ?_⟩
  have hcover : C.biUnion (fun z => ball z (d-1)) = univ := by
    apply eq_univ_of_forall
    intro x
    by_contra hx
    have hfar (z : Word k n) (hz : z ∈ C) : d ≤ leeDist x z := by
      have hh : ¬ leeDist x z ≤ d-1 :=
        fun h => hx (mem_biUnion.mpr ⟨z, hz, mem_ball.mpr h⟩)
      omega
    have hnot : x ∉ C := by
      intro h
      have hf := hfar x h
      rw [word_self] at hf
      omega
    have hinsert : separated d (insert x C) := by
      intro a ha b hb hab
      rcases mem_insert.mp ha with hax | haC <;> rcases mem_insert.mp hb with hbx | hbC
      · exact (hab (hax.trans hbx.symm)).elim
      · simpa only [hax] using hfar b hbC
      · simpa only [hbx, word_comm a x] using hfar a haC
      · exact hsep a haC b hbC hab
    have h := hmax (insert x C) (by simp [F, hinsert])
    rw [card_insert_of_notMem hnot] at h
    omega
  calc
    (2*k+3)^n = (C.biUnion fun z => ball z (d-1)).card := by rw [hcover, word_card]
    _ ≤ ∑ z ∈ C, (ball z (d-1)).card := card_biUnion_le
    _ = _ := by simp [ball_card]

private lemma local_bound {k n d r : ℕ} (hn : 0 < n)
    (C : Finset (Word k n)) (z : Word k n) (hsep : separated d C)
    (hball : ∀ x ∈ C, leeDist x z ≤ r)
    (hr : (r : ℝ) ≤ (n : ℝ) * meanDist k) :
    (C.card : ℝ) *
      ((d : ℝ) - (2*(r : ℝ) - (r : ℝ)^2 / ((n : ℝ)*meanDist k))) ≤ (d : ℝ) := by
  classical
  rcases C.eq_empty_or_nonempty with hC | hC
  · simp [hC]
  let M := (n : ℝ) * meanDist k
  let c : ℝ := C.card
  let u := c*(M-(r : ℝ))/M
  let S (j : Fin n × A k) := ∑ x ∈ C, coord x j
  let T := ∑ x ∈ C, ∑ y ∈ C, (leeDist x y : ℝ)
  have hM : 0 < M := mul_pos (by exact_mod_cast hn) (by unfold meanDist; positivity)
  have hc : 0 < c := by
    change 0 < (C.card : ℝ)
    exact_mod_cast hC.card_pos
  have hu : 0 ≤ u := div_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hr)) hM.le
  have huM : u*M = c*(M-(r : ℝ)) := div_mul_cancel₀ _ hM.ne'
  have hz : (∑ j, coord z j * coord z j) = M := by
    rw [coord_dot, word_self]
    simp [M]
  have hproj : u*M ≤ ∑ j, S j * coord z j := by
    rw [huM]
    calc
      _ = ∑ x ∈ C, (M-(r : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ C, ∑ j, coord x j * coord z j := by
        apply sum_le_sum
        intro x hx
        rw [coord_dot]
        exact sub_le_sub_left (by exact_mod_cast hball x hx) M
      _ = _ := by simp only [S, sum_mul]; exact sum_comm
  have hsq :
      0 ≤ (∑ j, S j * S j) - 2*u*(∑ j, S j * coord z j) + u*u*M := by
    have he (j : Fin n × A k) :
        (S j - u*coord z j)^2 =
          S j*S j - (2*u)*(S j*coord z j) + (u*u)*(coord z j*coord z j) := by ring
    simpa only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hz] using
      (sum_nonneg (s := univ) (fun j _ => sq_nonneg (S j - u*coord z j)))
  have hS : u*u*M ≤ ∑ j, S j*S j := by
    have h := mul_nonneg hu (sub_nonneg.mpr hproj)
    linarith only [hsq, show 0 ≤ u*(∑ j, S j*coord z j) - u*u*M by
      simpa only [mul_sub, mul_assoc] using h]
  have hsum : (∑ j, S j*S j) = c*c*M - T := by
    calc
      _ = ∑ j, ∑ x ∈ C, ∑ y ∈ C, coord x j * coord y j := by
        apply sum_congr rfl
        intro j _
        dsimp only [S]
        rw [sum_mul]
        simp only [mul_sum]
      _ = ∑ x ∈ C, ∑ y ∈ C, ∑ j, coord x j * coord y j := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        simp only [coord_dot, ← show M = (n : ℝ)*meanDist k from rfl, T,
          sum_sub_distrib, sum_const, nsmul_eq_mul, ← show c = (C.card : ℝ) from rfl,
          mul_assoc]
  have hlower : c*((c-1)*(d : ℝ)) ≤ T := by
    calc
      _ = ∑ x ∈ C, (c-1)*(d : ℝ) := by simp [c, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        rw [← C.sum_erase_add (fun y => (leeDist x y : ℝ)) hx, word_self, Nat.cast_zero, add_zero]
        calc
          _ = ∑ y ∈ C.erase x, (d : ℝ) := by
            rw [sum_const, nsmul_eq_mul, cast_card_erase_of_mem hx]
          _ ≤ _ := sum_le_sum fun y hy => by
            have hh := mem_erase.mp hy
            exact_mod_cast hsep x hx y hh.2 (Ne.symm hh.1)
  have hidentity :
      c*c*M - u*u*M = c*c*(2*(r : ℝ) - (r : ℝ)^2/M) := by
    dsimp only [u]
    field_simp [hM.ne']
    ring
  have hT : T ≤ c*c*(2*(r : ℝ) - (r : ℝ)^2/M) := by
    rw [← hidentity]
    linarith only [hS, hsum]
  change c*((d : ℝ) - (2*(r : ℝ) - (r : ℝ)^2/M)) ≤ (d : ℝ)
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [hlower.trans hT]

private lemma upper {k n d r : ℕ} (hn : 0 < n) (C : Finset (Word k n))
    (hsep : separated d C) (hr : (r : ℝ) ≤ (n : ℝ) * meanDist k) :
    ((C.card : ℝ) * (ballSize k n r : ℝ)) *
      ((d : ℝ) - (2*(r : ℝ) - (r : ℝ)^2 / ((n : ℝ)*meanDist k))) ≤
      (2*(k : ℝ)+3)^n * (d : ℝ) := by
  classical
  let gap := (d : ℝ) - (2*(r : ℝ) - (r : ℝ)^2 / ((n : ℝ)*meanDist k))
  let N (z : Word k n) := C.filter fun x => leeDist x z ≤ r
  have hN (z : Word k n) : ((N z).card : ℝ)*gap ≤ (d : ℝ) := by
    apply local_bound hn (N z) z _ _ hr
    · intro x hx y hy hxy
      exact hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
    · exact fun x hx => (mem_filter.mp hx).2
  have hcount (s : Finset (Word k n)) (p : Word k n → Prop) [DecidablePred p] :
      (∑ x ∈ s, if p x then (1:ℝ) else 0) = ((s.filter p).card : ℝ) := by
    rw [← sum_filter]
    simp
  have htotal : (∑ z : Word k n, ((N z).card : ℝ)) = (C.card : ℝ)*(ballSize k n r : ℝ) := by
    calc
      _ = ∑ z : Word k n, ∑ x ∈ C, if leeDist x z ≤ r then (1:ℝ) else 0 := by
        simp only [hcount, N]
      _ = ∑ x ∈ C, ∑ z : Word k n, if leeDist z x ≤ r then (1:ℝ) else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        exact sum_congr rfl fun z _ => by rw [word_comm x z]
      _ = _ := by
        simp only [hcount]
        change (∑ x ∈ C, ((ball x r).card : ℝ)) = _
        simp only [ball_card, sum_const, nsmul_eq_mul]
  change ((C.card : ℝ)*(ballSize k n r : ℝ))*gap ≤ _
  rw [← htotal, sum_mul]
  calc
    _ ≤ ∑ z : Word k n, (d : ℝ) := sum_le_sum fun z _ => hN z
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, word_card]
      push_cast
      ring

end OMA.LeeProof

theorem OMA.solution : type_of% @OMA.S_mo_70524.main := by
  intro k n d hn hd
  refine ⟨OMA.LeeProof.gilbert k n d hd, ?_⟩
  intro r C hC hr _
  exact OMA.LeeProof.upper hn C hC hr
