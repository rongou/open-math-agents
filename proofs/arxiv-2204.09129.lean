import OMAStatements.S_arxiv_2204_09129

open OMA.S_arxiv_2204_09129 Finset Filter

private def q1 (h t : ℕ) (i : Fin h) : ℝ := ((t / 2^i.val % 2 : ℕ) : ℝ)

private lemma q2 (h t : ℕ) (ht : t < 2^h) :
    ∑ i : Fin h, (2:ℝ)^i.val * q1 h t i = t := by
  induction h generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    simp [this]
  | succ h ih =>
    rw [pow_succ] at ht
    have hq : t / 2 < 2^h := by omega
    rw [Fin.sum_univ_succ]
    have he (i : Fin h) : q1 (h+1) t i.succ = q1 h (t/2) i := by
      simp [q1, Nat.div_div_eq_div_mul, pow_succ', Fin.val_succ]
    simp only [he, Fin.val_succ, pow_succ', Fin.val_zero, pow_zero, one_mul]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ih _ hq]
    simp only [q1, Fin.val_zero, pow_zero, Nat.div_one]
    exact_mod_cast (show t % 2 + 2 * (t / 2) = t by omega)

private abbrev q3 (h : ℕ) := Fin h ⊕ Fin (h+h)

private def q4 (h t : ℕ) : Point (q3 h) :=
  Sum.elim (q1 h t) (q1 (h+h) (t*t))

private noncomputable def q5 {I : Type} {n : ℕ} (p : Fin n → I) : Form I :=
  ∑ i : Fin n, (2:ℝ)^i.val • (LinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) (p i))

private lemma q6 (h t : ℕ) (ht : t < 2^h) :
    q5 (Sum.inl : Fin h → q3 h) (q4 h t) = t ∧
    q5 (Sum.inr : Fin (h+h) → q3 h) (q4 h t) = (t:ℝ)^2 := by
  have hs : t*t < 2^(h+h) := by rw [pow_add]; exact Nat.mul_self_lt_mul_self ht
  constructor
  · simpa [q5, LinearMap.sum_apply, q4] using q2 h t ht
  · simpa [q5, LinearMap.sum_apply, q4, pow_two] using q2 (h+h) (t*t) hs

private def q7 {I : Type} (q : ℕ → Point I) (j t : ℕ) : Point I :=
  q (t+2) + q j - q (t+1) - q (j+1)

private def q8 {I : Type} (q : ℕ → Point I) (N : ℕ) : Set (Point I) :=
  {r | r = 0 ∨ ∃ j t : ℕ, j ≤ t ∧ t+2 ≤ N ∧ r = q7 q j t}

private def q9 {I : Type} (q : ℕ → Point I) (N : ℕ) : Set (Point I) :=
  {x | ∃ i ≤ N, ∃ r ∈ q8 q N, x = q i + r}

private lemma q10 {I : Type} (q : ℕ → Point I) {N i : ℕ} (hi : i ≤ N) :
    q i ∈ q9 q N := ⟨i, hi, 0, Or.inl rfl, (add_zero _).symm⟩

private lemma q11 {I : Type} (q : ℕ → Point I) (N : ℕ) :
    (q9 q N).Finite := by
  have f := Set.finite_Iic N
  have fr := (f.image2 (q7 q) f).insert (0 : Point I)
  apply ((f.image q).image2 (fun a b => a+b) fr).subset
  rintro x ⟨i, hi, r, hr, rfl⟩
  refine ⟨_, ⟨i, hi, rfl⟩, r, ?_, rfl⟩
  rcases hr with rfl | ⟨j,t,hj,ht,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, by change j ≤ N; omega, t, by change t ≤ N; omega, rfl⟩

private lemma q12 (h N : ℕ) : inLatticeBox (q9 (q4 h) N) 5 := by
  have z0 (t : ℕ) (i : q3 h) : ∃ z : ℤ, q4 h t i = z ∧ 0 ≤ z ∧ z ≤ 1 := by
    cases i with
    | inl i =>
      refine ⟨(t / 2^i.val % 2 : ℕ), ?_, by positivity, ?_⟩
      · change (_ : ℝ) = ((↑(_ : ℕ) : ℤ) : ℝ)
        rw [Int.cast_natCast]
        rfl
      · exact_mod_cast (show t / 2^i.val % 2 ≤ 1 by omega)
    | inr i =>
      refine ⟨(t*t / 2^i.val % 2 : ℕ), ?_, by positivity, ?_⟩
      · change (_ : ℝ) = ((↑(_ : ℕ) : ℤ) : ℝ)
        rw [Int.cast_natCast]
        rfl
      · exact_mod_cast (show t*t / 2^i.val % 2 ≤ 1 by omega)
  refine ⟨fun _ => -2, ?_⟩
  rintro x ⟨s, _, r, hr, rfl⟩ i
  obtain ⟨v, hv, hv0, hv1⟩ := z0 s i
  rcases hr with rfl | ⟨j,t,_,_,rfl⟩
  · exact ⟨v, by simpa using hv, by change -2 ≤ _; omega, by change _ ≤ (-2:ℤ)+5; omega⟩
  obtain ⟨a, ha, ha0, ha1⟩ := z0 (t+2) i
  obtain ⟨b, hb, hb0, hb1⟩ := z0 j i
  obtain ⟨c, hc, hc0, hc1⟩ := z0 (t+1) i
  obtain ⟨d, hd, hd0, hd1⟩ := z0 (j+1) i
  refine ⟨v+(a+b-c-d), ?_, by change -2 ≤ _; omega, by change _ ≤ (-2:ℤ)+5; omega⟩
  simp [q7, Pi.add_apply, Pi.sub_apply, hv, ha, hb, hc, hd]

private lemma q13 {I : Type} {q : ℕ → Point I} {N : ℕ} {u v : Form I}
    (hu : ∀ t ≤ N, u (q t) = (t:ℝ)) (hv : ∀ t ≤ N, v (q t) = (t:ℝ)^2)
    {r : Point I} (hr : r ∈ q8 q N) :
    u r = 0 ∧ (r = 0 ∨ 0 < v r) := by
  rcases hr with rfl | ⟨j,t,hj,ht,rfl⟩
  · simp
  have z1 : j + 1 ≤ N := by omega
  have z2 : t + 1 ≤ N := by omega
  have z7 : j ≤ N := by omega
  have z5 : (j:ℝ) ≤ t := by exact_mod_cast hj
  simp only [q7, map_sub, map_add, hu _ ht, hu _ z7, hu _ z2, hu _ z1,
    hv _ ht, hv _ z7, hv _ z2, hv _ z1, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨by ring, Or.inr (by nlinarith)⟩

private lemma q14 {I : Type} {q : ℕ → Point I} {N : ℕ} {u v : Form I}
    (hu : ∀ t ≤ N, u (q t) = (t:ℝ)) (hv : ∀ t ≤ N, v (q t) = (t:ℝ)^2)
    {i : ℕ} (hi : i ≤ N) : vertex (q9 q N) (q i) := by
  refine ⟨q10 q hi, (2*(i:ℝ)) • u - v, ?_⟩
  rintro _ ⟨j, hj, r, hr, rfl⟩ z12
  obtain ⟨z14, hvr⟩ := q13 hu hv hr
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_add, hu i hi,
    hu j hj, hv i hi, hv j hj, z14, add_zero]
  rcases hvr with rfl | hvr
  · have z10 : j ≠ i := by rintro rfl; simp at z12
    have hn : (j:ℝ) ≠ i := by exact_mod_cast z10
    simp only [map_zero, add_zero]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  · nlinarith [sq_nonneg ((j:ℝ)-i)]

private lemma q15 {I : Type} [Fintype I] {q : ℕ → Point I} {N : ℕ} {u v : Form I}
    (hu : ∀ t ≤ N, u (q t) = (t:ℝ)) (hv : ∀ t ≤ N, v (q t) = (t:ℝ)^2)
    {i : ℕ} (hi : i ≤ N) {y : Point I}
    (he : edge (q9 q N) (q i) y) (him : improves (-v) (q i) y) :
    ∃ j ≤ N, y = q j ∧ i ≤ j+1 := by
  obtain ⟨_, _, ⟨hy, _⟩, w, hwy, hface⟩ := he
  obtain ⟨j, hj, r, hr, hyr⟩ := hy
  have z8 : v y ≤ v (q i) := by
    rcases him with hl | ⟨z3, _⟩
    · simpa using hl.le
    · simpa using z3.le
  have wj := (hface (q j) (q10 q hj)).1
  have wi := (hface (q i + r) ⟨i, hi, r, hr, rfl⟩).1
  have z17 : w (q i) = w (q j) + w r := by simpa [hyr] using hwy
  rw [map_add] at wi
  have rt : r = 0 := by
    rcases (q13 hu hv hr).2 with z13 | z15
    · exact z13
    obtain ⟨a,ha,hA,eq⟩ := (hface _ (q10 q hj)).2 (by linarith)
    have ev := congrArg (fun p => v p) eq
    simp only [map_add, map_smul, smul_eq_mul] at ev
    have vy : v y = v (q j) + v r := by rw [hyr, map_add]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr z8)]
  have z6 : y = q j := by simpa [rt] using hyr
  refine ⟨j, hj, z6, ?_⟩
  by_contra! hgap
  obtain ⟨t,z18⟩ : ∃ t : ℕ, i = t+2 := ⟨i-2, by omega⟩
  subst i
  have z5 : j ≤ t := by omega
  have z1 : j+1 ≤ N := by omega
  have z2 : t+1 ≤ N := by omega
  have wm := (hface (q (t+1)) (q10 q z2)).1
  have wn := (hface (q (j+1)) (q10 q z1)).1
  have wb := (hface (q (t+2) + q7 q j t)
    ⟨t+2, hi, q7 q j t, Or.inr ⟨j,t,z5,hi,rfl⟩, rfl⟩).1
  simp only [q7, map_sub, map_add] at wb
  rw [z6] at hwy
  obtain ⟨a, _, _, eq⟩ := (hface _ (q10 q z1)).2 (by linarith)
  rw [z6] at eq
  have ex := congrArg (fun p => u p) eq
  have ey := congrArg (fun p => v p) eq
  simp only [map_add, map_smul, smul_eq_mul, hu _ z1, hu _ hi, hu _ hj] at ex
  simp only [map_add, map_smul, smul_eq_mul, hv _ z1, hv _ hi, hv _ hj] at ey
  push_cast at ex ey
  have z3 : (j:ℝ)+1 = (1-a)*((t:ℝ)+2) + a*j := ex
  have hs : ((j:ℝ)+1)^2 = (1-a)*((t:ℝ)+2)^2 + a*(j:ℝ)^2 := ey
  have z16 : (j:ℝ) ≤ t := by exact_mod_cast z5
  nlinarith [(congrArg (fun b : ℝ => b*((t:ℝ)+2+j)) z3)]

private lemma q16 {I : Type} [Fintype I] {q : ℕ → Point I} {N : ℕ} {u v : Form I}
    (hu : ∀ t ≤ N, u (q t) = (t:ℝ)) (hv : ∀ t ≤ N, v (q t) = (t:ℝ)^2)
    {m : ℕ} {p : ℕ → Point I} (hstart : p 0 = q N)
    (steps : ∀ j < m, edge (q9 q N) (p j) (p (j+1)) ∧ improves (-v) (p j) (p (j+1)))
    (last : ∀ z ∈ q9 q N, ¬ improves (-v) (p m) z) : N ≤ m := by
  have z9 (s : ℕ) (hs : s ≤ m) : ∃ j ≤ N, p s = q j ∧ N ≤ j+s := by
    induction s with
    | zero => exact ⟨N, le_rfl, hstart, by omega⟩
    | succ s ih =>
      obtain ⟨i,hi,hpi,hn⟩ := ih (by omega)
      obtain ⟨he,him⟩ := steps s (by omega)
      rw [hpi] at he him
      obtain ⟨j,hj,hpj,hd⟩ := q15 hu hv hi he him
      exact ⟨j,hj,hpj,by omega⟩
  obtain ⟨j,hj,hpj,hn⟩ := z9 m le_rfl
  by_cases hz : j = 0
  · omega
  exfalso
  apply last _ (q10 q (Nat.zero_le N))
  apply Or.inl
  rw [hpj]
  simp only [LinearMap.neg_apply, hv j hj, hv 0 (Nat.zero_le N), Nat.cast_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, neg_lt_zero]
  positivity

private lemma q17 (C e : ℕ) : ∃ h : ℕ, 1 ≤ h ∧ C*(3*h+6)^e + 1 < 2^h := by
  let K : ℕ := (C+1)*9^e + 1
  have hK : 0 < (K:ℝ) := by dsimp [K]; positivity
  have z4 := (tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1:ℝ)<2)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/(K:ℝ) by positivity))
  obtain ⟨n,hn⟩ := eventually_atTop.1 z4
  let h := n+1
  have hh : 1 ≤ h := by dsimp [h]; omega
  have hr := hn h (show n ≤ h by dsimp [h]; omega)
  change (h:ℝ)^e / 2^h < 1/(K:ℝ) at hr
  have hm := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^h) hK).mp hr
  rw [one_mul] at hm
  have z11 : h^e*K < 2^h := by exact_mod_cast hm
  refine ⟨h, hh, lt_of_le_of_lt ?_ z11⟩
  have he : (3*h+6)^e ≤ (9*h)^e := Nat.pow_le_pow_left (by omega) e
  have hp : 0 < h^e := pow_pos (by omega) _
  rw [mul_pow] at he
  dsimp [K]
  nlinarith [Nat.mul_le_mul_left C he, Nat.zero_le (h^e*9^e)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2204_09129.main) := by
  classical
  rintro ⟨C,e,z1⟩
  obtain ⟨h,_,hg⟩ := q17 C e
  let N := 2^h-1
  let q := q4 h
  let u : Form (q3 h) := q5 Sum.inl
  let v : Form (q3 h) := q5 Sum.inr
  have z3 : 0 < 2^h := pow_pos (by decide) _
  have hs (t : ℕ) (ht : t ≤ N) : t < 2^h := by dsimp [N] at ht; omega
  have hu (t : ℕ) (ht : t ≤ N) : u (q t) = t := (q6 h t (hs t ht)).1
  have hv (t : ℕ) (ht : t ≤ N) : v (q t) = (t:ℝ)^2 := (q6 h t (hs t ht)).2
  obtain ⟨m,p,hlen,hstart,hsteps,hlast⟩ := z1 (q3 h) 5 (q9 q N) (q11 q N)
    (q12 h N) (-v) (q N) (q14 hu hv le_rfl)
  have z0 := q16 hu hv hstart hsteps hlast
  have hd := (vectorSpan ℝ (q9 q N)).finrank_le
  have z2 : Module.finrank ℝ (vectorSpan ℝ (q9 q N)) ≤ h+(h+h) := by
    simpa [Point,q3,Module.finrank_pi] using hd
  have hb : m ≤ C*(3*h+6)^e := hlen.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  dsimp [N] at z0
  omega
