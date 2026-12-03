import OMAStatements.S_mo_175804
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
open OMA.S_mo_175804 MvPolynomial
open scoped BigOperators
namespace Task
abbrev V := OMA.S_mo_175804.Var
abbrev P := OMA.S_mo_175804.Poly
noncomputable abbrev rr : P := OMA.S_mo_175804.R
noncomputable def maskV (A : Finset (Fin 4)) : V → P
  | Sum.inl i => if i ∈ A then X (Sum.inl i) else 0
  | Sum.inr j => X (Sum.inr j)
noncomputable def mask (A : Finset (Fin 4)) : P →ₐ[ℝ] P := aeval (maskV A)
lemma project_mask (p : P) : project p = mask {0,1} p := by
  unfold project mask
  congr 1
  apply congrArg (fun f : V → P => aeval f)
  funext v
  cases v with
  | inl i => fin_cases i <;> rfl
  | inr j => rfl
@[local simp] lemma mask_D (A : Finset (Fin 4)) (i : Fin 4) : mask A (D i) = if i ∈ A then D i else 0 := by simp [mask, maskV, D]
@[local simp] lemma mask_S (A : Finset (Fin 4)) (i : Fin 4) : mask A (S i) = S i := by simp [mask, maskV, S]
@[local simp] lemma mask_R (A : Finset (Fin 4)) : mask A rr = rr := by simp [mask, maskV, rr, OMA.S_mo_175804.R]
@[local simp] lemma mask_C (A : Finset (Fin 4)) (a : ℝ) : mask A (C a) = C a := by simp [mask]
@[local simp] lemma mask_c (A : Finset (Fin 4)) : mask A cTerm = cTerm := by
  simp only [cTerm,map_sub,map_sum,mask_R,mask_S]
@[local simp] lemma mask_A (A : Finset (Fin 4)) (i j : Fin 4) : mask A (aTerm i j) = aTerm i j := by
  simp only [aTerm,map_add,map_mul,map_ofNat,mask_c,mask_S]
@[local simp] lemma mask_B (A : Finset (Fin 4)) (i : Fin 4) : mask A (bTerm i) = bTerm i := by
  simp only [bTerm,map_add,map_sub,map_mul,map_sum,map_ofNat,mask_R,mask_S]
lemma mask_Q : mask {0,1} (pairQuartic 0 1) = pairQuartic 0 1 := by
  simp [pairQuartic, map_ofNat]
lemma coeff_mask (A : Finset (Fin 4)) (p : P) (m : V →₀ ℕ) :
    coeff m (mask A p) = if ∀ i, i ∉ A → m (Sum.inl i) = 0 then coeff m p else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, hp, hq, coeff_add]
    split <;> simp
  | monomial u c =>
    have he : mask A (monomial u c) = if ∀ i, i ∉ A → u (Sum.inl i) = 0 then monomial u c else 0 := by
      unfold mask
      rw [aeval_def, eval₂_monomial]
      simp only [algebraMap_eq]
      split
      next h =>
        rw [monomial_eq]
        congr 1
        apply Finsupp.prod_congr
        intro v hv
        cases v with
        | inl i =>
          have hi : i ∈ A := by
            by_contra hn
            exact (Finsupp.mem_support_iff.mp hv) (h i hn)
          simp [maskV, hi]
        | inr j => rfl
      next h =>
        push Not at h
        obtain ⟨i, hi, hu⟩ := h
        have hh : u.prod (fun v k => maskV A v ^ k) = 0 := by
          apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hu)
          simp [maskV, hi, zero_pow hu]
        rw [hh, mul_zero]
    rw [he]
    by_cases h : u = m
    · subst m
      split <;> simp
    · simp only [coeff_monomial, if_neg h]
      split <;> simp [coeff_monomial, h]
lemma mask_hom {p : P} {n : ℕ} (h : p.IsHomogeneous n) (A : Finset (Fin 4)) :
    (mask A p).IsHomogeneous n := by
  intro m hm
  rw [coeff_mask] at hm
  split at hm
  · exact h hm
  · exact (hm rfl).elim
lemma mask_comp {A B : Finset (Fin 4)} (h : A ⊆ B) (p : P) : mask A (mask B p) = mask A p := by
  ext m
  simp only [coeff_mask]
  split
  next ha => rw [if_pos (fun i hi => ha i (fun hn => hi (h hn)))]
  next => rfl
lemma perm_inv (σ : Equiv.Perm (Fin 4)) (z : V) : permVar σ.symm (permVar σ z) = z := by
  rcases z with i | (_ | i) <;> simp [permVar]
lemma perm_inj (σ : Equiv.Perm (Fin 4)) : Function.Injective (permVar σ) := fun x y h => by
  simpa only [perm_inv] using congrArg (permVar σ.symm) h
lemma perm_surj (σ : Equiv.Perm (Fin 4)) : Function.Surjective (permVar σ) := fun y => ⟨permVar σ.symm y, by simpa using perm_inv σ.symm y⟩
lemma perm_coeff {p : P} (hp : Invariant p) (σ : Equiv.Perm (Fin 4)) (m : V →₀ ℕ) :
    coeff (m.mapDomain (permVar σ)) p = coeff m p := by
  rw [← hp σ, coeff_rename_mapDomain _ (perm_inj σ), hp σ]
lemma rename_mask (σ : Equiv.Perm (Fin 4)) (A B : Finset (Fin 4)) (h : ∀ i, σ i ∈ A ↔ i ∈ B) (p : P) :
  rename (permVar σ) (mask B p) = mask A (rename (permVar σ) p) := by
  ext m
  obtain ⟨m, rfl⟩ := Finsupp.mapDomain_surjective (perm_surj σ) m
  rw [coeff_rename_mapDomain _ (perm_inj σ), coeff_mask, coeff_mask, coeff_rename_mapDomain _ (perm_inj σ)]
  congr 1
  apply propext
  constructor
  · intro hm i hi
    obtain ⟨j, rfl⟩ := σ.surjective i
    change m.mapDomain (permVar σ) (permVar σ (Sum.inl j)) = 0
    rw [Finsupp.mapDomain_apply (perm_inj σ)]
    exact hm j (fun hn => hi ((h j).mpr hn))
  · intro hm i hi
    have hh := hm (σ i) (fun hn => hi ((h i).mp hn))
    change m.mapDomain (permVar σ) (permVar σ (Sum.inl i)) = 0 at hh
    rwa [Finsupp.mapDomain_apply (perm_inj σ)] at hh
lemma kernel_iff {p : P} (hp : Invariant p) : project p = 0 ↔ ThreeIndexTerms p := by
  classical
  rw [project_mask]
  constructor
  · intro h m hm
    let A : Finset (Fin 4) := Finset.univ.filter (fun i => 0 < m (Sum.inl i))
    change 3 ≤ A.card
    by_contra hn
    have hcard : Fintype.card A ≤ Fintype.card (Fin 2) := by simpa using (show A.card ≤ 2 by omega)
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
    let f : A → Fin 4 := fun x => Fin.castLE (by decide) (g x)
    have hf : Function.Injective f := fun x y hxy => g.injective (Fin.castLE_injective _ hxy)
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : A => (x : Fin 4)) f Subtype.val_injective hf
    have hz : ∀ i : Fin 4, i ∉ ({0,1} : Finset (Fin 4)) → (m.mapDomain (permVar σ)) (Sum.inl i) = 0 := by
      intro i hi
      have he : permVar σ (Sum.inl (σ.symm i)) = Sum.inl i := by simp [permVar]
      rw [← he, Finsupp.mapDomain_apply (perm_inj σ)]
      by_contra hne
      have hj : σ.symm i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      have hh : i = f ⟨σ.symm i, hj⟩ := by simpa using hσ ⟨σ.symm i, hj⟩
      have hlt : i.val < 2 := by rw [hh]; exact (g _).isLt
      exact hi (by revert hlt; fin_cases i <;> decide)
    have ht := congrArg (coeff (m.mapDomain (permVar σ))) h
    rw [coeff_mask, if_pos hz, perm_coeff hp, coeff_zero] at ht
    exact (mem_support_iff.mp hm) ht
  · intro h
    ext m
    rw [coeff_mask, coeff_zero]
    split
    next hm =>
      by_contra hne
      have h₁ := h m (mem_support_iff.mpr hne)
      have h₂ : (Finset.univ.filter (fun i : Fin 4 => 0 < m (Sum.inl i))) ⊆ {0,1} := by
        intro i hi
        by_contra hn
        have := (Finset.mem_filter.mp hi).2
        rw [hm _ hn] at this
        omega
      have hh := Finset.card_le_card h₂
      have hc : ({0,1} : Finset (Fin 4)).card = 2 := by decide
      change 3 ≤ (Finset.univ.filter (fun i : Fin 4 => 0 < m (Sum.inl i))).card at h₁
      omega
    next => rfl
@[local simp] lemma rnD (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : rename (permVar σ) (D i) = D (σ i) := by simp [D, permVar]
@[local simp] lemma rnS (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : rename (permVar σ) (S i) = S (σ i) := by simp [S, permVar]
@[local simp] lemma rnR (σ : Equiv.Perm (Fin 4)) : rename (permVar σ) rr = rr := by simp [rr, OMA.S_mo_175804.R, permVar]
@[local simp] lemma rnSum (σ : Equiv.Perm (Fin 4)) : rename (permVar σ) (∑ i, S i) = ∑ i, S i := by
  simp only [map_sum, rnS]
  exact Equiv.sum_comp σ S
lemma rnA (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) : rename (permVar σ) (aTerm i j) = aTerm (σ i) (σ j) := by
  simp only [aTerm, cTerm, map_add, map_sub, map_mul, rnSum, rnR, rnS, map_ofNat]
lemma rnQ (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) : rename (permVar σ) (pairQuartic i j) = pairQuartic (σ i) (σ j) := by
  simp only [pairQuartic, rnA, bTerm, cTerm, map_add, map_sub, map_mul, map_pow, rnSum, rnR, rnS, rnD, map_ofNat]
lemma Qswap (i j : Fin 4) : pairQuartic i j = pairQuartic j i := by
  have ha : aTerm j i = aTerm i j := by unfold aTerm; ring
  unfold pairQuartic
  rw [ha]
  ring
lemma particular_inv : Invariant particular := by
  intro σ
  unfold particular
  simp only [map_mul, rename_C, map_sum]
  congr 1
  trans ∑ i : Fin 4, ∑ j : Fin 4, if σ i = σ j then 0 else D (σ i) * D (σ j) * pairQuartic (σ i) (σ j)
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [h, rnQ]
  · let F := fun i j : Fin 4 => if i = j then 0 else D i * D j * pairQuartic i j
    change (∑ i, ∑ j, F (σ i) (σ j)) = ∑ i, ∑ j, F i j
    simp_rw [Equiv.sum_comp σ (F _)]
    exact Equiv.sum_comp σ (fun i => ∑ j, F i j)
lemma Dh (i : Fin 4) : (D i).IsHomogeneous 1 := isHomogeneous_X ℝ _
lemma Sh (i : Fin 4) : (S i).IsHomogeneous 1 := isHomogeneous_X ℝ _
lemma Rh : rr.IsHomogeneous 1 := isHomogeneous_X ℝ _
lemma sumSh : (∑ i, S i).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ => Sh i)
lemma twoh : (2 : P).IsHomogeneous 0 := by
  change (C (2 : ℝ) : P).IsHomogeneous 0
  exact isHomogeneous_C _ _
lemma ch : cTerm.IsHomogeneous 1 := Rh.sub sumSh
lemma ah (i j : Fin 4) : (aTerm i j).IsHomogeneous 1 := (ch.add (twoh.mul (Sh i))).add (twoh.mul (Sh j))
lemma bh (i : Fin 4) : (bTerm i).IsHomogeneous 1 := (Rh.add sumSh).sub (twoh.mul (Sh i))
lemma Qh (i j : Fin 4) : (pairQuartic i j).IsHomogeneous 4 := by
  unfold pairQuartic
  exact ((((Dh i).pow 2 |>.sub ((ah i j).mul (bh j))).mul
    ((Dh i).pow 2 |>.sub (ch.mul (bh i)))).add
    (((Dh j).pow 2 |>.sub (ch.mul (bh j))).mul
      ((Dh j).pow 2 |>.sub ((ah i j).mul (bh i)))) |>.add
      ((twoh.mul ((Dh i).pow 2)).mul ((Dh j).pow 2))) |>.sub (((ah i j).mul (bh j)).mul ch |>.mul (bh i))
lemma particular_hom : particular.IsHomogeneous 6 := by
  unfold particular
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  split
  · exact isHomogeneous_zero _ _ _
  · exact ((Dh i).mul (Dh j)).mul (Qh i j)
lemma proj_particular : project particular = pairQuartic 0 1 * (D 0 * D 1) := by
  rw [project_mask]
  unfold particular
  simp only [map_mul, Fin.sum_univ_four]
  simp [← Qswap (0 : Fin 4) 1, mask_Q]
  rw [show D 0 * D 1 * pairQuartic 0 1 + D 1 * D 0 * pairQuartic 0 1 = C 2 * (pairQuartic 0 1 * (D 0 * D 1)) by
    change _ = (2:P) * _; ring, ← mul_assoc, ← C_mul]
  norm_num
noncomputable def ev (x : ℝ) : P →+* ℝ := eval (fun v : V => match v with
  | Sum.inl _ => 0
  | Sum.inr none => x
  | Sum.inr (some i) => 2 ^ i.val)
@[local simp] lemma evD (x : ℝ) (i : Fin 4) : ev x (D i) = 0 := by simp [ev, D]
@[local simp] lemma evS (x : ℝ) (i : Fin 4) : ev x (S i) = 2 ^ i.val := by simp [ev, S]
@[local simp] lemma evR (x : ℝ) : ev x rr = x := by simp [ev, rr, OMA.S_mo_175804.R]
@[local simp] lemma evSum (x : ℝ) : ev x (∑ i, S i) = 15 := by
  simp [Fin.sum_univ_four]
  norm_num
noncomputable def q0 : P := aTerm 0 1 * bTerm 1 * cTerm * bTerm 0
lemma evA (x : ℝ) (i j : Fin 4) : ev x (aTerm i j) = x - 15 + 2 * 2 ^ i.val + 2 * 2 ^ j.val := by
  simp only [aTerm, cTerm, map_add, map_sub, map_mul, map_ofNat, evSum, evR, evS]
lemma evQ0 (x : ℝ) : ev x q0 = (x - 9) * (x + 11) * (x - 15) * (x + 13) := by
  simp only [q0, evA, bTerm, cTerm, map_add, map_sub, map_mul, map_ofNat, evSum, evR, evS]
  norm_num
  ring
lemma Q_ne : pairQuartic 0 1 ≠ 0 := by
  have h : ev 0 (pairQuartic 0 1) = ev 0 q0 := by
    simp only [pairQuartic, q0, map_add, map_sub, map_mul, map_pow, map_ofNat, evD]
    ring
  intro he
  rw [he, map_zero] at h
  norm_num [evQ0] at h
lemma a_prime (i j : Fin 4) : Prime (aTerm i j) := by
  have hc : coeff (Finsupp.single (Sum.inr none) 1) (aTerm i j) = 1 := by
    simp [aTerm, cTerm, OMA.S_mo_175804.R, S, coeff_add, coeff_sub, coeff_X, Finsupp.single_eq_single_iff, coeff_sum, show (2:P) = C 2 by rfl, coeff_C_mul]
  have hn : aTerm i j ≠ 0 := by intro h; simp [h] at hc
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one ((ah i j).totalDegree hn)
  intro x hx
  exact isUnit_of_dvd_one (hc ▸ hx (Finsupp.single (Sum.inr none) 1))
lemma force {B : P} (σ : Equiv.Perm (Fin 4)) (hinv : rename (permVar σ) (q0 * B) = q0 * B)
    (x : ℝ) (hz : ev x (aTerm (σ 0) (σ 1)) = 0) (hne : ev x q0 ≠ 0) : aTerm (σ 0) (σ 1) ∣ B := by
  have hd : aTerm 0 1 ∣ q0 * B := ⟨bTerm 1 * cTerm * bTerm 0 * B, by unfold q0; ring⟩
  have hd' := map_dvd (rename (permVar σ)) hd
  rw [hinv, rnA] at hd'
  refine ((a_prime _ _).dvd_mul.mp hd').resolve_left ?_
  intro hf
  exact hne (zero_dvd_iff.mp (hz ▸ map_dvd (ev x) hf))
lemma combine {p q B : P} (hq : Prime q) (hn : ¬ q ∣ p) (hp : p ∣ B) (h : q ∣ B) : p*q ∣ B := by
  obtain ⟨u,rfl⟩ := hp
  obtain ⟨v,hv⟩ := (hq.dvd_mul.mp h).resolve_left hn
  exact ⟨v, by rw [hv, mul_assoc]⟩
lemma ndvd_eval {p q : P} (x : ℝ) (hp : ev x p = 0) (hq : ev x q ≠ 0) : ¬ p ∣ q := by
  intro h
  exact hq (zero_dvd_iff.mp (hp ▸ map_dvd (ev x) h))
lemma two_factors {B : P}
    (h2 : rename (permVar (Equiv.swap 1 2)) (q0*B) = q0*B)
    (h3 : rename (permVar (Equiv.swap 1 3)) (q0*B) = q0*B) : aTerm 0 2 * aTerm 0 3 ∣ B := by
  have h02 : aTerm 0 2 ∣ B := by
    simpa only [show Equiv.swap (1:Fin 4) 2 0 = 0 by decide, Equiv.swap_apply_left] using
      force _ h2 5 (by norm_num [evA, show Equiv.swap (1:Fin 4) 2 0 = 0 by decide]) (by norm_num [evQ0])
  have h03 : aTerm 0 3 ∣ B := by
    simpa only [show Equiv.swap (1:Fin 4) 3 0 = 0 by decide, Equiv.swap_apply_left] using
      force _ h3 (-3) (by norm_num [evA, show Equiv.swap (1:Fin 4) 3 0 = 0 by decide]) (by norm_num [evQ0])
  exact combine (a_prime 0 3) (ndvd_eval (-3) (by norm_num [evA]) (by norm_num [evA])) h02 h03
lemma three_factors {B : P} (hb : Invariant (q0*B)) : (aTerm 0 2 * aTerm 0 3) * aTerm 2 1 ∣ B := by
  have hh : aTerm 2 1 ∣ B := by
    simpa only [show Equiv.swap (0:Fin 4) 2 1 = 1 by decide, Equiv.swap_apply_left] using
      force _ (hb (Equiv.swap 0 2)) 3 (by norm_num [evA, show Equiv.swap (0:Fin 4) 2 1 = 1 by decide]) (by norm_num [evQ0])
  exact combine (a_prime 2 1) (ndvd_eval 3 (by norm_num [evA]) (by norm_num [evA,map_mul])) (two_factors (hb _) (hb _)) hh

def w : V → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 0
noncomputable abbrev wc := MvPolynomial.weightedHomogeneousComponent (R := ℝ) w
lemma wm (σ : Equiv.Perm (Fin 4)) (m : V →₀ ℕ) :
    Finsupp.weight w (m.mapDomain (permVar σ)) = Finsupp.weight w m := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj (perm_inj σ)]
  apply Finsupp.sum_congr
  intro v _
  cases v <;> rfl
lemma rename_wc (σ : Equiv.Perm (Fin 4)) (n : ℕ) (p : P) :
    rename (permVar σ) (wc n p) = wc n (rename (permVar σ) p) := by
  ext m
  obtain ⟨m,rfl⟩ := Finsupp.mapDomain_surjective (perm_surj σ) m
  rw [coeff_rename_mapDomain _ (perm_inj σ), coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent,
    wm, coeff_rename_mapDomain _ (perm_inj σ)]
lemma wc_hom {p : P} {k : ℕ} (h : p.IsHomogeneous k) (n : ℕ) : (wc n p).IsHomogeneous k := by
  intro m hm
  rw [coeff_weightedHomogeneousComponent] at hm
  split at hm
  · exact h hm
  · exact (hm rfl).elim
lemma wc_mul {w' : V → ℕ} {q : ℕ} {A B : P} (hA : A.IsWeightedHomogeneous w' q) (n : ℕ) :
    weightedHomogeneousComponent w' n (A * B) =
      if q ≤ n then A * weightedHomogeneousComponent w' (n-q) B else 0 := by
  classical
  ext m
  rw [coeff_weightedHomogeneousComponent]
  by_cases h : q ≤ n
  · rw [if_pos h]
    by_cases hm : Finsupp.weight w' m = n
    · rw [if_pos hm, coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have ht := congrArg (Finsupp.weight w') (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
      rw [map_add, hm] at ht
      by_cases hq : Finsupp.weight w' x.1 = q
      · have hb : Finsupp.weight w' x.2 = n-q := by omega
        simp [coeff_weightedHomogeneousComponent, hb]
      · simp [hA.coeff_eq_zero _ hq]
    · rw [if_neg hm]
      symm
      apply (hA.mul (weightedHomogeneousComponent_isWeightedHomogeneous (n-q) B)).coeff_eq_zero
      omega
  · rw [if_neg h, coeff_zero]
    split
    next hm =>
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      have ht := congrArg (Finsupp.weight w') (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
      rw [map_add, hm] at ht
      have hn : Finsupp.weight w' x.1 ≠ q := by omega
      simp [hA.coeff_eq_zero _ hn]
    next => rfl
lemma homogeneous_div {q n : ℕ} {A B F : P} (hA : A.IsHomogeneous q) (hn : A ≠ 0)
    (hF : F.IsHomogeneous n) (h : A * B = F) : B.IsHomogeneous (n-q) := by
  intro m hm
  change Finsupp.weight (1 : V → ℕ) m = n-q
  let k := Finsupp.weight (1 : V → ℕ) m
  change k = n-q
  by_contra hk
  have hh := wc_mul hA (q+k) (B := B)
  have hqk : q + k ≠ n := by omega
  rw [h, hF.weightedHomogeneousComponent_ne _ hqk, if_pos (by omega), show q+k-q=k by omega] at hh
  have hz := (mul_eq_zero.mp hh.symm).resolve_left hn
  have he := congrArg (coeff m) hz
  rw [coeff_weightedHomogeneousComponent, if_pos (show Finsupp.weight (1 : V → ℕ) m = k from rfl), coeff_zero] at he
  exact hm he
lemma w_le (m : V →₀ ℕ) : Finsupp.weight w m ≤ Finsupp.weight (1 : V → ℕ) m := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  apply Finset.sum_le_sum
  intro v _
  cases v <;> simp [w]
lemma w_zero (m : V →₀ ℕ) : Finsupp.weight w m = 0 ↔ ∀ i : Fin 4, m (Sum.inl i) = 0 := by
  rw [Finsupp.weight_apply]
  unfold Finsupp.sum
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h i
    by_contra hz
    have hh := h (Sum.inl i) (Finsupp.mem_support_iff.mpr hz)
    exact hz (by simpa [w] using hh)
  · intro h v _
    cases v with
    | inl i => simp [w, h i]
    | inr j => simp [w]
lemma wc_zero (p : P) : wc 0 p = mask ∅ p := by
  ext m
  simp [coeff_weightedHomogeneousComponent, coeff_mask, w_zero]
lemma mask_wc_pos (p : P) {k : ℕ} (hk : k ≠ 0) : mask ∅ (wc k p) = 0 := by
  ext m
  rw [coeff_mask, coeff_zero]
  simp only [Finset.notMem_empty, forall_const, not_false_eq_true]
  split
  next h => simp [coeff_weightedHomogeneousComponent, (w_zero m).mpr h, Ne.symm hk]
  next => rfl
noncomputable def q2 : P := -(aTerm 0 1 * bTerm 1 + cTerm * bTerm 0) * D 0 ^ 2 - (cTerm * bTerm 1 + aTerm 0 1 * bTerm 0) * D 1 ^ 2
noncomputable def q4 : P := (D 0 ^ 2 + D 1 ^ 2) ^ 2
lemma Q_form : pairQuartic 0 1 = q0 + q2 + q4 := by unfold pairQuartic q0 q2 q4; ring
lemma wD (i : Fin 4) : (D i).IsWeightedHomogeneous w 1 := isWeightedHomogeneous_X ℝ w _
lemma wS (i : Fin 4) : (S i).IsWeightedHomogeneous w 0 := isWeightedHomogeneous_X ℝ w _
lemma wR : rr.IsWeightedHomogeneous w 0 := isWeightedHomogeneous_X ℝ w _
lemma wsum : (∑ i, S i).IsWeightedHomogeneous w 0 := by
  apply IsWeightedHomogeneous.sum
  exact fun i _ => wS i
lemma wtwo : (2 : P).IsWeightedHomogeneous w 0 := by
  change (C (2 : ℝ) : P).IsWeightedHomogeneous w 0
  exact isWeightedHomogeneous_C _ _
lemma wC : cTerm.IsWeightedHomogeneous w 0 := wR.sub wsum
lemma wA (i j : Fin 4) : (aTerm i j).IsWeightedHomogeneous w 0 := (wC.add (wtwo.mul (wS i))).add (wtwo.mul (wS j))
lemma wB (i : Fin 4) : (bTerm i).IsWeightedHomogeneous w 0 := (wR.add wsum).sub (wtwo.mul (wS i))
lemma wq0 : q0.IsWeightedHomogeneous w 0 := (((wA 0 1).mul (wB 1)).mul wC).mul (wB 0)
lemma mask_Q_empty : mask ∅ (pairQuartic 0 1) = q0 := by
  rw [Q_form]
  simp [q0,q2,q4]
set_option maxHeartbeats 2000000 in
lemma wc_mask_prod (H : P) (k : ℕ) (hk : k ≤ 2) (h0 : mask ∅ H = 0) :
    wc k (mask {0} (pairQuartic 0 1 * H)) = q0 * wc k (mask {0} H) := by
  have m0 : mask ({0} : Finset (Fin 4)) q0 = q0 := by simp [q0]
  have m4 : (mask ({0} : Finset (Fin 4)) q4).IsWeightedHomogeneous w 4 := by
    simpa [q4] using (((wD 0).pow 2).pow 2)
  have m2 : (mask ({0} : Finset (Fin 4)) q2).IsWeightedHomogeneous w 2 := by
    simpa [q2] using (((wA 0 1).mul (wB 1) |>.add (wC.mul (wB 0))).neg.mul ((wD 0).pow 2))
  have hz : wc 0 (mask {0} H) = 0 := by rw [wc_zero, mask_comp (Finset.empty_subset _), h0]
  simp only [Q_form, add_mul, map_add, map_mul, m0, wc_mul wq0 k, wc_mul m2 k, wc_mul m4 k,
    if_neg (by omega : ¬ 4 ≤ k), if_pos (Nat.zero_le k), Nat.sub_zero, add_zero]
  split
  next h => rw [show k-2=0 by omega, hz, mul_zero, add_zero]
  next => rw [add_zero]
lemma force_zero {B : P} {t : ℕ} (hB : B.IsHomogeneous t) (ht : t ≤ 2) (hi : Invariant (q0*B)) : B = 0 := by
  by_contra hn
  obtain ⟨L,hL⟩ := three_factors hi
  have hN := mul_ne_zero (mul_ne_zero (a_prime 0 2).ne_zero (a_prime 0 3).ne_zero) (a_prime 2 1).ne_zero
  have hLne : L ≠ 0 := by intro h; apply hn; simp [hL,h]
  have hh := totalDegree_mul_of_isDomain hN hLne
  rw [← hL, hB.totalDegree hn, (((ah 0 2).mul (ah 0 3)).mul (ah 2 1)).totalDegree hN] at hh
  omega
lemma force_pos {B : P} {t : ℕ} (hB : B.IsHomogeneous t) (ht : t ≤ 2) (hz : mask ∅ B = 0)
    (h2 : rename (permVar (Equiv.swap 1 2)) (q0*B) = q0*B)
    (h3 : rename (permVar (Equiv.swap 1 3)) (q0*B) = q0*B) : B = 0 := by
  by_contra hn
  obtain ⟨L,hL⟩ := two_factors h2 h3
  have hN := mul_ne_zero (a_prime 0 2).ne_zero (a_prime 0 3).ne_zero
  have hLne : L ≠ 0 := by intro h; apply hn; simp [hL,h]
  have hh := totalDegree_mul_of_isDomain hN hLne
  rw [← hL, hB.totalDegree hn, ((ah 0 2).mul (ah 0 3)).totalDegree hN] at hh
  have hc := totalDegree_eq_zero_iff_eq_C.mp (show L.totalDegree = 0 by omega)
  have he := congrArg (mask ∅) hL
  rw [hz, hc] at he
  simp only [map_mul, mask_A, mask_C] at he
  exact hn (by rw [hL,hc]; exact he.symm)
lemma slice_zero {p H : P} {t : ℕ} (hp : Invariant p) (hH : H.IsHomogeneous t) (ht : t ≤ 2)
    (h : pairQuartic 0 1 * H = mask {0,1} p) : mask {0} H = 0 := by
  have hsub : ({0} : Finset (Fin 4)) ⊆ {0,1} := by decide
  have hE : q0 * mask ∅ H = mask ∅ p := by
    have he := congrArg (mask ∅) h
    rwa [map_mul, mask_Q_empty, mask_comp (Finset.empty_subset _)] at he
  have hz : mask ∅ H = 0 := force_zero (mask_hom hH _) ht (by
    intro σ
    rw [hE, rename_mask σ ∅ ∅ (by simp), hp σ])
  have hs (k : ℕ) (hk : k ≤ 2) : wc k (mask {0} H) = 0 := by
    by_cases hk0 : k = 0
    · subst k
      rw [wc_zero, mask_comp (Finset.empty_subset _), hz]
    have he : q0 * wc k (mask {0} H) = wc k (mask {0} p) := by
      rw [← wc_mask_prod H k hk hz, h, mask_comp hsub]
    apply force_pos (wc_hom (mask_hom hH _) _) ht (mask_wc_pos _ hk0)
    · rw [he, rename_wc, rename_mask (Equiv.swap 1 2) {0} {0} (by decide), hp _]
    · rw [he, rename_wc, rename_mask (Equiv.swap 1 3) {0} {0} (by decide), hp _]
  ext m
  rw [coeff_zero]
  by_contra hm
  let k := Finsupp.weight w m
  have hk : k ≤ 2 := (w_le m).trans (by rw [show Finsupp.weight (1 : V → ℕ) m = t from mask_hom hH {0} hm]; exact ht)
  have he := congrArg (coeff m) (hs k hk)
  rw [coeff_weightedHomogeneousComponent, if_pos (show Finsupp.weight w m = k from rfl), coeff_zero] at he
  exact hm he
lemma Hswap {p H : P} (hp : Invariant p) (h : pairQuartic 0 1 * H = mask {0,1} p) :
    rename (permVar (Equiv.swap 0 1)) H = H := by
  apply mul_left_cancel₀ Q_ne
  have he := congrArg (rename (permVar (Equiv.swap 0 1))) h
  rwa [map_mul, rnQ, Equiv.swap_apply_left, Equiv.swap_apply_right, ← Qswap 0 1,
    rename_mask (Equiv.swap 0 1) {0,1} {0,1} (by decide), hp _, ← h] at he
lemma slice_one {H : P} (hs : rename (permVar (Equiv.swap 0 1)) H = H) (h : mask {0} H = 0) : mask {1} H = 0 := by
  have he := congrArg (rename (permVar (Equiv.swap 0 1))) h
  rwa [map_zero, rename_mask (Equiv.swap 0 1) {1} {0} (by decide), hs] at he
noncomputable def dd : V →₀ ℕ := Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inl 1) 1
lemma dd_mono : monomial dd (1 : ℝ) = D 0 * D 1 := by
  rw [D, D, X, X, monomial_mul]
  simp [dd]
lemma only_dd {H : P} {t : ℕ} (hH : H.IsHomogeneous t) (ht : t ≤ 2)
    (h01 : mask {0,1} H = H) (h0 : mask {0} H = 0) (h1 : mask {1} H = 0) : H = C (coeff dd H) * (D 0 * D 1) := by
  classical
  rw [← dd_mono, C_mul_monomial, mul_one]
  ext m
  rw [coeff_monomial]
  split
  next h => rw [← h]
  next h =>
    by_contra hm
    have ha (i : Fin 4) (hi : i ∉ ({0,1} : Finset (Fin 4))) : m (Sum.inl i) = 0 := by
      have he := congrArg (coeff m) h01
      rw [coeff_mask] at he
      split at he
      next h => exact h i hi
      next => exact (hm he.symm).elim
    have hp0 : 0 < m (Sum.inl 0) := by
      by_contra hn
      have he := congrArg (coeff m) h1
      rw [coeff_mask, if_pos, coeff_zero] at he
      · exact hm he
      · intro i hi
        by_cases hi0 : i = 0
        · subst i; omega
        · exact ha i (by simpa [hi0] using hi)
    have hp1 : 0 < m (Sum.inl 1) := by
      by_contra hn
      have he := congrArg (coeff m) h0
      rw [coeff_mask, if_pos, coeff_zero] at he
      · exact hm he
      · intro i hi
        by_cases hi1 : i = 1
        · subst i; omega
        · exact ha i (by simpa [hi1] using hi)
    have hd : Finsupp.weight (1 : V → ℕ) m = t := hH hm
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hd
    simp only [Pi.one_apply, smul_eq_mul, mul_one, Fintype.sum_sum_type, Fintype.sum_option, Fin.sum_univ_four] at hd
    apply h
    ext v
    rcases v with i | (_ | i)
    · fin_cases i <;> simp [dd] <;> omega
    · simp [dd]; omega
    · fin_cases i <;> simp [dd] <;> omega
lemma proj_part_ne : project particular ≠ 0 := by
  rw [proj_particular]
  exact mul_ne_zero Q_ne (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
lemma classify {n : ℕ} {p : P} (hp : Admissible n p) (hn : n ≤ 6) :
    n = 6 ∧ ∃ a : ℝ, a ≠ 0 ∧ project p = C a * project particular := by
  obtain ⟨hph, hpi, hpn, H, hH⟩ := hp
  have he : pairQuartic 0 1 * mask {0,1} H = mask {0,1} p := by
    rw [project_mask] at hH
    have hh := congrArg (mask {0,1}) hH.symm
    rwa [map_mul, mask_Q, mask_comp (fun _ h => h)] at hh
  let G := mask ({0,1} : Finset (Fin 4)) H
  change pairQuartic 0 1 * G = mask {0,1} p at he
  have hGn : G ≠ 0 := by
    intro h0
    rw [h0, mul_zero, ← project_mask] at he
    exact hpn he.symm
  have hGh := homogeneous_div (Qh 0 1) Q_ne (mask_hom hph _) he
  have hn2 : n-4 ≤ 2 := by omega
  have hG0 := slice_zero hpi hGh hn2 he
  have hG1 := slice_one (Hswap hpi he) hG0
  have hG := only_dd hGh hn2 (mask_comp (fun _ h => h) H) hG0 hG1
  let a := coeff dd G
  have ha : a ≠ 0 := by intro h0; apply hGn; rw [hG]; change C a * _ = 0; simp [h0]
  have hg : G.IsHomogeneous 2 := by rw [hG]; exact (((Dh 0).mul (Dh 1)).C_mul a)
  have hd := (Qh 0 1).mul hg
  rw [he, ← project_mask] at hd
  have hd1 := hd.totalDegree hpn
  have hd2 := (mask_hom hph {0,1}).totalDegree (show mask {0,1} p ≠ 0 by rwa [← project_mask])
  rw [← project_mask] at hd2
  refine ⟨by omega, a, ha, ?_⟩
  rw [project_mask p, ← he, hG, proj_particular]
  ring
lemma particular_adm : Admissible 6 particular :=
  ⟨particular_hom, particular_inv, proj_part_ne, ⟨D 0 * D 1, proj_particular⟩⟩
lemma inv_C_mul {p : P} (hp : Invariant p) (a : ℝ) : Invariant (C a * p) := by
  intro σ; rw [map_mul, rename_C, hp σ]
end Task
open Task
theorem OMA.solution : type_of% @OMA.S_mo_175804.main := by
  constructor
  · refine ⟨⟨particular, particular_adm⟩, ?_⟩
    intro n hn
    obtain ⟨p,hp⟩ := hn
    by_contra! hh
    have he := (classify hp (by omega)).1
    omega
  · intro p
    constructor
    · intro hp
      obtain ⟨_,a,ha,he⟩ := classify hp le_rfl
      let k := p - C a * particular
      have hi : Invariant k := by intro σ; simp only [k,map_sub,hp.2.1 σ,inv_C_mul particular_inv a σ]
      have hz : project k = 0 := by
        rw [project_mask]; dsimp only [k]
        rw [map_sub, map_mul, mask_C, ← project_mask, ← project_mask]
        exact sub_eq_zero.mpr he
      exact ⟨a,k,ha,hp.1.sub (particular_hom.C_mul a),hi,(kernel_iff hi).mp hz,by dsimp [k]; ring⟩
    · rintro ⟨a,k,ha,hkh,hki,hkt,rfl⟩
      have hz := (kernel_iff hki).mpr hkt
      have he : project (C a * particular + k) = C a * project particular := by
        rw [project_mask, map_add, map_mul, mask_C, ← project_mask k, hz, add_zero, ← project_mask particular]
      refine ⟨(particular_hom.C_mul a).add hkh, ?_, ?_, ?_⟩
      · intro σ; rw [map_add, inv_C_mul particular_inv a σ, hki σ]
      · rw [he]; exact mul_ne_zero (C_ne_zero.mpr ha) proj_part_ne
      · rw [he,proj_particular]; exact ⟨C a * (D 0 * D 1), by ring⟩
