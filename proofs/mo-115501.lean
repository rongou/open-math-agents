import OMAStatements.S_mo_115501

namespace OMA.Near
open WittVector
variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
abbrev W (p : ℕ) (k : Type*) := WittVector p k
abbrev K (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] := FractionRing (W p k)
noncomputable abbrev emb (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] : W p k →+* K p k := algebraMap _ _

lemma smod_iff (x y : W p k) (m : ℕ) :
    x ≡ y [SMOD (Ideal.span {(p : W p k)}) ^ m • (⊤ : Submodule (W p k) (W p k))] ↔
      (p : W p k)^m ∣ x-y := by
  rw [SModEq.sub_mem, Ideal.span_singleton_pow]
  change x-y ∈ (Ideal.span {(p : W p k)^m} * ⊤ : Ideal (W p k)) ↔ _
  rw [Ideal.mul_top, Ideal.mem_span_singleton]

lemma pow_smul_addhom {ι κ : Type*} (f : (ι → W p k) →+ (κ → W p k)) (n : ℕ) (x : ι → W p k) :
    f ((p : W p k)^n • x) = (p : W p k)^n • f x := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul (R := W p k), Nat.cast_smul_eq_nsmul (R := W p k), map_nsmul]

variable [CharP k p]
lemma pNZ : (p : K p k) ≠ 0 := by
  simpa only [map_natCast, map_zero] using (IsFractionRing.injective (W p k) (K p k)).ne (WittVector.p_nonzero p k)

lemma coeffIter (n : ℕ) (x : W p k) :
    ((WittVector.frobenius : W p k →+* W p k)^[n] x).coeff 0 = (x.coeff 0) ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, ← pow_succ]

variable [PerfectRing k p]
noncomputable abbrev sig (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p] : K p k ≃+* K p k := WittVector.FractionRing.frobenius p k

lemma sig_emb (a : W p k) : sig p k (emb p k a) = emb p k (WittVector.frobenius a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p k) a

lemma sig_iter_emb (n : ℕ) (a : W p k) : (sig p k)^[n] (emb p k a) =
    emb p k ((WittVector.frobenius : W p k →+* W p k)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, sig_emb]

lemma denom (x : K p k) : ∃ m : ℕ, ∃ a : W p k,
    (p : K p k)^m * x = emb p k a := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (W p k) x
  obtain ⟨m, u, hu, h⟩ := WittVector.exists_eq_pow_p_mul b (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  obtain ⟨v, hv⟩ := WittVector.isUnit_of_coeff_zero_ne_zero u hu
  refine ⟨m, a * ↑v⁻¹, ?_⟩
  rw [h, ← hv, map_mul, map_pow, map_natCast, map_mul]
  have hpn : (p : K p k) ≠ 0 := pNZ
  have hvn : emb p k (v : W p k) ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective (W p k) (K p k)).ne (Units.ne_zero v)
  have hi : emb p k (↑v⁻¹ : W p k) = (emb p k ↑v)⁻¹ := by
    change (emb p k).toMonoidHom (↑v⁻¹ : W p k) = ((emb p k).toMonoidHom ↑v)⁻¹
    simpa only [Units.val_inv_eq_inv_val, Units.coe_map] using (Units.coe_map_inv (emb p k).toMonoidHom v).symm
  rw [hi]
  field_simp

lemma denomFinite {ι : Type*} [Fintype ι] (x : ι → K p k) :
    ∃ m : ℕ, ∃ a : ι → W p k, ∀ i, (p : K p k)^m * x i = emb p k (a i) := by
  classical
  choose m a h using fun i => denom (x i)
  let M := Finset.univ.sup m
  have hM (i : ι) : m i ≤ M := Finset.le_sup (Finset.mem_univ i)
  refine ⟨M, fun i => (p : W p k)^(M - m i) * a i, fun i => ?_⟩
  rw [map_mul, map_pow, map_natCast, ← h, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hM i)]

lemma complete {ι : Type*} (s : ℕ → ι → W p k)
    (h : ∀ m n, m ≤ n → ∀ i, (p : W p k)^m ∣ s m i - s n i) :
    ∃ l : ι → W p k, ∀ n i, (p : W p k)^n ∣ s n i - l i := by
  classical
  let I : Ideal (W p k) := Ideal.span {(p : W p k)}
  have : IsAdicComplete I (W p k) := WittVector.isAdicCompleteIdealSpanP
  have h' (i : ι) : ∃ l : W p k, ∀ n, (p : W p k)^n ∣ s n i - l := by
    obtain ⟨l, hl⟩ := IsPrecomplete.prec (I := I) inferInstance
      (f := fun n => s n i) (fun {m n} hmn => (smod_iff _ _ _).2 (h m n hmn i))
    exact ⟨l, fun n => (smod_iff _ _ _).1 (hl n)⟩
  choose l hl using h'
  exact ⟨l, fun n i => hl i n⟩

lemma separated (x : W p k) (h : ∀ n : ℕ, (p : W p k)^n ∣ x) : x = 0 := by
  ext i
  rw [WittVector.zero_coeff]
  exact (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero x (i+1)).1
    (Ideal.mem_span_singleton.2 (h (i+1))) i (Nat.lt_succ_self _)

lemma lift_approx {ι κ : Type*} (f : (ι → W p k) →+ (κ → W p k)) (a : ℕ)
    (h : ∀ y, ∃ u v, f u = (p : W p k)^a • (y + (p : W p k) • v))
    (y : κ → W p k) : ∃ x, f x = (p : W p k)^a • y := by
  classical
  choose u v huv using h
  let r : ℕ → κ → W p k := Nat.rec y fun _ r => -v r
  let s : ℕ → ι → W p k := Nat.rec 0 fun m z => z + (p : W p k)^m • u (r m)
  have step (m : ℕ) : s (m+1) = s m + (p : W p k)^m • u (r m) := rfl
  have fr (m : ℕ) : (p : W p k)^a • y - f (s m) = (p : W p k)^(a+m) • r m := by
    induction m with
    | zero => simp [s, r]
    | succ m ih =>
      rw [step, map_add, sub_add_eq_sub_sub, ih, pow_smul_addhom, huv]
      change _ = (p : W p k)^(a+(m+1)) • -v (r m)
      simp only [smul_add, smul_smul]
      rw [← mul_assoc, ← pow_add, Nat.add_comm m a, sub_add_cancel_left, ← Nat.add_assoc, pow_succ, smul_neg]
  have hc (m n : ℕ) (hmn : m ≤ n) (i : ι) : (p : W p k)^m ∣ s m i - s n i := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [step]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← sub_sub]
      exact dvd_sub ih (dvd_mul_of_dvd_left (pow_dvd_pow _ hmn) _)
  obtain ⟨l, hl⟩ := complete s hc
  refine ⟨l, ?_⟩
  have hdiv (n : ℕ) : ∃ t : ι → W p k, s n - l = (p : W p k)^n • t := by
    choose t ht using hl n
    exact ⟨t, funext ht⟩
  funext i
  apply sub_eq_zero.mp
  apply separated
  intro n
  obtain ⟨t, ht⟩ := hdiv n
  have eq : f (s n) - f l = (p : W p k)^n • f t := by rw [← map_sub, ht, pow_smul_addhom]
  have he : f l - (p : W p k)^a • y = -((p : W p k)^n • f t + (p : W p k)^(a+n) • r n) := by
    rw [← eq, ← fr]
    abel
  rw [← Pi.sub_apply, he]
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dvd_neg]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_add_left _ _)) _)

lemma normalize {m : ℕ} (c : Fin m → W p k) (hc : ∃ i, c i ≠ 0) :
    ∃ q : ℕ, ∃ b : Fin m → W p k, (∀ i, c i = (p : W p k)^q * b i) ∧ ∃ i, (b i).coeff 0 ≠ 0 := by
  classical
  have hex : ∃ e : ℕ, ∃ i, ¬ (p : W p k)^e ∣ c i := by
    obtain ⟨i, hi⟩ := hc
    by_contra! h
    exact hi (separated (c i) fun n => h n i)
  have hpos : 0 < Nat.find hex := by
    by_contra! h
    have he := Nat.find_spec hex
    rw [Nat.eq_zero_of_le_zero h] at he
    simp at he
  let q := Nat.find hex - 1
  have he : q + 1 = Nat.find hex := by omega
  have hd (i : Fin m) : (p : W p k)^q ∣ c i := by
    by_contra h
    have hh := Nat.find_min' hex (show ∃ j, ¬ (p : W p k)^q ∣ c j from ⟨i,h⟩)
    omega
  choose b hb using hd
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  refine ⟨q, b, hb, i, ?_⟩
  intro h
  have h' := (WittVector.mem_span_p_iff_coeff_zero_eq_zero (b i)).2 h
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h'
  apply hi
  rw [← he, hb i, hz, pow_succ, ← mul_assoc]
  exact dvd_mul_right _ _

lemma iterAdd {R : Type*} [AddCommGroup R] (f : R →+ R) (n : ℕ) (x y : R) :
    f^[n] (x+y) = f^[n] x + f^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

lemma iterZero {R : Type*} [AddCommGroup R] (f : R →+ R) (n : ℕ) : f^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_zero]

lemma residueSolve [IsAlgClosed k] {m : ℕ} (a : Fin m → k) (ha : ∃ i, a i ≠ 0) (y : k) :
    ∃ x : k, ∑ i, a i * x ^ (p ^ (i : ℕ)) = y := by
  classical
  open Polynomial in
  let P : Polynomial k := ∑ i : Fin m, C (a i) * X ^ (p ^ (i : ℕ))
  open Polynomial in
  obtain ⟨i, hi⟩ := ha
  open Polynomial in
  have hp : 1 < p := Fact.out (p := Nat.Prime p) |>.one_lt
  have hpos : 0 < p ^ (i : ℕ) := pow_pos (by omega) _
  open Polynomial in
  have hc : (P - C y).coeff (p ^ (i : ℕ)) = a i := by
    simp only [P, coeff_sub, coeff_C, hpos.ne', if_false, sub_zero, finsetSum_coeff,
      coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      have hne : p ^ (j : ℕ) ≠ p ^ (i : ℕ) := fun h => hji (Fin.ext ((pow_right_injective₀ (by omega : 0 < p) (by omega : p ≠ 1)) h))
      simp [Ne.symm hne]
    · simp
  open Polynomial in
  have hdeg : (0 : WithBot ℕ) < (P - C y).degree :=
    lt_of_lt_of_le (by exact_mod_cast hpos) (le_degree_of_ne_zero (hc ▸ hi))
  open Polynomial in
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (P - C y) (ne_of_gt hdeg)
  open Polynomial in
  exact ⟨x, by simpa [IsRoot, P, eval_finsetSum, sub_eq_zero] using hx⟩

variable [IsAlgClosed k]
set_option maxHeartbeats 1000000 in
lemma scalarIntegral {m : ℕ} (b : Fin m → W p k) (hb : ∃ i, (b i).coeff 0 ≠ 0) (y : W p k) :
    ∃ x : W p k, ∑ i, b i * (WittVector.frobenius : W p k →+* W p k)^[i.val] x = y := by
  classical
  let φ : W p k →+ W p k := (WittVector.frobenius : W p k →+* W p k).toAddMonoidHom
  let F : W p k →+ W p k :=
    { toFun := fun x => ∑ i : Fin m, b i * φ^[i.val] x
      map_zero' := by simp only [iterZero, mul_zero, Finset.sum_const_zero]
      map_add' := by intro x y; simp only [iterAdd, mul_add, Finset.sum_add_distrib] }
  have hF (x) : F x = ∑ i : Fin m, b i * (WittVector.frobenius : W p k →+* W p k)^[i.val] x := rfl
  let f : (Unit → W p k) →+ (Unit → W p k) :=
    { toFun := fun x _ => F (x ())
      map_zero' := by funext i; change F 0 = 0; exact map_zero F
      map_add' := by intro x y; funext i; change F (x () + y ()) = F (x ()) + F (y ()); exact map_add F _ _ }
  have h (y' : Unit → W p k) : ∃ u v, f u = (p : W p k)^0 • (y' + (p : W p k) • v) := by
    obtain ⟨x, hx⟩ := residueSolve (p := p) (fun i => (b i).coeff 0) hb ((y' ()).coeff 0)
    let w : W p k := WittVector.teichmuller p x
    have hw : (F w - y' ()).coeff 0 = 0 := by
      change WittVector.constantCoeff (F w - y' ()) = 0
      rw [map_sub, hF, map_sum]
      simp only [map_mul, WittVector.constantCoeff_apply, coeffIter, w, WittVector.teichmuller_coeff_zero, hx, sub_self]
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp ((WittVector.mem_span_p_iff_coeff_zero_eq_zero _).2 hw)
    refine ⟨fun _ => w, fun _ => v, ?_⟩
    funext i
    simp only [pow_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    exact sub_eq_iff_eq_add'.mp hv
  obtain ⟨x, hx⟩ := lift_approx f 0 h (fun _ => y)
  refine ⟨x (), ?_⟩
  have hh := congrFun hx ()
  simp only [pow_zero, one_smul] at hh
  exact (hF _).symm.trans (show F (x ()) = y from hh)

lemma scalarBound {m : ℕ} (a : Fin m → K p k) (ha : ∃ i, a i ≠ 0) :
    ∃ q : ℕ, ∀ y : W p k, ∃ x : W p k,
      ∑ i, a i * (sig p k)^[i.val] (emb p k x) = (p : K p k)^q * emb p k y := by
  obtain ⟨D, c, hc⟩ := denomFinite a
  have hnz : ∃ i, c i ≠ 0 := by
    obtain ⟨i, hi⟩ := ha
    refine ⟨i, fun hz => ?_⟩
    have h := hc i
    rw [hz, map_zero] at h
    exact (mul_ne_zero (pow_ne_zero _ pNZ) hi) h
  obtain ⟨q, b, hb, hbn⟩ := normalize c hnz
  refine ⟨q, fun y => ?_⟩
  obtain ⟨x, hx⟩ := scalarIntegral b hbn ((p : W p k)^D * y)
  refine ⟨x, mul_left_cancel₀ (pow_ne_zero D pNZ) ?_⟩
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, hc, hb, map_mul, map_pow, map_natCast, sig_iter_emb, mul_assoc, ← map_mul]
  rw [← Finset.mul_sum, ← map_sum, hx, map_mul, map_pow, map_natCast]
  ring

lemma iterMul (n : ℕ) (a b : K p k) : (sig p k)^[n] (a*b) = (sig p k)^[n] a * (sig p k)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul]

lemma iterInv (n : ℕ) (a : K p k) : (sig p k)^[n] ((sig p k).symm^[n] a) = a :=
   Function.LeftInverse.iterate (RingEquiv.apply_symm_apply (sig p k)) n a

lemma iterate_smul {ι : Type*} (T : (ι → K p k) →+ (ι → K p k))
    (hT : ∀ (a : K p k) (v : ι → K p k), T (a • v) = sig p k a • T v)
    (j : ℕ) (a : K p k) (v : ι → K p k) :
    T^[j] (a • v) = (sig p k)^[j] a • T^[j] v := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', ih, hT]

lemma telescope {M : Type*} [AddCommGroup M] (T : M →+ M) (n : ℕ) (x : M) :
    (AddMonoidHom.id M - T) (∑ j : Fin n, T^[j.val] x) = x - T^[n] x := by
  rw [Fin.sum_univ_eq_sum_range (fun j => T^[j] x) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, map_add, ih, Function.iterate_succ_apply']
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply]
    abel

set_option maxHeartbeats 1500000 in
lemma orbitBound {ι : Type*} [Fintype ι] (T : (ι → K p k) →+ (ι → K p k))
    (hT : ∀ (a : K p k) (v : ι → K p k), T (a • v) = sig p k a • T v)
    (e : ι → K p k) :
    ∃ C : ℕ, ∀ y : W p k, ∃ u : ι → W p k,
      (AddMonoidHom.id (ι → K p k) - T) (fun i => emb p k (u i)) = ((p : K p k)^C * emb p k y) • e := by
  classical
  let m := Fintype.card ι + 1
  let v (i : Fin m) := T^[i.val] e
  have hli : ¬ LinearIndependent (K p k) v := by
    intro h
    have hh := h.fintype_card_le_finrank
    simp [m] at hh
  rw [Fintype.linearIndependent_iff] at hli
  push Not at hli
  obtain ⟨c, hc, hcn⟩ := hli
  let a (i : Fin m) := (sig p k).symm^[i.val] (c i)
  have ha (i : Fin m) : (sig p k)^[i.val] (a i) = c i := iterInv _ _
  let b (j : Fin m) := a j.rev
  have hbn : ∃ i, b i ≠ 0 := by
    obtain ⟨i, hi⟩ := hcn
    refine ⟨i.rev, ?_⟩
    change a i.rev.rev ≠ 0
    rw [Fin.rev_rev]
    intro hz
    apply hi
    rw [← ha i, hz]
    exact iterZero (sig p k).toAddMonoidHom _
  obtain ⟨q, hq⟩ := scalarBound b hbn
  obtain ⟨D, R, hR⟩ := denomFinite (fun z : Fin m × Fin m × ι =>
    (((sig p k)^[z.2.1.val] (a z.1)) • T^[z.2.1.val] e) z.2.2)
  refine ⟨D+q, fun y => ?_⟩
  obtain ⟨x, hx⟩ := hq y
  let t := emb p k x
  let z (i : Fin m) := a i * (sig p k)^[i.rev.val] t
  have hz : ∑ i, z i = (p : K p k)^q * emb p k y := by
    rw [← hx, ← Equiv.sum_comp Fin.revPerm z]
    simp only [Fin.revPerm_apply, z, b, t, Fin.rev_rev]
  let S : ι → K p k := ∑ i : Fin m, ∑ j : Fin i.val, T^[j.val] (z i • e)
  have hs : (AddMonoidHom.id (ι → K p k) - T) S = (∑ i, z i) • e := by
    have hc' : ∑ i : Fin m, T^[i.val] (z i • e) = 0 := by
      calc
        _ = ∑ i : Fin m, (sig p k)^[m-1] t • (c i • v i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [iterate_smul T hT]
          dsimp only [z]
          rw [iterMul, ha, ← Function.iterate_add_apply]
          have hidx : i.val + i.rev.val = m-1 := by
            have := i.isLt
            change i.val + (m - (i.val + 1)) = m - 1
            omega
          rw [hidx, smul_smul, mul_comm]
        _ = 0 := by rw [← Finset.smul_sum, hc, smul_zero]
    unfold S
    rw [map_sum]
    simp_rw [telescope]
    rw [Finset.sum_sub_distrib, hc', sub_zero, Finset.sum_smul]
  let u : ι → W p k := fun l => ∑ i : Fin m, ∑ j : Fin i.val,
    R (i, Fin.castLE (Nat.le_of_lt i.isLt) j, l) *
      (WittVector.frobenius : W p k →+* W p k)^[j.val+i.rev.val] x
  have hemb : (fun l => emb p k (u l)) = (p : K p k)^D • S := by
    funext l
    simp only [u, S, map_sum, map_mul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [← sig_iter_emb, ← hR, iterate_smul T hT]
    dsimp only [z]
    rw [iterMul, ← Function.iterate_add_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Fin.val_castLE]
    ring
  refine ⟨u, ?_⟩
  have hscale : sig p k ((p : K p k)^D) = (p : K p k)^D := by simp
  rw [hemb, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, hT, hscale, ← smul_sub]
  change (p : K p k)^D • ((AddMonoidHom.id (ι → K p k) - T) S) = _
  rw [hs, hz, smul_smul, pow_add, mul_assoc]

noncomputable def incl {ι : Type*} : (ι → W p k) →+ (ι → K p k) where
  toFun x i := emb p k (x i)
  map_zero' := by funext i; exact map_zero (emb p k)
  map_add' x y := by funext i; exact map_add (emb p k) _ _

set_option maxHeartbeats 1000000 in
lemma solveBound {ι : Type*} [Fintype ι] (T : (ι → K p k) →+ (ι → K p k))
    (hT : ∀ (a : K p k) (v : ι → K p k), T (a • v) = sig p k a • T v) :
    ∃ D : ℕ, ∀ y : ι → W p k, ∃ x : ι → W p k,
      incl x - T (incl x) = (p : K p k)^D • incl y := by
  classical
  let e (i : ι) : ι → K p k := Pi.single i 1
  let F := AddMonoidHom.id (ι → K p k) - T
  choose C hC using fun i => orbitBound T hT (e i)
  let D := Finset.univ.sup C
  refine ⟨D, fun y => ?_⟩
  let y' (i : ι) := (p : W p k)^(D-C i) * y i
  choose x hx using fun i => hC i (y' i)
  have hx' (i : ι) : F (incl (x i)) = ((p : K p k)^D * emb p k (y i)) • e i := by
    have hi : C i ≤ D := Finset.le_sup (Finset.mem_univ i)
    change F (fun j => emb p k (x i j)) = _
    rw [hx i]
    dsimp only [y']
    rw [map_mul, map_pow, map_natCast, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
  refine ⟨∑ i, x i, ?_⟩
  change F (incl (∑ i, x i)) = _
  rw [map_sum, map_sum]
  simp_rw [hx']
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · change (p : K p k)^D * emb p k (y j) * (if j = j then 1 else 0) = (p : K p k)^D * emb p k (y j)
    simp
  · intro i hi hij
    simp [Ne.symm hij]
  · simp

abbrev Mat (d : ℕ) (R : Type*) := Matrix (Fin d) (Fin d) R
abbrev Ix (d : ℕ) := Fin d × Fin d

def flat {R : Type*} [AddZeroClass R] (d : ℕ) : Mat d R ≃+ (Ix d → R) where
  toFun X i := X i.1 i.2
  invFun x := Matrix.of fun i j => x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma mapSmul {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (a : R) (X : Mat d R) :
    f.mapMatrix (a • X) = f a • f.mapMatrix X := by
  apply Matrix.ext
  intro i j
  exact f.map_mul _ _

noncomputable def matTwist {d : ℕ} (A : (Mat d (K p k))ˣ) : Mat d (K p k) →+ Mat d (K p k) where
  toFun X := A.val * (sig p k).toRingHom.mapMatrix X * (A⁻¹).val
  map_zero' := by rw [map_zero, mul_zero, zero_mul]
  map_add' X Y := by rw [map_add, mul_add, add_mul]

lemma matTwist_smul {d : ℕ} (A : (Mat d (K p k))ˣ) (s : K p k) (X : Mat d (K p k)) :
    matTwist A (s • X) = sig p k s • matTwist A X := by
  change A.val * (sig p k).toRingHom.mapMatrix (s • X) * (A⁻¹).val = _
  rw [mapSmul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

lemma matTwist_one {d : ℕ} (A : (Mat d (K p k))ˣ) : matTwist A 1 = 1 := by
  change A.val * (sig p k).toRingHom.mapMatrix 1 * (A⁻¹).val = 1
  rw [map_one, mul_one, Units.mul_inv]

lemma congrUnit {d n : ℕ} (hn : 0 < n) (X : Mat d (W p k)) : IsUnit (1 + (p : W p k)^n • X) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  let c : W p k →+* k := WittVector.constantCoeff
  change c (1 + (p : W p k)^n • X).det ≠ 0
  rw [RingHom.map_det, map_add, map_one, mapSmul, map_pow]
  have hc : c (p : W p k) = 0 := WittVector.coeff_p_zero p k
  rw [hc, zero_pow hn.ne', zero_smul, add_zero, Matrix.det_one]
  exact one_ne_zero

lemma matClear {d : ℕ} (A : (Mat d (K p k))ˣ) :
    ∃ B : ℕ, ∃ L : Mat d (W p k) →+ Mat d (W p k),
      ∀ X, (emb p k).mapMatrix (L X) = (p : K p k)^B • matTwist A ((emb p k).mapMatrix X) := by
  obtain ⟨a,u,hu⟩ := denomFinite (flat d A.val)
  obtain ⟨b,v,hv⟩ := denomFinite (flat d (A⁻¹).val)
  let U := (flat d).symm u
  let V := (flat d).symm v
  let φ : W p k →+* W p k := WittVector.frobenius
  let L : Mat d (W p k) →+ Mat d (W p k) :=
    { toFun := fun X => U * φ.mapMatrix X * V
      map_zero' := by rw [map_zero, mul_zero, zero_mul]
      map_add' X Y := by rw [map_add, mul_add, add_mul] }
  let ι := emb p k
  have hU : ι.mapMatrix U = (p : K p k)^a • A.val := by
    ext i j
    exact (hu (i,j)).symm
  have hV : ι.mapMatrix V = (p : K p k)^b • (A⁻¹).val := by
    ext i j
    exact (hv (i,j)).symm
  refine ⟨a+b, L, fun X => ?_⟩
  have he : ι.mapMatrix (φ.mapMatrix X) = (sig p k).toRingHom.mapMatrix (ι.mapMatrix X) := by
    ext i j
    exact (sig_emb (X i j)).symm
  change ι.mapMatrix (U * φ.mapMatrix X * V) = (p : K p k)^(a+b) •
    (A.val * (sig p k).toRingHom.mapMatrix (ι.mapMatrix X) * (A⁻¹).val)
  rw [map_mul, map_mul, hU, hV, he, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]

lemma matBound {d : ℕ} (A : (Mat d (K p k))ˣ) :
    ∃ C : ℕ, ∀ Y : Mat d (W p k), ∃ X : Mat d (W p k),
      (emb p k).mapMatrix X - matTwist A ((emb p k).mapMatrix X) = (p : K p k)^C • (emb p k).mapMatrix Y := by
  let T := (flat d).toAddMonoidHom.comp ((matTwist A).comp (flat d).symm.toAddMonoidHom)
  have hT (a : K p k) (v : Ix d → K p k) : T (a • v) = sig p k a • T v := by
    change flat d (matTwist A (a • (flat d).symm v)) = _
    rw [matTwist_smul]
    rfl
  obtain ⟨C, hC⟩ := solveBound T hT
  refine ⟨C, fun Y => ?_⟩
  obtain ⟨x, hx⟩ := hC (flat d Y)
  refine ⟨(flat d).symm x, ?_⟩
  ext i j
  exact congrFun hx (i,j)

set_option maxHeartbeats 1400000 in
lemma matrixFinish {d n B C : ℕ} (hn : 0 < n) (A : (Mat d (K p k))ˣ)
    (L : Mat d (W p k) →+ Mat d (W p k))
    (hL : ∀ X, (emb p k).mapMatrix (L X) = (p : K p k)^B • matTwist A ((emb p k).mapMatrix X))
    (hC : ∀ Y : Mat d (W p k), ∃ X : Mat d (W p k), (emb p k).mapMatrix X - matTwist A ((emb p k).mapMatrix X) = (p : K p k)^C • (emb p k).mapMatrix Y)
    (H : OMA.S_mo_115501.CongruenceMatrices p k d (n+(B+C+1))) :
    ∃ g : OMA.S_mo_115501.CongruenceMatrices p k d n, OMA.S_mo_115501.TwistedEquation A g.val H.val := by
  classical
  let r := B+C+1
  let N := n+r
  let E := (emb p k).mapMatrix (m := Fin d)
  let F := matTwist A
  have hH (i j : Fin d) : (p : W p k)^N ∣ H.val.val i j - (1 : Mat d (W p k)) i j := H.property i j
  choose P hP using hH
  let Pm : Mat d (W p k) := Matrix.of P
  have HH : H.val.val = 1 + (p : W p k)^N • Pm := by
    apply Matrix.ext
    intro i j
    exact sub_eq_iff_eq_add'.mp (hP i j)
  let fW : Mat d (W p k) →+ Mat d (W p k) :=
    { toFun := fun X => (p : W p k)^B • X - L X * H.val.val
      map_zero' := by rw [smul_zero, map_zero, zero_mul, sub_zero]
      map_add' := by intro X Y; simp only [smul_add, map_add, add_mul]; abel }
  let f : (Ix d → W p k) →+ (Ix d → W p k) :=
    (flat d).toAddMonoidHom.comp (fW.comp (flat d).symm.toAddMonoidHom)
  have hinj : Function.Injective E := by
    intro X Y h
    apply Matrix.ext
    intro i j
    exact IsFractionRing.injective (W p k) (K p k) (congrArg (fun M : Mat d (K p k) => M i j) h)
  have hf (Y : Ix d → W p k) : ∃ u v, f u = (p : W p k)^(B+C) • (Y + (p : W p k) • v) := by
    let Yw := (flat d).symm Y
    obtain ⟨X, hX⟩ := hC Yw
    have hInt : (p : W p k)^B • X - L X = (p : W p k)^(B+C) • Yw := by
      apply hinj
      dsimp only [E]
      rw [map_sub, mapSmul, hL, mapSmul, map_pow, map_natCast, map_pow, map_natCast, ← smul_sub, hX, smul_smul, pow_add]
    let v := -((p : W p k)^n • (L X * Pm))
    refine ⟨flat d X, flat d v, ?_⟩
    have hEq : fW X = (p : W p k)^(B+C) • (Yw + (p : W p k) • v) := by
      change (p : W p k)^B • X - L X * H.val.val = _
      rw [HH, mul_add, mul_one, Matrix.mul_smul, sub_add_eq_sub_sub, hInt]
      simp only [v, smul_add, smul_neg, smul_smul]
      have hn' : (p : W p k)^N = (p : W p k)^(B+C) * ((p : W p k) * (p : W p k)^n) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        dsimp [N, r]
        omega
      rw [hn']
      abel
    have h := congrArg (flat d) hEq
    change flat d (fW X) = _ at h
    have hh : f (flat d X) = flat d (fW X) := by
      change flat d (fW ((flat d).symm (flat d X))) = _
      rw [AddEquiv.symm_apply_apply]
    rw [hh, h]
    rfl
  obtain ⟨x, hx⟩ := lift_approx f (B+C) hf (flat d ((p : W p k)^(B+1) • Pm))
  let X : Mat d (W p k) := (flat d).symm x
  have hxW : fW X = (p : W p k)^(B+r) • Pm := by
    apply (flat d).injective
    change f x = _
    rw [hx]
    funext i
    change (p : W p k)^(B+C) * ((p : W p k)^(B+1) * Pm i.1 i.2) = (p : W p k)^(B+r) * Pm i.1 i.2
    rw [← mul_assoc, ← pow_add, show B+C+(B+1) = B+r by dsimp [r]; omega]
  have hxK : E X - F (E X) * E H.val.val = (p : K p k)^r • E Pm := by
    have e := congrArg E hxW
    change E ((p : W p k)^B • X - L X * H.val.val) = _ at e
    dsimp only [E] at e
    rw [map_sub, map_mul, mapSmul, mapSmul, map_pow, map_natCast, map_pow, map_natCast,
      hL, Matrix.smul_mul, ← smul_sub, pow_add (p : K p k) B r, ← smul_smul] at e
    ext i j
    exact mul_left_cancel₀ (pow_ne_zero B (pNZ (p := p) (k := k))) (congrArg (fun M : Mat d (K p k) => M i j) e)
  let G := (1 : Mat d (W p k)) + (p : W p k)^n • X
  have hG : E G = F (E G) * E H.val.val := by
    apply sub_eq_zero.mp
    have hmap : E G = 1 + (p : K p k)^n • E X := by
      dsimp only [E, G]
      rw [map_add, map_one, mapSmul, map_pow, map_natCast]
    have hmapH : E H.val.val = 1 + (p : K p k)^N • E Pm := by
      rw [HH]
      dsimp only [E]
      rw [map_add, map_one, mapSmul, map_pow, map_natCast]
    have hFs : ∀ V, F ((p : K p k)^n • V) = (p : K p k)^n • F V := by
      intro V
      dsimp [F]
      rw [matTwist_smul, map_pow, map_natCast]
    calc
      _ = (1 - E H.val.val) + (p : K p k)^n • (E X - F (E X) * E H.val.val) := by
        rw [hmap, map_add, hFs, show F 1 = 1 from matTwist_one _, add_mul, one_mul, Matrix.smul_mul, smul_sub]
        abel
      _ = 0 := by
        rw [hxK, hmapH, smul_smul, ← pow_add]
        abel
  obtain ⟨g, hg⟩ := congrUnit hn X
  have hg' : g.val = G := hg
  refine ⟨⟨g, fun i j => ?_⟩, ?_⟩
  · rw [hg']
    refine ⟨X i j, ?_⟩
    change (1 : Mat d (W p k)) i j + (p : W p k)^n * X i j - (1 : Mat d (W p k)) i j = _
    abel
  · let σg := g.val.map ((sig p k).toRingHom.comp (emb p k))
    change E (g⁻¹).val * A.val * σg = E (H.val⁻¹).val * A.val
    have hgEq : E g.val = (A.val * σg * (A⁻¹).val) * E H.val.val := by
      have h : E g.val = F (E g.val) * E H.val.val := by rw [hg']; exact hG
      exact h
    have hgInv : E (g⁻¹).val * E g.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have hHInv : E H.val.val * E (H.val⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    have ee : E g.val * E (H.val⁻¹).val * A.val = A.val * σg := by
      rw [hgEq, mul_assoc (A.val * σg * (A⁻¹).val), hHInv, mul_one, mul_assoc (A.val * σg), Units.inv_mul, mul_one]
    calc
      _ = E (g⁻¹).val * (A.val * σg) := mul_assoc _ _ _
      _ = E (g⁻¹).val * (E g.val * E (H.val⁻¹).val * A.val) := congrArg (fun Z => E (g⁻¹).val * Z) ee.symm
      _ = (E (g⁻¹).val * E g.val) * (E (H.val⁻¹).val * A.val) := by simp only [mul_assoc]
      _ = _ := by rw [hgInv, one_mul]

end OMA.Near

theorem OMA.solution : type_of% @OMA.S_mo_115501.main := by
  intro p hp k hk hc ha hperf d hd A n hn
  obtain ⟨B, L, hL⟩ := OMA.Near.matClear A
  obtain ⟨C, hC⟩ := OMA.Near.matBound A
  refine ⟨n+(B+C+1), by omega, ?_⟩
  intro H
  exact OMA.Near.matrixFinish hn A L hL hC H