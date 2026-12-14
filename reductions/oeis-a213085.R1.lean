import OMAStatements.S_oeis_a213085

/-!
For fixed odd h and ANY degree D, at most h exponents in [u,(u+2)^D]
lack a witness for 2^v*h once u is large. More precisely, prime-part
witnesses suffice outside those exceptions. Thus it would suffice to
descend from a polynomial window, with the degree allowed to depend on h.

The prime-part witness and smoothness argument are adapted from
@marcusbuffett, reductions/OeisA212844.conjecture.R1.lean. Instead of
fixing a window length and colouring by a prime and a residue, we bound
the valuation of the whole exponent difference by its bit length.
This gives a single colour per prime and an explicit exponential window.
-/

namespace OMA.R_oeis_a213085_R1

open OMA.S_oeis_a213085

/-- Recover the odd target from its positive dyadic multiples. -/
def H1 : Prop :=
  ∀ h : ℕ, Odd h →
    (∀ v : ℕ, 0 < v → ∃ n : ℕ, 1 ≤ n ∧ b n = 2^v*h) →
    ∃ n : ℕ, 1 ≤ n ∧ b n = h

/-- Descend from a polynomial interval of later exponents for even targets. -/
def H2 : Prop :=
  ∀ h : ℕ, Odd h → ∃ d : ℕ, ∀ v : ℕ, 0 < v →
    (∀ w : ℕ, v < w → w ≤ (v+2)^d → ∃ n : ℕ, 1 ≤ n ∧ b n = 2^w*h) →
    ∃ n : ℕ, 1 ≤ n ∧ b n = 2^v*h

open Filter

private def e (v : ℕ) := 2^v+2-v

private theorem witness {v h p : ℕ} (hp : p.Prime) (ho : Odd p) (hh : h < p)
    (hr : 2^e v ≡ h [MOD p]) : b (2^v*p) = 2^v*h := by
  have : Fact p.Prime := ⟨hp⟩
  have hv := v.lt_two_pow_self
  have hc : 0 < 2^v := by positivity
  apply Nat.mod_eq_of_modEq _ (Nat.mul_lt_mul_of_pos_left hh hc)
  apply (Nat.modEq_and_modEq_iff_modEq_mul (ho.coprime_two_left.pow_left v)).mp
  constructor
  · have := Nat.le_mul_of_pos_right (2^v) hp.pos
    exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  · have hf : 2^(2^v*p+2) ≡ 2^(2^v+2) [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      push_cast
      rw [pow_add, pow_add, Nat.mul_comm (2^v) p, pow_mul, ZMod.pow_card]
    apply hf.trans
    rw [show 2^v+2 = v+e v by unfold e; omega, pow_add]
    exact hr.mul_left _

private theorem bits {p n m : ℕ} (hp : p.Prime) (hn : 0 < n) (hl : n < 2^m) :
    padicValNat p n < m := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra! h
  have hd := (padicValNat_dvd_iff_le hn.ne').mpr h
  exact hl.not_ge ((Nat.pow_le_pow_left hp.two_le m).trans (Nat.le_of_dvd hn hd))

private theorem separate {p v w E : ℕ} (hp : p.Prime) (ho : Odd p)
    (hv : 2 ≤ v) (hw : v < w) (hc : 2^e v ≡ 2^e w [MOD p^E]) :
    E < p+w+2 := by
  have : Fact p.Prime := ⟨hp⟩
  have step (i : ℕ) (hi : 2 ≤ i) : e i < e (i+1) := by
    unfold e
    rw [pow_succ]
    have := i.lt_two_pow_self
    omega
  have hlt : e v < e w := by
    clear hc
    induction w, hw using Nat.le_induction with
    | base => exact step v hv
    | succ i hi ih => exact ih.trans (step i (by omega))
  let t := e w - e v
  have ht : 0 < t := Nat.sub_pos_of_lt hlt
  let A := 2^(p-1)
  have hA : 1 < A := Nat.one_lt_pow (by have := hp.one_lt; omega) (by decide)
  have hcop := ho.coprime_two_right
  have hpA : ¬ p ∣ A := hp.coprime_iff_not_dvd.mp (hcop.pow_right _)
  have hf : p ∣ A-1 := by
    apply Nat.ModEq.dvd'
    simpa [A,Nat.totient_prime hp] using (Nat.ModEq.pow_totient hcop.symm).symm
  have he : 2^t ≡ 1 [MOD p^E] := by
    apply Nat.ModEq.cancel_left_of_coprime ((hcop.pow_left E).pow_right (e v))
    rw [mul_one, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact hc.symm
  have hd : p^E ∣ A^t-1 := by
    have hz : A^t ≡ 1 [MOD p^E] := by
      simpa only [A,← pow_mul, Nat.mul_comm t (p-1),one_pow] using he.pow (p-1)
    exact hz.symm.dvd'
  have ha := Nat.one_lt_pow ht.ne' hA
  have hE := (padicValNat_dvd_iff_le (by omega : A^t-1 ≠ 0)).mp hd
  have heq := padicValNat.pow_sub_pow ho hA hf hpA ht.ne'
  simp only [one_pow] at heq
  have h₁ := bits (m := p) hp (show 0 < A-1 by omega)
    (lt_of_lt_of_le (Nat.sub_lt (by omega) (by decide)) (Nat.pow_le_pow_right (by decide) (Nat.sub_le p 1)))
  have h₂ := bits (m := w+2) hp ht (by
    rw [pow_add]; dsimp [t,e]; have := w.lt_two_pow_self; omega)
  omega

private theorem colour {h v E : ℕ} (ho : Odd h)
    (hcut : h.factorial^E+h < 2^e v)
    (hmiss : ¬ ∃ p : ℕ, p.Prime ∧ Odd p ∧ h < p ∧ b (2^v*p) = 2^v*h) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≤ h ∧ 2^e v ≡ h [MOD p^E] := by
  let N := 2^e v-h
  have hhY : h ≤ 2^e v := by omega
  have hTpos : e v ≠ 0 := by unfold e; have := v.lt_two_pow_self; omega
  have hYN : N+h = 2^e v := Nat.sub_add_cancel hhY
  have hNo : Odd N := by
    obtain ⟨i,hi⟩ := (even_two.pow_of_ne_zero hTpos : Even (2^e v : ℕ))
    obtain ⟨j,hj⟩ := ho
    exact ⟨i-j-1,by omega⟩
  have hfac (p : ℕ) (hp : p.Prime) (hpd : p ∣ N) : p ≤ h := by
    by_contra! hl
    have hop := hNo.of_dvd_nat hpd
    have hr := ((Nat.modEq_iff_dvd' hhY).mpr hpd).symm
    exact hmiss ⟨p,hp,hop,hl,witness hp hop hl hr⟩
  by_contra! hn
  have hN : N ∣ h.factorial^E := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
    intro p k hp hpk
    by_cases hk : k = 0
    · simp [hk]
    have hpd := (dvd_pow_self p hk).trans hpk
    have hle := hfac p hp hpd
    have hnp : ¬p^E ∣ N := by
      intro hpow
      exact hn p hp (hNo.of_dvd_nat hpd) hle ((Nat.modEq_iff_dvd' hhY).mpr hpow).symm
    have hkE : k ≤ E := by
      by_contra! hl
      exact hnp ((pow_dvd_pow p hl.le).trans hpk)
    exact (pow_dvd_pow p hkE).trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hle) E)
  exact (Nat.le_of_dvd (pow_pos h.factorial_pos E) hN).not_gt (by omega)

/-- Explicit window. The upper endpoint W can be exponential in u. -/
theorem window (h u W : ℕ) (ho : Odd h) (hu : 2 ≤ u)
    (hw : h.factorial*(h+W+2)+h+u+1 ≤ 2^u)
    (S : Finset ℕ) (hS : ∀ v ∈ S, u ≤ v ∧ v ≤ W ∧
      ¬ ∃ p : ℕ, p.Prime ∧ Odd p ∧ h < p ∧ b (2^v*p) = 2^v*h) :
    S.card ≤ h := by
  classical
  let E := h+W+2
  have chooseP (v : ℕ) (hv : v ∈ S) :
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≤ h ∧ 2^e v ≡ h [MOD p^E] := by
    obtain ⟨hlo,_,hm⟩ := hS v hv
    apply colour ho _ hm
    have h₁ : h.factorial^E ≤ 2^(h.factorial*E) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left h.factorial.lt_two_pow_self.le _
    have h₂ : h.factorial*E + h + 1 ≤ e v := by
      have hmono (k : ℕ) : 2^u + k ≤ 2^(u+k) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc u, pow_succ]
          have : 1 ≤ 2^(u+k) := Nat.one_le_two_pow
          omega
      have := hmono (v-u)
      rw [Nat.add_sub_of_le hlo] at this
      dsimp [E,e]
      omega
    have h₃ := Nat.pow_le_pow_right (n := 2) (by decide) h₂
    rw [Nat.add_assoc, pow_add] at h₃
    have h₄ := (h+1).lt_two_pow_self
    have := Nat.mul_le_mul_left (2^(h.factorial*E)) h₄.le
    have : 1 ≤ 2^(h.factorial*E) := Nat.one_le_two_pow
    nlinarith
  let P (v : ℕ) := if hv : v ∈ S then (chooseP v hv).choose else 0
  have spec (v : ℕ) (hv : v ∈ S) : (P v).Prime ∧ Odd (P v) ∧ P v ≤ h ∧
      2^e v ≡ h [MOD P v ^ E] := by simpa [P,hv] using (chooseP v hv).choose_spec
  have sep (v w : ℕ) (hv : v ∈ S) (hw' : w ∈ S) (hvw : v < w) (he : P v = P w) : False := by
    obtain ⟨hp,hodd,hp',hc⟩ := spec v hv
    have hc' := (spec w hw').2.2.2
    rw [← he] at hc'
    have := (hS v hv).1
    have := separate hp hodd (by omega) hvw (hc.trans hc'.symm)
    have := (hS w hw').2.1
    unfold E at *
    omega
  have hinj : Set.InjOn P S := by
    intro v hv w hw' he
    rcases lt_trichotomy v w with hlt | heq | hgt
    · exact (sep v w hv hw' hlt he).elim
    · exact heq
    · exact (sep w v hw' hv hgt he.symm).elim
  have hin : ∀ v ∈ S, P v ∈ Finset.Icc 1 h := fun v hv =>
    Finset.mem_Icc.mpr ⟨(spec v hv).1.pos,(spec v hv).2.2.1⟩
  simpa using Finset.card_le_card_of_injOn P hin hinj

/-- A fixed power of the starting exponent fits inside the explicit window. -/
theorem polynomial_window (h D : ℕ) (ho : Odd h) (hd : 1 ≤ D) :
    ∃ B, ∀ u ≥ B, ∀ S : Finset ℕ, (∀ v ∈ S, u ≤ v ∧ v ≤ (u+2)^D ∧
      ¬ ∃ p : ℕ, p.Prime ∧ Odd p ∧ h < p ∧ b (2^v*p) = 2^v*h) →
      S.card ≤ h := by
  let C := h.factorial*(h+3)+h+2
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt D (by norm_num : (1:ℝ) < 2)).const_mul
    (4*(C:ℝ))
  rw [mul_zero] at ht
  obtain ⟨B,hB⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨B+2,fun u hu => window h u _ ho (by omega) ?_⟩
  have hlim := hB (u+2) (by omega)
  change 4*(C:ℝ) * ((↑(u+2 : ℕ) : ℝ)^D / 2^(u+2)) < 1 at hlim
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hlim
  have hn : 4*C*(u+2)^D < 2^(u+2) := by exact_mod_cast hlim
  rw [pow_add] at hn
  have hle : u+2 ≤ (u+2)^D := by simpa using Nat.pow_le_pow_right (show 0 < u+2 by omega) hd
  dsimp [C] at hn
  nlinarith [Nat.mul_le_mul_left (h.factorial*(h+2)+h) (show 1 ≤ (u+2)^D by omega)]

theorem even_targets (descent : H2) (h : ℕ) (ho : Odd h) (v : ℕ) (hv0 : 0 < v) :
    ∃ n : ℕ, 1 ≤ n ∧ b n = 2^v*h := by
  classical
  obtain ⟨d,hd⟩ := descent h ho
  let Miss := fun j : ℕ => 0 < j ∧ ¬ ∃ n : ℕ, 1 ≤ n ∧ b n = 2^j*h
  by_contra hv
  have move (x : {j // Miss j}) :
      ∃ y : {j // Miss j}, x.val < y.val ∧ y.val ≤ (x.val+2)^d := by
    by_contra hx
    apply x.property.2
    apply hd _ x.property.1
    intro w hw hw'
    by_contra hm
    exact hx ⟨⟨w,x.property.1.trans hw,hm⟩,hw,hw'⟩
  let f (x : {j // Miss j}) := (move x).choose
  let seq (i : ℕ) := (f^[i] ⟨v,hv0,hv⟩).val
  have step (i : ℕ) : seq i < seq (i+1) ∧ seq (i+1) ≤ (seq i+2)^d := by
    unfold seq
    rw [Function.iterate_succ_apply']
    exact (move _).choose_spec
  have mono : StrictMono seq := strictMono_nat_of_lt_succ fun i => (step i).1
  obtain ⟨B,hB⟩ := polynomial_window h ((d+2)^h) ho (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  let u := seq B
  have bound (i : ℕ) : seq (B+i)+2 ≤ (u+2)^((d+2)^i) := by
    induction i with
    | zero => simp [u]
    | succ i ih =>
      rw [← Nat.add_assoc, pow_succ (d+2), pow_mul]
      apply le_trans _ (Nat.pow_le_pow_left ih _)
      have := (step (B+i)).2
      rw [pow_add]
      have hpos : 1 ≤ (seq (B+i)+2)^d := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith [Nat.mul_le_mul_left ((seq (B+i)+2)^d)
        (show 4 ≤ (seq (B+i)+2)^2 by nlinarith)]
  let S := (Finset.range (h+1)).image (fun i => seq (B+i))
  have hs : S.card ≤ h := by
    apply hB u (mono.id_le B)
    intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    refine ⟨mono.monotone (Nat.le_add_right ..), ?_, ?_⟩
    · exact (mono.monotone (Nat.add_le_add_left hi' B)).trans
        ((Nat.le_add_right ..).trans (bound h))
    · rintro ⟨p,hp,_,_,he⟩
      exact (f^[B+i] ⟨v,hv0,hv⟩).property.2 ⟨_,Nat.mul_pos (by positivity) hp.pos,he⟩
  have hinj : Function.Injective (fun i => seq (B+i)) :=
    fun _ _ he => Nat.add_left_cancel (mono.injective he)
  simp [S,Finset.card_image_of_injective _ hinj] at hs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a213085.main := by
  intro oddStep descent k
  by_cases hk : k = 0
  · subst k; exact ⟨1,by decide,by decide⟩
  obtain ⟨v,h,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk
  by_cases hv : v = 0
  · subst v
    simpa using oddStep h ho (even_targets descent h ho)
  exact even_targets descent h ho v (Nat.pos_of_ne_zero hv)

end OMA.R_oeis_a213085_R1
