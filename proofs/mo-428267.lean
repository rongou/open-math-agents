import OMAStatements.S_mo_428267
/- References:
Ahmet Arikan, Is Baumslag’s one-relator group countably dominated? (2022), https://mathoverflow.net/questions/428267
Gilbert Baumslag, A non-cyclic one-relator group all of whose finite quotients are cyclic (1969), https://doi.org/10.1017/S1446788700007783
-/

-- Problem: Is Baumslag's one-relator group $\langle a,b: a = [a,a^b]\rangle$ countably dominated?
-- Upstream: formal-conjectures statements/mo-428267.lean:0 (declaration OMA.S_mo_428267.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace BaumslagDomination
open OMA.S_mo_428267

abbrev Point := ℚ × ℤ

abbrev Residue := {x : ℚ // 0 ≤ x ∧ x < 1}

def translate : Equiv.Perm Point where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by simp
  right_inv p := by simp

def contract : Equiv.Perm Point where
  toFun p := (p.1 / 2, p.2 + 1)
  invFun p := (p.1 * 2, p.2 - 1)
  left_inv p := by simp
  right_inv p := by simp

def translateCoords : Point ≃ (Residue × ℤ) × ℤ where
  toFun p := ((⟨Int.fract p.1, Int.fract_nonneg _, Int.fract_lt_one _⟩, p.2), ⌊p.1⌋)
  invFun q := ((q.1.1 : ℚ) + (q.2 : ℚ), q.1.2)
  left_inv p := by
    apply Prod.ext
    · change p.1 - (⌊p.1⌋ : ℚ) + (⌊p.1⌋ : ℚ) = p.1
      exact sub_add_cancel _ _
    · rfl
  right_inv := by
    rintro ⟨⟨⟨r, hr₀, hr₁⟩, j⟩, k⟩
    have hf : ⌊r⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using And.intro hr₀ hr₁)
    simp [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hr₀, hr₁⟩,
      Int.floor_add_intCast, hf]

def contractCoords : Point ≃ ℚ × ℤ where
  toFun p := (p.1 * 2 ^ p.2, p.2)
  invFun q := (q.1 / 2 ^ q.2, q.2)
  left_inv p := by
    have h : (2 : ℚ) ^ p.2 ≠ 0 := zpow_ne_zero _ (by norm_num)
    simp [h]
  right_inv p := by
    have h : (2 : ℚ) ^ p.2 ≠ 0 := zpow_ne_zero _ (by norm_num)
    simp [h]

lemma translate_step (p : Point) :
    translateCoords (translate p) = ((translateCoords p).1, (translateCoords p).2 + 1) := by
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      change Int.fract (p.1 + 1) = Int.fract p.1
      simpa only [Int.cast_one] using Int.fract_add_intCast p.1 1
    · rfl
  · change ⌊p.1 + 1⌋ = ⌊p.1⌋ + 1
    simpa only [Int.cast_one] using Int.floor_add_intCast p.1 1

lemma contract_step (p : Point) :
    contractCoords (contract p) = ((contractCoords p).1, (contractCoords p).2 + 1) := by
  change (p.1 / 2 * (2 : ℚ) ^ (p.2 + 1), p.2 + 1) = (p.1 * 2 ^ p.2, p.2 + 1)
  rw [zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
  congr 1
  ring

lemma contract_conjugates :
    contract⁻¹ * translate * contract = translate * translate := by
  apply Equiv.ext
  intro p
  change ((p.1 / 2 + 1) * 2, p.2 + 1 - 1) = (p.1 + 1 + 1, p.2)
  exact Prod.ext (by ring) (by omega)

def stablePerm (e : ℚ ≃ Residue × ℤ) : Equiv.Perm Point :=
  contractCoords.trans ((e.prodCongr (Equiv.refl ℤ)).trans translateCoords.symm)

lemma stable_conjugates (e : ℚ ≃ Residue × ℤ) :
    (stablePerm e)⁻¹ * translate * stablePerm e = contract := by
  apply Equiv.ext
  intro p
  apply (stablePerm e).injective
  change stablePerm e ((stablePerm e).symm (translate (stablePerm e p))) =
    stablePerm e (contract p)
  rw [Equiv.apply_symm_apply]
  apply translateCoords.injective
  rw [translate_step]
  simp [stablePerm, contract_step]

def zeroResidue : Residue := ⟨0, by norm_num⟩

def slot (f : ℕ → Bool) (n : ℕ) : ℕ :=
  2 * n + 2 + if f n then 1 else 0

def destination (f : ℕ → Bool) : ℕ → Residue × ℤ
  | 0 => (zeroResidue, 0)
  | n+1 => (zeroResidue, (slot f n : ℤ))

lemma slot_bounds (f : ℕ → Bool) (n : ℕ) :
    2 * n + 2 ≤ slot f n ∧ slot f n ≤ 2 * n + 3 := by
  unfold slot
  split <;> omega

lemma destination_injective (f : ℕ → Bool) : Function.Injective (destination f) := by
  intro n m h
  have he := congrArg Prod.snd h
  cases n with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      change (0 : ℤ) = (slot f m : ℤ) at he
      have hm := (slot_bounds f m).1
      omega
  | succ n =>
    cases m with
    | zero =>
      change (slot f n : ℤ) = 0 at he
      have hn := (slot_bounds f n).1
      omega
    | succ m =>
      change (slot f n : ℤ) = (slot f m : ℤ) at he
      have hn := slot_bounds f n
      have hm := slot_bounds f m
      congr 1
      omega

lemma extend_matching {L R : Type} [Countable L] [Countable R]
    (s : ℕ → L) (t : ℕ → R) (hs : Function.Injective s) (ht : Function.Injective t)
    [Infinite {x : L // x ∉ Set.range s}] [Infinite {x : R // x ∉ Set.range t}] :
    ∃ e : L ≃ R, ∀ n, e (s n) = t n := by
  classical
  obtain ⟨ec⟩ : Nonempty ({x : L // x ∉ Set.range s} ≃ {x : R // x ∉ Set.range t}) :=
    nonempty_equiv_of_countable
  let es := Equiv.ofInjective s hs
  let et := Equiv.ofInjective t ht
  let ls := Equiv.sumCompl (fun x => x ∈ Set.range s)
  let rt := Equiv.sumCompl (fun x => x ∈ Set.range t)
  refine ⟨ls.symm.trans (((es.symm.trans et).sumCongr ec).trans rt), ?_⟩
  intro n
  have h : ls.symm (s n) = Sum.inl (es n) := by
    apply ls.injective
    simp [ls, es, Equiv.sumCompl_apply_inl]
  change rt (((es.symm.trans et).sumCongr ec) (ls.symm (s n))) = t n
  rw [h]
  simp [rt, et, Equiv.sumCompl_apply_inl]

lemma matching (f : ℕ → Bool) :
    ∃ e : ℚ ≃ Residue × ℤ, ∀ n : ℕ, e (n : ℚ) = destination f n := by
  let s : ℕ → ℚ := fun n => n
  haveI : Infinite {x : ℚ // x ∉ Set.range s} := by
    let g : ℕ → {x : ℚ // x ∉ Set.range s} := fun n =>
      ⟨-(n : ℚ) - 1, by
        rintro ⟨k, hk⟩
        change (k : ℚ) = -(n : ℚ) - 1 at hk
        have hn : (0 : ℚ) ≤ n := by positivity
        have hk₀ : (0 : ℚ) ≤ k := by positivity
        linarith⟩
    apply Infinite.of_injective g
    intro n m h
    have h' : -(n : ℚ) - 1 = -(m : ℚ) - 1 := congrArg Subtype.val h
    exact Nat.cast_injective (show (n : ℚ) = m by linarith)
  haveI : Infinite {x : Residue × ℤ // x ∉ Set.range (destination f)} := by
    let g : ℕ → {x : Residue × ℤ // x ∉ Set.range (destination f)} := fun n =>
      ⟨(zeroResidue, -(n : ℤ) - 1), by
        rintro ⟨k, hk⟩
        have h := congrArg Prod.snd hk
        cases k <;> simp only [destination] at h <;> omega⟩
    apply Infinite.of_injective g
    intro n m h
    have h' : -(n : ℤ) - 1 = -(m : ℤ) - 1 :=
      congrArg (fun x : {x : Residue × ℤ // x ∉ Set.range (destination f)} => x.val.2) h
    omega
  exact extend_matching s (destination f) Nat.cast_injective (destination_injective f)

lemma stable_on_nat (f : ℕ → Bool) (e : ℚ ≃ Residue × ℤ)
    (he : ∀ n : ℕ, e (n : ℚ) = destination f n) (n : ℕ) :
    stablePerm e ((n : ℚ), 0) = (0, (destination f n).2) := by
  have h : (n : ℚ) * 2 ^ (0 : ℤ) = (n : ℚ) := by simp
  change translateCoords.symm (e ((n : ℚ) * 2 ^ (0 : ℤ)), 0) =
    (0, (destination f n).2)
  rw [h, he]
  cases n <;> simp [translateCoords, destination, zeroResidue]

abbrev aG : G := PresentedGroup.of 0
abbrev bG : G := PresentedGroup.of 1
abbrev cG : G := bG⁻¹ * aG * bG

def representation (e : ℚ ≃ Residue × ℤ) : G →* Equiv.Perm Point :=
  PresentedGroup.toGroup (f := ![translate, stablePerm e]) (by
    intro r hr
    simp only [Set.mem_singleton_iff] at hr
    subst r
    simp only [rel, map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [stable_conjugates]
    calc
      _ = translate⁻¹ * (translate⁻¹ * (contract⁻¹ * translate * contract)) := by group
      _ = 1 := by rw [contract_conjugates]; group)

lemma representation_a (e : ℚ ≃ Residue × ℤ) : representation e aG = translate := by
  simp [representation, PresentedGroup.toGroup.of]

lemma representation_b (e : ℚ ≃ Residue × ℤ) : representation e bG = stablePerm e := by
  simp [representation, PresentedGroup.toGroup.of]

def base : Point := (0, 0)

lemma translate_pow (n : ℕ) : (translate ^ n) base = ((n : ℚ), 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [translate, Nat.cast_succ]

lemma contract_pow (n : ℕ) : (contract ^ n) base = (0, (n : ℤ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [contract, Nat.cast_succ]

def word (n k : ℕ) : G := (cG ^ k)⁻¹ * bG * aG ^ (n + 1)

lemma word_fixes (f : ℕ → Bool) (e : ℚ ≃ Residue × ℤ)
    (he : ∀ n : ℕ, e (n : ℚ) = destination f n) (n : ℕ) :
    representation e (word n (slot f n)) base = base := by
  simp only [word, map_mul, map_inv, map_pow, representation_a, representation_b,
    stable_conjugates, Equiv.Perm.mul_apply, translate_pow]
  rw [stable_on_nat f e he (n + 1)]
  change ((contract ^ slot f n)⁻¹) (0, (slot f n : ℤ)) = base
  rw [← contract_pow (slot f n)]
  exact (contract ^ slot f n).symm_apply_apply base

lemma proper_omits_c {H : Subgroup G} (hH : H ≠ ⊤) (hb : bG ∈ H) : cG ∉ H := by
  intro hc
  have ha : aG ∈ H := by
    have h : bG * cG * bG⁻¹ = aG := by
      change bG * (bG⁻¹ * aG * bG) * bG⁻¹ = aG
      group
    rw [← h]
    exact H.mul_mem (H.mul_mem hb hc) (H.inv_mem hb)
  apply hH
  apply top_unique
  rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ha
  · exact hb

lemma word_difference (n k : ℕ) : word n k * (word n (k+1))⁻¹ = cG := by
  simp only [word, pow_succ]
  group <;> simp [cG]

def fixes (e : ℚ ≃ Residue × ℤ) : Subgroup G :=
  (MulAction.stabilizer (Equiv.Perm Point) base).comap (representation e)

end BaumslagDomination

open OMA.S_mo_428267 BaumslagDomination in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428267.main) := by
  classical
  rintro ⟨X, hX, hcover⟩
  let f : ℕ → Bool := fun n => decide (word n (2*n+2) ∈ X n)
  obtain ⟨e, he⟩ := matching f
  have hne : fixes e ≠ ⊤ := by
    intro ht
    have ha : aG ∈ fixes e := by rw [ht]; trivial
    change representation e aG base = base at ha
    rw [representation_a] at ha
    have h := congrArg Prod.fst ha
    change (0 : ℚ) + 1 = 0 at h
    norm_num at h
  obtain ⟨n, hn⟩ := hcover (fixes e) hne
  have hb : bG ∈ X n := hn (show bG ∈ fixes e from by
    change representation e bG base = base
    rw [representation_b]
    simpa [base, destination] using stable_on_nat f e he 0)
  have hc := proper_omits_c (hX n) hb
  have hw : word n (slot f n) ∈ X n := hn (word_fixes f e he n)
  by_cases hm : word n (2*n+2) ∈ X n
  · have hslot : slot f n = (2*n+2) + 1 := by simp [slot, f, hm]
    rw [hslot] at hw
    have hprod := (X n).mul_mem hm ((X n).inv_mem hw)
    rw [word_difference] at hprod
    exact hc hprod
  · have hslot : slot f n = 2*n+2 := by simp [slot, f, hm]
    rw [hslot] at hw
    exact hm hw
