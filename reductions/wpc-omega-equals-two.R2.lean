import OMAStatements.S_wpc_omega_equals_two

/-!
# Reduction of the matrix multiplication exponent conjecture to prime fields

Credit: @bigdegenenergy

We decompose `∀ (F : Type*) [Field F], omega F = 2` into three independent hypotheses:

* `H1`: The universal quadratic lower bound `2 ≤ omega K` for every small field `K : Type`
  (Bürgisser–Clausen–Shokrollahi, Chapter 15). Because `Real.sInf_empty : sInf ∅ = 0`,
  `2 ≤ omega K` simultaneously witnesses nonemptiness of `{τ | Admissible K τ}` (via an explicit
  cubic straight-line program) and the lower bound `∀ τ, Admissible K τ → 2 ≤ τ` (via an `Ω(n^2)`
  gate count from distinct degree-2 output polynomials).
* `H2`: The open characteristic-zero prime-field upper bound `omega ℚ ≤ 2`.
* `H3`: The open positive-characteristic prime-field upper bound `omega (ZMod p) ≤ 2` for every
  prime `p`.

To combine `H1`, `H2`, and `H3` for an arbitrary field `F : Type*` in any universe:
1. Pushing straight-line programs forward along `MvPolynomial.map φ` shows that any field
   homomorphism `φ : K →+* F` yields `Admissible K τ → Admissible F τ`.
2. Conversely, any sequence of witnessing straight-line programs for `Admissible F τ` uses only
   countably many scalar constants in `F`; descending to the subfield they generate and shrinking
   that countable subfield to `Type` via `Shrink` produces a small field `K : Type` satisfying
   `Admissible K τ`, transferring the universal lower bound `2 ≤ τ` from `H1` to every universe.
3. Classifying `ringChar F` into `0` (`Rat.castHom F : ℚ →+* F`) or a prime `p`
   (`ZMod.castHom dvd_rfl F : ZMod p →+* F`) transfers the upper bound from `H2` or `H3` and
   concludes `omega F = 2` by `le_antisymm`.
-/

namespace OMA.R_wpc_omega_equals_two_R2

lemma available_map {K : Type*} [Field K] {F : Type*} [Field F] {n : ℕ}
    (φ : K →+* F) {prior : List (OMA.S_wpc_omega_equals_two.Wire K n)}
    {p : OMA.S_wpc_omega_equals_two.Wire K n}
    (h : OMA.S_wpc_omega_equals_two.Available prior p) :
    OMA.S_wpc_omega_equals_two.Available (prior.map (MvPolynomial.map φ))
      (MvPolynomial.map φ p) := by
  rcases h with hmem | ⟨c, rfl⟩ | ⟨e, rfl⟩
  · exact Or.inl (List.mem_map.mpr ⟨p, hmem, rfl⟩)
  · exact Or.inr (Or.inl ⟨φ c, by simp⟩)
  · exact Or.inr (Or.inr ⟨e, by simp⟩)

lemma validProgram_map {K : Type*} [Field K] {F : Type*} [Field F] {n : ℕ}
    (φ : K →+* F) :
    ∀ {program : List (OMA.S_wpc_omega_equals_two.Wire K n)},
      OMA.S_wpc_omega_equals_two.ValidProgram program →
      OMA.S_wpc_omega_equals_two.ValidProgram (program.map (MvPolynomial.map φ))
  | [], _ => trivial
  | _ :: _, ⟨hprior, x, y, hx, hy, hop⟩ => by
      refine ⟨validProgram_map φ hprior, MvPolynomial.map φ x, MvPolynomial.map φ y,
        available_map φ hx, available_map φ hy, ?_⟩
      rcases hop with rfl | rfl | rfl
      · exact Or.inl (map_add (MvPolynomial.map φ) x y)
      · exact Or.inr (Or.inl (map_sub (MvPolynomial.map φ) x y))
      · exact Or.inr (Or.inr (map_mul (MvPolynomial.map φ) x y))

lemma multiplies_map {K : Type*} [Field K] {F : Type*} [Field F] {n : ℕ}
    (φ : K →+* F) {program : List (OMA.S_wpc_omega_equals_two.Wire K n)}
    (h : OMA.S_wpc_omega_equals_two.Multiplies program) :
    OMA.S_wpc_omega_equals_two.Multiplies (program.map (MvPolynomial.map φ)) := by
  refine ⟨validProgram_map φ h.1, fun i k => ?_⟩
  have hav := available_map φ (h.2 i k)
  simpa [map_sum, map_mul] using hav

lemma admissible_of_ringHom {K : Type*} [Field K] {F : Type*} [Field F]
    (φ : K →+* F) {τ : ℝ}
    (h : OMA.S_wpc_omega_equals_two.Admissible K τ) :
    OMA.S_wpc_omega_equals_two.Admissible F τ := by
  rcases h with ⟨c, hc, hprog⟩
  refine ⟨c, hc, fun n hn => ?_⟩
  rcases hprog n hn with ⟨program, hmul, hlen⟩
  exact ⟨program.map (MvPolynomial.map φ), multiplies_map φ hmul, by simpa using hlen⟩

lemma countable_subfield_closure {F : Type*} [Field F] {s : Set F} (hs : s.Countable) :
    Countable (Subfield.closure s) := by
  have : Countable s := hs.to_subtype
  have hcoeff_inj :
      Function.Injective (fun p : MvPolynomial s ℤ => AddMonoidAlgebra.coeff p) := by
    intro p q h
    exact MvPolynomial.ext_iff.mpr fun m => congr_arg (fun f : (s →₀ ℕ) →₀ ℤ => f m) h
  have : Countable (MvPolynomial s ℤ) := hcoeff_inj.countable
  have hrange : (Set.range (MvPolynomial.aeval (R := ℤ) ((↑) : s → F))).Countable :=
    Set.countable_range _
  have hadj : Countable (Algebra.adjoin ℤ s) := by
    rw [Algebra.adjoin_eq_range]
    exact hrange.to_subtype
  have : Countable (Subring.closure s) :=
    Countable.of_equiv (Algebra.adjoin ℤ s) (Subring.closureEquivAdjoinInt s).toEquiv.symm
  let divMap : Subring.closure s × Subring.closure s → F := fun p => (p.1 : F) / (p.2 : F)
  have hsub : (Subfield.closure s : Set F) ⊆ Set.range divMap := by
    intro x hx
    rcases Subfield.mem_closure_iff.mp hx with ⟨y, hy, z, hz, rfl⟩
    exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
  exact ((Set.countable_range divMap).mono hsub).to_subtype

lemma available_scalars {F : Type*} [Field F] {n : ℕ}
    {prior : List (OMA.S_wpc_omega_equals_two.Wire F n)}
    {z : OMA.S_wpc_omega_equals_two.Wire F n}
    (hz : OMA.S_wpc_omega_equals_two.Available prior z) :
    ∃ T : Set F, T.Finite ∧ ∀ (E : Subfield F), T ⊆ (E : Set F) →
      ∀ {prior' : List (OMA.S_wpc_omega_equals_two.Wire E n)},
        prior'.map (MvPolynomial.map E.subtype) = prior →
        ∃ z' : OMA.S_wpc_omega_equals_two.Wire E n,
          MvPolynomial.map E.subtype z' = z ∧
          OMA.S_wpc_omega_equals_two.Available prior' z' := by
  rcases hz with hmem | ⟨c, rfl⟩ | ⟨e, rfl⟩
  · refine ⟨∅, Set.finite_empty, fun E _ prior' hmap => ?_⟩
    rw [← hmap, List.mem_map] at hmem
    rcases hmem with ⟨z', hz', rfl⟩
    exact ⟨z', rfl, Or.inl hz'⟩
  · refine ⟨{c}, Set.finite_singleton c, fun E hT prior' _ => ?_⟩
    have hc : c ∈ E := hT (Set.mem_singleton c)
    exact ⟨MvPolynomial.C ⟨c, hc⟩, by simp, Or.inr (Or.inl ⟨⟨c, hc⟩, rfl⟩)⟩
  · refine ⟨∅, Set.finite_empty, fun E _ prior' _ => ?_⟩
    exact ⟨MvPolynomial.X e, by simp, Or.inr (Or.inr ⟨e, rfl⟩)⟩

lemma validProgram_scalars {F : Type*} [Field F] {n : ℕ} :
    ∀ {prog : List (OMA.S_wpc_omega_equals_two.Wire F n)},
      OMA.S_wpc_omega_equals_two.ValidProgram prog →
      ∃ S : Set F, S.Finite ∧ ∀ (E : Subfield F), S ⊆ (E : Set F) →
        ∃ prog' : List (OMA.S_wpc_omega_equals_two.Wire E n),
          prog'.map (MvPolynomial.map E.subtype) = prog ∧
          OMA.S_wpc_omega_equals_two.ValidProgram prog'
  | [], _ =>
      ⟨∅, Set.finite_empty, fun _ _ => ⟨[], rfl, trivial⟩⟩
  | _ :: _, ⟨hprior, x, y, hx, hy, hop⟩ => by
      rcases validProgram_scalars hprior with ⟨S₀, hS₀, liftPrior⟩
      rcases available_scalars hx with ⟨Tx, hTx, liftX⟩
      rcases available_scalars hy with ⟨Ty, hTy, liftY⟩
      refine ⟨S₀ ∪ Tx ∪ Ty, (hS₀.union hTx).union hTy, fun E hsub => ?_⟩
      have hS₀E : S₀ ⊆ (E : Set F) := fun a ha => hsub (Or.inl (Or.inl ha))
      have hTxE : Tx ⊆ (E : Set F) := fun a ha => hsub (Or.inl (Or.inr ha))
      have hTyE : Ty ⊆ (E : Set F) := fun a ha => hsub (Or.inr ha)
      rcases liftPrior E hS₀E with ⟨prior', hmap, hvalid'⟩
      rcases liftX E hTxE hmap with ⟨x', hxmap, hxavail⟩
      rcases liftY E hTyE hmap with ⟨y', hymap, hyavail⟩
      rcases hop with rfl | rfl | rfl
      · refine ⟨(x' + y') :: prior', ?_, hvalid', x', y', hxavail, hyavail, Or.inl rfl⟩
        simp [hmap, hxmap, hymap]
      · refine ⟨(x' - y') :: prior', ?_, hvalid', x', y', hxavail, hyavail, Or.inr (Or.inl rfl)⟩
        simp [hmap, hxmap, hymap]
      · refine ⟨(x' * y') :: prior', ?_, hvalid', x', y', hxavail, hyavail, Or.inr (Or.inr rfl)⟩
        simp [hmap, hxmap, hymap]

lemma multiplies_scalars {F : Type*} [Field F] {n : ℕ}
    {prog : List (OMA.S_wpc_omega_equals_two.Wire F n)}
    (h : OMA.S_wpc_omega_equals_two.Multiplies prog) :
    ∃ S : Set F, S.Finite ∧ ∀ (E : Subfield F), S ⊆ (E : Set F) →
      ∃ prog' : List (OMA.S_wpc_omega_equals_two.Wire E n),
        prog'.length = prog.length ∧
        OMA.S_wpc_omega_equals_two.Multiplies prog' := by
  rcases validProgram_scalars h.1 with ⟨S₀, hS₀, liftProg⟩
  choose T hT liftOut using fun (ik : Fin n × Fin n) => available_scalars (h.2 ik.1 ik.2)
  refine ⟨S₀ ∪ ⋃ ik : Fin n × Fin n, T ik, hS₀.union (Set.finite_iUnion hT), fun E hsub => ?_⟩
  rcases liftProg E (fun a ha => hsub (Or.inl ha)) with ⟨prog', hmap, hvalid'⟩
  refine ⟨prog', by rw [← hmap, List.length_map], hvalid', fun i k => ?_⟩
  have hTik : T (i, k) ⊆ (E : Set F) := fun a ha =>
    hsub (Or.inr (Set.mem_iUnion.mpr ⟨(i, k), ha⟩))
  rcases liftOut (i, k) E hTik hmap with ⟨z', hzmap, hzavail⟩
  have htarget :
      MvPolynomial.map E.subtype
        (∑ j : Fin n, MvPolynomial.X (Sum.inl (i, j)) * MvPolynomial.X (Sum.inr (j, k))) =
      ∑ j : Fin n, MvPolynomial.X (Sum.inl (i, j)) * MvPolynomial.X (Sum.inr (j, k)) := by
    simp [map_sum, map_mul]
  have heq :
      z' = ∑ j : Fin n, MvPolynomial.X (Sum.inl (i, j)) * MvPolynomial.X (Sum.inr (j, k)) :=
    MvPolynomial.map_injective E.subtype E.subtype_injective (hzmap.trans htarget.symm)
  rwa [← heq]

lemma admissible_exists_small_field {F : Type*} [Field F] {τ : ℝ}
    (h : OMA.S_wpc_omega_equals_two.Admissible F τ) :
    ∃ (K : Type) (_ : Field K), OMA.S_wpc_omega_equals_two.Admissible K τ := by
  rcases h with ⟨c, hc, hprog⟩
  choose prog hmul hlen using fun (n : {m : ℕ // 1 ≤ m}) => hprog n.1 n.2
  choose S hS liftMul using fun (n : {m : ℕ // 1 ≤ m}) => multiplies_scalars (hmul n)
  let U : Set F := ⋃ n : {m : ℕ // 1 ≤ m}, S n
  have hU : U.Countable := Set.countable_iUnion fun n => (hS n).countable
  let E : Subfield F := Subfield.closure U
  have : Countable E := countable_subfield_closure hU
  have : Small.{0} E := Countable.toSmall E
  refine ⟨Shrink.{0} E, inferInstance, ?_⟩
  have hadmE : OMA.S_wpc_omega_equals_two.Admissible E τ := by
    refine ⟨c, hc, fun n hn => ?_⟩
    have hSn : S ⟨n, hn⟩ ⊆ (E : Set F) :=
      Set.Subset.trans (Set.subset_iUnion S ⟨n, hn⟩) Subfield.subset_closure
    rcases liftMul ⟨n, hn⟩ E hSn with ⟨prog', hlen', hmul'⟩
    refine ⟨prog', hmul', ?_⟩
    rw [hlen']
    exact hlen ⟨n, hn⟩
  exact admissible_of_ringHom (Shrink.ringEquiv (α := E)).symm.toRingHom hadmE

lemma admissible_nonempty_of_two_le_omega {K : Type} [Field K]
    (hK : 2 ≤ OMA.S_wpc_omega_equals_two.omega K) :
    {τ : ℝ | OMA.S_wpc_omega_equals_two.Admissible K τ}.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h0 : OMA.S_wpc_omega_equals_two.omega K = 0 := by
    simp [OMA.S_wpc_omega_equals_two.omega, hemp]
  linarith

lemma admissible_bddBelow_of_two_le_omega {K : Type} [Field K]
    (hK : 2 ≤ OMA.S_wpc_omega_equals_two.omega K) :
    BddBelow {τ : ℝ | OMA.S_wpc_omega_equals_two.Admissible K τ} := by
  by_contra hbdd
  have h0 : OMA.S_wpc_omega_equals_two.omega K = 0 := by
    simpa [OMA.S_wpc_omega_equals_two.omega] using Real.sInf_of_not_bddBelow hbdd
  linarith

lemma omega_eq_two_of_primeField_hom {K : Type} [Field K] {F : Type*} [Field F]
    (hsmall : ∀ (L : Type) [Field L], 2 ≤ OMA.S_wpc_omega_equals_two.omega L)
    (hK_le : OMA.S_wpc_omega_equals_two.omega K ≤ 2)
    (φ : K →+* F) :
    OMA.S_wpc_omega_equals_two.omega F = 2 := by
  have hK_ne : {τ : ℝ | OMA.S_wpc_omega_equals_two.Admissible K τ}.Nonempty :=
    admissible_nonempty_of_two_le_omega (hsmall K)
  have hF_lb : ∀ τ : ℝ, OMA.S_wpc_omega_equals_two.Admissible F τ → 2 ≤ τ := by
    intro τ hτ
    rcases admissible_exists_small_field hτ with ⟨L, hL, hLτ⟩
    let _ : Field L := hL
    exact le_trans (hsmall L) (csInf_le (admissible_bddBelow_of_two_le_omega (hsmall L)) hLτ)
  have hF_bdd : BddBelow {τ : ℝ | OMA.S_wpc_omega_equals_two.Admissible F τ} :=
    ⟨2, fun τ hτ => hF_lb τ hτ⟩
  rcases hK_ne with ⟨τ₀, hτ₀⟩
  have hF_ne : {τ : ℝ | OMA.S_wpc_omega_equals_two.Admissible F τ}.Nonempty :=
    ⟨τ₀, admissible_of_ringHom φ hτ₀⟩
  have h_ge : 2 ≤ OMA.S_wpc_omega_equals_two.omega F :=
    le_csInf hF_ne fun τ hτ => hF_lb τ hτ
  have h_le : OMA.S_wpc_omega_equals_two.omega F ≤ 2 := by
    refine le_trans ?_ hK_le
    exact csInf_le_csInf hF_bdd ⟨τ₀, hτ₀⟩ fun τ hτ => admissible_of_ringHom φ hτ
  exact le_antisymm h_le h_ge

/-- Classical universal quadratic lower bound on the matrix multiplication exponent over every
small field. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K], 2 ≤ OMA.S_wpc_omega_equals_two.omega K

/-- Open characteristic-zero prime-field upper bound: the matrix multiplication exponent over `ℚ`
is at most `2`. -/
def H2 : Prop :=
  OMA.S_wpc_omega_equals_two.omega ℚ ≤ 2

/-- Open positive-characteristic prime-field upper bound: for every prime `p`, the matrix
multiplication exponent over `ZMod p` is at most `2`. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)], OMA.S_wpc_omega_equals_two.omega (ZMod p) ≤ 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wpc_omega_equals_two.main := by
  intro h1 h2 h3 F _
  let p : ℕ := ringChar F
  have : CharP F p := ringChar.of_eq rfl
  rcases CharP.char_is_prime_or_zero F p with hp | hp
  · have : Fact (Nat.Prime p) := ⟨hp⟩
    exact omega_eq_two_of_primeField_hom h1 (h3 p) (ZMod.castHom dvd_rfl F)
  · have : CharP F 0 := ringChar.of_eq hp
    have : CharZero F := CharP.charP_to_charZero F
    exact omega_eq_two_of_primeField_hom h1 h2 (Rat.castHom F)

end OMA.R_wpc_omega_equals_two_R2
