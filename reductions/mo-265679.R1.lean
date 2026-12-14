import OMAStatements.S_mo_265679

/-! Any failure of Rota's basis-selection property specializes, in the same
dimension, to a finite field. We preserve the simultaneous zero pattern of
finitely many integral polynomials by adding variables for inverses and
passing to a maximal ideal. In characteristic zero one may exclude any
prescribed finite set of residue characteristics. -/

namespace OMA.R_mo_265679_R1

open OMA.S_mo_265679 MvPolynomial Matrix

private theorem int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I hI
  by_cases z : I=⊥
  · subst I
    apply bot_unique
    intro x hx
    have unit := Ideal.mem_jacobson_bot.mp hx x
    change x=0
    rcases Int.isUnit_eq_one_or unit with h|h <;> nlinarith [sq_nonneg x]
  · have : I.IsMaximal := hI.isMaximal_of_ne_bot z
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem finite_field_of_finite_type (L : Type*) [Field L] [Algebra.FiniteType ℤ L] :
    Finite L := by
  let : IsJacobsonRing ℤ := int_jacobson
  let : Module.Finite ℤ L := finite_of_finite_type_of_isJacobsonRing ℤ L
  let I : Ideal L := ⊥
  let q := I.under ℤ
  have mq : q.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal I
  have fq : Finite (ℤ ⧸ q) := q.finiteQuotientOfFreeOfNeBot (q.bot_lt_of_maximal Int.not_isField).ne'
  have : Finite (L ⧸ I) := Module.finite_of_finite (ℤ ⧸ q)
  exact Finite.of_surjective _ (RingEquiv.quotientBot L).surjective

private def ev {σ : Type*} {K : Type*} [CommRing K] (x : σ → K) :=
  MvPolynomial.eval₂Hom (Int.castRingHom K) x

/-- Finite-field realizability of a finite integral zero/nonzero pattern.
Integers that vanish in the source still vanish in the residue field.
The explicitly prescribed integer N stays nonzero. -/
theorem specialize {σ ι : Type} [Finite σ] [Finite ι] {K : Type*} [Field K]
    (x : σ → K) (f : ι → MvPolynomial σ ℤ) (N : ℕ) (hN : (N:K)≠0) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (y : σ → L),
      (N:L)≠0 ∧ (∀ t : ℤ, (t:K)=0 → (t:L)=0) ∧ ∀ i, ev y (f i)=0 ↔ ev x (f i)=0 := by
  classical
  let P := MvPolynomial (σ ⊕ Option ι) ℤ
  let aux : Option ι → K := fun i => i.elim ((N:K)⁻¹) (fun j => (ev x (f j))⁻¹)
  let a := ev (Sum.elim x aux)
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal (RingHom.ker a) (RingHom.ker_ne_top a)
  let : m.IsMaximal := hm
  let L := P ⧸ m
  letI : Field L := Ideal.Quotient.field m
  have fin : Finite (P ⧸ m) := by
    let hFT : Algebra.FiniteType ℤ (P ⧸ m) := inferInstance
    exact @finite_field_of_finite_type (P ⧸ m) (Ideal.Quotient.field m) hFT
  let b := Ideal.Quotient.mk m
  let y (j : σ) : L := b (X (Sum.inl j))
  have zero (r : P) (h : a r = 0) : b r=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (le h)
  let lift := (MvPolynomial.rename (R := ℤ) (Sum.inl : σ → σ ⊕ Option ι)).toRingHom
  have liftA (r : MvPolynomial σ ℤ) : a (lift r)=ev x r :=
    MvPolynomial.eval₂Hom_rename _ _ _ _
  have liftB : b.comp lift = ev y := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [lift,ev,b]
    · intro j; simp [lift,ev,y]
  have liftB' (r : MvPolynomial σ ℤ) : b (lift r)=ev y r :=
    DFunLike.congr_fun liftB r
  have keep (r s : P) (h : a r * a s=1) : b r ≠ 0 := by
    have hh := zero (r*s-1) (by simpa only [map_sub,map_mul,map_one,sub_eq_zero] using h)
    intro z; simp [map_sub,map_mul,map_one,z] at hh
  refine ⟨L, inferInstance, fin, y, ?_, ?_, ?_⟩
  · have hn := keep (N:P) (X (Sum.inr none)) (by simp [a,ev,aux,hN])
    simpa only [map_natCast] using hn
  · intro t h
    simpa only [map_intCast] using zero (t:P) (by simpa only [map_intCast] using h)
  · intro i
    by_cases h : ev x (f i)=0
    · exact ⟨fun _ => h,fun _ => liftB' _ ▸ zero _ ((liftA _).trans h)⟩
    · have h' := keep (lift (f i)) (X (Sum.inr (some i))) (by
        rw [liftA]; simpa [a,ev,aux] using mul_inv_cancel₀ h)
      rw [liftB'] at h'
      exact ⟨fun z => False.elim (h' z),fun z => False.elim (h z)⟩

private theorem li_iff {K : Type*} [Field K] {n : ℕ} (a : Matrix (Fin n) (Fin n) K) :
    LinearIndependent K (fun i => a i) ↔ a.det ≠ 0 := by
  exact Matrix.linearIndependent_rows_iff_isUnit.trans
    ((Matrix.isUnit_iff_isUnit_det a).trans isUnit_iff_ne_zero)

private noncomputable def basisPoly {n : ℕ} {E : Type} (s : Fin n → E) : MvPolynomial (E × Fin n) ℤ :=
  (Matrix.of (fun i j : Fin n => X (s i,j))).det

private theorem basisPoly_eval {E : Type} {n : ℕ} {T : Type*} [Field T]
    (w : E × Fin n → T) (s : Fin n → E) :
    ev w (basisPoly s) = (Matrix.of (fun i j : Fin n => w (s i,j))).det := by
  unfold basisPoly
  rw [(ev w).map_det]
  congr 1
  ext i j; simp [ev]

/-- For a labeled vector configuration all of its ordered basis tests survive
at once; repetitions and the empty basis are allowed. -/
theorem finite_realization {E : Type} [Finite E] {n : ℕ} {K : Type*} [Field K]
    (a : E → Fin n → K) (N : ℕ) (hN : (N:K)≠0) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (b : E → Fin n → L),
      (N:L)≠0 ∧ (∀ t : ℤ, (t:K)=0 → (t:L)=0) ∧ ∀ s : Fin n → E,
        LinearIndependent L (b ∘ s) ↔ LinearIndependent K (a ∘ s) := by
  classical
  obtain ⟨L,lf,fin,y,hn,hc,h⟩ := specialize (fun z : E × Fin n => a z.1 z.2) (fun s : Fin n → E => basisPoly s) N hN
  let : Field L := lf
  refine ⟨L,lf,fin,(fun i j => y (i,j)),hn,hc,fun s => ?_⟩
  have hh := (h s).not
  rw [basisPoly_eval,basisPoly_eval] at hh
  exact (li_iff (Matrix.of (fun i j => y (s i,j)))).trans
    (hh.trans (li_iff (Matrix.of (fun i j => a (s i) j))).symm)

private def InDimension (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ row : Fin n → Module.Basis (Fin n) K (Fin n → K),
    ∃ perm : Fin n → Equiv.Perm (Fin n), ∀ j,
      ∃ col : Module.Basis (Fin n) K (Fin n → K), ∀ i, col i=row i (perm i j)

private theorem basis_iff {K : Type*} [Field K] {n : ℕ} (v : Fin n → Fin n → K) :
    (∃ b : Module.Basis (Fin n) K (Fin n → K), ∀ i, b i=v i) ↔ LinearIndependent K v := by
  classical
  constructor
  · rintro ⟨b,hb⟩
    exact (funext hb : (fun i => b i)=v) ▸ b.linearIndependent
  · intro h
    exact ⟨basisOfPiSpaceOfLinearIndependent h, fun i => congrFun (coe_basisOfPiSpaceOfLinearIndependent h) i⟩

private theorem dim_iff {K : Type*} [Field K] {n : ℕ} : InDimension K n ↔
    ∀ a : Fin n × Fin n → Fin n → K,
      (∀ r, LinearIndependent K (fun j => a (r,j))) →
      ∃ p : Fin n → Equiv.Perm (Fin n), ∀ j, LinearIndependent K (fun i => a (i,p i j)) := by
  constructor
  · intro h a ha
    choose b eq using fun i => (basis_iff _).2 (ha i)
    obtain ⟨p,hp⟩ := h b
    refine ⟨p,fun j => (basis_iff _).1 ?_⟩
    obtain ⟨c,hc⟩ := hp j
    exact ⟨c,fun i => (hc i).trans (eq i _)⟩
  · intro h b
    obtain ⟨p,hp⟩ := h (fun z => b z.1 z.2) (fun i => (b i).linearIndependent)
    exact ⟨p,fun j => (basis_iff _).2 (hp j)⟩

/-- Each failure has a finite residue witness in the same dimension, with
prescribed nonzero integer N and compatible prime characteristic. -/
theorem finite_failure {K : Type*} [Field K] {n : ℕ} (bad : ¬ InDimension K n)
    (N : ℕ) (hN : (N:K)≠0) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L), (N:L)≠0 ∧
      (∀ t : ℤ, (t:K)=0 → (t:L)=0) ∧ ¬ InDimension L n := by
  classical
  rw [dim_iff] at bad
  push Not at bad
  obtain ⟨a,rows,fail⟩ := bad
  obtain ⟨L,lf,fin,b,hn,hc,tests⟩ := finite_realization a N hN
  let : Field L := lf
  refine ⟨L,lf,fin,hn,hc,fun hl => ?_⟩
  obtain ⟨p,good⟩ := dim_iff.mp hl b (fun r => (tests (fun j => (r,j))).2 (rows r))
  obtain ⟨j,hj⟩ := fail p
  exact hj ((tests (fun i => (i,p i j))).1 (good j))

/-- A characteristic-zero counterexample gives finite-field failures in the
same dimension and in arbitrarily large prime characteristics. -/
theorem failure_char_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (bad : ¬ InDimension K n) (B : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L), B<ringChar L ∧ ¬ InDimension L n := by
  obtain ⟨L,lf,fin,hn,_,badL⟩ := finite_failure bad B.factorial (by exact_mod_cast B.factorial_ne_zero)
  let : Field L := lf
  have hp : (ringChar L).Prime := CharP.char_is_prime L _
  refine ⟨L,lf,fin,?_,badL⟩
  by_contra! h
  exact hn ((CharP.cast_eq_zero_iff L (ringChar L) _).2 (Nat.dvd_factorial hp.pos h))

/-- In positive characteristic the finite witness stays in that characteristic. -/
theorem failure_char_prime {K : Type*} [Field K] {p n : ℕ} [CharP K p] (hp : p.Prime)
    (bad : ¬ InDimension K n) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L), CharP L p ∧ ¬ InDimension L n := by
  obtain ⟨L,lf,fin,_,hc,badL⟩ := finite_failure bad 1 (by simp)
  let : Field L := lf
  refine ⟨L,lf,fin,(CharP.charP_iff_prime_eq_zero hp).2 ?_,badL⟩
  have eq : ((p:ℕ):K)=0 := CharP.cast_eq_zero K p
  simpa only [Int.cast_natCast] using hc (p:ℤ) (by simpa only [Int.cast_natCast] using eq)

/-- Descent along a field embedding, in every dimension separately. -/
private theorem descend {K L : Type*} [Field K] [Field L] (g : K →+* L)
    {n : ℕ} (hl : InDimension L n) : InDimension K n := by
  apply dim_iff.mpr
  intro a rows
  have preserve (s : Fin n → Fin n × Fin n) :
      LinearIndependent L (fun i j => g (a (s i) j)) ↔ LinearIndependent K (fun i => a (s i)) := by
    let M := Matrix.of (fun i j => a (s i) j)
    change LinearIndependent L (M.map g).row ↔ LinearIndependent K M.row
    have de : (M.map g).det = g M.det := (g.map_det M).symm
    exact (li_iff (M.map g)).trans (by rw [de,ne_eq,map_eq_zero]; exact (li_iff M).symm)
  obtain ⟨p,hp⟩ := dim_iff.mp hl (fun z j => g (a z j))
    (fun r => (preserve (fun j => (r,j))).2 (rows r))
  exact ⟨p,fun j => (preserve (fun i => (i,p i j))).1 (hp j)⟩

/-- Transfer to the prime fields from either source proposed in the question. -/
def H1 : Prop := (OMA.S_mo_265679.RotaOver ℝ ∨ OMA.S_mo_265679.RotaOver (ZMod 2)) →
    ∀ p : ℕ, ∀ [Fact p.Prime], OMA.S_mo_265679.RotaOver (ZMod p)

/-- Ascent by one prime degree in a tower of finite fields. -/
def H2 : Prop := (OMA.S_mo_265679.RotaOver ℝ ∨ OMA.S_mo_265679.RotaOver (ZMod 2)) →
    ∀ p : ℕ, ∀ [Fact p.Prime], ∀ d q : ℕ, 0<d → q.Prime →
      OMA.S_mo_265679.RotaOver (GaloisField p d) → OMA.S_mo_265679.RotaOver (GaloisField p (q*d))

section

private theorem all_finite (first : H1) (step : H2)
    (source : RotaOver ℝ ∨ RotaOver (ZMod 2)) (L : Type) [Field L] [Finite L] : RotaOver L := by
  letI := Fintype.ofFinite L
  let p := ringChar L
  let : Fact p.Prime := ⟨CharP.char_is_prime L p⟩
  have tower : ∀ d : ℕ, 0<d → RotaOver (GaloisField p d) := by
    apply induction_on_primes
    · omega
    · intro _ n
      exact descend (GaloisField.equivZmodP p).toRingHom (first source p n)
    · intro q d hq ih pos
      have hd : 0<d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at pos
      exact step source p d q hd hq (ih hd)
  obtain ⟨d,hd,card⟩ := FiniteField.card L p
  letI : Algebra (ZMod p) L := ZMod.algebra _ _
  let e := GaloisField.algEquivGaloisFieldOfFintype p d card
  intro n
  exact descend e.toRingHom (tower d d.property n)

end

/-- Finite fields suffice for the basis conjecture in every universe. -/
theorem of_finite_fields (h : ∀ (L : Type) [Field L] [Finite L], RotaOver L)
    (K : Type*) [Field K] : RotaOver K := by
  intro n
  by_contra bad
  obtain ⟨L,lf,fin,_,_,contra⟩ := finite_failure bad 1 (by simp)
  exact contra (@h L lf fin n)

/-- Necessity at the universe containing the two residual tests. -/
theorem necessary (h :
    (RotaOver ℝ → ∀ (K : Type) [Field K], RotaOver K) ∧
    (RotaOver (ZMod 2) → ∀ (K : Type) [Field K], RotaOver K)) : H1 ∧ H2 := by
  have allK (source : RotaOver ℝ ∨ RotaOver (ZMod 2)) (K : Type) [Field K] : RotaOver K :=
    source.elim (fun a => h.1 a K) (fun b => h.2 b K)
  exact ⟨fun src p _ => allK src (ZMod p),
         fun src p _ d q _ _ _ => allK src (GaloisField p (q*d))⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_265679.main := by
  intro first step
  exact ⟨fun h K _ => of_finite_fields (all_finite first step (Or.inl h)) K,
         fun h K _ => of_finite_fields (all_finite first step (Or.inr h)) K⟩

end OMA.R_mo_265679_R1
