import OMAReductions.R_Erdos946_erdos_946_variants_spiro_5040_R2
import Mathlib

/-!
GGPY's admissible-triplet theorem (H1 of the parent reduction), cut at nine analytic lemmas so that
each proof fits one file. The statements are those of plby/lean-proofs (Erdos964.admissible_semiprime_triples)
and frenzymath/FormalPantheon (BoundedGaps), restated in Mathlib terms.

H1: Pólya–Vinogradov for primitive characters, and the truncated explicit formula.
H2: these imply Bombieri–Vinogradov (via Siegel, Siegel–Walfisz and the large sieve).
H3: these imply the PNT in affine slices and Bombieri–Vinogradov for semiprimes at scale L.
H4: the last two and Bombieri–Vinogradov imply the triplet statement (with Wirsing's mean value).
-/
namespace OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

/-- The coprime residues below a positive modulus are nonempty (used inside `Finset.sup'`). -/
lemma cr {q : ℕ} (h : 0 < q) : {x ∈ range q | x.Coprime q}.Nonempty :=
  ⟨1 % q, by rcases Nat.lt_or_ge 1 q with h1 | h1 <;> simp_all [Nat.mod_lt _ h, Nat.mod_eq_of_lt]⟩

/-- Only finitely many zeros of `L(s, χ)`, together with the pole at `1` when `χ` is principal,
lie in a closed rectangle. -/
lemma ef {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z w : ℂ) :
    {ρ | ρ ∈ Complex.Rectangle z w ∧ (χ = 1 ∧ ρ = 1 ∨ (ρ ≠ 1 ∨ χ ≠ 1) ∧ χ.LFunction ρ = 0)}.Finite := by
  have finiteZeros : ∀ (f : ℂ → ℂ), Differentiable ℂ f → f ≠ 0 →
      {s | s ∈ Complex.Rectangle z w ∧ f s = 0}.Finite := by
    intro f hf hne
    have hA : AnalyticOnNhd ℂ f (Complex.Rectangle z w) := fun s _ => hf.analyticAt s
    apply (hA.meromorphicOn.divisor_support_finite_of_subset
      (isCompact_uIcc.reProdIm isCompact_uIcc) Set.Subset.rfl).subset
    rintro s ⟨hsU, hfs⟩
    have htop : analyticOrderAt f s ≠ ⊤ := by
      rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s (fun u => hf.analyticAt u)]
      exact hne
    have horder : analyticOrderAt f s ≠ 0 := (hf.analyticAt s).analyticOrderAt_ne_zero.mpr hfs
    rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply hA hsU]
    lift analyticOrderAt f s to ℕ using htop with n hn
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    exact_mod_cast horder
  by_cases hχ : χ = 1
  · subst χ
    let G : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ N
    have hGne : G ≠ 0 := by
      intro hzero
      have hGone : G 1 = 0 := by rw [hzero]; rfl
      exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N hGone
    have hGfinite := finiteZeros G
      (by simpa [G] using DirichletCharacter.differentiable_LFunctionTrivChar₁ N) hGne
    apply (hGfinite.union (Set.finite_singleton (1 : ℂ))).subset
    rintro ρ ⟨hρ, hpole | hzero⟩
    · exact Set.mem_union_right _ hpole.2
    · have hρ1 : ρ ≠ 1 := hzero.1.resolve_right (by simp)
      have htriv : DirichletCharacter.LFunctionTrivChar N ρ = 0 := hzero.2
      apply Set.mem_union_left
      refine ⟨hρ, ?_⟩
      dsimp only [G]
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hρ1, htriv, mul_zero]
  · have hLne : DirichletCharacter.LFunction χ ≠ 0 := by
      intro hzero
      have htwo : DirichletCharacter.LFunction χ (2 : ℂ) = 0 := by rw [hzero]; rfl
      exact (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by norm_num)) htwo
    apply (finiteZeros (DirichletCharacter.LFunction χ)
      (DirichletCharacter.differentiable_LFunction hχ) hLne).subset
    rintro ρ ⟨hρ, hpole | hzero⟩
    · exact (hχ hpole.1).elim
    · exact ⟨hρ, hzero.2⟩

def H1 : Prop := (∀{q:ℕ},1<q→∀χ:DirichletCharacter ℂ q,χ.IsPrimitive→∀a b:ℕ,‖∑h∈Icc a b,χ h‖<√q*log q)∧(∃K:ℕ,1≤K∧∀(q:ℕ)[NeZero q](χ:DirichletCharacter ℂ q)(T:ℝ),2≤T→∀x:ℕ,4≤x→T≤x→‖∑n∈Icc 1 x,χ n*Λ n-((if χ=1 then ((x:ℝ):ℂ) else 0)-∑ρ∈(ef χ (0-|T| *Complex.I) (1+|T| *Complex.I)).toFinset with χ.LFunction ρ=0∧0<ρ.re∧ρ.re<1,(analyticOrderNatAt χ.LFunction ρ:ℂ)*dslope (fun s=>Complex.exp (s*log x)) 0 ρ)‖≤K*(x*log (x*q)^2/T))

def H2 : Prop := (∀{q:ℕ},1<q→∀χ:DirichletCharacter ℂ q,χ.IsPrimitive→∀a b:ℕ,‖∑h∈Icc a b,χ h‖<√q*log q)→(∃K:ℕ,1≤K∧∀(q:ℕ)[NeZero q](χ:DirichletCharacter ℂ q)(T:ℝ),2≤T→∀x:ℕ,4≤x→T≤x→‖∑n∈Icc 1 x,χ n*Λ n-((if χ=1 then ((x:ℝ):ℂ) else 0)-∑ρ∈(ef χ (0-|T| *Complex.I) (1+|T| *Complex.I)).toFinset with χ.LFunction ρ=0∧0<ρ.re∧ρ.re<1,(analyticOrderNatAt χ.LFunction ρ:ℂ)*dslope (fun s=>Complex.exp (s*log x)) 0 ρ)‖≤K*(x*log (x*q)^2/T))→(∀A:ℝ,0≤A→∃C:ℝ,0≤C∧∃X0:ℕ,4≤X0∧∀x:ℕ,X0≤x→∀Q:ℕ,Q≤√x/log x^(A+5)→∑q∈Icc 1 Q,(if h:0<q then sup' _ (cr h) fun a=>|(#{n∈range (x+1)|n.Prime∧n%q=a%q}:ℝ)-x.primeCounting/q.totient| else 0)≤C*x/log x^A)

def H3 : Prop := (∀{q:ℕ},1<q→∀χ:DirichletCharacter ℂ q,χ.IsPrimitive→∀a b:ℕ,‖∑h∈Icc a b,χ h‖<√q*log q)→(∃K:ℕ,1≤K∧∀(q:ℕ)[NeZero q](χ:DirichletCharacter ℂ q)(T:ℝ),2≤T→∀x:ℕ,4≤x→T≤x→‖∑n∈Icc 1 x,χ n*Λ n-((if χ=1 then ((x:ℝ):ℂ) else 0)-∑ρ∈(ef χ (0-|T| *Complex.I) (1+|T| *Complex.I)).toFinset with χ.LFunction ρ=0∧0<ρ.re∧ρ.re<1,(analyticOrderNatAt χ.LFunction ρ:ℂ)*dslope (fun s=>Complex.exp (s*log x)) 0 ρ)‖≤K*(x*log (x*q)^2/T))→(∀A:ℝ,0≤A→∃C:ℝ,0≤C∧∃X0:ℕ,4≤X0∧∀x:ℕ,X0≤x→∀Q:ℕ,Q≤√x/log x^(A+5)→∑q∈Icc 1 Q,(if h:0<q then sup' _ (cr h) fun a=>|(#{n∈range (x+1)|n.Prime∧n%q=a%q}:ℝ)-x.primeCounting/q.totient| else 0)≤C*x/log x^A)→(∀k c:ℕ,1≤k→1≤c→∀ε:ℝ,0<ε→∃Y:ℝ,2≤Y∧∀N p L U:ℕ,1≤N→0<p→Y≤N/p→p*L≤k*N+c-1→k*(2*N)+c-1≤p*U→|(#{r∈filter Nat.Prime (Ioc L U)|k*N+c-1<p*r∧p*r≤k*(2*N)+c-1}:ℝ)-k*(N/p)/log (N/p)|≤ε*(N/p/log (N/p)))∧(∀a:ℕ,∀η θ:ℝ,0<η→0<θ→θ<1→∃C:ℝ,0≤C∧∃L0:ℕ,16≤L0∧∀L:ℕ,L0≤L→∀P:Finset ℕ,(∀p∈P,p.Prime)→(∀p∈P,p≤L)→(∀p∈P,(L:ℝ)^η<p)→let Q:=⌊(L:ℝ)^θ⌋₊;let f:=fun z=>image (fun pq:ℕ×ℕ=>pq.1*pq.2) {pq∈P×ˢfilter Nat.Prime (Ioc L (L^2))|pq.1*pq.2≤z};∀X:ℕ→ℕ,(∀q,0<q→q≤Q→X q∈Icc 1 (L^2))→∀r:ℕ→ℕ,(∀q,0<q→q≤Q→(r q).Coprime q)→∑q∈Ioc 0 Q,|(#{n∈f (X q)|n≡r q[MOD q]}:ℝ)-#(f (X q))/q.totient|≤C*L^2/log L^a)

def H4 : Prop := (∀k c:ℕ,1≤k→1≤c→∀ε:ℝ,0<ε→∃Y:ℝ,2≤Y∧∀N p L U:ℕ,1≤N→0<p→Y≤N/p→p*L≤k*N+c-1→k*(2*N)+c-1≤p*U→|(#{r∈filter Nat.Prime (Ioc L U)|k*N+c-1<p*r∧p*r≤k*(2*N)+c-1}:ℝ)-k*(N/p)/log (N/p)|≤ε*(N/p/log (N/p)))→(∀A:ℝ,0≤A→∃C:ℝ,0≤C∧∃X0:ℕ,4≤X0∧∀x:ℕ,X0≤x→∀Q:ℕ,Q≤√x/log x^(A+5)→∑q∈Icc 1 Q,(if h:0<q then sup' _ (cr h) fun a=>|(#{n∈range (x+1)|n.Prime∧n%q=a%q}:ℝ)-x.primeCounting/q.totient| else 0)≤C*x/log x^A)→(∀a:ℕ,∀η θ:ℝ,0<η→0<θ→θ<1→∃C:ℝ,0≤C∧∃L0:ℕ,16≤L0∧∀L:ℕ,L0≤L→∀P:Finset ℕ,(∀p∈P,p.Prime)→(∀p∈P,p≤L)→(∀p∈P,(L:ℝ)^η<p)→let Q:=⌊(L:ℝ)^θ⌋₊;let f:=fun z=>image (fun pq:ℕ×ℕ=>pq.1*pq.2) {pq∈P×ˢfilter Nat.Prime (Ioc L (L^2))|pq.1*pq.2≤z};∀X:ℕ→ℕ,(∀q,0<q→q≤Q→X q∈Icc 1 (L^2))→∀r:ℕ→ℕ,(∀q,0<q→q≤Q→(r q).Coprime q)→∑q∈Ioc 0 Q,|(#{n∈f (X q)|n≡r q[MOD q]}:ℝ)-#(f (X q))/q.totient|≤C*L^2/log L^a)→∀b:Fin 3→ℕ,(∀i,0<b i)→Function.Injective b→(∀p:ℕ,p.Prime→∃t:ℕ,∀i,¬p∣t+b i)→∃i j:Fin 3,i<j∧{t:ℕ|(∃p q:ℕ,p.Prime∧q.Prime∧p≠q∧2<p∧2<q∧t+b i=p*q)∧∃p q:ℕ,p.Prime∧q.Prime∧p≠q∧2<p∧2<q∧t+b j=p*q}.Infinite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2.H1 := by
  unfold H1 H2 H3 H4 OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2.H1
  rintro ⟨c,e⟩ h2 h3 h4
  obtain ⟨l,a⟩ := h3 c e (h2 c e)
  exact h4 l (h2 c e) a

end OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1
