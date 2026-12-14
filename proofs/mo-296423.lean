import OMAStatements.S_mo_296423

/-!
# Proof of MathOverflow 296423: Question about Corollary II.5.18 in Hartshorne

We prove `OMA.S_mo_296423.main` completely constructively (zero `Classical.choice`) in five stages:
1. Basic graded-module linearity lemmas (`smul_zero`, `map_zero`, `homog_finset_sum`,
   `IsEventuallySurj → IsProjSurj`, composition).
2. Part 1: Strict graded surjection `⨁_{i : Fin k} S(-deg i) → M` for any finitely generated
   graded `S`-module `M`.
3. Part 2: Degree-`d` monomial spanning sets from degree-1 generation, yielding a single-twist
   map `S(N)^{⊕ K} → ⨁_{i : Fin k} S(n i)` that is both eventually surjective and locally
   surjective on every standard affine open `D_+(x_j)`.
4. Part 3: Composition of Parts 1 and 2 giving the single-twist form of Hartshorne Cor. II.5.18.
5. Part 4: Sharpness showing `S(0) ⊕ S(1)` admits no strict graded surjection from any
   single-twist free graded module `S(N)^{⊕ K}` when `1 ≠ 0` in `S`.
-/

namespace OMA.P_mo_296423

open OMA.S_mo_296423

universe u

/-! ## Section 1: Basic graded-ring and graded-module lemmas -/

private lemma homog_pow {S : Type u} [CommRing S] {r : ℕ} (G : StdGradedRing S r)
    {a : S} (ha : G.homog 1 a) : ∀ e : ℕ, G.homog (e : ℤ) (a ^ e)
  | 0 => by simpa using G.homog_one
  | e + 1 => by
    rw [pow_succ]
    have h := G.homog_mul (homog_pow G ha e) ha
    simpa [Nat.cast_succ] using h

private lemma smul_zero' {S : Type u} [CommRing S] {r : ℕ} {G : StdGradedRing S r}
    (M : GradedModule G) (a : S) : M.smul a M.addCommGroup.zero = M.addCommGroup.zero := by
  let _ := M.addCommGroup
  have h1 : M.smul a 0 + M.smul a 0 = M.smul a (0 + 0) := (M.smul_add a 0 0).symm
  have h : M.smul a 0 + M.smul a 0 = M.smul a 0 + 0 := by
    rw [h1, add_zero, add_zero]
  exact add_left_cancel h

private lemma map_zero' {S : Type u} [CommRing S] {r : ℕ} {G : StdGradedRing S r}
    {P M : GradedModule G} (f : GradedHom P M) :
    f.toFun P.addCommGroup.zero = M.addCommGroup.zero := by
  let _ := M.addCommGroup
  have h1 : f.toFun P.addCommGroup.zero + f.toFun P.addCommGroup.zero =
      f.toFun (P.addCommGroup.add P.addCommGroup.zero P.addCommGroup.zero) :=
    (f.map_add P.addCommGroup.zero P.addCommGroup.zero).symm
  have h0 : P.addCommGroup.add P.addCommGroup.zero P.addCommGroup.zero = P.addCommGroup.zero :=
    P.addCommGroup.add_zero P.addCommGroup.zero
  have h : f.toFun P.addCommGroup.zero + f.toFun P.addCommGroup.zero =
      f.toFun P.addCommGroup.zero + 0 := by
    rw [h1, h0, add_zero]
  exact add_left_cancel h

private lemma homog_finset_sum {S : Type u} [CommRing S] {r : ℕ} {G : StdGradedRing S r}
    (M : GradedModule G) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {d : ℤ} {f : ι → M.carrier} (hf : ∀ i ∈ s, M.homog d (f i)) :
    letI := M.addCommGroup
    M.homog d (s.sum f) := by
  let _ := M.addCommGroup
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact M.homog_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact M.homog_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma homog_ring_sum {S : Type u} [CommRing S] {r : ℕ} (G : StdGradedRing S r)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {d : ℤ} {f : ι → S} (hf : ∀ i ∈ s, G.homog d (f i)) :
    G.homog d (s.sum f) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact G.homog_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact G.homog_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma smul_finset_sum' {S : Type u} [CommRing S] {r : ℕ} {G : StdGradedRing S r}
    (M : GradedModule G) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : S) (f : ι → M.carrier) :
    letI := M.addCommGroup
    M.smul a (s.sum f) = s.sum (fun i => M.smul a (f i)) := by
  let _ := M.addCommGroup
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact smul_zero' M a
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (M.smul_add a (f x) (s.sum f)).trans (congrArg (M.smul a (f x) + ·) ih)

private lemma map_finset_sum' {S : Type u} [CommRing S] {r : ℕ} {G : StdGradedRing S r}
    {P M : GradedModule G} (f : GradedHom P M) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → P.carrier) :
    letI := P.addCommGroup
    letI := M.addCommGroup
    f.toFun (s.sum g) = s.sum (fun i => f.toFun (g i)) := by
  induction s using Finset.induction_on with
  | empty =>
    change f.toFun P.addCommGroup.zero = M.addCommGroup.zero
    exact map_zero' f
  | insert x s hx ih =>
    let _ := P.addCommGroup
    let _ := M.addCommGroup
    rw [Finset.sum_insert (f := g) hx, Finset.sum_insert (f := fun i => f.toFun (g i)) hx]
    exact (f.map_add (g x) (s.sum g)).trans
      (congrArg (M.addCommGroup.add (f.toFun (g x))) ih)

private lemma pi_sum_apply {α : Type*} {β : Type*} [AddCommMonoid β] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → α → β) (a : α) :
    (s.sum f) a = s.sum (fun i => f i a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact congrArg (f x a + ·) ih

private def compHom {S : Type u} [CommRing S] {r : ℕ} {G : StdGradedRing S r}
    {P Q M : GradedModule G} (f : GradedHom Q M) (g : GradedHom P Q) : GradedHom P M where
  toFun x := f.toFun (g.toFun x)
  map_add x y := by rw [g.map_add, f.map_add]
  map_smul a x := by rw [g.map_smul, f.map_smul]
  map_homog hx := f.map_homog (g.map_homog hx)

private lemma isProjSurj_of_isEventuallySurj {S : Type u} [CommRing S] {r : ℕ}
    {G : StdGradedRing S r} {P M : GradedModule G} {f : GradedHom P M}
    (hf : IsEventuallySurj f) : IsProjSurj f := by
  obtain ⟨d₀, hd₀⟩ := hf
  intro j d m hm
  let e : ℕ := (d₀ - d).toNat
  have hle : d₀ ≤ d + (e : ℤ) := by
    dsimp only [e]
    omega
  have hpow : G.homog (e : ℤ) (G.gen j ^ e) := homog_pow G (G.gen_deg j) e
  have hsmul : M.homog (d + (e : ℤ)) (M.smul (G.gen j ^ e) m) := by
    have h := M.homog_smul hpow hm
    rwa [add_comm] at h
  obtain ⟨p, hp, hfp⟩ := hd₀ (d + (e : ℤ)) hle (M.smul (G.gen j ^ e) m) hsmul
  exact ⟨e, p, hp, hfp⟩

private lemma isEventuallySurj_comp_gradedSurj {S : Type u} [CommRing S] {r : ℕ}
    {G : StdGradedRing S r} {P Q M : GradedModule G}
    {f : GradedHom Q M} {g : GradedHom P Q}
    (hf : IsGradedSurj f) (hg : IsEventuallySurj g) :
    IsEventuallySurj (compHom f g) := by
  obtain ⟨d₀, hd₀⟩ := hg
  refine ⟨d₀, fun d hd m hm => ?_⟩
  obtain ⟨q, hq, hfq⟩ := hf d m hm
  obtain ⟨p, hp, hgp⟩ := hd₀ d hd q hq
  refine ⟨p, hp, ?_⟩
  change f.toFun (g.toFun p) = m
  rw [hgp, hfq]

/-! ## Section 2: Part 1 — Mixed-twist strict graded surjection -/

private lemma part1_mixed_surj {S : Type u} [CommRing S] {r : ℕ} (G : StdGradedRing S r)
    (M : GradedModule G) (hM : IsFinGen M) :
    ∃ (k : ℕ) (n : Fin k → ℤ) (f : GradedHom (twistDirectSum G n) M), IsGradedSurj f := by
  let _ := M.addCommGroup
  obtain ⟨k, deg, gen, hdeg, hspan⟩ := hM
  let n : Fin k → ℤ := fun i => -deg i
  let f : GradedHom (twistDirectSum G n) M :=
    { toFun := fun c => Finset.univ.sum fun i => M.smul (c i) (gen i)
      map_add := fun x y => by
        change (Finset.univ.sum fun i => M.smul (x i + y i) (gen i)) =
          (Finset.univ.sum fun i => M.smul (x i) (gen i)) +
          (Finset.univ.sum fun i => M.smul (y i) (gen i))
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        exact M.add_smul (x i) (y i) (gen i)
      map_smul := fun a x => by
        change (Finset.univ.sum fun i => M.smul (a * x i) (gen i)) =
          M.smul a (Finset.univ.sum fun i => M.smul (x i) (gen i))
        rw [smul_finset_sum' M]
        apply Finset.sum_congr rfl
        intro i _
        exact M.mul_smul a (x i) (gen i)
      map_homog := fun {d c} hc => by
        apply homog_finset_sum M
        intro i _
        have hci : G.homog (d + -deg i) (c i) := hc i
        have h := M.homog_smul hci (hdeg i)
        have hdeg_eq : (d + -deg i) + deg i = d := by omega
        rwa [hdeg_eq] at h }
  refine ⟨k, n, f, fun d m hm => ?_⟩
  obtain ⟨c, hc, hsum⟩ := hspan d m hm
  refine ⟨c, ?_, hsum.symm⟩
  intro i
  have hsub : d + -deg i = d - deg i := by omega
  rw [hsub]
  exact hc i

/-! ## Section 3: Part 2 — Single uniform twist surjection onto any mixed twist -/

private lemma exists_deg_generators_concat {S : Type u} [CommRing S] {r : ℕ}
    (G : StdGradedRing S r) (d : ℕ) (K : ℕ) (m : Fin K → S)
    (hm : ∀ a, G.homog (d : ℤ) (m a))
    (hspan : ∀ e : ℤ, (d : ℤ) ≤ e → ∀ s : S, G.homog e s →
      ∃ c : Fin K → S, (∀ a, G.homog (e - (d : ℤ)) (c a)) ∧ s = Finset.univ.sum fun a => c a * m a) :
    ∀ (q : ℕ) (w : Fin q → S), (∀ j, G.homog 1 (w j)) →
      ∃ (K' : ℕ) (m' : Fin K' → S),
        (∀ a, G.homog ((d : ℤ) + 1) (m' a)) ∧
        (∀ (e : ℤ), (d : ℤ) + 1 ≤ e → ∀ (u : Fin q → S), (∀ j, G.homog (e - 1) (u j)) →
          ∃ c : Fin K' → S, (∀ a, G.homog (e - ((d : ℤ) + 1)) (c a)) ∧
            (Finset.univ.sum fun j => u j * w j) = Finset.univ.sum fun a => c a * m' a)
  | 0, _, _ =>
    ⟨0, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
      fun _ _ _ _ => ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a, by simp⟩⟩
  | q + 1, w, hw => by
    obtain ⟨K₁, m₁, hm₁, hspan₁⟩ :=
      exists_deg_generators_concat G d K m hm hspan q (fun j => w j.succ) (fun j => hw j.succ)
    let m' : Fin (K + K₁) → S := Fin.addCases (fun a => m a * w 0) m₁
    refine ⟨K + K₁, m', ?_, ?_⟩
    · intro idx
      refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
      · dsimp only [m']; rw [Fin.addCases_left]; exact G.homog_mul (hm a) (hw 0)
      · dsimp only [m']; rw [Fin.addCases_right]; exact hm₁ b
    · intro e he u hu
      have he' : (d : ℤ) ≤ e - 1 := by omega
      obtain ⟨c₀, hc₀, hu₀⟩ := hspan (e - 1) he' (u 0) (hu 0)
      obtain ⟨c₁, hc₁, hu₁⟩ := hspan₁ e he (fun j => u j.succ) (fun j => hu j.succ)
      refine ⟨Fin.addCases c₀ c₁, ?_, ?_⟩
      · intro idx
        refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
        · dsimp only
          rw [Fin.addCases_left]
          have heq : e - ((d : ℤ) + 1) = (e - 1) - (d : ℤ) := by omega
          rw [heq]
          exact hc₀ a
        · dsimp only
          rw [Fin.addCases_right]
          exact hc₁ b
      · rw [Fin.sum_univ_succ, Fin.sum_univ_add, hu₀, hu₁, Finset.sum_mul]
        congr 1
        · apply Finset.sum_congr rfl
          intro a _
          dsimp only [m']
          rw [Fin.addCases_left, Fin.addCases_left, mul_assoc]
        · apply Finset.sum_congr rfl
          intro b _
          dsimp only [m']
          rw [Fin.addCases_right, Fin.addCases_right]

private lemma exists_deg_generators {S : Type u} [CommRing S] {r : ℕ} (G : StdGradedRing S r) :
    ∀ d : ℕ, ∃ (K : ℕ) (m : Fin K → S),
      (∀ a, G.homog (d : ℤ) (m a)) ∧
      (∀ e : ℤ, (d : ℤ) ≤ e → ∀ s : S, G.homog e s →
        ∃ c : Fin K → S, (∀ a, G.homog (e - (d : ℤ)) (c a)) ∧
          s = Finset.univ.sum fun a => c a * m a)
  | 0 => by
    refine ⟨1, fun _ => 1, fun _ => G.homog_one, fun e _ s hs => ?_⟩
    refine ⟨fun _ => s, fun _ => by simpa using hs, ?_⟩
    simp
  | d + 1 => by
    obtain ⟨K, m, hm, hspan⟩ := exists_deg_generators G d
    obtain ⟨K', m', hm', hspan'⟩ :=
      exists_deg_generators_concat G d K m hm hspan (r + 1) G.gen G.gen_deg
    refine ⟨K', m', fun a => by simpa [Nat.cast_succ] using hm' a, fun e he s hs => ?_⟩
    have he1 : (d : ℤ) + 1 ≤ e := by simpa [Nat.cast_succ] using he
    let e' : ℕ := (e - 1).toNat
    have he'_eq : ((e' : ℤ) + 1) = e := by
      dsimp only [e']
      omega
    have hs' : G.homog ((e' : ℤ) + 1) s := he'_eq.symm ▸ hs
    obtain ⟨u, hu, hsu⟩ := G.gen_deg1 e' s hs'
    have hu' : ∀ j, G.homog (e - 1) (u j) := by
      intro j
      have : (e' : ℤ) = e - 1 := by omega
      exact this ▸ hu j
    obtain ⟨c, hc, hcu⟩ := hspan' e he1 u hu'
    refine ⟨c, fun a => by simpa [Nat.cast_succ] using hc a, hsu.trans hcu⟩

private lemma exists_uniform_twist_onto_mixed {S : Type u} [CommRing S] {r : ℕ}
    (G : StdGradedRing S r) :
    ∀ (k : ℕ) (n : Fin k → ℤ) (N : ℤ), (∀ i, N ≤ n i) →
      ∃ (K : ℕ) (g : GradedHom (twistDirectSum G (fun _ : Fin K => N)) (twistDirectSum G n)),
        IsEventuallySurj g
  | 0, n, N, _ => by
    let g : GradedHom (twistDirectSum G (fun _ : Fin 0 => N)) (twistDirectSum G n) :=
      { toFun := fun _ i => Fin.elim0 i
        map_add := fun _ _ => funext fun i => Fin.elim0 i
        map_smul := fun _ _ => funext fun i => Fin.elim0 i
        map_homog := fun _ i => Fin.elim0 i }
    refine ⟨0, g, 0, fun _ _ _ _ => ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a, funext fun i => Fin.elim0 i⟩⟩
  | k + 1, n, N, hle => by
    let d₀_nat : ℕ := (n 0 - N).toNat
    have hd₀_eq : (d₀_nat : ℤ) = n 0 - N := by
      have h0 : N ≤ n 0 := hle 0
      dsimp only [d₀_nat]
      omega
    obtain ⟨K₀, m₀, hm₀, hspan₀⟩ := exists_deg_generators G d₀_nat
    obtain ⟨K₁, g₁, d₁, hg₁⟩ :=
      exists_uniform_twist_onto_mixed G k (fun i => n i.succ) N (fun i => hle i.succ)
    let splitL : (Fin (K₀ + K₁) → S) → (Fin K₀ → S) := fun p a => p (Fin.castAdd K₁ a)
    let splitR : (Fin (K₀ + K₁) → S) → (Fin K₁ → S) := fun p b => p (Fin.natAdd K₀ b)
    let g : GradedHom (twistDirectSum G (fun _ : Fin (K₀ + K₁) => N)) (twistDirectSum G n) :=
      { toFun := fun p =>
          Fin.cases (Finset.univ.sum fun a : Fin K₀ => splitL p a * m₀ a) (g₁.toFun (splitR p))
        map_add := fun x y => by
          funext i
          refine Fin.cases ?_ ?_ i
          · change (Finset.univ.sum fun a : Fin K₀ => (x (Fin.castAdd K₁ a) + y (Fin.castAdd K₁ a)) * m₀ a) =
              (Finset.univ.sum fun a : Fin K₀ => x (Fin.castAdd K₁ a) * m₀ a) +
              (Finset.univ.sum fun a : Fin K₀ => y (Fin.castAdd K₁ a) * m₀ a)
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro a _
            exact add_mul _ _ _
          · intro j
            change g₁.toFun (fun b => x (Fin.natAdd K₀ b) + y (Fin.natAdd K₀ b)) j =
              g₁.toFun (splitR x) j + g₁.toFun (splitR y) j
            exact congrFun (g₁.map_add (splitR x) (splitR y)) j
        map_smul := fun s x => by
          funext i
          refine Fin.cases ?_ ?_ i
          · change (Finset.univ.sum fun a : Fin K₀ => (s * x (Fin.castAdd K₁ a)) * m₀ a) =
              s * (Finset.univ.sum fun a : Fin K₀ => x (Fin.castAdd K₁ a) * m₀ a)
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            exact mul_assoc _ _ _
          · intro j
            change g₁.toFun (fun b => s * x (Fin.natAdd K₀ b)) j = s * g₁.toFun (splitR x) j
            exact congrFun (g₁.map_smul s (splitR x)) j
        map_homog := fun {d p} hp => by
          intro i
          refine Fin.cases ?_ ?_ i
          · change G.homog (d + n 0) (Finset.univ.sum fun a : Fin K₀ => splitL p a * m₀ a)
            apply homog_ring_sum G
            intro a _
            have hpa : G.homog (d + N) (splitL p a) := hp (Fin.castAdd K₁ a)
            have hmul := G.homog_mul hpa (hm₀ a)
            have hdeg : (d + N) + (d₀_nat : ℤ) = d + n 0 := by omega
            rwa [hdeg] at hmul
          · intro j
            change G.homog (d + n j.succ) (g₁.toFun (splitR p) j)
            have hpR : (twistDirectSum G (fun _ : Fin K₁ => N)).homog d (splitR p) :=
              fun b => hp (Fin.natAdd K₀ b)
            exact g₁.map_homog hpR j }
    refine ⟨K₀ + K₁, g, max (-N) d₁, fun d hd f hf => ?_⟩
    have hd_N : -N ≤ d := le_trans (le_max_left _ _) hd
    have hd_1 : d₁ ≤ d := le_trans (le_max_right _ _) hd
    have he0 : (d₀_nat : ℤ) ≤ d + n 0 := by omega
    obtain ⟨p₀, hp₀, hsum₀⟩ := hspan₀ (d + n 0) he0 (f 0) (hf 0)
    have hfR : (twistDirectSum G (fun i : Fin k => n i.succ)).homog d (fun i => f i.succ) :=
      fun i => hf i.succ
    obtain ⟨p₁, hp₁, hg₁p₁⟩ := hg₁ d hd_1 (fun i => f i.succ) hfR
    let p₁' : Fin K₁ → S := p₁
    refine ⟨Fin.addCases p₀ p₁', ?_, ?_⟩
    · intro idx
      refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
      · change G.homog (d + N) (Fin.addCases p₀ p₁' (Fin.castAdd K₁ a))
        rw [Fin.addCases_left]
        have hdeg : d + N = (d + n 0) - (d₀_nat : ℤ) := by omega
        rw [hdeg]
        exact hp₀ a
      · change G.homog (d + N) (Fin.addCases p₀ p₁' (Fin.natAdd K₀ b))
        rw [Fin.addCases_right]
        exact hp₁ b
    · funext i
      refine Fin.cases ?_ ?_ i
      · change (Finset.univ.sum fun a : Fin K₀ => Fin.addCases p₀ p₁' (Fin.castAdd K₁ a) * m₀ a) = f 0
        have hsub : (Finset.univ.sum fun a : Fin K₀ => Fin.addCases p₀ p₁' (Fin.castAdd K₁ a) * m₀ a) =
            Finset.univ.sum fun a : Fin K₀ => p₀ a * m₀ a := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Fin.addCases_left]
        rw [hsub, ← hsum₀]
      · intro j
        change g₁.toFun (fun b => Fin.addCases p₀ p₁' (Fin.natAdd K₀ b)) j = f j.succ
        have hR : (fun b : Fin K₁ => Fin.addCases p₀ p₁' (Fin.natAdd K₀ b)) = p₁ :=
          funext fun b => Fin.addCases_right b
        rw [hR]
        exact congrFun hg₁p₁ j

/-! ## Section 4: Lower bound for finite integer tuples & Part 4 sharpness -/

private lemma exists_lower_bound :
    ∀ (k : ℕ) (n : Fin k → ℤ), ∃ N : ℤ, ∀ i : Fin k, N ≤ n i
  | 0, _ => ⟨0, fun i => Fin.elim0 i⟩
  | k + 1, n => by
    obtain ⟨N₁, hN₁⟩ := exists_lower_bound k (fun i => n i.succ)
    refine ⟨min (n 0) N₁, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · exact min_le_left _ _
    · intro j; exact le_trans (min_le_right _ _) (hN₁ j)

private lemma part4_sharpness {S : Type u} [CommRing S] {r : ℕ} (G : StdGradedRing S r)
    (h10 : (1 : S) ≠ 0) (N : ℤ) (K : ℕ)
    (f : GradedHom (twistDirectSum G (fun _ : Fin K => N))
      (twistDirectSum G (fun i : Fin 2 => if i.1 = 0 then (0 : ℤ) else 1))) :
    ¬ IsGradedSurj f := by
  intro hsurj
  rcases le_or_gt N 0 with hNle | hNgt
  · -- Case `N ≤ 0`: `(0, 1)` of degree `-1` in `S(0) ⊕ S(1)` has no preimage in `S(N)^{⊕ K}`.
    let m₀ : Fin 2 → S := fun i => if i.1 = 0 then 0 else 1
    have hm₀ : (twistDirectSum G (fun i : Fin 2 => if i.1 = 0 then (0 : ℤ) else 1)).homog (-1) m₀ := by
      intro i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun x => Fin.elim0 x) j) i
      · change G.homog (-1 + 0) 0
        exact G.homog_zero _
      · change G.homog (-1 + 1) 1
        simpa using G.homog_one
    obtain ⟨p, hp, hfp⟩ := hsurj (-1) m₀ hm₀
    have hp0 : p = (twistDirectSum G (fun _ : Fin K => N)).addCommGroup.zero := by
      funext a
      have hpa : G.homog (-1 + N) (p a) := hp a
      have hlt : -1 + N < 0 := by omega
      exact G.homog_neg_eq_zero hlt hpa
    rw [hp0, map_zero' f] at hfp
    have h1 : (0 : S) = 1 := congrFun hfp 1
    exact h10 h1.symm
  · -- Case `N > 0`: every basis vector `e_a` of `S(N)^{⊕ K}` has degree `-N`, so `f(e_a) 0 = 0`,
    -- hence `(f p) 0 = 0` for all `p`, contradicting surjectivity onto `(1, 0)` of degree `0`.
    let m₁ : Fin 2 → S := fun i => if i.1 = 0 then 1 else 0
    have hm₁ : (twistDirectSum G (fun i : Fin 2 => if i.1 = 0 then (0 : ℤ) else 1)).homog 0 m₁ := by
      intro i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun x => Fin.elim0 x) j) i
      · change G.homog (0 + 0) 1
        simpa using G.homog_one
      · change G.homog (0 + 1) 0
        exact G.homog_zero _
    obtain ⟨p, _, hfp⟩ := hsurj 0 m₁ hm₁
    let P := twistDirectSum G (fun _ : Fin K => N)
    let Q := twistDirectSum G (fun i : Fin 2 => if i.1 = 0 then (0 : ℤ) else 1)
    let e : Fin K → (Fin K → S) := fun a b => if b = a then 1 else 0
    have he_homog : ∀ a : Fin K, P.homog (-N) (e a) := by
      intro a b
      dsimp only [P, twistDirectSum, e]
      by_cases hba : b = a
      · rw [if_pos hba]
        have : -N + N = 0 := by omega
        rw [this]
        exact G.homog_one
      · rw [if_neg hba]
        exact G.homog_zero _
    have hfe0 : ∀ a : Fin K, f.toFun (e a) 0 = 0 := by
      intro a
      have hfa : Q.homog (-N) (f.toFun (e a)) := f.map_homog (he_homog a)
      have hfa0 : G.homog (-N + 0) (f.toFun (e a) 0) := hfa 0
      have hlt : -N + 0 < 0 := by omega
      exact G.homog_neg_eq_zero hlt hfa0
    let p' : Fin K → S := p
    have hp_decomp : p = @Finset.sum _ _ P.addCommGroup.toAddCommMonoid Finset.univ
        (fun a : Fin K => P.smul (p' a) (e a)) := by
      funext b
      change p' b = (Finset.univ.sum fun a : Fin K => (fun i : Fin K => p' a * e a i)) b
      rw [pi_sum_apply]
      rw [Finset.sum_eq_single b]
      · simp [e]
      · intro a _ hne
        simp [e, Ne.symm hne]
      · intro h; exact False.elim (h (Finset.mem_univ b))
    have hfp0 : f.toFun p 0 = 0 := by
      rw [hp_decomp, map_finset_sum' f]
      let g : Fin K → Fin 2 → S := fun a => f.toFun (P.smul (p' a) (e a))
      change (Finset.univ.sum g) 0 = 0
      rw [pi_sum_apply]
      apply Finset.sum_eq_zero
      intro a _
      have hsm : f.toFun (P.smul (p a) (e a)) 0 = p a * f.toFun (e a) 0 :=
        congrFun (f.map_smul (p a) (e a)) 0
      dsimp only [g, p']
      rw [hsm, hfe0 a, mul_zero]
    have h01 : (0 : S) = 1 := hfp0.symm.trans (congrFun hfp 0)
    exact h10 h01.symm

end OMA.P_mo_296423

theorem OMA.solution : type_of% @OMA.S_mo_296423.main := by
  intro S _ r G
  open OMA.S_mo_296423 OMA.P_mo_296423 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M hM
    exact part1_mixed_surj G M hM
  · intro k n N hle
    obtain ⟨K, g, hg⟩ := exists_uniform_twist_onto_mixed G k n N hle
    exact ⟨K, g, hg, isProjSurj_of_isEventuallySurj hg⟩
  · intro M hM
    obtain ⟨k, n, f, hf⟩ := part1_mixed_surj G M hM
    obtain ⟨N, hN⟩ := exists_lower_bound k n
    obtain ⟨K, g, hg⟩ := exists_uniform_twist_onto_mixed G k n N hN
    have hfg : IsEventuallySurj (compHom f g) := isEventuallySurj_comp_gradedSurj hf hg
    exact ⟨N, K, compHom f g, hfg, isProjSurj_of_isEventuallySurj hfg⟩
  · intro h10 N K f
    exact part4_sharpness G h10 N K f
