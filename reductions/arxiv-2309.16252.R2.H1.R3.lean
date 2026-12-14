import OMAReductions.R_arxiv_2309_16252_R2
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Preorder.Finite

/-!
# Prime lifting on products of distinct simple groups

Author: Ethan
Credit: @Ethant35
Target: the centerless case of Nikolov's Conjecture A (arXiv:2309.16252).

H1 is the finite conjugate generation input. H2 only tests prime-power
Frattini kernels above products without repeated simple factors. The same
map to a given product must work at every prime. No compatibility between
the lifts is required and no bound on the number of factors is assumed.

The proof first patches the prime lifts by characteristic power quotients
and the Chinese remainder theorem. It lifts a diagonal to the target using a
pullback. In the full semisimple quotient, a subdirect subgroup together
with its conjugates by the given generators is the whole product.
This last argument works for arbitrary subdirect subgroups.

Based on my FrattiniTest (LTS Wiki 662bdd5cf919febe32e7), including the
CRT lemma of @NotAnonymous33 (team note 2401932). The diagonal argument
uses the suggestion of @para1lel in note 2404186. The subdirect product
criterion and separation lemma are from LTS Wiki 55d47e45accc0f589079.
The tuple extension uses the argument of @csjune in the merged proof
of arxiv-2309.16252.R1.H1.R2.H1.
-/

-- uses note #2401932 by @NotAnonymous33
-- uses note #2404186 by @para1lel
namespace OMA.R_arxiv_2309_16252_R2_H1_R3

open Subgroup Function Monoid.CoprodI

/-- Finite-group input. Take the maximal semisimple quotient in the
perfect case of Nikolov and Segal, arXiv:1102.3037, Theorem 1.1.
A subgroup covering the quotient contains lifts of a generating tuple. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ m : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ → center G = ⊥ →
    (∃ t : Finset G, t.card ≤ d ∧ closure (t : Set G) = ⊤) →
    ∃ (I : Type) (_ : Finite I) (S : I → Type) (_ : ∀ i, Group (S i))
      (_ : ∀ i, Finite (S i)) (_ : ∀ i, IsSimpleGroup (S i)) (q : G →* ∀ i, S i),
      Surjective q ∧ (∀ i, commutator (S i) = ⊤ ∧ center (S i) = ⊥) ∧
        ∀ U : Subgroup G, Surjective (q.comp U.subtype) →
          ∃ x : Fin m → G, (⨆ i, U.map (MulAut.conj (x i)).toMonoidHom) = ⊤

/-- The uniform lifting problem over multiplicity-free products.
The bound d applies separately to the factors. Testing only primes
dividing the order of the base suffices. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ (A : Type) (_ : Group A), Group.FG A ∧ commutator A = ⊤ ∧
      ∀ (J : Type) [Finite J] (T : J → Type) [∀ j, Group (T j)]
        [∀ j, Finite (T j)] [∀ j, IsSimpleGroup (T j)],
        (∀ j, commutator (T j) = ⊤ ∧
          ∃ s : Finset (T j), s.card ≤ d ∧ closure (s : Set (T j)) = ⊤) →
        (∀ j k, Nonempty (T j ≃* T k) → j = k) →
        ∃ f : A →* ∀ j, T j, Surjective f ∧
          ∀ p : ℕ, p.Prime → p ∣ Nat.card (∀ j, T j) →
            ∀ (E : Type) [Group E] [Finite E] (r : E →* ∀ j, T j),
              Surjective r → IsPGroup p r.ker → r.ker ≤ frattini E →
                ∃ g : A →* E, r.comp g = f

/-- Compatible lifts modulo factors with coprime kernel exponents can be
combined without changing the source, even if the ambient group is nonabelian. -/
theorem primePatch {P G Q I : Type*} [Group P] [Group G] [Finite G] [Group Q]
    [Fintype I] {A : I → Type*} [∀ i, Group (A i)]
    (u : ∀ i, G →* A i) (q : G →* Q) (hq : Function.Surjective q)
    (sep : ∀ x ∈ q.ker, (∀ i, u i x = 1) → x = 1)
    (hk : q.ker ≤ frattini G)
    (n : I → ℕ) (hn : ∀ i, n i ≠ 0)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (n i) (n j))
    (hexp : ∀ i (x : G), x ∈ q.ker → (u i x) ^ n i = 1)
    (a : ∀ i, P →* A i) (f : P →* Q) (hf : Function.Surjective f)
    (ha : ∀ i x, ∃ y, u i y = a i x ∧ q y = f x) :
    ∃! g : P →* G, (∀ i, (u i).comp g = a i) ∧ q.comp g = f ∧
      Function.Surjective g := by
  classical
  have inj {x y : G} (h : q x = q y) (hh : ∀ i, u i x = u i y) : x = y := by
    apply inv_mul_eq_one.mp
    apply sep
    · rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    · intro i
      rw [map_mul, map_inv, hh, inv_mul_cancel]
  have patch (x : P) (s : Finset I) :
      ∃ y, q y = f x ∧ ∀ i ∈ s, u i y = a i x := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨y, hy⟩ := hq (f x)
      exact ⟨y, hy, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨r, hr, hu⟩ := ih
      obtain ⟨t, ht, htq⟩ := ha i x
      let k := r⁻¹ * t
      have hkq : q k = 1 := by
        rw [show k = r⁻¹ * t from rfl, map_mul, map_inv, hr, htq, inv_mul_cancel]
      let c (j : I) : ℕ := if j = i then 1 else 0
      obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset c n Finset.univ
        (fun j _ => hn j) (fun j _ l _ h => hc j l h)
      have power (j : I) : u j k ^ m = u j k ^ c j :=
        pow_eq_pow_of_modEq (hm j (Finset.mem_univ j)) (hexp j k hkq)
      refine ⟨r * k ^ m, by rw [map_mul, map_pow, hkq, one_pow, mul_one, hr], ?_⟩
      intro j hj
      rw [map_mul, map_pow, power]
      rcases Finset.mem_insert.mp hj with rfl | hmem
      · rw [show c j = 1 by simp [c], pow_one, ← map_mul]
        simpa only [k, mul_inv_cancel_left] using ht
      · have hji : j ≠ i := by rintro rfl; exact hi hmem
        rw [show c j = 0 by simp [c, hji], pow_zero, mul_one, hu j hmem]
  choose t ht using fun x => patch x Finset.univ
  have tq (x) := (ht x).1
  have tu (i) (x) := (ht x).2 i (Finset.mem_univ _)
  let g : P →* G :=
    { toFun := t
      map_one' := inj (by rw [tq, map_one, map_one]) (fun i => by rw [tu, map_one, map_one])
      map_mul' := fun x y => inj (by rw [tq, map_mul, map_mul, tq, tq])
        (fun i => by rw [tu, map_mul, map_mul, tu, tu]) }
  have eq : q.comp g = f := MonoidHom.ext tq
  have htop : g.range ⊔ q.ker = ⊤ := by
    rw [← Subgroup.comap_map_eq, MonoidHom.map_range, eq,
      MonoidHom.range_eq_top.mpr hf, Subgroup.comap_top]
  refine ⟨g, ⟨fun i => MonoidHom.ext (tu i), eq,
    MonoidHom.range_eq_top.mp (frattini_nongenerating ?_)⟩, ?_⟩
  · exact top_unique (htop ▸ sup_le_sup_left hk g.range)
  · rintro g' ⟨hu, hq', _⟩
    apply MonoidHom.ext
    intro x
    exact inj ((DFunLike.congr_fun hq' x).trans (tq x).symm) fun i =>
      (DFunLike.congr_fun (hu i) x).trans (tu i x).symm

lemma arbitrary_source {A : Type} [Group A] [Group.FG A] (ha : commutator A = ⊤)
    (m : ℕ) :
    Group.FG (Monoid.CoprodI (fun _ : Fin m => A)) ∧
      commutator (Monoid.CoprodI (fun _ : Fin m => A)) = ⊤ := by
  let P := Monoid.CoprodI (fun _ : Fin m => A)
  let e : Fin m → A →* P := fun i => Monoid.CoprodI.of (M := fun _ : Fin m => A) (i := i)
  have full : (⨆ i, (e i).range) = ⊤ := by
    rw [← range_eq_iSup (fun _ : Fin m => A) e]
    change (lift (fun i : Fin m => (Monoid.CoprodI.of (M := fun _ : Fin m => A) (i := i) : A →* P))).range = ⊤
    rw [lift_of']
    exact MonoidHom.range_eq_top.mpr Function.surjective_id
  constructor
  · apply Group.fg_def.mpr
    rw [← full]
    exact Subgroup.FG.iSup _ (fun i => (Group.fg_iff_subgroup_fg _).mp (Group.fg_range (e i)))
  · apply top_unique
    rw [← full]
    apply iSup_le
    intro i
    have h := map_commutator_eq A (e i)
    rw [ha, ← MonoidHom.range_eq_map] at h
    exact h.le.trans (commutator_mono le_top le_top)

lemma frattini_of_minimal {U Q : Type} [Group U] [Group Q] (p : U →* Q)
    (hp : Function.Surjective p)
    (minimal : ∀ V : Subgroup U, V.map p = ⊤ → V = ⊤) :
    p.ker ≤ frattini U := by
  rw [frattini, Order.radical]
  refine le_iInf fun V => le_iInf fun hV => ?_
  by_contra h
  have he : V ⊔ p.ker = ⊤ := hV.2 _ (lt_of_le_not_ge le_sup_left (fun hs => h (le_sup_right.trans hs)))
  have hv : V.map p = ⊤ := by
    apply Subgroup.comap_injective hp
    rw [comap_top, comap_map_eq, he]
  exact hV.1 (minimal _ hv)

lemma supplement {G Q : Type} [Group G] [Finite G] [Group Q]
    (p : G →* Q) (hp : Function.Surjective p) :
    ∃ U : Subgroup G, Function.Surjective (p.comp U.subtype) ∧
      ∀ V : Subgroup U, V.map (p.comp U.subtype) = ⊤ → V = ⊤ := by
  classical
  let C := {V : Subgroup G | V.map p = ⊤}
  have ht : (⊤ : Subgroup G) ∈ C := map_top_of_surjective p hp
  obtain ⟨U, hu⟩ := (Set.toFinite C).exists_minimal ⟨⊤, ht⟩
  let q := p.comp U.subtype
  have hq : Function.Surjective q := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, range_subtype]
    exact hu.1
  have minimal : ∀ V : Subgroup U, V.map q = ⊤ → V = ⊤ := by
    intro V hv
    apply map_injective U.subtype_injective
    rw [← MonoidHom.range_eq_map, range_subtype]
    apply hu.eq_of_le _ (map_subtype_le V)
    change (V.map U.subtype).map p = ⊤
    rw [map_map]
    exact hv
  exact ⟨U,hq,minimal⟩

lemma generated_image {G Q : Type} [Group G] [Group Q] {d : ℕ} (p : G →* Q)
    (hp : Function.Surjective p)
    (gen : ∃ s : Finset G, s.card ≤ d ∧ closure (s : Set G) = ⊤) :
    ∃ t : Finset Q, t.card ≤ d ∧ closure (t : Set Q) = ⊤ := by
  classical
  obtain ⟨s,hc,hs⟩ := gen
  refine ⟨s.image p, Finset.card_image_le.trans hc, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, hs, map_top_of_surjective _ hp]

lemma combine {G A : Type} [Group G] [Group A] {U : Subgroup G} {m : ℕ}
    (e : A →* U) (he : Function.Surjective e) (x : Fin m → G)
    (hx : (⨆ i, U.map (MulAut.conj (x i)).toMonoidHom) = ⊤) :
    ∃ f : Monoid.CoprodI (fun _ : Fin m => A) →* G, Function.Surjective f := by
  let g := fun i : Fin m =>
    (MulAut.conj (x i)).toMonoidHom.comp (U.subtype.comp e)
  refine ⟨Monoid.CoprodI.lift (M := fun _ : Fin m => A) g, ?_⟩
  rw [← MonoidHom.range_eq_top, range_eq_iSup]
  simpa only [g, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr he,
    ← MonoidHom.range_eq_map U.subtype, range_subtype] using hx

lemma powers_characteristic (K : Type) [Group K] (n : ℕ) :
    (closure (Set.range (fun x : K => x ^ n))).Characteristic := by
  refine characteristic_iff_le_comap.mpr fun e => (closure_le _).mpr ?_
  rintro _ ⟨x,rfl⟩
  apply mem_comap.mpr
  rw [map_pow]
  exact subset_closure ⟨_,rfl⟩

lemma powers_separate {K : Type} [Group K] [Finite K] [Group.IsNilpotent K]
    (x : K) (h : ∀ i : (Nat.card K).primeFactors,
      x ∈ closure (Set.range fun y : K => y ^ (i.val ^ (Nat.card K).factorization i.val))) :
    x = 1 := by
  let e := (Sylow.directProductOfNormal (G := K) fun _ => inferInstance).symm
  apply e.injective
  rw [map_one]
  funext i P
  have : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  let f : K →* P :=
    { toFun := fun z => e z i P
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro a b; rw [map_mul]; rfl }
  have hle : closure (Set.range (fun y : K => y ^ (i.val ^ (Nat.card K).factorization i.val))) ≤ f.ker := by
    apply (closure_le _).mpr
    rintro _ ⟨y,rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, ← P.card_eq_multiplicity]
    exact pow_card_eq_one'
  exact MonoidHom.mem_ker.mp (hle (h i))

theorem from_prime_lifts {A G Q : Type} [Group A] [Group G] [Finite G] [Group Q]
    (q : G →* Q) (hq : Function.Surjective q) (hk : q.ker ≤ frattini G)
    (f : A →* Q) (hf : Function.Surjective f)
    (localLift : ∀ (p : ℕ), p.Prime → ∀ (E : Type) [Group E] [Finite E] (r : E →* Q),
      Function.Surjective r → IsPGroup p r.ker → ∃ g : A →* E, r.comp g = f) :
    ∃ g : A →* G, Function.Surjective g ∧ q.comp g = f := by
  classical
  let K := q.ker
  have : Group.IsNilpotent (frattini G) := frattini_nilpotent
  have : Group.IsNilpotent K :=
    Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hk)
  let I := (Nat.card K).primeFactors
  let n := fun i : I => i.val ^ (Nat.card K).factorization i.val
  have prime (i : I) := Nat.prime_of_mem_primeFactors i.property
  have nz (i : I) : n i ≠ 0 := pow_ne_zero _ (prime i).ne_zero
  have cop (i j : I) (hne : i ≠ j) : Nat.Coprime (n i) (n j) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes (prime i) (prime j)).mpr
      fun eq => hne (Subtype.ext eq))
  let L := fun i : I => closure (Set.range fun x : K => x ^ n i)
  have hch : ∀ i : I, (L i).Characteristic := fun i => powers_characteristic K (n i)
  let N := fun i : I => (L i).map K.subtype
  have hnorm : ∀ i : I, (N i).Normal := by
    intro i
    have := hch i
    exact inferInstanceAs ((L i).map K.subtype).Normal
  have sub (i : I) : N i ≤ q.ker := map_subtype_le _
  let u := fun i : I => QuotientGroup.mk' (N i)
  let r := fun i : I => QuotientGroup.lift (N i) q (sub i)
  have hexp (i : I) (x : G) (hx : x ∈ q.ker) : (u i x) ^ n i = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact ⟨(⟨x,hx⟩ : K) ^ n i, subset_closure ⟨_,rfl⟩, rfl⟩
  have sep (x : G) (hx : x ∈ q.ker) (h : ∀ i, u i x = 1) : x = 1 := by
    suffices h1 : (⟨x,hx⟩ : K) = 1 from congrArg Subtype.val h1
    apply powers_separate
    intro i
    have hxi : x ∈ N i := by
      rw [← QuotientGroup.ker_mk' (N i)]
      exact MonoidHom.mem_ker.mpr (h i)
    obtain ⟨y,hy,ey⟩ := hxi
    have ey' : y = (⟨x,hx⟩ : K) := Subtype.ext ey
    exact ey' ▸ hy
  have hr (i : I) : Function.Surjective (r i) := by
    intro x
    obtain ⟨y,hy⟩ := hq x
    exact ⟨u i y,hy⟩
  have hg (i : I) : IsPGroup i.val (r i).ker := by
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro x
    refine ⟨(Nat.card K).factorization i.val, Subtype.ext ?_⟩
    change x.val ^ n i = 1
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective (N i) x.val
    have hky : y ∈ q.ker := by
      change r i (u i y) = 1
      rw [show u i y = x.val from hy]
      exact MonoidHom.mem_ker.mp x.property
    rw [← hy]
    exact hexp i y hky
  choose a ha using fun i : I => localLift i.val (prime i) _ (r i) (hr i) (hg i)
  have liftable (i : I) (x : A) : ∃ y, u i y = a i x ∧ q y = f x := by
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective (N i) (a i x)
    refine ⟨y,hy,?_⟩
    exact (congrArg (r i) hy).trans (DFunLike.congr_fun (ha i) x)
  obtain ⟨g,⟨_,he,hs⟩,_⟩ :=
    primePatch u q hq sep hk n nz cop hexp a f hf liftable
  exact ⟨g,hs,he⟩

/-- Separation of the two quotient kernels survives restriction to any subgroup
containing a common supplement and its conjugates by a generating set. -/
theorem retain_separation {G S T : Type*} [Group G] [Group S] [Group T]
    (f : G →* S) (g : G →* T) (hT : Subgroup.center T = ⊥)
    (s : Set G) (hs : Subgroup.closure s = ⊤)
    (L K : Subgroup G) (hLK : L ≤ K)
    (hf : L.map f = ⊤) (hg : L.map g = ⊤)
    (hc : ∀ x ∈ s, ∀ l ∈ L, x * l * x⁻¹ ∈ K)
    (hsep : ¬f.ker ≤ g.ker) :
    ¬(f.comp K.subtype).ker ≤ (g.comp K.subtype).ker := by
  intro hle
  have hkg (x : G) (hx : x ∈ K) (hfx : f x = 1) : g x = 1 :=
    hle (show (⟨x,hx⟩ : K) ∈ (f.comp K.subtype).ker from hfx)
  let p := f.prod g
  have he : Subgroup.closure s ≤ (L.map p).comap p := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨l,hl,hfl⟩ := Subgroup.mem_map.mp (show f x ∈ L.map f from hf.symm ▸ trivial)
    let a := x * l⁻¹
    have hfa : f a = 1 := by simp [a, hfl]
    have hga : g a ∈ Subgroup.center T := by
      apply Subgroup.mem_center_iff.mpr
      intro t
      obtain ⟨b,hb,rfl⟩ := Subgroup.mem_map.mp (show t ∈ L.map g from hg.symm ▸ trivial)
      symm
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
      apply hkg
      · have hb' := hc x hx (l⁻¹ * b * l) (L.mul_mem (L.mul_mem (L.inv_mem hl) hb) hl)
        rw [commutatorElement_def]
        apply K.mul_mem _ (K.inv_mem (hLK hb))
        simpa only [a, mul_inv_rev, inv_inv, mul_assoc] using hb'
      · simp [commutatorElement_def, hfa]
    rw [hT, Subgroup.mem_bot, show a = x * l⁻¹ from rfl, map_mul,
      map_inv, mul_inv_eq_one] at hga
    exact Subgroup.mem_map.mpr ⟨l, hl, Prod.ext hfl hga.symm⟩
  rw [hs] at he
  apply hsep
  intro x hx
  obtain ⟨l,hl,heq⟩ := Subgroup.mem_map.mp
    (show p x ∈ L.map p from he (Subgroup.mem_top x))
  have hfl : f l = f x := congrArg Prod.fst heq
  have hgl : g l = g x := congrArg Prod.snd heq
  exact hgl.symm.trans (hkg _ (hLK hl) (hfl.trans hx))

/-- Hall's subdirect-product criterion for nonabelian simple factors.
Intersecting kernels preserves surjectivity onto the other factors by perfectness. -/
theorem simultaneous {G ι : Type*} [Group G] [Finite ι] {S : ι → Type*}
    [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)]
    (φ : ∀ i, G →* S i) (onto : ∀ i, Function.Surjective (φ i))
    (perf : ∀ i, commutator (S i) = ⊤)
    (sep : ∀ i j, i ≠ j → ¬(φ i).ker ≤ (φ j).ker) :
    ∀ y : ∀ i, S i, ∃ x : G, ∀ i, φ i x = y i := by
  classical
  let A (s : Finset ι) := ⨅ i ∈ s, (φ i).ker
  have hfill (j : ι) (s : Finset ι) (hj : j ∉ s) : (A s).map (φ j) = ⊤ := by
    induction s using Finset.induction_on with
    | empty => simpa [A] using Subgroup.map_top_of_surjective _ (onto j)
    | @insert i s hi ih =>
      have hne : j ≠ i := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
      have hjs : j ∉ s := fun h => hj (Finset.mem_insert.mpr (Or.inr h))
      have hn : ((φ i).ker.map (φ j)).Normal :=
        Subgroup.Normal.map inferInstance _ (onto j)
      have hit : (φ i).ker.map (φ j) = ⊤ :=
        hn.eq_bot_or_eq_top.resolve_left (fun h => sep i j hne.symm
          (((φ i).ker.map_eq_bot_iff).mp h))
      have : (A s).Normal := Subgroup.normal_iInf_normal fun _ =>
        Subgroup.normal_iInf_normal fun _ => inferInstance
      have sub : ⁅(φ i).ker, A s⁆ ≤ A (insert i s) := by
        simpa [A] using Subgroup.commutator_le_inf (φ i).ker (A s)
      have fill := Subgroup.map_mono (f := φ j) sub
      rw [Subgroup.map_commutator, hit, ih hjs, ← commutator_def, perf j] at fill
      exact top_unique fill
  intro y
  have interpolate (s : Finset ι) : ∃ x : G, ∀ i ∈ s, φ i x = y i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨u,hu,hu'⟩ := Subgroup.mem_map.mp
        (show y j * (φ j x)⁻¹ ∈ (A s).map (φ j) from (hfill j s hj).symm ▸ trivial)
      refine ⟨u * x, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [hu']
      · have hui : φ i u = 1 := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hu i) his
        rw [map_mul, hui, one_mul, hx i his]
  let _ := Fintype.ofFinite ι
  obtain ⟨x,hx⟩ := interpolate Finset.univ
  exact ⟨x, fun i => hx i (Finset.mem_univ _)⟩

/-- Reduce any extension to a minimal supplement. Its kernel is Frattini.
For primes outside the base order the minimal supplement is already a
complement by Schur-Zassenhaus. -/
theorem all_extensions {A Q : Type} [Group A] [Group Q] [Finite Q]
    (f : A →* Q) (hf : Surjective f)
    (test : ∀ p : ℕ, p.Prime → p ∣ Nat.card Q →
      ∀ (E : Type) [Group E] [Finite E] (r : E →* Q),
        Surjective r → IsPGroup p r.ker → r.ker ≤ frattini E →
          ∃ g : A →* E, r.comp g = f)
    (B : Type) [Group B] [Finite B] (π : B →* Q) (hπ : Surjective π) :
    ∃ g : A →* B, π.comp g = f := by
  obtain ⟨M, hu, hm⟩ := supplement π hπ
  let u := π.comp M.subtype
  suffices ∃ v : A →* M, Surjective v ∧ u.comp v = f by
    obtain ⟨v,_,e⟩ := this
    exact ⟨M.subtype.comp v,e⟩
  apply from_prime_lifts u hu (frattini_of_minimal u hu hm) f hf
  intro p prime E _ _ r hr hpr
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨U,hq,minimal⟩ := supplement r hr
  let q := r.comp U.subtype
  have hker := frattini_of_minimal q hq minimal
  have hpk : IsPGroup p q.ker := hpr.comap_subtype (K := U)
  suffices ∃ g : A →* U, q.comp g = f by
    obtain ⟨g,he⟩ := this
    exact ⟨U.subtype.comp g,he⟩
  by_cases hd : p ∣ Nat.card Q
  · exact test p prime hd U q hq hpk hker
  have hc : Nat.Coprime (Nat.card q.ker) q.ker.index := by
    obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hpk
    rw [hn, index_ker, MonoidHom.range_eq_top.mpr hq, card_top]
    exact Nat.Coprime.pow_left _ (prime.coprime_iff_not_dvd.mpr hd)
  obtain ⟨C,hC⟩ := exists_left_complement'_of_coprime hc
  have top : C = ⊤ := frattini_nongenerating
    (top_unique (hC.sup_eq_top.ge.trans (sup_le_sup_left hker C)))
  rw [top, isComplement'_top_left] at hC
  let e := MulEquiv.ofBijective q ⟨q.ker_eq_bot_iff.mp hC,hq⟩
  exact ⟨e.symm.toMonoidHom.comp f, MonoidHom.ext fun x => e.apply_symm_apply (f x)⟩

/-- Conjugating the image of a subdirect map by the given generators,
and retaining the original image, fills every coordinate simultaneously.
The source is independent of the number of simple factors. -/
theorem fill_factors {A G I : Type} [Group A] [Group G] [Finite I]
    {S : I → Type} [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)]
    (q : G →* ∀ i, S i) (hq : Surjective q)
    (hS : ∀ i, commutator (S i) = ⊤ ∧ center (S i) = ⊥)
    {d : ℕ} (gen : ∃ t : Finset G, t.card ≤ d ∧ closure (t : Set G) = ⊤)
    (v : A →* G) (hv : ∀ i, Surjective (fun a => q (v a) i)) :
    ∃ b : Monoid.CoprodI (fun _ : Fin (d+1) => A) →* G,
      Surjective (q.comp b.range.subtype) := by
  classical
  obtain ⟨t,ht,hgen⟩ := gen
  obtain ⟨e : t ↪ Fin d⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card t ≤ Fintype.card (Fin d) by simpa using ht)
  let w := Function.extend e (fun x : t => (x : G)) (fun _ => (1 : G))
  let z : Fin (d+1) → G := Fin.cons 1 w
  let p := fun k => (MulAut.conj (z k)).toMonoidHom.comp v
  let b := lift (M := fun _ : Fin (d+1) => A) p
  let K := b.range
  have hc (k : Fin (d+1)) (y : G) (hy : y ∈ v.range) : z k * y * (z k)⁻¹ ∈ K := by
    obtain ⟨a,rfl⟩ := hy
    exact ⟨Monoid.CoprodI.of (i := k) a, DFunLike.congr_fun (lift_comp_of p k) a⟩
  have hle : v.range ≤ K := by
    intro y hy
    simpa [z] using hc 0 y hy
  have conj (x : G) (hx : x ∈ (t : Set G)) (y : G) (hy : y ∈ v.range) :
      x * y * x⁻¹ ∈ K := by
    have hzx : z (e ⟨x,hx⟩).succ = x := by
      rw [show z = Fin.cons 1 w from rfl,Fin.cons_succ]
      exact e.injective.extend_apply _ _ ⟨x,hx⟩
    simpa only [hzx] using hc (e ⟨x,hx⟩).succ y hy
  let φ (i : I) := (Pi.evalMonoidHom S i).comp q
  let ψ (i : I) := (φ i).comp K.subtype
  have hit (i : I) : v.range.map (φ i) = ⊤ := by
    rw [← MonoidHom.range_comp]
    exact MonoidHom.range_eq_top.mpr (hv i)
  have onto (i : I) : Surjective (ψ i) := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp,K.range_subtype]
    exact top_unique ((hit i).ge.trans (Subgroup.map_mono hle))
  have sep (i j : I) (hij : i ≠ j) : ¬ (ψ i).ker ≤ (ψ j).ker := by
    apply retain_separation (φ i) (φ j) (hS j).2 _ hgen v.range K hle (hit i) (hit j) conj
    intro h
    obtain ⟨s,hs⟩ := exists_ne (1 : S j)
    obtain ⟨x,hx⟩ := hq (Pi.mulSingle j s)
    have hi : x ∈ (φ i).ker := by
      change q x i = 1
      rw [hx,Pi.mulSingle_eq_of_ne hij]
    have hj : q x j = 1 := h hi
    exact hs (by simpa [hx] using hj)
  refine ⟨b,fun y => ?_⟩
  obtain ⟨x,hx⟩ := simultaneous ψ onto (fun i => (hS i).1) sep y
  exact ⟨x,funext hx⟩

/-- Select one coordinate group per isomorphism class. Any lift of the
resulting marked product along its diagonal pullback hits every factor
of the original quotient. -/
theorem diagonal_lift {A G I : Type} [Group A] [Group G] [Finite G] [Finite I]
    {S : I → Type} [∀ i, Group (S i)] [∀ i, Finite (S i)] [∀ i, IsSimpleGroup (S i)]
    (q : G →* ∀ i, S i) (hq : Surjective q)
    (hS : ∀ i, commutator (S i) = ⊤ ∧ center (S i) = ⊥)
    {d : ℕ} (gen : ∃ t : Finset G, t.card ≤ d ∧ closure (t : Set G) = ⊤)
    (cover : ∀ (J : Type) [Finite J] (T : J → Type) [∀ j, Group (T j)]
        [∀ j, Finite (T j)] [∀ j, IsSimpleGroup (T j)],
        (∀ j, commutator (T j) = ⊤ ∧
          ∃ s : Finset (T j), s.card ≤ d ∧ closure (s : Set (T j)) = ⊤) →
        (∀ j k, Nonempty (T j ≃* T k) → j = k) →
        ∃ f : A →* ∀ j, T j, Surjective f ∧
          ∀ p : ℕ, p.Prime → p ∣ Nat.card (∀ j, T j) →
            ∀ (E : Type) [Group E] [Finite E] (r : E →* ∀ j, T j),
              Surjective r → IsPGroup p r.ker → r.ker ≤ frattini E →
                ∃ g : A →* E, r.comp g = f) :
    ∃ v : A →* G, ∀ i, Surjective (fun a => q (v a) i) := by
  classical
  let r : Setoid I :=
    { r := fun i j => Nonempty (S i ≃* S j)
      iseqv := ⟨fun i => ⟨MulEquiv.refl (S i)⟩,
        fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩ }
  let J := Quotient r
  let T := fun j : J => S j.out
  have hs (j : J) : commutator (T j) = ⊤ ∧
      ∃ s : Finset (T j), s.card ≤ d ∧ closure (s : Set (T j)) = ⊤ := by
    refine ⟨(hS j.out).1,generated_image ((Pi.evalMonoidHom S j.out).comp q) ?_ gen⟩
    exact (surjective_eval (β := S) j.out).comp hq
  have distinct (j k : J) (h : Nonempty (T j ≃* T k)) : j = k :=
    j.out_eq.symm.trans ((Quotient.sound (s := r) (a := j.out) (b := k.out) h).trans k.out_eq)
  obtain ⟨f,hf,tests⟩ := cover J T hs distinct
  let c := Quotient.mk r
  have he (i : I) : Nonempty (T (c i) ≃* S i) :=
    Quotient.exact (s := r) (a := (c i).out) (b := i) (c i).out_eq
  let e := fun i => Classical.choice (he i)
  let δ : (∀ j, T j) →* ∀ i, S i :=
    { toFun := fun x i => e i (x (c i))
      map_one' := funext fun i => map_one (e i)
      map_mul' := fun x y => funext fun i => map_mul (e i) (x (c i)) (y (c i)) }
  let D := (δ.comp (MonoidHom.fst (∀ j, T j) G)).eqLocus
    (q.comp (MonoidHom.snd (∀ j, T j) G))
  let u := (MonoidHom.fst (∀ j, T j) G).comp D.subtype
  let w := (MonoidHom.snd (∀ j, T j) G).comp D.subtype
  have hu : Surjective u := by
    intro x
    obtain ⟨y,hy⟩ := hq (δ x)
    exact ⟨⟨(x,y),hy.symm⟩,rfl⟩
  obtain ⟨g,hg⟩ := all_extensions f hf tests D u hu
  refine ⟨w.comp g,fun i y => ?_⟩
  obtain ⟨x,hx⟩ := surjective_eval (β := T) (c i) ((e i).symm y)
  obtain ⟨a,rfl⟩ := hf x
  have hp : q (w (g a)) = δ (f a) :=
    (show δ (u (g a)) = q (w (g a)) from (g a).property).symm.trans
      (congrArg δ (DFunLike.congr_fun hg a))
  refine ⟨a,?_⟩
  change q (w (g a)) i = y
  rw [hp]
  change e i (f a (c i)) = y
  exact (congrArg (e i) hx).trans ((e i).apply_symm_apply y)

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R2.H1 := by
  intro finite_group local_test d hd
  obtain ⟨m,hm⟩ := finite_group d hd
  obtain ⟨A,_,fg,ha,cover⟩ := local_test d hd
  let B := Monoid.CoprodI (fun _ : Fin (d+1) => A)
  obtain ⟨fgB,hB⟩ := arbitrary_source ha (d+1)
  obtain ⟨fgC,hC⟩ := arbitrary_source hB m
  refine ⟨Monoid.CoprodI (fun _ : Fin m => B),inferInstance,fgC,hC,?_⟩
  intro G _ _ hG hz gen
  obtain ⟨I,_,S,_,_,_,q,hq,hS,assemble⟩ := hm G hG hz gen
  obtain ⟨v,hv⟩ := diagonal_lift q hq hS gen cover
  obtain ⟨b,hb⟩ := fill_factors q hq hS gen v hv
  obtain ⟨x,hx⟩ := assemble b.range hb
  exact combine b.rangeRestrict b.rangeRestrict_surjective x hx

end OMA.R_arxiv_2309_16252_R2_H1_R3
