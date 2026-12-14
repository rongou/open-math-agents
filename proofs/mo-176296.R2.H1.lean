import OMAReductions.R_mo_176296_R2

-- Credit: @longvvy
/-!
# A common Noetherian cover in characteristic zero

Adapted from @apullin's proof of mo-176296.R1.H1, in particular the
cardinality bound, generic extensions and saturation argument in
proofs/mo-176296.R1.H1.lean (Apache-2.0). The auxiliary results are
included here because proof files cannot import one another.

In characteristic zero the diagonal copy of the integers embeds in both
power series rings. We enlarge it inside their product, retaining injective
projections while realizing every pair of prescribed constant terms.
Closing under finite linear equations ensures the subring is Noetherian.
-/

open Cardinal

namespace CommonDomain

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/240936 (@apullin)
-- The Krull intersection argument for cardinality is also used in
-- https://mathoverflow.net/questions/162030.
theorem cardinal_le_residue_sequences {A K : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Field K] (a : A →+* K) (ha : Function.Surjective a) :
    #A ≤ #(ℕ → K) := by
  classical
  let I := RingHom.ker a
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian I
  obtain ⟨sectionMap, hsection⟩ := ha.hasRightInverse
  have coeffs (x : A) : ∃ d : t → A, ∑ i, d i * (i : A) = x - sectionMap (a x) := by
    apply Ideal.mem_span_range_iff_exists_fun.mp
    rw [Subtype.range_coe]
    change _ ∈ Submodule.span A (t : Set A)
    rw [ht]
    exact RingHom.mem_ker.mpr (by simp [hsection (a x)])
  choose d hd using coeffs
  let code : A → List t → K := fun x l => a (l.foldl d x)
  have distinguish (n : ℕ) : ∀ x y : A, code x = code y → x - y ∈ I ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x y hxy
      have he : a x = a y := congrFun hxy []
      have children (i : t) : code (d x i) = code (d y i) := by
        funext l
        exact congrFun hxy (i :: l)
      have hsum : x - y = ∑ i : t, (d x i - d y i) * (i : A) := by
        simp only [sub_mul, Finset.sum_sub_distrib, hd, he]
        abel
      rw [pow_succ, hsum]
      apply Submodule.sum_mem
      intro i _
      exact Ideal.mul_mem_mul (ih _ _ (children i)) (ht ▸ Ideal.subset_span i.2)
  obtain ⟨enumerate, henumerate⟩ := exists_surjective_nat (List t)
  refine Cardinal.mk_le_of_injective (f := fun x n => code x (enumerate n)) ?_
  intro x y hxy
  have hcode : code x = code y := by
    funext l
    obtain ⟨n, rfl⟩ := henumerate l
    exact congrFun hxy n
  have hmem : x - y ∈ (⨅ n : ℕ, I ^ n : Ideal A) := by
    simp only [Submodule.mem_iInf]
    exact fun n => distinguish n x y hcode
  rw [I.iInf_pow_eq_bot_of_isDomain (RingHom.ker_ne_top a), Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

theorem cardinal_powerSeries {A : Type} [Semiring A] :
    #(PowerSeries A) = #A ^ ℵ₀ := by
  let e : PowerSeries A ≃ (ℕ → A) :=
    { toFun := fun p n => PowerSeries.coeff n p
      invFun := PowerSeries.mk
      left_inv := fun p => PowerSeries.ext (fun n => PowerSeries.coeff_mk n _)
      right_inv := fun f => funext (fun n => PowerSeries.coeff_mk n f) }
  simpa only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_nat] using Cardinal.mk_congr e

theorem cardinal_powerSeries_residue {A K : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Field K] (a : A →+* K) (ha : Function.Surjective a) :
    #(PowerSeries A) = #K ^ ℵ₀ := by
  rw [cardinal_powerSeries]
  refine le_antisymm ?_ (Cardinal.power_le_power_right (Cardinal.mk_le_of_surjective ha))
  have h := Cardinal.power_le_power_right (c := ℵ₀) (cardinal_le_residue_sequences a ha)
  simpa only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_nat,
    ← Cardinal.power_mul, Cardinal.mul_eq_self (le_refl ℵ₀)] using h

section Extension

variable {U V : Type} [CommRing U] [CommRing V]

def coordOK (S : Subring (U × V)) : Prop :=
  ∀ z ∈ S, (z.1 = 0 → z = 0) ∧ (z.2 = 0 → z = 0)

theorem coordOK.mono {S S' : Subring (U × V)} (h : coordOK S') (hs : S ≤ S') :
    coordOK S := fun z hz => h z (hs hz)

theorem coordOK.fst {S : Subring (U × V)} (h : coordOK S) :
    Function.Injective ((RingHom.fst U V).comp S.subtype) :=
  (injective_iff_map_eq_zero _).mpr fun z hz => Subtype.ext ((h z z.2).1 hz)

theorem coordOK.snd {S : Subring (U × V)} (h : coordOK S) :
    Function.Injective ((RingHom.snd U V).comp S.subtype) :=
  (injective_iff_map_eq_zero _).mpr fun z hz => Subtype.ext ((h z z.2).2 hz)

theorem coordOK_bot [CharZero U] [CharZero V] : coordOK (⊥ : Subring (U × V)) := by
  intro z hz
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hz
  change ((n : U) = 0 → (n : U × V) = 0) ∧ ((n : V) = 0 → (n : U × V) = 0)
  constructor <;> intro hn <;> rw [Int.cast_eq_zero.mp hn, Int.cast_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/240936 (@apullin)
theorem coordOK_iSup {ι : Type} [Nonempty ι] {S : ι → Subring (U × V)}
    (hd : Directed (· ≤ ·) S) (h : ∀ i, coordOK (S i)) : coordOK (⨆ i, S i) := by
  intro z hz
  obtain ⟨i, hi⟩ := (Subring.mem_iSup_of_directed hd).mp hz
  exact h i z hi

theorem cardinal_closure_le {T : Type} [CommRing T] (s : Set T) :
    #(Subring.closure s) ≤ max #s ℵ₀ := by
  let f := MvPolynomial.eval₂Hom (Int.castRingHom T) (Subtype.val : s → T)
  have h : f.range = Subring.closure s := by
    apply le_antisymm
    · rintro x ⟨p, rfl⟩
      let g := MvPolynomial.eval₂Hom (Int.castRingHom (Subring.closure s))
        (fun x : s => (⟨x, Subring.subset_closure x.2⟩ : Subring.closure s))
      have hcomp : (Subring.closure s).subtype.comp g = f := by
        ext i <;> simp [f, g]
      change f p ∈ Subring.closure s
      rw [← hcomp]
      exact (g p).2
    · apply Subring.closure_le.mpr
      intro x hx
      exact ⟨MvPolynomial.X (⟨x, hx⟩ : s), by simp [f]⟩
  rw [← h]
  exact (Cardinal.mk_le_of_surjective f.rangeRestrict_surjective).trans (by
    refine (MvPolynomial.cardinalMk_le_max (σ := s) (R := ℤ)).trans ?_
    rw [Cardinal.mk_int]
    exact sup_le (sup_le (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))

theorem small_extend {T : Type} [CommRing T] {κ : Cardinal} (hκ : ℵ₀ < κ)
    {S : Subring T} (hS : #S < κ) (F : Finset T) :
    #(Subring.closure ((S : Set T) ∪ (F : Set T))) < κ :=
  (cardinal_closure_le _).trans_lt <| max_lt
    ((Cardinal.mk_union_le _ _).trans_lt <|
      Cardinal.add_lt_of_lt hκ.le hS ((Cardinal.finset_card_lt_aleph0 F).trans hκ)) hκ

theorem choose_generic {R T : Type} [CommRing R] [CommRing T] [IsDomain T]
    {κ : Cardinal} (hκ : ℵ₀ < κ) (hr : #R < κ) (ht : κ ≤ #T)
    (ι : R →+* T) (hι : Function.Injective ι) (x a : T) (ha : a ≠ 0) :
    ∃ z : T, Function.Injective (Polynomial.eval₂RingHom ι (x + a * z)) := by
  classical
  let bad := ⋃ p : {p : Polynomial R // p ≠ 0},
    {y : T | (p.val.map ι).IsRoot y}
  have hbad : #bad < κ := by
    apply (Cardinal.mk_iUnion_le _).trans_lt
    apply Cardinal.mul_lt_of_lt hκ.le
    · exact (Cardinal.mk_subtype_le _).trans_lt
        (Polynomial.cardinalMk_le_max.trans_lt (max_lt hr hκ))
    · refine (ciSup_le' (fun p => ?_)).trans_lt hκ
      exact (Polynomial.finite_setOfPred_isRoot ((Polynomial.map_ne_zero_iff hι).mpr p.2)).lt_aleph0.le
  by_contra! h
  have he (z : T) : x + a * z ∈ bad := by
    have hn := h z
    rw [injective_iff_map_eq_zero] at hn
    push Not at hn
    obtain ⟨p, hp, hp0⟩ := hn
    exact Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, by
      simpa only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_map,
        Polynomial.coe_eval₂RingHom] using hp⟩
  let g : T → bad := fun z => ⟨x + a * z, he z⟩
  have hg : Function.Injective g := fun _ _ heq =>
    mul_left_cancel₀ ha (add_left_cancel (congrArg Subtype.val heq))
  exact (hbad.not_ge (ht.trans (Cardinal.mk_le_of_injective hg)))

theorem coordOK_adjoin {S : Subring (U × V)} {z : U × V}
    (h₁ : Function.Injective (Polynomial.eval₂RingHom ((RingHom.fst U V).comp S.subtype) z.1))
    (h₂ : Function.Injective (Polynomial.eval₂RingHom ((RingHom.snd U V).comp S.subtype) z.2)) :
    coordOK (Subring.closure ((S : Set (U × V)) ∪ {z})) := by
  let f := Polynomial.eval₂RingHom S.subtype z
  have hle : Subring.closure ((S : Set (U × V)) ∪ {z}) ≤ f.range := by
    apply Subring.closure_le.mpr
    rintro w (hw | hw)
    · exact ⟨Polynomial.C (⟨w, hw⟩ : S), by simp [f]⟩
    · obtain rfl : w = z := hw
      exact ⟨Polynomial.X, by simp [f]⟩
  have hcomp₁ : (RingHom.fst U V).comp f =
      Polynomial.eval₂RingHom ((RingHom.fst U V).comp S.subtype) z.1 := by
    ext p <;> simp [f]
  have hcomp₂ : (RingHom.snd U V).comp f =
      Polynomial.eval₂RingHom ((RingHom.snd U V).comp S.subtype) z.2 := by
    ext p <;> simp [f]
  intro w hw
  obtain ⟨p, rfl⟩ := hle hw
  constructor
  · intro hp
    have hz : (RingHom.fst U V).comp f p = (RingHom.fst U V).comp f 0 := by simpa using hp
    rw [hcomp₁] at hz
    simp [h₁ hz]
  · intro hp
    have hz : (RingHom.snd U V).comp f p = (RingHom.snd U V).comp f 0 := by simpa using hp
    rw [hcomp₂] at hz
    simp [h₂ hz]

theorem generic_pair [IsDomain U] [IsDomain V] {κ : Cardinal} (hκ : ℵ₀ < κ) (hU : κ ≤ #U) (hV : κ ≤ #V)
    {S : Subring (U × V)} (hS : coordOK S) (hs : #S < κ) (x a : U × V)
    (ha₁ : a.1 ≠ 0) (ha₂ : a.2 ≠ 0) :
    ∃ z : U × V, coordOK (Subring.closure ((S : Set (U × V)) ∪ {x + a * z})) := by
  obtain ⟨z₁, hz₁⟩ := choose_generic hκ hs hU _ hS.fst x.1 a.1 ha₁
  obtain ⟨z₂, hz₂⟩ := choose_generic hκ hs hV _ hS.snd x.2 a.2 ha₂
  exact ⟨(z₁, z₂), coordOK_adjoin hz₁ hz₂⟩

end Extension

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/240936 (@apullin)
section Equations

variable {U V : Type} [CommRing U] [CommRing V] [IsDomain U] [IsDomain V]

theorem coordOK_adjoin_quotient {S : Subring (U × V)} (hS : coordOK S)
    {a p : U × V} (ha : a ∈ S) (ha₀ : a ≠ 0) (hp : a * p ∈ S) :
    coordOK (Subring.closure ((S : Set (U × V)) ∪ {p})) := by
  let W : Subring (U × V) :=
    { carrier := {x | ∃ n : ℕ, a ^ n * x ∈ S}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨0, by simp⟩
      neg_mem' := by
        rintro x ⟨n, hn⟩
        exact ⟨n, by simpa only [mul_neg] using S.neg_mem hn⟩
      add_mem' := by
        rintro x y ⟨m, hm⟩ ⟨n, hn⟩
        refine ⟨m + n, ?_⟩
        change a ^ (m + n) * (x + y) ∈ S
        have h := S.add_mem (S.mul_mem (S.pow_mem ha n) hm)
          (S.mul_mem (S.pow_mem ha m) hn)
        convert h using 1
        rw [pow_add]
        ring
      mul_mem' := by
        rintro x y ⟨m, hm⟩ ⟨n, hn⟩
        exact ⟨m + n, by simpa only [pow_add, mul_mul_mul_comm] using S.mul_mem hm hn⟩ }
  apply coordOK.mono (S' := W)
  · intro x hx
    obtain ⟨n, hn⟩ := hx
    have ha₁ : a.1 ≠ 0 := mt (hS a ha).1 ha₀
    have ha₂ : a.2 ≠ 0 := mt (hS a ha).2 ha₀
    have cancel (h : a ^ n * x = 0) : x = 0 := by
      have h₁ : a.1 ^ n * x.1 = 0 := congrArg Prod.fst h
      have h₂ : a.2 ^ n * x.2 = 0 := congrArg Prod.snd h
      exact Prod.ext ((mul_eq_zero.mp h₁).resolve_left (pow_ne_zero n ha₁))
        ((mul_eq_zero.mp h₂).resolve_left (pow_ne_zero n ha₂))
    exact ⟨fun hl => cancel ((hS _ hn).1 (by change a.1 ^ n * x.1 = 0; simp [hl])),
      fun hr => cancel ((hS _ hn).2 (by change a.2 ^ n * x.2 = 0; simp [hr]))⟩
  · apply Subring.closure_le.mpr
    rintro x (hx | hx)
    · exact ⟨0, by simpa using hx⟩
    · obtain rfl : x = p := hx
      exact ⟨1, by simpa using hp⟩

theorem span_in_larger_subring {T : Type} [CommRing T] {S S' : Subring T}
    (h : S ≤ S') {v : Set T} {x : T} (hx : x ∈ Submodule.span S v) :
    x ∈ Submodule.span S' v := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul s y _ hy => exact Submodule.smul_mem _ (Subring.inclusion h s) hy

-- Change one free coefficient at a time; the last coefficient is forced by the pivot.
theorem solve_with_pivot {κ : Cardinal} (hκ : ℵ₀ < κ) (hU : κ ≤ #U) (hV : κ ≤ #V)
    (n : ℕ) (S : Subring (U × V)) (hS : coordOK S) (hc : #S < κ)
    (a : U × V) (ha : a ∈ S) (ha₀ : a ≠ 0)
    (b : Fin n → U × V) (hb : ∀ i, b i ∈ S)
    (x p : U × V) (hx : x ∈ S) (w : Fin n → U × V)
    (heq : a * p + ∑ i, b i * w i = x) :
    ∃ F : Finset (U × V),
      let S' := Subring.closure ((S : Set (U × V)) ∪ (F : Set (U × V)))
      coordOK S' ∧ x ∈ Submodule.span S' (insert a (Set.range b)) := by
  classical
  induction n generalizing S x p with
  | zero =>
    have hp : a * p = x := by simpa using heq
    refine ⟨{p}, ?_⟩
    let S' := Subring.closure ((S : Set (U × V)) ∪ (({p} : Finset (U × V)) : Set (U × V)))
    change coordOK S' ∧ x ∈ Submodule.span S' _
    constructor
    · simpa only [S', Finset.coe_singleton] using coordOK_adjoin_quotient hS ha ha₀ (hp ▸ hx)
    · have hp' : p ∈ S' := Subring.subset_closure (Or.inr (Finset.mem_singleton_self p))
      rw [← hp, mul_comm]
      exact Submodule.smul_mem _ (⟨p, hp'⟩ : S') (Submodule.subset_span (Set.mem_insert _ _))
  | succ n ih =>
    obtain ⟨z, hz⟩ := generic_pair hκ hU hV hS hc (w 0) a
      (mt (hS a ha).1 ha₀) (mt (hS a ha).2 ha₀)
    let y := w 0 + a * z
    let S₁ := Subring.closure ((S : Set (U × V)) ∪ {y})
    have hle : S ≤ S₁ := fun _ h => Subring.subset_closure (Or.inl h)
    have hy : y ∈ S₁ := Subring.subset_closure (Or.inr rfl)
    have hsmall : #S₁ < κ := by simpa only [S₁, Finset.coe_singleton] using small_extend hκ hc {y}
    let x' := x - b 0 * y
    have hx' : x' ∈ S₁ := S₁.sub_mem (hle hx) (S₁.mul_mem (hle (hb 0)) hy)
    have heq' : a * (p - b 0 * z) + ∑ i : Fin n, b i.succ * w i.succ = x' := by
      rw [Fin.sum_univ_succ] at heq
      dsimp [x', y]
      rw [← heq]
      ring
    obtain ⟨F, hF, hxp⟩ := ih S₁ hz hsmall (hle ha) (fun i => b i.succ)
      (fun i => hle (hb i.succ)) x' (p - b 0 * z) hx' (fun i => w i.succ) heq'
    let S₂ := Subring.closure ((S₁ : Set (U × V)) ∪ (F : Set (U × V)))
    refine ⟨insert y F, ?_⟩
    have hflat : Subring.closure ((S : Set (U × V)) ∪ (↑(insert y F) : Set (U × V))) = S₂ := by
      rw [Finset.coe_insert, ← Set.singleton_union, ← Set.union_assoc]
      simp only [S₂, S₁, Subring.closure_union, Subring.closure_eq]
    dsimp only
    rw [hflat]
    refine ⟨hF, ?_⟩
    have hsub : insert a (Set.range (fun i : Fin n => b i.succ)) ⊆ insert a (Set.range b) := by
      apply Set.insert_subset_insert
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, rfl⟩
    have ht := (Submodule.span_mono (R := S₂) hsub) hxp
    have hy₂ : y ∈ S₂ := Subring.subset_closure (Or.inl hy)
    have hyb : b 0 * y ∈ Submodule.span S₂ (insert a (Set.range b)) := by
      rw [mul_comm]
      exact Submodule.smul_mem _ (⟨y, hy₂⟩ : S₂)
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
    have h := Submodule.add_mem _ ht hyb
    change x - b 0 * y + b 0 * y ∈ _ at h
    rwa [sub_add_cancel] at h

theorem solve_span {κ : Cardinal} (hκ : ℵ₀ < κ) (hU : κ ≤ #U) (hV : κ ≤ #V)
    (S : Subring (U × V)) (hS : coordOK S) (hc : #S < κ)
    (t : Finset (U × V)) (ht : (t : Set (U × V)) ⊆ S)
    (x : U × V) (hx : x ∈ S) (hx' : x ∈ Ideal.span (t : Set (U × V))) :
    ∃ F : Finset (U × V),
      let S' := Subring.closure ((S : Set (U × V)) ∪ (F : Set (U × V)))
      coordOK S' ∧ x ∈ Submodule.span S' (t : Set (U × V)) := by
  classical
  let e := (Fintype.equivFin t).symm
  let b := fun i => (e i : U × V)
  have hrange : Set.range b = (t : Set (U × V)) := by
    rw [← Subtype.range_coe (s := (t : Set (U × V)))]
    exact e.surjective.range_comp _
  rw [← hrange] at hx'
  obtain ⟨w, hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx'
  simp only [mul_comm (w _) (b _)] at hw
  by_cases h : ∃ a ∈ t, a ≠ 0
  · obtain ⟨a, hat, ha⟩ := h
    obtain ⟨F, hF, hmem⟩ := solve_with_pivot hκ hU hV _ S hS hc a (ht hat) ha b
      (fun i => ht (e i).2) x 0 hx w (by simpa using hw)
    rw [hrange, Set.insert_eq_of_mem hat] at hmem
    exact ⟨F, hF, hmem⟩
  · push Not at h
    have hb (i : Fin (Fintype.card t)) : b i = 0 := h _ (e i).2
    have hx₀ : x = 0 := by simpa [hb] using hw.symm
    exact ⟨∅, by simpa using hS, hx₀ ▸ Submodule.zero_mem _⟩

end Equations

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/240936 (@apullin)
-- Each request gets unboundedly many stages, so it can be met after its
-- finitely many inputs have entered the chain.
set_option maxHeartbeats 800000 in
theorem saturate_subring {T J : Type} [CommRing T] [Nonempty J] {κ : Cardinal}
    (hκ : ℵ₀ < κ) (hJ : #J ≤ κ)
    (good : Subring T → Prop) (hbot : good ⊥)
    (hunion : ∀ {ι : Type} [Nonempty ι] (S : ι → Subring T),
      Directed (· ≤ ·) S → (∀ i, good (S i)) → good (⨆ i, S i))
    (need : J → Set T) (finite_need : ∀ j, (need j).Finite)
    (done : J → Subring T → Prop)
    (mono_done : ∀ j {S S' : Subring T}, S ≤ S' → done j S → done j S')
    (extend_good : ∀ j (S : Subring T), #S < κ → good S → need j ⊆ S →
      ∃ F : Finset T, let S' := Subring.closure ((S : Set T) ∪ (F : Set T))
        good S' ∧ done j S') :
    ∃ D : Subring T, good D ∧ ∀ j, need j ⊆ D → done j D := by
  classical
  let ι := κ.ord.ToType
  have hι : #ι = κ := Cardinal.mk_ord_toType κ
  have hinf : ℵ₀ ≤ #ι := hι ▸ hκ.le
  have : Infinite ι := Cardinal.aleph0_le_mk_iff.mp hinf
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (show #(J × ι) ≤ #ι by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hι]
    exact (Cardinal.mul_le_max_of_aleph0_le_right hκ.le).trans (max_le hJ le_rfl))
  let task (i : ι) : J :=
    if h : i ∈ Set.range e then (Classical.choose h).1 else Classical.arbitrary J
  have at_e (j : J) (i : ι) : task (e (j, i)) = j := by
    have he : e (j, i) ∈ Set.range e := ⟨(j, i), rfl⟩
    rw [show task (e (j, i)) = _ from dif_pos he]
    exact congrArg Prod.fst (e.injective (Classical.choose_spec he))
  have after_any (j : J) (i : ι) : ∃ k, i < k ∧ task k = j := by
    by_contra! h
    let f : ι → Set.Iic i := fun k => ⟨e (j, k), le_of_not_gt (fun hk => h _ hk (at_e j k))⟩
    have hf : Function.Injective f := fun k l he => congrArg Prod.snd
      (e.injective (congrArg Subtype.val he))
    exact (Cardinal.mk_Iic_lt i (by simp [ι]) hinf).not_ge (Cardinal.mk_le_of_injective hf)
  have extension (j : J) (S : Subring T) :
      ∃ F : Finset T,
        let S' := Subring.closure ((S : Set T) ∪ (F : Set T))
        (good S → good S') ∧ (#S < κ → good S → need j ⊆ S → done j S') := by
    by_cases h : #S < κ ∧ good S ∧ need j ⊆ S
    · obtain ⟨F, hF, hd⟩ := extend_good j S h.1 h.2.1 h.2.2
      exact ⟨F, fun _ => hF, fun _ _ _ => hd⟩
    · exact ⟨∅, by simp,
        fun hc hg hn => (h ⟨hc, hg, hn⟩).elim⟩
  choose step step_good step_done using extension
  let gen : ι → Finset T := wellFounded_lt.fix fun i g =>
    step (task i) (Subring.closure (⋃ j : Set.Iio i, (g j.1 j.2 : Set T)))
  let before (i : ι) := Subring.closure (⋃ j : Set.Iio i, (gen j.1 : Set T))
  let after (i : ι) := Subring.closure ((before i : Set T) ∪ (gen i : Set T))
  have gen_eq (i : ι) : gen i = step (task i) (before i) := wellFounded_lt.fix_eq _ _
  have small (i : ι) : #(before i) < κ := by
    refine (cardinal_closure_le _).trans_lt (max_lt ?_ hκ)
    apply (Cardinal.mk_iUnion_le _).trans_lt
    have hseg : #(Set.Iio i) < κ := calc
      #(Set.Iio i) < #ι := Cardinal.mk_Iio_lt i (by simp [ι])
      _ = κ := hι
    refine Cardinal.mul_lt_of_lt hκ.le hseg (?_ : (⨆ j : Set.Iio i, #(↑(gen j.1) : Set T)) < κ)
    exact (ciSup_le' fun j : Set.Iio i => (Cardinal.finset_card_lt_aleph0 (gen j.1)).le).trans_lt hκ
  have before_mono : Monotone before := by
    intro i k hik
    apply Subring.closure_mono
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨j.1, j.2.trans_le hik⟩, hj⟩
  have before_after (i : ι) : before i ≤ after i :=
    fun _ hx => Subring.subset_closure (Or.inl hx)
  have after_before {i k : ι} (h : i < k) : after i ≤ before k := by
    apply Subring.closure_le.mpr
    rintro x (hx | hx)
    · exact before_mono h.le hx
    · exact Subring.subset_closure (Set.mem_iUnion.mpr ⟨⟨i, h⟩, hx⟩)
  have after_mono : Monotone after := by
    intro i k h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (after_before h).trans (before_after k)
  have before_iSup (i : ι) : before i = ⨆ j : Set.Iio i, after j.1 := by
    apply le_antisymm
    · apply Subring.closure_le.mpr
      intro x hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      exact (le_iSup (fun j : Set.Iio i => after j.1) j) (Subring.subset_closure (Or.inr hj))
    · exact iSup_le (fun j => after_before j.2)
  have good_stages (i : ι) : good (before i) ∧ good (after i) := by
    refine (wellFounded_lt (α := ι)).induction
      (C := fun k => good (before k) ∧ good (after k)) i ?_
    intro i ih
    have hgood : good (before i) := by
      rw [before_iSup]
      cases isEmpty_or_nonempty (Set.Iio i) with
      | inl h =>
        let _ : IsEmpty (Set.Iio i) := h
        simpa only [iSup_of_empty] using hbot
      | inr h =>
        let _ : Nonempty (Set.Iio i) := h
        exact hunion (fun j : Set.Iio i => after j.1)
          (Monotone.directed_le (fun _ _ hk => after_mono hk))
          (fun j => (ih j.1 (show j.1 < i from j.2)).2)
    refine ⟨hgood, ?_⟩
    change good (Subring.closure ((before i : Set T) ∪ (gen i : Set T)))
    rw [gen_eq]
    exact step_good _ _ hgood
  let D := ⨆ i, after i
  refine ⟨D, hunion _ after_mono.directed_le (fun i => (good_stages i).2), ?_⟩
  intro j hj
  have hsub : (↑(finite_need j).toFinset : Set T) ⊆ ⋃ i, (after i : Set T) := by
    rw [Set.Finite.coe_toFinset, ← Subring.coe_iSup_of_directed after_mono.directed_le]
    exact hj
  have hdir : Directed (· ⊆ ·) (fun i => (after i : Set T)) :=
    Monotone.directed_le (fun _ _ h => SetLike.coe_subset_coe.mpr (after_mono h))
  obtain ⟨i, hi⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion hsub
  rw [Set.Finite.coe_toFinset] at hi
  obtain ⟨k, hik, htk⟩ := after_any j i
  apply mono_done j (le_iSup after k)
  change done j (Subring.closure ((before k : Set T) ∪ (gen k : Set T)))
  rw [gen_eq, htk]
  exact step_done j (before k) (small k) (good_stages k).1 (hi.trans (after_before hik))

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/240936 (@apullin)
-- Generators of an extended ideal already generate its contraction when finite
-- linear equations with coefficients in the subring can be solved there.
theorem noetherian_of_span_closed {T : Type} [CommRing T] [IsNoetherianRing T] (S : Subring T)
    (h : ∀ (t : Finset T), (t : Set T) ⊆ S → ∀ x ∈ S,
      x ∈ Ideal.span (t : Set T) → x ∈ Submodule.span S (t : Set T)) :
    IsNoetherianRing S := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  let j := Algebra.linearMap S T
  let v := j '' (I : Set S)
  obtain ⟨t, ht, heq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset v).mp
    (IsNoetherian.noetherian (Submodule.span T v))
  have htS : (t : Set T) ⊆ S := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := ht hx
    exact y.2
  let g : t → S := fun x => ⟨x, htS x.2⟩
  have hg : Set.range g ⊆ (I : Set S) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ := ht x.2
    exact (show y = g x from Subtype.ext hxy) ▸ hy
  let J := Ideal.span (Set.range g)
  have hJfg : J.FG := Submodule.fg_def.mpr ⟨Set.range g, Set.finite_range _, rfl⟩
  have him : j '' Set.range g = (t : Set T) := by
    rw [← Set.range_comp]
    exact Subtype.range_coe
  have hmap : Submodule.map j J = Submodule.span S (t : Set T) := by
    change Submodule.map j (Submodule.span S (Set.range g)) = _
    rw [Submodule.map_span, him]
  have hIJ : I ≤ J := by
    intro x hx
    have hxT : (x : T) ∈ Ideal.span (t : Set T) := by
      change (x : T) ∈ Submodule.span T (t : Set T)
      rw [← heq]
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    have hxS := h t htS (x : T) x.2 hxT
    rw [← hmap] at hxS
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hxS
    exact (show y = x from Subtype.ext hyx) ▸ hy
  have he : J = I := le_antisymm (Ideal.span_le.mpr hg) hIJ
  exact he ▸ hJfg

-- Specialize the saturation construction of @apullin (PR #240936)
-- to prescribed pairs of constant terms and the common parameter X.
theorem lift_constants {A B : Type} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [IsNoetherianRing A] [IsNoetherianRing B]
    [CharZero A] [CharZero B] {κ : Cardinal} (hκ : ℵ₀ < κ)
    (hU : #(PowerSeries A) = κ) (hV : #(PowerSeries B) = κ) :
    ∃ S : Subring (PowerSeries A × PowerSeries B), coordOK S ∧ IsNoetherianRing S ∧
      ∀ a : A, ∀ b : B, ∃ z ∈ S,
        PowerSeries.constantCoeff z.1 = a ∧ PowerSeries.constantCoeff z.2 = b := by
  classical
  let : CharZero (PowerSeries A) := charZero_of_injective_ringHom PowerSeries.C_injective
  let : CharZero (PowerSeries B) := charZero_of_injective_ringHom PowerSeries.C_injective
  let T := PowerSeries A × PowerSeries B
  let X : T := (PowerSeries.X, PowerSeries.X)
  let const : T → A × B := fun z =>
    (PowerSeries.constantCoeff z.1, PowerSeries.constantCoeff z.2)
  have keep (x w : T) : const (x + X * w) = const x := by
    change (PowerSeries.constantCoeff (x.1 + PowerSeries.X * w.1),
      PowerSeries.constantCoeff (x.2 + PowerSeries.X * w.2)) =
      (PowerSeries.constantCoeff x.1, PowerSeries.constantCoeff x.2)
    simp only [map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero]
  let J := T ⊕ (T × Finset T)
  have hT : #T = κ := by
    simp only [T, Cardinal.mk_prod, Cardinal.lift_id, hU, hV, Cardinal.mul_eq_self hκ.le]
  have : Infinite T := Cardinal.aleph0_le_mk_iff.mp (hT ▸ hκ.le)
  have hJ : #J ≤ κ := by
    simp only [J, Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.lift_id,
      Cardinal.mk_finset_of_infinite, hT, Cardinal.mul_eq_self hκ.le, Cardinal.add_eq_self hκ.le,
      le_refl]
  let need : J → Set T
    | .inl _ => ∅
    | .inr (x, t) => insert x (t : Set T)
  let done : J → Subring T → Prop
    | .inl x, S => ∃ z ∈ S, const z = const x
    | .inr (x, t), S => x ∈ Ideal.span (t : Set T) → x ∈ Submodule.span S (t : Set T)
  have hfinite (j : J) : (need j).Finite := by
    rcases j with x | ⟨x, t⟩
    · exact Set.finite_empty
    · exact t.finite_toSet.insert x
  have hmono (j : J) {S S' : Subring T} (hle : S ≤ S') : done j S → done j S' := by
    rcases j with x | ⟨x, t⟩
    · rintro ⟨z, hz, hqz⟩
      exact ⟨z, hle hz, hqz⟩
    · exact fun h hx => span_in_larger_subring hle (h hx)
  have hstep (j : J) (S : Subring T) (hs : #S < κ) (hS : coordOK S) (hn : need j ⊆ S) :
      ∃ F : Finset T, let S' := Subring.closure ((S : Set T) ∪ (F : Set T))
        coordOK S' ∧ done j S' := by
    rcases j with x | ⟨x, t⟩
    · obtain ⟨w, hw⟩ := generic_pair hκ hU.ge hV.ge hS hs x X
        PowerSeries.X_ne_zero PowerSeries.X_ne_zero
      refine ⟨{x + X * w}, by simpa only [Finset.coe_singleton] using hw, ?_⟩
      exact ⟨x + X * w, Subring.subset_closure (Or.inr (Finset.mem_singleton_self _)),
        keep x w⟩
    · by_cases hx : x ∈ Ideal.span (t : Set T)
      · obtain ⟨F, hF, hFx⟩ := solve_span hκ hU.ge hV.ge S hS hs t
          (fun y hy => hn (Set.mem_insert_of_mem _ hy)) x (hn (Set.mem_insert _ _)) hx
        exact ⟨F, hF, fun _ => hFx⟩
      · exact ⟨∅, by simpa using hS, fun h => (hx h).elim⟩
  obtain ⟨S, hS, hd⟩ := saturate_subring hκ hJ coordOK coordOK_bot
    (fun _ hs h => coordOK_iSup hs h) need hfinite done hmono hstep
  refine ⟨S, hS, noetherian_of_span_closed S ?_, ?_⟩
  · intro t ht x hx
    exact hd (.inr (x, t)) (Set.insert_subset hx ht)
  · intro a b
    obtain ⟨z, hz, he⟩ :=
      hd (.inl (PowerSeries.C a, PowerSeries.C b)) (Set.empty_subset _)
    change const z = const (PowerSeries.C a, PowerSeries.C b) at he
    refine ⟨z, hz, ?_, ?_⟩
    · exact (congrArg Prod.fst he).trans (PowerSeries.constantCoeff_C a)
    · exact (congrArg Prod.snd he).trans (PowerSeries.constantCoeff_C b)

end CommonDomain

theorem OMA.solution : OMA.R_mo_176296_R2.H1 := by
  intro A B K _ _ _ _ _ _ _ hA hB a b ha hb _ _
  let : CharZero A := (CharP.ringChar_zero_iff_CharZero A).mp hA
  let : CharZero B := (CharP.ringChar_zero_iff_CharZero B).mp hB
  have hκ : ℵ₀ < #K ^ ℵ₀ := by
    exact Cardinal.aleph0_lt_continuum.trans_le
      (Cardinal.two_power_aleph0.symm.le.trans
        (Cardinal.power_le_power_right (Cardinal.two_le_iff.mpr ⟨0, 1, zero_ne_one⟩)))
  obtain ⟨S, hS, hnoeth, lift⟩ := CommonDomain.lift_constants hκ
    (CommonDomain.cardinal_powerSeries_residue a ha)
    (CommonDomain.cardinal_powerSeries_residue b hb)
  refine ⟨S, inferInstance, Function.Injective.isDomain _ hS.fst, hnoeth,
    PowerSeries.constantCoeff.comp ((RingHom.fst _ _).comp S.subtype),
    PowerSeries.constantCoeff.comp ((RingHom.snd _ _).comp S.subtype), ?_, ?_⟩
  · intro x
    obtain ⟨z, hz, hx, _⟩ := lift x 0
    exact ⟨⟨z, hz⟩, hx⟩
  · intro y
    obtain ⟨z, hz, _, hy⟩ := lift 0 y
    exact ⟨⟨z, hz⟩, hy⟩
