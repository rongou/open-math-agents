import OMAStatements.S_mo_349926

open scoped BigOperators commutatorElement

namespace WidthWitness

theorem center_pi {I S : Type} [Fintype I] [Group S] [IsSimpleGroup S]
    (hc : Subgroup.center S = ⊥) (N : Subgroup (I → S)) [hN : N.Normal] :
    Subgroup.center ((I → S) ⧸ N) = ⊥ := by
  classical
  refine le_antisymm ?_ bot_le
  intro x
  induction x using QuotientGroup.induction_on with
  | H g =>
    intro hg
    let φ := QuotientGroup.mk' N
    have hcomm (s : I → S) : ⁅s, g⁆ ∈ N := by
      apply (QuotientGroup.eq_one_iff (N := N) _).mp
      change φ ⁅s, g⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact Subgroup.mem_center_iff.mp hg (φ s)
    have hcoord (j : I) : Pi.mulSingle j (g j) ∈ N := by
      by_cases hj : g j = 1
      · simp [hj]
      let f : S →* (I → S) := MonoidHom.mulSingle (fun _ : I => S) j
      obtain ⟨t, ht⟩ : ∃ t : S, t * g j ≠ g j * t := by
        by_contra! h
        have hm : g j ∈ Subgroup.center S := Subgroup.mem_center_iff.mpr h
        exact hj (by simpa [hc] using hm)
      have hu : ⁅t, g j⁆ ≠ 1 := fun h => ht (commutatorElement_eq_one_iff_mul_comm.mp h)
      have hF : f ⁅t, g j⁆ = ⁅f t, g⁆ := by
        ext i
        by_cases hi : i = j
        · subst i
          simp [commutatorElement_def, f]
        · simp [commutatorElement_def, f, hi]
      have hmem : ⁅t, g j⁆ ∈ N.comap f := by
        change f ⁅t, g j⁆ ∈ N
        rw [hF]
        exact hcomm (f t)
      rcases (hN.comap f).eq_bot_or_eq_top with h | h
      · exact (hu (by simpa [h] using hmem)).elim
      · change g j ∈ N.comap f
        simp [h]
    have hm : g ∈ N := by
      rw [← Finset.noncommProd_mulSingle g]
      exact Subgroup.noncommProd_mem _ _ fun j _ => hcoord j
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff (N := N) g).mpr hm)

abbrev S := alternatingGroup (Fin 5)
abbrev Index (n : ℕ) := Option ((Fin n → S) × (Fin n → S))
abbrev Base (n : ℕ) := Index n → S

lemma match_coords (n : ℕ) (a b : Fin n → Base n) :
    ∃ j k, j ≠ k ∧ (∀ i, a i j = a i k) ∧ ∀ i, b i j = b i k := by
  classical
  let f : Index n → (Fin n → S) × (Fin n → S) :=
    fun j => (fun i => a i j, fun i => b i j)
  have hn : ¬ Function.Injective f := by
    intro h
    have hcard := Fintype.card_le_of_injective f h
    change Fintype.card (Option ((Fin n → S) × (Fin n → S))) ≤ _ at hcard
    rw [Fintype.card_option] at hcard
    omega
  obtain ⟨j, k, h, hjk⟩ := Function.not_injective_iff.mp hn
  exact ⟨j, k, hjk, fun i => congrArg (fun z => z.1 i) h, fun i => congrArg (fun z => z.2 i) h⟩

section
variable (Q : Type) [Group Q] [Fintype Q]

abbrev R := ZMod (Fintype.card Q + 1)

def total : (Q → R Q) →+ R Q where
  toFun v := ∑ x, v x
  map_zero' := by simp
  map_add' f g := Finset.sum_add_distrib

abbrev V := (total Q).ker

def tr (q : Q) (v : V Q) : V Q :=
  ⟨fun x => v.val (q⁻¹ * x), (Equiv.sum_comp (Equiv.mulLeft q⁻¹) v.val).trans v.property⟩

def trEquiv (q : Q) : V Q ≃+ V Q where
  toFun := tr Q q
  invFun := tr Q q⁻¹
  left_inv v := by
    apply Subtype.ext
    funext x
    change v.val (q⁻¹ * ((q⁻¹)⁻¹ * x)) = v.val x
    simp [← mul_assoc]
  right_inv v := by
    apply Subtype.ext
    funext x
    change v.val ((q⁻¹)⁻¹ * (q⁻¹ * x)) = v.val x
    simp [← mul_assoc]
  map_add' _ _ := rfl

def act : Q →* MulAut (Multiplicative (V Q)) where
  toFun q := (trEquiv Q q).toMultiplicative
  map_one' := by
    ext v x
    change (Multiplicative.toAdd v).val ((1 : Q)⁻¹ * x) = (Multiplicative.toAdd v).val x
    simp
  map_mul' p q := by
    ext v x
    change (Multiplicative.toAdd v).val ((p * q)⁻¹ * x) =
      (Multiplicative.toAdd v).val (q⁻¹ * (p⁻¹ * x))
    simp [mul_assoc]

abbrev G := SemidirectProduct (Multiplicative (V Q)) Q (act Q)
abbrev incl : Multiplicative (V Q) →* G Q := SemidirectProduct.inl
abbrev lift : Q →* G Q := SemidirectProduct.inr
abbrev proj : G Q →* Q := SemidirectProduct.rightHom

lemma aug_mem (N : Subgroup (G Q)) (v : V Q)
    (h : ∀ q, ⁅incl Q (Multiplicative.ofAdd v), lift Q q⁆ ∈ N) :
    incl Q (Multiplicative.ofAdd v) ∈ N := by
  classical
  let K := (N.comap (incl Q)).toAddSubgroup'
  have hd (q : Q) : v - tr Q q v ∈ K := by
    change incl Q (Multiplicative.ofAdd (v - tr Q q v)) ∈ N
    rw [sub_eq_add_neg]
    change incl Q (Multiplicative.ofAdd v * ((act Q q) (Multiplicative.ofAdd v))⁻¹) ∈ N
    rw [map_mul, map_inv, SemidirectProduct.inl_aut, map_inv]
    convert h q using 1
    simp only [commutatorElement_def]
    group
  have hz : (∑ q : Q, tr Q q v) = 0 := by
    apply Subtype.ext
    funext x
    change ((total Q).ker.subtype (∑ q : Q, tr Q q v)) x = 0
    rw [map_sum, Finset.sum_apply]
    exact (((Equiv.inv Q).trans (Equiv.mulRight x)).sum_comp v.val).trans v.property
  have hs : (∑ q : Q, (v - tr Q q v)) ∈ K := K.sum_mem fun q _ => hd q
  rw [Finset.sum_sub_distrib, hz, sub_zero, Finset.sum_const, Finset.card_univ] at hs
  have hc : Fintype.card Q • v = -v := by
    apply Subtype.ext
    funext x
    change Fintype.card Q • v.val x = -v.val x
    have hm : (Fintype.card Q : R Q) = -1 :=
      eq_neg_of_add_eq_zero_left (ZMod.natCast_self' (Fintype.card Q))
    rw [nsmul_eq_mul, hm, neg_one_mul]
  exact K.neg_mem_iff.mp (hc ▸ hs)

lemma center_G (hQ : ∀ (M : Subgroup Q) [M.Normal], Subgroup.center (Q ⧸ M) = ⊥)
    (N : Subgroup (G Q)) [hN : N.Normal] : Subgroup.center (G Q ⧸ N) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro z hz
  let p := proj Q
  have hp : Function.Surjective p := SemidirectProduct.rightHom_surjective
  let M := N.map p
  let : M.Normal := hN.map p hp
  let f : G Q ⧸ N →* Q ⧸ M := QuotientGroup.map N M p (Subgroup.le_comap_map p N)
  have hf : Function.Surjective f :=
    QuotientGroup.map_surjective_of_surjective N M p
      ((QuotientGroup.mk'_surjective M).comp hp) (Subgroup.le_comap_map p N)
  have hcen : f z ∈ Subgroup.center (Q ⧸ M) := by
    apply Subgroup.mem_center_iff.mpr
    intro m
    obtain ⟨y, rfl⟩ := hf m
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz y]
  have h1 : f z = 1 := by simpa [hQ M] using hcen
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N z
  have hm : p g ∈ M := (QuotientGroup.eq_one_iff (N := M) (p g)).mp h1
  obtain ⟨k, hk, hkg⟩ := hm
  let x := g * k⁻¹
  have hx : x.right = 1 := by
    change p (g * k⁻¹) = 1
    simp [← hkg]
  let v := Multiplicative.toAdd x.left
  have hv : incl Q (Multiplicative.ofAdd v) = x := by
    ext
    · rfl
    · exact hx.symm
  let π := QuotientGroup.mk' N
  have heq : π (incl Q (Multiplicative.ofAdd v)) = π g := by
    rw [hv]
    have hk' : π k = 1 := (QuotientGroup.eq_one_iff (N := N) k).mpr hk
    simp [x, hk']
  have hvN : incl Q (Multiplicative.ofAdd v) ∈ N := by
    apply aug_mem Q
    intro q
    apply (QuotientGroup.eq_one_iff (N := N) _).mp
    change π ⁅incl Q (Multiplicative.ofAdd v), lift Q q⁆ = 1
    rw [map_commutatorElement, heq, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hz (π (lift Q q))).symm
  exact Subgroup.mem_bot.mpr (heq.symm.trans ((QuotientGroup.eq_one_iff (N := N) _).mpr hvN))

def spike [DecidableEq Q] : V Q := by
  refine ⟨fun x => (if x = 1 then (Fintype.card Q : R Q) else 0) - 1, ?_⟩
  change (∑ x : Q, ((if x = 1 then (Fintype.card Q : R Q) else 0) - 1)) = 0
  simp [Finset.sum_sub_distrib]

variable (H : Subgroup Q) [Fintype H]

def orbitHom : H.comap (proj Q) →* Multiplicative (R Q) where
  toFun g := Multiplicative.ofAdd (∑ x : H, (Multiplicative.toAdd g.val.left).val x)
  map_one' := by
    change (∑ _ : H, (0 : R Q)) = 0
    simp
  map_mul' g h := by
    let q : H := ⟨g.val.right, g.property⟩
    let a := (Multiplicative.toAdd g.val.left).val
    let b := (Multiplicative.toAdd h.val.left).val
    change (∑ x : H, (a x + b (q⁻¹ * x : H))) = (∑ x : H, a x) + (∑ x : H, b x)
    rw [Finset.sum_add_distrib]
    exact congrArg (fun z : R Q => (∑ x : H, a x) + z)
      (Equiv.sum_comp (Equiv.mulLeft q⁻¹) (fun x : H => b x))

lemma not_short [DecidableEq Q] (hH : H ≠ ⊤) {n : ℕ} (a b : Fin n → G Q)
    (ha : ∀ i, proj Q (a i) ∈ H) (hb : ∀ i, proj Q (b i) ∈ H) :
    (List.ofFn (fun i => ⁅a i, b i⁆)).prod ≠ incl Q (Multiplicative.ofAdd (spike Q)) := by
  classical
  let K := H.comap (proj Q)
  let L : List K := List.ofFn fun i => ⁅(⟨a i, ha i⟩ : K), (⟨b i, hb i⟩ : K)⁆
  intro h
  have hprod : K.subtype L.prod = incl Q (Multiplicative.ofAdd (spike Q)) := by
    simp only [L, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement]
    exact h
  have he : orbitHom Q H L.prod = 1 := by
    rw [map_list_prod, List.map_ofFn]
    change (List.ofFn (fun i => orbitHom Q H (⁅(⟨a i, ha i⟩ : K), (⟨b i, hb i⟩ : K)⁆))).prod = 1
    have hh : ∀ i, orbitHom Q H (⁅(⟨a i, ha i⟩ : K), (⟨b i, hb i⟩ : K)⁆) = 1 := by
      intro i
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    simp [hh]
  let w : K := ⟨incl Q (Multiplicative.ofAdd (spike Q)), H.one_mem⟩
  have hw : L.prod = w := Subtype.ext hprod
  rw [hw] at he
  change (∑ x : H, ((if (x : Q) = 1 then (Fintype.card Q : R Q) else 0) - 1)) = 0 at he
  have hcast : (Fintype.card Q : R Q) = (Fintype.card H : R Q) := by
    apply sub_eq_zero.mp
    simpa [Finset.sum_sub_distrib, show ∀ x : H, (x : Q) = 1 ↔ x = 1 from
      fun x => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩] using he
  have hlt : Fintype.card H < Fintype.card Q := by
    apply Fintype.card_lt_of_injective_not_surjective (fun x : H => (x : Q)) Subtype.val_injective
    intro hs
    apply hH
    apply eq_top_iff.mpr
    intro q _
    obtain ⟨x, rfl⟩ := hs q
    exact x.property
  have hv := congrArg ZMod.val hcast
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_self (Fintype.card Q)),
    Nat.mod_eq_of_lt (hlt.trans (Nat.lt_succ_self (Fintype.card Q))), ne_of_gt hlt] at hv

end
end WidthWitness

open WidthWitness

theorem OMA.solution : type_of% @OMA.S_mo_349926.main := by
  classical
  intro n
  let : Finite (G (Base n)) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let v := spike (Base n)
  refine ⟨G (Base n), inferInstance, inferInstance, ?_, incl (Base n) (Multiplicative.ofAdd v), ?_, ?_⟩
  · apply center_G
    intro M hM
    apply center_pi _ M
    exact alternatingGroup.center_eq_bot (by norm_num)
  · apply aug_mem
    intro q
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · rintro ⟨a, b, he⟩
    obtain ⟨j, k, hjk, ha, hb⟩ := match_coords n
      (fun i => proj (Base n) (a i)) (fun i => proj (Base n) (b i))
    let H : Subgroup (Base n) := MonoidHom.eqLocus (Pi.evalMonoidHom (fun _ => S) j)
      (Pi.evalMonoidHom (fun _ => S) k)
    have hproper : H ≠ ⊤ := by
      intro hh
      obtain ⟨s, hs⟩ := exists_ne (1 : S)
      let u : Base n := Pi.mulSingle j s
      have hmem : u ∈ H := by simp [hh]
      change u j = u k at hmem
      exact hs (by simpa [u, hjk.symm] using hmem)
    let : Fintype H := Fintype.ofFinite H
    apply not_short (Base n) H hproper a b ha hb
    simpa only [commutatorElement_def] using he.symm
