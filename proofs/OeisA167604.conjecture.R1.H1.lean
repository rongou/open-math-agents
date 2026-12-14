import OMAReductions.R_OeisA167604_conjecture_R1
import Mathlib

-- Credit: @longvvy
-- Step OeisA167604.conjecture.R1.H1

/-!
# Capture of a missing prime in Chua's sequence

The key input is a squarefree representative modulo p, up to sign. We give
a group growth and sieve argument for the large moduli.
-/

open Finset
open scoped Pointwise

namespace ChuaCapture

section Groups
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
open Classical

private def loss (S : Finset G) (a : G) := #(a • S \ S)

private lemma loss_add (S : Finset G) (a b : G) :
    loss S (a*b) ≤ loss S a + loss S b := by
  unfold loss
  rw [mul_smul]
  have sub : a • (b • S) \ S ⊆ (a • S \ S) ∪ a • (b • S \ S) := by
    rw [smul_finset_sdiff]
    intro x hx
    simp only [mem_sdiff, mem_union] at *
    tauto
  exact (card_le_card sub).trans ((card_union_le ..).trans (by rw [card_smul_finset]))

private lemma loss_inter (S : Finset G) (a : G) :
    loss S a + #(S ∩ a • S) = #S := by
  unfold loss
  rw [inter_comm, card_sdiff_add_card_inter, card_smul_finset]

private lemma loss_inv (S : Finset G) (a : G) : loss S a⁻¹ = loss S a := by
  have h := card_smul_finset a (a⁻¹ • S \ S)
  rw [smul_finset_sdiff, smul_inv_smul] at h
  unfold loss
  rw [← h]
  have h' := card_sdiff_add_card_inter S (a • S)
  have he := loss_inter S a
  unfold loss at he
  omega

private lemma overlaps (S B : Finset G) :
    ∑ a ∈ B, #(S ∩ a • S) ≤ #S * #S := by
  let f : G × G → G := fun x => x.1 / x.2
  calc
    _ ≤ ∑ a ∈ B, #((S ×ˢ S).filter fun x => f x = a) := by
      apply sum_le_sum
      intro a _
      refine card_le_card_of_injOn (fun x => (x, a⁻¹ * x)) ?_ ?_
      · intro x hx
        obtain ⟨h1,h2⟩ := mem_inter.mp hx
        obtain ⟨y,hy,e⟩ := mem_smul_finset.mp h2
        change a*y = x at e
        subst x
        simp [h1, hy, f]
      · exact fun _ _ _ _ he => (Prod.mk.inj he).1
    _ ≤ _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact (card_filter_le ..).trans (by rw [card_product])

private noncomputable def elts (H : Subgroup G) := (H : Set G).toFinset

@[simp] private lemma mem_elts {H : Subgroup G} {x : G} : x ∈ elts H ↔ x ∈ H := by
  simp [elts]

@[simp] private lemma card_elts (H : Subgroup G) : #(elts H) = Nat.card H := by
  simp [elts, Nat.card_eq_fintype_card]

private lemma closed_ball (H : Subgroup G) (B S : Finset G)
    (hB : Subgroup.closure (B : Set G) = H) (D : ℕ)
    (hb : ∀ a ∈ B, loss S a ≤ D) (r : ℕ) (h : ∃ a ∈ H, r < loss S a) :
    ∃ a ∈ H, r < loss S a ∧ loss S a ≤ r + D := by
  by_contra! hn
  let T := (elts H).filter fun a => loss S a ≤ r
  have one : (1 : G) ∈ T := mem_filter.mpr ⟨mem_elts.mpr H.one_mem, by simp [loss]⟩
  have act (b : G) (hbh : b ∈ H) (hb' : loss S b ≤ D) (x : G) (hx : x ∈ T) :
      b * x ∈ T := by
    obtain ⟨hh,hl⟩ := mem_filter.mp hx
    have m := H.mul_mem hbh (mem_elts.mp hh)
    refine mem_filter.mpr ⟨mem_elts.mpr m, le_of_not_gt fun gt => ?_⟩
    have := hn _ m gt
    have := loss_add S b x
    omega
  have all' (a : G) (ha : a ∈ Subgroup.closure (B : Set G)) :
      (∀ x ∈ T, a*x ∈ T) ∧ (∀ x ∈ T, a⁻¹*x ∈ T) := by
    induction ha using Subgroup.closure_induction with
    | mem b h =>
      have bh : b ∈ H := hB ▸ Subgroup.subset_closure h
      exact ⟨act b bh (hb b h), act _ (H.inv_mem bh) (by rw [loss_inv]; exact hb b h)⟩
    | one => simp
    | mul x y _ _ ih jh =>
      simp only [mul_assoc,mul_inv_rev]
      exact ⟨fun z hz => ih.1 _ (jh.1 z hz), fun z hz => jh.2 _ (ih.2 z hz)⟩
    | inv x _ ih => simpa using ih.symm
  obtain ⟨a,ha,hlt⟩ := h
  have hmem := (all' a (by rwa [hB])).1 1 one
  rw [mul_one] at hmem
  exact hlt.not_ge (mem_filter.mp hmem).2

private lemma expansion (H : Subgroup G) (B S : Finset G)
    (hB : Subgroup.closure (B : Set G) = H) (D : ℕ)
    (hb : ∀ a ∈ B, loss S a ≤ D)
    (hs : 2 * #S ≤ Nat.card H) (hd : 2*D < #S) : #B ≤ 16 * D := by
  let ball := fun r => (elts H).filter fun a => loss S a ≤ r
  have inside : ∀ a ∈ B, a ∈ H := fun a ha => hB ▸ Subgroup.subset_closure ha
  have upper (r : ℕ) (hr : 2*r < #S) : #(ball r) < 2 * #S := by
    have hle : #(ball r) * (#S-r) ≤ #S * #S := by
      calc
        _ = ∑ _a ∈ ball r, (#S-r) := by simp
        _ ≤ _ := le_trans (sum_le_sum (s := ball r) (g := fun a => #(S ∩ a • S))
          (fun a ha => by
            have := (mem_filter.mp ha).2
            have := loss_inter S a
            omega)) (overlaps S _)
    by_contra! hge
    nlinarith [Nat.sub_add_cancel (show r ≤ #S by omega),
      Nat.mul_le_mul_right (#S-r) hge]
  have grow (i : ℕ) (hi : 2*((3*i+1)*D) < #S) :
      (i+1)*#B ≤ #(ball ((3*i+1)*D)) := by
    induction i with
    | zero =>
      simp only [Nat.mul_zero, zero_add, one_mul]
      exact card_le_card fun a ha => mem_filter.mpr ⟨mem_elts.mpr (inside a ha),hb a ha⟩
    | succ i ih =>
      let r := (3*i+1)*D
      have he : (3*(i+1)+1)*D = r+3*D := by unfold r; ring
      rw [he] at hi ⊢
      have hx : ∃ a ∈ H, r+D < loss S a := by
        by_contra! hevery
        have sub : elts H ⊆ ball (r+D) := fun a ha => mem_filter.mpr ⟨ha, hevery _ (mem_elts.mp ha)⟩
        have hl := card_le_card sub
        rw [card_elts] at hl
        have := upper (r+D) (by omega)
        omega
      obtain ⟨x,hx,hlo,hup⟩ := closed_ball H B S hB D hb (r+D) hx
      have sep : ∀ y ∈ x • B, r < loss S y ∧ y ∈ ball (r+3*D) := by
        intro y hy
        obtain ⟨a,ha,rfl⟩ := mem_smul_finset.mp hy
        change r < loss S (x*a) ∧ x*a ∈ _
        have lo := loss_add S (x*a) a⁻¹
        rw [mul_inv_cancel_right,loss_inv] at lo
        have up := loss_add S x a
        have := hb a ha
        exact ⟨by omega, mem_filter.mpr ⟨mem_elts.mpr (H.mul_mem hx (inside a ha)),by omega⟩⟩
      have dis : Disjoint (ball r) (x • B) := disjoint_left.mpr fun y hy hy' =>
        (sep y hy').1.not_ge (mem_filter.mp hy).2
      have sub : ball r ∪ x • B ⊆ ball (r+3*D) := by
        intro y hy
        rcases mem_union.mp hy with hy | hy
        · obtain ⟨hm,hw⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨hm,hw.trans (Nat.le_add_right ..)⟩
        · exact (sep y hy).2
      have tot := card_le_card sub
      rw [card_union_of_disjoint dis,card_smul_finset] at tot
      rw [add_mul,one_mul]
      exact le_trans (Nat.add_le_add_right (ih (by change 2*r < #S; omega)) _) tot
  have aux (i : ℕ) (hi : 2*((3*i+1)*D) < #S) :=
    (grow i hi).trans_lt (upper _ hi)
  by_cases hD : D = 0
  · have := aux (2*#S) (by simp only [hD,mul_zero]; omega)
    have hpos : 0 < #B := by
      by_contra! h
      have emp := card_eq_zero.mp (by omega : #B = 0)
      have : Nat.card H = 1 := by rw [← hB, emp]; simp
      omega
    nlinarith
  let i := (#S-2*D-1)/(6*D)
  have h1 : i*(6*D) ≤ #S-2*D-1 := Nat.div_mul_le_self ..
  have h2 : #S-2*D-1 < (i+1)*(6*D) := by
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 6*D)).mp (by exact (Nat.lt_succ_self i))
  have h3 := aux i (by nlinarith [show #S-2*D-1+1+2*D = #S by omega])
  by_contra! hh
  nlinarith [Nat.mul_le_mul_left (i+1) hh.le, show #S-2*D-1+1+2*D = #S by omega]

private def products (A : Finset G) := A.powerset.image fun U => ∏ x ∈ U, x

private lemma prod_mem {A : Finset G} {x : G} :
    x ∈ products A ↔ ∃ T ⊆ A, ∏ a ∈ T, a = x := by simp [products]

private lemma single_mem {A : Finset G} : A ⊆ products A :=
  fun a ha => prod_mem.mpr ⟨{a}, singleton_subset_iff.mpr ha, prod_singleton ..⟩

private lemma mul_mem {A B : Finset G} {x y : G} (h : Disjoint A B)
    (hx : x ∈ products A) (hy : y ∈ products B) : x*y ∈ products (A ∪ B) := by
  obtain ⟨T,hT,rfl⟩ := prod_mem.mp hx
  obtain ⟨U,hU,rfl⟩ := prod_mem.mp hy
  exact prod_mem.mpr ⟨T ∪ U,union_subset_union hT hU,prod_union (h.mono hT hU)⟩

private lemma inside_products {H : Subgroup G} {A : Finset G} (ha : A ⊆ elts H) :
    products A ⊆ elts H := by
  intro x hx
  obtain ⟨T,hT,rfl⟩ := prod_mem.mp hx
  exact mem_elts.mpr (H.prod_mem fun a h => mem_elts.mp (ha (hT h)))

private lemma complement_loss {H : Subgroup G} {T : Finset G} (ht : T ⊆ elts H)
    {x : G} (hx : x ∈ H) : loss (elts H \ T) x = loss T x := by
  have eq : x • elts H = elts H := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_smul_finset])
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_smul_finset.mp hy
    exact mem_elts.mpr (H.mul_mem hx (mem_elts.mp hz))
  have h : (elts H \ x • T) \ (elts H \ T) = T \ x • T := by
    ext a
    simp only [mem_sdiff]
    have := @ht a
    tauto
  unfold loss
  rw [smul_finset_sdiff,eq,h]
  have e := loss_inter T x
  unfold loss at e
  have := card_sdiff_add_card_inter T (x • T)
  omega

private lemma grow_products {H : Subgroup G} {A U : Finset G} {D : ℕ}
    (ha : A ⊆ elts H) (hu : U ⊆ A)
    (hmiss : ¬ elts H ⊆ products A)
    (hs : 2*D < #U) (hb : 16*D < #(A \ U))
    (hgen : Subgroup.closure ((A \ U : Finset G) : Set G) = H) :
    ∃ W ⊆ A, #W = #U+1 ∧ #(products U) + D < #(products W) := by
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hmiss
  have ht := inside_products (hu.trans ha)
  have hm : #(A \ U) ≤ #(elts H \ products U) := by
    refine card_le_card_of_injOn (fun x => z / x) ?_ (fun x _ y _ h => div_right_injective h)
    intro x hx
    have xA := (mem_sdiff.mp hx).1
    refine mem_sdiff.mpr ⟨mem_elts.mpr (H.div_mem (mem_elts.mp hz) (mem_elts.mp (ha xA))),?_⟩
    intro hy
    have he : U ∪ (A \ U) = A := union_sdiff_of_subset hu
    have h := mul_mem disjoint_sdiff_self_right hy (single_mem hx)
    rw [he,div_mul_cancel] at h
    exact hz' h
  have grow : ∃ x ∈ A \ U, D < loss (products U) x := by
    by_contra! hn
    by_cases small : 2 * #(products U) ≤ Nat.card H
    · exact hb.not_ge (expansion H _ _ hgen D hn small (hs.trans_le (card_le_card single_mem)))
    · have eq := card_sdiff_of_subset ht
      rw [card_elts] at eq
      refine hb.not_ge (expansion H _ (elts H \ products U) hgen D ?_ (by omega) (by omega))
      intro x hx
      rw [complement_loss ht (mem_elts.mp (ha (mem_sdiff.mp hx).1))]
      exact hn x hx
  obtain ⟨x,hx,hgain⟩ := grow
  obtain ⟨hxA,hxu⟩ := mem_sdiff.mp hx
  refine ⟨insert x U,insert_subset hxA hu,card_insert_of_notMem hxu,?_⟩
  have sub : products U ∪ (x • products U \ products U) ⊆ products (insert x U) := by
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨T,hT,he⟩ := prod_mem.mp hy
      exact prod_mem.mpr ⟨T,hT.trans (subset_insert ..),he⟩
    · obtain ⟨t,ht,rfl⟩ := mem_smul_finset.mp (mem_sdiff.mp hy).1
      obtain ⟨T,hT,rfl⟩ := prod_mem.mp ht
      exact prod_mem.mpr ⟨insert x T,insert_subset_insert x hT,prod_insert (fun h => hxu (hT h))⟩
  have hh := card_le_card sub
  rw [card_union_of_disjoint disjoint_sdiff_self_right] at hh
  exact lt_of_lt_of_le (Nat.add_lt_add_left hgain _) hh

set_option maxHeartbeats 900000 in
private lemma core (A : Finset G) (L : ℕ) (hl : 85 ≤ L)
    (hA : L + (144 * Nat.card G).sqrt ≤ #A) :
    ∃ H : Subgroup G, L ≤ Nat.card H ∧ elts H ⊆ products (A ∩ elts H) := by
  let Good (H : Subgroup G) := L + (144 * Nat.card H).sqrt ≤ #(A ∩ elts H)
  have ht : Good ⊤ := by
    simpa [Good,elts,Nat.card_eq_fintype_card] using hA
  obtain ⟨H,hgood,hmin⟩ := Set.exists_min_image {H | Good H}
    (fun H => Nat.card H) (Set.toFinite _) ⟨⊤,ht⟩
  let B := A ∩ elts H
  let k := (144 * Nat.card H).sqrt
  change L + k ≤ #B at hgood
  have hb : B ⊆ elts H := inter_subset_right
  have hcard := card_le_card hb
  rw [card_elts] at hcard
  have lo : k*k ≤ 144 * Nat.card H := Nat.sqrt_le _
  have up : 144 * Nat.card H < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have hk : 150 ≤ k := by
    by_contra! e
    nlinarith
  refine ⟨H,by omega,?_⟩
  by_contra hm
  let D := (7*k)/160
  have hgen (U : Finset G) (hu : U ⊆ B) (hsmall : 100*#U ≤ 28*k) :
      Subgroup.closure ((B \ U : Finset G) : Set G) = H := by
    let K := Subgroup.closure ((B \ U : Finset G) : Set G)
    have hkh : K ≤ H := (Subgroup.closure_le H).mpr fun x hx =>
      mem_elts.mp (hb (mem_sdiff.mp hx).1)
    change K = H
    by_contra hn
    have lt : Nat.card K < Nat.card H := by
      rw [← card_elts, ← card_elts]
      apply card_lt_card
      refine ⟨fun x hx => mem_elts.mpr (hkh (mem_elts.mp hx)),fun h => hn (le_antisymm hkh ?_)⟩
      exact fun x hx => mem_elts.mp (h (mem_elts.mpr hx))
    have dbl : 2 * Nat.card K ≤ Nat.card H := by
      obtain ⟨j,hj⟩ := Subgroup.card_dvd_of_le hkh
      have : 2 ≤ j := by nlinarith
      nlinarith
    have hks := Nat.sqrt_le (144 * Nat.card K)
    have hh : 100 * (144 * Nat.card K).sqrt ≤ 72*k := by
      by_contra! hc
      nlinarith [mul_self_le_mul_self (Nat.zero_le _) hc.le]
    have hsub : B \ U ⊆ A ∩ elts K := by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1,
        mem_elts.mpr (Subgroup.subset_closure (show x ∈ ((B \ U : Finset G) : Set G) from hx))⟩
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset hu] at hle
    exact lt.not_ge (hmin K (show Good K from by unfold Good; omega))
  have step (i : ℕ) (hi : 100*i ≤ 17*k+100) :
      ∃ U ⊆ B, #U = 2*D+1+i ∧ i * (D+1) ≤ #(products U) := by
    induction i with
    | zero =>
      obtain ⟨U,hu,he⟩ := exists_subset_card_eq (s := B) (n := 2*D+1) (by unfold D; omega)
      exact ⟨U,hu,he,by simp⟩
    | succ i ih =>
      obtain ⟨U,hu,he,hp⟩ := ih (by omega)
      obtain ⟨W,hw,he',hp'⟩ := grow_products (D := D) hb hu hm (by omega)
        (by rw [card_sdiff_of_subset hu]; unfold D at *; omega)
        (hgen U hu (by unfold D at *; omega))
      exact ⟨W,hw,by omega,by rw [add_mul,one_mul]; omega⟩
  obtain ⟨U,hu,_,hbig⟩ := step (17*k/100+1) (by omega)
  have hbound := card_le_card (inside_products (hu.trans hb))
  rw [card_elts] at hbound
  have h1 : 17*k+1 ≤ 100*(17*k/100+1) := by omega
  have h2 : 7*k+1 ≤ 160*(D+1) := by unfold D; omega
  nlinarith [Nat.mul_le_mul h1 h2]

set_option maxHeartbeats 1000000 in
private lemma full_or_sparse (A : Finset G) (L : ℕ) (hl : 85 ≤ L)
    (hA : L + (144 * Nat.card G).sqrt ≤ #A)
    (hm : ¬ (univ : Finset G) ⊆ products A) :
    ∃ K : Subgroup G, L ≤ Nat.card K ∧ (#(A \ elts K)+2)*Nat.card K ≤ Nat.card G := by
  obtain ⟨H,hh,hH⟩ := core A L hl hA
  let S := products A
  let K := MulAction.stabilizer G S
  have splitA (B : Finset G) (hB : B ⊆ A) :
      products A = products B * products (A \ B) := by
    ext x
    rw [mem_mul]
    constructor
    · intro hx
      obtain ⟨T,hT,rfl⟩ := prod_mem.mp hx
      refine ⟨_,prod_mem.mpr ⟨T ∩ B,inter_subset_right,rfl⟩,_,
        prod_mem.mpr ⟨T \ B,sdiff_subset_sdiff hT (Subset.refl _),rfl⟩,?_⟩
      exact prod_inter_mul_prod_sdiff T B id
    · rintro ⟨a,ha,b,hb,rfl⟩
      simpa [union_sdiff_of_subset hB] using mul_mem disjoint_sdiff_self_right ha hb
  have keep (a : G) (B : Finset G) (hb : B ⊆ A) (hc : ∀ x ∈ products B, a*x ∈ products B) :
      a ∈ K := by
    apply MulAction.mem_stabilizer_iff.mpr
    change a • products A = products A
    rw [splitA B hb]
    refine eq_of_subset_of_card_le ?_ (by rw [card_smul_finset])
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_smul_finset.mp hy
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hx
    exact mem_mul.mpr ⟨_,hc u hu,v,hv,mul_assoc ..⟩
  have hk : H ≤ K := by
    intro a ha
    apply keep a (A ∩ elts H) inter_subset_left
    intro x hx
    exact hH (mem_elts.mpr (H.mul_mem ha (mem_elts.mp (inside_products inter_subset_right hx))))
  have card_bound (B : Finset G) (hB : B ⊆ A \ elts K) :
      (#B+1) * Nat.card K ≤ #(elts K * products B) := by
    induction B using Finset.induction_on with
    | empty =>
      have h1 : (1 : G) ∈ products ∅ := prod_mem.mpr ⟨∅,Subset.rfl,prod_empty⟩
      have sub : elts K ⊆ elts K * products ∅ := fun x hx =>
        mem_mul.mpr ⟨x,hx,1,h1,mul_one x⟩
      simpa using card_le_card sub
    | @insert a B ha ih =>
      obtain ⟨ham,hb⟩ := insert_subset_iff.mp hB
      have hne := (mem_sdiff.mp ham).2
      have extB : ∃ x ∈ products B, a*x ∉ elts K * products B := by
        by_contra! no
        apply hne
        rw [mem_elts]
        apply MulAction.mem_stabilizer_iff.mpr
        refine eq_of_subset_of_card_le ?_ (by rw [card_smul_finset])
        intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_smul_finset.mp hy
        change a * z ∈ products A
        have sub : B ⊆ A := hb.trans sdiff_subset
        unfold S at hz
        rw [splitA B sub] at hz
        obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hz
        obtain ⟨g,hg,w,hw,he⟩ := mem_mul.mp (no u hu)
        rw [← mul_assoc,← he,mul_assoc]
        have hv' : w*v ∈ S := by
          unfold S
          rw [splitA B sub]
          exact mem_mul.mpr ⟨w,hw,v,hv,rfl⟩
        have hact : g • S = S := MulAction.mem_stabilizer_iff.mp (mem_elts.mp hg : g ∈ K)
        change g * (w*v) ∈ S
        rw [← hact]
        exact mem_smul_finset.mpr ⟨_,hv',rfl⟩
      obtain ⟨x,hx,hout⟩ := extB
      have dis : Disjoint (elts K * products B) ((a*x) • elts K) := by
        apply disjoint_left.mpr
        intro y hy hz
        obtain ⟨g,hg,rfl⟩ := mem_smul_finset.mp hz
        obtain ⟨h,hh',z,hz,he⟩ := mem_mul.mp hy
        apply hout
        refine mem_mul.mpr ⟨_,mem_elts.mpr (K.div_mem (mem_elts.mp hh') (mem_elts.mp hg)),z,hz,?_⟩
        change h*z = a*x*g at he
        rw [div_mul_eq_mul_div,he,mul_div_cancel_right]
      have sub : elts K * products B ∪ (a*x) • elts K ⊆ elts K * products (insert a B) := by
        intro y hy
        rcases mem_union.mp hy with hy | hy
        · obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hy
          obtain ⟨T,hT,rfl⟩ := prod_mem.mp hv
          exact mem_mul.mpr ⟨u,hu,_,prod_mem.mpr ⟨T,hT.trans (subset_insert ..),rfl⟩,rfl⟩
        · obtain ⟨g,hg,rfl⟩ := mem_smul_finset.mp hy
          obtain ⟨T,hT,rfl⟩ := prod_mem.mp hx
          exact mem_mul.mpr ⟨g,hg,_,prod_mem.mpr ⟨insert a T,insert_subset_insert a hT,
            prod_insert (fun h => ha (hT h))⟩,mul_comm ..⟩
      have hs := card_le_card sub
      rw [card_union_of_disjoint dis,card_smul_finset,card_elts] at hs
      rw [card_insert_of_notMem ha,add_mul (#B+1),one_mul]
      exact (Nat.add_le_add_right (ih hb) _).trans hs
  refine ⟨K,hh.trans (Subgroup.card_le_of_le hk),?_⟩
  obtain ⟨z,_,hz⟩ := not_subset.mp hm
  let T := elts K * products (A \ elts K)
  have hdis : Disjoint T (z • elts K) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨g,hg,rfl⟩ := mem_smul_finset.mp hy'
    obtain ⟨h,hh',x,hx,he⟩ := mem_mul.mp hy
    have hmem : h/g ∈ K := K.div_mem (mem_elts.mp hh') (mem_elts.mp hg)
    have heq : (h/g) • S = S := MulAction.mem_stabilizer_iff.mp hmem
    have xm : x ∈ S := by
      obtain ⟨W,hw,rfl⟩ := prod_mem.mp hx
      exact prod_mem.mpr ⟨W,hw.trans sdiff_subset,rfl⟩
    apply hz
    change z ∈ S
    rw [← heq]
    refine mem_smul_finset.mpr ⟨x,xm,?_⟩
    change h*x = z*g at he
    change h/g*x = z
    rw [div_mul_eq_mul_div,he,mul_div_cancel_right]
  have hle := card_le_univ (T ∪ z • elts K)
  rw [card_union_of_disjoint hdis,card_smul_finset,card_elts,← Nat.card_eq_fintype_card] at hle
  rw [show #(A \ elts K)+2 = #(A \ elts K)+1+1 by omega,add_mul (_+1),one_mul]
  exact (Nat.add_le_add_right (card_bound _ Subset.rfl) _).trans hle

end Groups

section Sieve
private def rough (A : Finset ℕ) (n : ℕ) :=
  (Icc 1 n).filter fun a => ∀ p ∈ A, ¬ p ∣ a

private def q (i : ℕ) := max 2 (2*i+1)

private lemma max_lower {A : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (ha : ∀ a ∈ A, Nat.Prime a ∧ a < p) : q #A ≤ p := by
  refine max_le hp.two_le ?_
  have h : #A ≤ p/2 := by
    refine le_trans (card_le_card_of_injOn (t := range (p/2)) (fun a => (a-1)/2) ?_ ?_) (card_range _).le
    · intro a h
      obtain ⟨hh,hp'⟩ := ha a h
      have := hh.two_le
      exact mem_range.mpr (by change (a-1)/2 < p/2; omega)
    · intro a h b h' he
      change (a-1)/2 = (b-1)/2 at he
      obtain ⟨pa,la⟩ := ha a h
      obtain ⟨pb,lb⟩ := ha b h'
      have aa := pa.two_le
      have bb := pb.two_le
      rcases pa.eq_two_or_odd with rfl | hi <;>
        rcases pb.eq_two_or_odd with rfl | hj <;> try omega

  rcases hp.eq_two_or_odd with rfl | hk
  · have emp : A = ∅ := eq_empty_of_forall_notMem fun a h =>
      ((ha a h).2.not_ge (ha a h).1.two_le)
    simp [emp]
  · omega

private lemma rough_remove {p : ℕ} (hp : p.Prime) (A : Finset ℕ)
    (ha : ∀ a ∈ A, Nat.Prime a ∧ a < p) (n : ℕ) :
    #(rough (insert p A) n) + #(rough A (n/p)) = #(rough A n) := by
  have h : (rough A n).filter (fun a => p ∣ a) = (rough A (n/p)).image (p * ·) := by
    ext a
    constructor
    · intro h
      obtain ⟨h,⟨x,rfl⟩⟩ := mem_filter.mp h
      obtain ⟨hx,ha'⟩ := mem_filter.mp h
      obtain ⟨lo,hi⟩ := mem_Icc.mp hx
      refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hp.pos).mpr
        (by rwa [mul_comm])⟩,fun b hb hd => ha' b hb (dvd_mul_of_dvd_right hd _)⟩,rfl⟩
      by_contra! hzero
      simp [show x = 0 by omega] at lo
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hxx,hc⟩ := mem_filter.mp hx
      obtain ⟨lo,hi⟩ := mem_Icc.mp hxx
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.mul_pos hp.pos lo,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hi⟩,?_⟩,
        dvd_mul_right ..⟩
      intro b hb hd
      have hn := ha b hb
      rcases hn.1.dvd_mul.mp hd with he | he
      · exact hn.2.ne ((Nat.prime_dvd_prime_iff_eq hn.1 hp).mp he)
      · exact hc b hb he
  have h' : (rough A n).filter (fun a => ¬ p ∣ a) = rough (insert p A) n := by
    ext x
    simp [rough,and_assoc,and_left_comm,and_comm]
  have tot := card_filter_add_card_filter_not (s := rough A n) (fun a => p ∣ a)
  rw [h,h',card_image_of_injective _ (mul_right_injective₀ hp.ne_zero),add_comm] at tot
  exact tot

private def rate (A : Finset ℕ) : ℚ := ∏ p ∈ A, (1-1/(p : ℚ))

private lemma rate_range {A : Finset ℕ} (ha : ∀ p ∈ A, Nat.Prime p) :
    0 ≤ rate A ∧ rate A ≤ 1 := by
  have h (p : ℕ) (hp : p ∈ A) : 0 ≤ 1 - 1/(p : ℚ) := by
    have : (1 : ℚ) < p := by exact_mod_cast (ha p hp).one_lt
    exact sub_nonneg.mpr (div_le_self (by norm_num) this.le)
  exact ⟨prod_nonneg h,prod_le_one h fun p _ => sub_le_self _ (by positivity)⟩

private lemma rough_est (A : Finset ℕ) (ha : ∀ p ∈ A, Nat.Prime p) (n : ℕ) :
    |(#(rough A n) : ℚ) - rate A * n| ≤ 2^#A - 1 := by
  induction A using Finset.induction_on_max generalizing n with
  | empty => simp [rough,rate,Nat.card_Icc]
  | @insert p A h ih =>
    have hp := ha p (mem_insert_self ..)
    have ha' : ∀ a ∈ A, Nat.Prime a := fun a h => ha _ (mem_insert_of_mem h)
    have hl : p ∉ A := fun hm => lt_irrefl _ (h p hm)
    have e : (#(rough (insert p A) n) : ℚ) + #(rough A (n/p)) = #(rough A n) := by
      exact_mod_cast rough_remove hp A (fun a ha => ⟨ha' a ha,h a ha⟩) n
    have er : rate (insert p A) = (1-1/(p : ℚ)) * rate A := prod_insert hl
    have ppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have low : ((n/p : ℕ) : ℚ) ≤ n/(p : ℚ) := by
      rw [le_div_iff₀ ppos]
      exact_mod_cast Nat.div_mul_le_self n p
    have high : (n : ℚ)/p < ((n/p : ℕ) : ℚ)+1 := by
      rw [div_lt_iff₀ ppos]
      exact_mod_cast (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self (n/p))
    obtain ⟨rl,ru⟩ := rate_range ha'
    obtain ⟨l₁,u₁⟩ := abs_le.mp (ih ha' n)
    obtain ⟨l₂,u₂⟩ := abs_le.mp (ih ha' (n/p))
    rw [card_insert_of_notMem hl,pow_succ,er,
        show (1-1/(p:ℚ))*rate A*n = rate A*n-rate A*(n/(p:ℚ)) by ring]
    apply abs_le.mpr
    constructor <;> linarith [mul_le_mul_of_nonneg_left low rl,mul_le_mul_of_nonneg_left high.le rl]

private def density : ℕ → ℚ
  | 0 => 1
  | i+1 => density i * (1-1/(q i : ℚ))

private def cost (t : ℕ) : ℕ → ℚ
  | 0 => 0
  | i+1 => cost t i + if t ≤ i then 1/(q i : ℚ) else 0

private lemma rate_lower (A : Finset ℕ) (ha : ∀ p ∈ A, Nat.Prime p) :
    density #A ≤ rate A := by
  induction A using Finset.induction_on_max with
  | empty => simp [rate,density]
  | @insert p A h ih =>
    have hp := ha p (mem_insert_self ..)
    have ha' : ∀ a ∈ A, Nat.Prime a := fun a h => ha _ (mem_insert_of_mem h)
    have hl : p ∉ A := fun hm => lt_irrefl _ (h p hm)
    have hq : (q #A : ℚ) ≤ p := by exact_mod_cast max_lower hp (fun a h' => ⟨ha' a h',h _ h'⟩)
    have hq' : (1:ℚ) ≤ q #A := by exact_mod_cast (show 1 ≤ q #A by unfold q; omega)
    rw [card_insert_of_notMem hl,density,show rate (insert p A) =
      rate A * (1-1/(p:ℚ)) by rw [mul_comm]; exact prod_insert hl]
    exact mul_le_mul (ih ha') (sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hq) _)
      (sub_nonneg.mpr (div_le_self (by norm_num) hq')) (rate_range ha').1

private lemma rough_bound (A : Finset ℕ) (ha : ∀ p ∈ A, Nat.Prime p)
    (n t : ℕ) (ht : t ≤ #A) (hc : cost t #A ≤ 1) :
    density t * (1-cost t #A) * n - ((#A:ℚ)+1-t)*2^t ≤ (#(rough A n) : ℚ) := by
  have aux : ∃ r : ℚ, density t ≤ r ∧ 0 ≤ r ∧
      (∀ m, m ≤ n → (#(rough A m):ℚ) ≤ r*m + 2^t) ∧
      r * (1-cost t #A) * n - ((#A:ℚ)+1-t)*2^t ≤ (#(rough A n) : ℚ) := by
    clear hc
    induction A using Finset.induction_on_max with
    | empty =>
      simp only [card_empty, nonpos_iff_eq_zero] at ht
      subst t
      exact ⟨1,le_rfl,by norm_num,by simp [rough,Nat.card_Icc],by simp [cost,rough,Nat.card_Icc]⟩
    | @insert p A h ih =>
      have hp := ha p (mem_insert_self ..)
      have ha' : ∀ a ∈ A, Nat.Prime a := fun a h => ha _ (mem_insert_of_mem h)
      have hl : p ∉ A := fun hm => lt_irrefl _ (h p hm)
      by_cases eq : t = #(insert p A)
      · subst t
        have hz (i j : ℕ) (hij : i ≤ j) : cost j i = 0 := by
          induction i with
          | zero => rfl
          | succ i hi => rw [cost,if_neg (by omega),hi (by omega),add_zero]
        refine ⟨_,rate_lower _ ha,(rate_range ha).1,fun m _ => ?_,?_⟩
        · linarith [(abs_le.mp (rough_est _ ha m)).2]
        · rw [hz _ _ le_rfl]
          linarith [(abs_le.mp (rough_est _ ha n)).1]
      rw [card_insert_of_notMem hl] at ht eq ⊢
      obtain ⟨r,hr,hr0,hu,hlo⟩ := ih ha' (by omega)
      refine ⟨r,hr,hr0,fun m hm => ?_,?_⟩
      · have he := rough_remove hp A (fun a ha => ⟨ha' a ha,h a ha⟩) m
        exact le_trans (Nat.cast_le.mpr (by omega)) (hu m hm)
      have hq := max_lower hp (fun a h' => ⟨ha' a h',h _ h'⟩)
      have hqp : (0:ℚ) < q #A := by exact_mod_cast (show 0 < q #A by unfold q; omega)
      have hd : ((n/p : ℕ):ℚ) ≤ 1/(q #A:ℚ)*n := by
        rw [one_div,inv_mul_eq_div,le_div_iff₀ hqp]
        exact_mod_cast (Nat.mul_le_mul_left (n/p) hq).trans (Nat.div_mul_le_self ..)
      have e : (#(rough (insert p A) n) : ℚ) + #(rough A (n/p)) = #(rough A n) := by
        exact_mod_cast rough_remove hp A (fun a ha => ⟨ha' a ha,h a ha⟩) n
      rw [cost,if_pos (by omega),Nat.cast_succ]
      linarith [hu (n/p) (Nat.div_le_self ..),mul_le_mul_of_nonneg_left hd hr0]
  obtain ⟨r,hr,_,_,he⟩ := aux
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hc)) (Nat.cast_nonneg _)) le_rfl) he

private lemma density_big (t : ℕ) (ht : 20 ≤ t) :
    (3 : ℚ)/(t+15) ≤ density t := by
  induction t, ht using Nat.le_induction with
  | base => decide +kernel
  | succ t ht ih =>
    have hq : (q t : ℚ) = 2*t+1 := by unfold q; rw [max_eq_right (by omega)]; push_cast; rfl
    have ht' : (20 : ℚ) ≤ t := by exact_mod_cast ht
    rw [density,hq,Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih
      (sub_nonneg.mpr (div_le_self (by norm_num) (by linarith))))
    field_simp
    nlinarith

private lemma cost_big (t s : ℕ) (hs : s ≤ 2*t) : cost t s ≤ 1/2 := by
  have aux (i : ℕ) : cost t i ≤ ((i-t:ℕ) : ℚ)/(2*t+1) := by
    induction i with
    | zero => simp [cost]
    | succ i ih =>
      rw [cost]
      split
      next hi =>
        have hq : (2*(t:ℚ)+1) ≤ q i := by exact_mod_cast (show 2*t+1 ≤ q i by unfold q; omega)
        rw [show i+1-t = i-t+1 by omega,Nat.cast_add,Nat.cast_one,add_div]
        exact add_le_add ih (one_div_le_one_div_of_le (by positivity) hq)
      next hi => simpa [Nat.sub_eq_zero_of_le (show i+1 ≤ t by omega),
        Nat.sub_eq_zero_of_le (show i ≤ t by omega)] using ih
  refine (aux s).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h : ((s-t:ℕ):ℚ) ≤ t := by exact_mod_cast (show s-t ≤ t by omega)
  linarith

private lemma power_big (t : ℕ) (ht : 20 ≤ t) :
    4*(2*t+2)*(2*t+1) < 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; nlinarith

private def sTest (s t n : ℕ) : Prop :=
  cost t s ≤ 1 ∧
    (n : ℚ) < (s+2:ℚ)*(density t * (1-cost t s)*n - ((s:ℚ)+1-t)*2^t)

private instance (s t n : ℕ) : Decidable (sTest s t n) := by unfold sTest; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem short_tests : ∀ s : Fin 40,
    sTest s ((s.val+2)/3) (max 12000 (2^s.val)) := by decide +kernel

set_option maxHeartbeats 800000 in
private lemma sieve_numeric (s n : ℕ) (hn : 12000 ≤ n) (hp : 2^s ≤ n) :
    ∃ t ≤ s, sTest s t n := by
  by_cases hs : s < 40
  · let t := (s+2)/3
    let m := max 12000 (2^s)
    obtain ⟨hc,he⟩ : sTest s t m := short_tests ⟨s,hs⟩
    refine ⟨t,by unfold t; omega,hc,?_⟩
    have hmn : (m : ℚ) ≤ n := by exact_mod_cast max_le hn hp
    have h0 : (0:ℚ) < m := by exact_mod_cast (show 0 < m by unfold m; omega)
    have ht : (t:ℚ) ≤ s := by exact_mod_cast (show t ≤ s by unfold t; omega)
    have hpos : 0 ≤ ((s:ℚ)+2)*(((s:ℚ)+1-t)*2^t) := by
      have : (0 : ℚ) ≤ s+1-(t:ℚ) := by linarith
      positivity
    have hmul : 1 < ((s:ℚ)+2)*(density t*(1-cost t s)) := by
      apply lt_of_mul_lt_mul_right _ h0.le
      linarith
    linarith [mul_nonneg (sub_nonneg.mpr hmul.le) (sub_nonneg.mpr hmn)]
  let t := (s+1)/2
  have ht : 20 ≤ t := by unfold t; omega
  have hst : s ≤ 2*t := by unfold t; omega
  have hts : 2*t ≤ s+1 := by unfold t; omega
  have hc := cost_big t s hst
  refine ⟨t,by omega,by linarith,?_⟩
  have h1 : (2:ℚ)*t ≤ s+1 := by exact_mod_cast hts
  have h2 : (20:ℚ) ≤ t := by exact_mod_cast ht
  have h3 : (3:ℚ)/2 ≤ (s+2:ℚ)*(density t * (1-cost t s)) := by
    refine le_trans (b := (s+2:ℚ)*((3/(t+15))*(1/2))) ?_ ?_
    · field_simp
      linarith
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul (density_big t ht) (by linarith) (by norm_num)
          (le_trans (by positivity) (density_big t ht))) (by positivity)
  have h4 : 2*(s+2)*(s+1)*2^t < n := by
    have hpow : 2^(2*t) ≤ 2*n := calc
      _ ≤ 2^(s+1) := Nat.pow_le_pow_right (by decide) hts
      _ ≤ _ := by rw [pow_succ]; omega
    rw [two_mul t,pow_add] at hpow
    have ha : 4*(s+2)*(s+1) < 2^t := lt_of_le_of_lt (by gcongr) (power_big t ht)
    nlinarith [Nat.mul_lt_mul_of_pos_right ha (show 0 < 2^t by positivity)]
  have h5 : (2:ℚ)*(s+2)*(s+1)*2^t < n := by exact_mod_cast h4
  linarith [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℚ) n),
    show (0:ℚ) ≤ (s+2:ℚ)*t*2^t by positivity]

private lemma sieve (A : Finset ℕ) (ha : ∀ p ∈ A, Nat.Prime p)
    (n : ℕ) (hn : 12000 ≤ n) (hp : 2^#A ≤ n) :
    n < (#A+2)*#(rough A n) := by
  obtain ⟨t,ht,hc,he⟩ := sieve_numeric #A n hn hp
  exact_mod_cast he.trans_le (mul_le_mul_of_nonneg_left (rough_bound A ha n t ht hc) (by positivity))

end Sieve

section Certificates

-- Each row encodes a primitive root, followed by increasing exponents in base 16384.

private def valP (p g i : ℕ) :=
  (g^(i%128) * (g^128 % p)^(i/128)) % p

private def factors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, d => if d = 0 then [] else d%16384 :: factors k (d/16384)

-- Fixed factorials for trial division in the two short ranges.
private def f180 : ℕ := 200896062499134299656951336898466838917540340798867777940435335160044860953395980941180138112097309735631594101037399609671032132186331495273609598531966730972945653558819806475064353856858157445040809209560358463319644664891114256430017824141796753818192338642302693327818731986039603200000000000000000000000000000000000000000000

private def primeB (n : ℕ) : Bool :=
  if n ≤ 14 then decide n.Prime
  else if n ≤ 180 then n.gcd 87178291200 == 1
  else n.gcd f180 == 1

private def pickP (p g i : ℕ) :=
  if primeB (valP p g i) then valP p g i else p - valP p g i

private def blockOK (p g k : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ => false)
    (fun _ nextBlock code lo len =>
      if (p-1)/2 ≤ len then true
      else
        let i := code % 16384
        decide (lo < i ∧ i ≤ len ∧ i < (p-1)/2) && primeB (pickP p g i) &&
          nextBlock (code/16384) i (len+i)) k

private lemma block_succ (p g k d lo len : ℕ) :
    blockOK p g (k+1) d lo len =
      if (p-1)/2 ≤ len then true
      else
        let i := d % 16384
        decide (lo < i ∧ i ≤ len ∧ i < (p-1)/2) && primeB (pickP p g i) &&
          blockOK p g k (d/16384) i (len+i) := rfl

private def rowOK (p code : ℕ) : Bool :=
  let g := code%16384
  let fs := factors 13 (code/2^210)
  decide (0 < g ∧ g < p ∧ fs.prod = p-1) &&
    (fs.all fun r => primeB r && valP p g ((p-1)/r) != 1) &&
    blockOK p g 15 (code/16384) 0 1

private def batchOK (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => true)
    (fun _ nextBatch p data =>
      if primeB p then rowOK p (data%2^392) && nextBatch (p+2) (data / 2^392)
      else nextBatch (p+2) data) k

private lemma batch_succ (k p d : ℕ) :
    batchOK (k+1) p d =
      if primeB p then rowOK p (d%2^392) && batchOK k (p+2) (d/2^392)
      else batchOK k (p+2) d := rfl

private lemma trial {n k : ℕ} (lo : k < n) (hk : 1 ≤ k) (lt : n < k*k) :
    n.gcd k.factorial = 1 ↔ n.Prime := by
  constructor
  · intro h
    by_contra hm
    have le := Nat.minFac_sq_le_self (by omega : 0 < n) hm
    have hle : n.minFac ≤ k := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (Nat.minFac_pos n) hle)
    exact (Nat.minFac_prime (by omega : n ≠ 1)).not_dvd_one (h ▸ hd)
  · intro h
    rw [← Nat.coprime_iff_gcd_eq_one,h.coprime_iff_not_dvd,h.dvd_factorial]
    exact lo.not_ge

private lemma primeB_iff {n : ℕ} (hn : n < 32400) : primeB n = true ↔ n.Prime := by
  unfold primeB
  split
  · simp
  next h =>
    split
    next le =>
      rw [beq_iff_eq,show 87178291200 = Nat.factorial 14 by decide]
      exact trial (by omega) (by decide) (by omega)
    next h' =>
      rw [beq_iff_eq,show f180 = Nat.factorial 180 by decide +kernel]
      exact trial (by omega) (by decide) hn

private def represents (p : ℕ) (x : ZMod p) :=
  ∃ T : Finset ℕ, (∀ a ∈ T, Nat.Prime a ∧ a < p) ∧ (∏ a ∈ T, (a : ZMod p)) ^ 2 = x ^ 2

private lemma row_sound {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hu : p ≤ 12000)
    (code : ℕ) (hok : rowOK p code = true) (x : ZMod p) (hx : x ≠ 0) : represents p x := by
  let g := code%16384
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne] at hok
  obtain ⟨⟨⟨hg0,hg,hefs⟩,ht⟩,hc⟩ := hok
  have hprime := hp.out
  have gn : (g : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hd => hg.not_ge (Nat.le_of_dvd hg0 hd)
  have hv (i : ℕ) :
      valP p g i < p ∧ (valP p g i : ZMod p) = (g:ZMod p)^i := by
    refine ⟨Nat.mod_lt _ hprime.pos,?_⟩
    unfold valP
    rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,ZMod.natCast_mod,
      Nat.cast_pow,← pow_mul,← pow_add,Nat.mod_add_div]
  have ho : orderOf (g : ZMod p) = p-1 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one gn)
    intro r hr hd he
    rw [← hefs] at hd
    obtain ⟨q,hq,hdiv⟩ := (hr.prime.dvd_prod_iff.mp hd)
    obtain ⟨hq1,hq2⟩ := ht q hq
    have hle : q ≤ p-1 := Nat.le_of_dvd (by omega) (hefs ▸ List.dvd_prod hq)
    have hqpr := (primeB_iff (by omega)).mp hq1
    have eq := (Nat.prime_dvd_prime_iff_eq hr hqpr).mp hdiv
    subst q
    have h := hq2
    obtain ⟨hl,heq⟩ := hv ((p-1)/r)
    apply h
    have he' := congrArg ZMod.val (heq.trans he)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hl, ZMod.val_one] at he'
    exact he'
  let m := (p-1)/2
  have me : 2*m = p-1 := by
    have := hprime.eq_two_or_odd
    unfold m; omega
  have hs (i : ℕ) (hi : i < m) (hok' : primeB (pickP p g i) = true) :
      Nat.Prime (pickP p g i) ∧ pickP p g i < p ∧
        (pickP p g i : ZMod p)^2 = (g:ZMod p)^(2*i) := by
    obtain ⟨hl,he⟩ := hv i
    have hpos : valP p g i ≠ 0 := by
      intro hz
      rw [hz,Nat.cast_zero] at he
      exact pow_ne_zero i gn he.symm
    have le : pickP p g i < p := by unfold pickP; split <;> omega
    refine ⟨(primeB_iff (by omega)).mp hok',le,?_⟩
    rw [mul_comm, pow_mul]
    unfold pickP
    split
    · rw [he]
    · rw [Nat.cast_sub hl.le,ZMod.natCast_self,zero_sub,neg_sq,he]
  let good (lo len : ℕ) := ∀ j < len, ∃ T : Finset ℕ,
    (∀ a ∈ T, Nat.Prime a ∧ a < p ∧ ∃ i ≤ lo, a = pickP p g i ∧ i < m ∧
      (a:ZMod p)^2 = (g:ZMod p)^(2*i)) ∧
    (∏ a ∈ T, (a : ZMod p))^2 = (g:ZMod p)^(2*j)
  have run (k d lo len : ℕ) (ok : blockOK p g k d lo len = true) (h : good lo len) :
      ∀ j < m, represents p ((g:ZMod p)^j) := by
    induction k generalizing d lo len with
    | zero => simp [blockOK] at ok
    | succ k ih =>
      rw [block_succ] at ok
      split at ok
      next stop =>
        intro j hj
        obtain ⟨T,hT,he⟩ := h j (by omega)
        exact ⟨T,fun a ha => ⟨(hT a ha).1,(hT a ha).2.1⟩,by rw [he,mul_comm, pow_mul]⟩
      next =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨h1,h2,h3⟩,hb⟩,hn⟩ := ok
        let i := d % 16384
        let a := pickP p g i
        obtain ⟨pa,la,ea⟩ := hs i h3 hb
        apply ih _ _ _ hn
        intro j hj
        let u := if j < len then j else j-i
        obtain ⟨T,hT,he⟩ := h u (by unfold u i; split <;> omega)
        have old (b : ℕ) (hbt : b ∈ T) : Nat.Prime b ∧ b < p ∧
            ∃ l ≤ i, b = pickP p g l ∧ l < m ∧ (b:ZMod p)^2 = (g:ZMod p)^(2*l) := by
          obtain ⟨pb,lb,l,hl,e⟩ := hT b hbt
          exact ⟨pb,lb,l,hl.trans h1.le,e⟩
        by_cases hj' : j < len
        · exact ⟨T,old,by simpa [u,hj'] using he⟩
        have fresh : a ∉ T := by
          intro ha
          obtain ⟨_,_,l,hl,_,_,el⟩ := hT a ha
          have eq : 2*i = 2*l := pow_injOn_Iio_orderOf (x := (g:ZMod p))
            (by rw [ho]; change 2*i < p-1; unfold i; omega)
            (by rw [ho]; change 2*l < p-1; omega) (ea.symm.trans el)
          unfold i at eq
          omega
        refine ⟨insert a T,?_,?_⟩
        · intro b hb'
          rcases mem_insert.mp hb' with rfl | hb'
          · exact ⟨pa,la,i,le_rfl,rfl,h3,ea⟩
          · exact old b hb'
        · rw [prod_insert fresh,mul_pow,ea,he,← pow_add]
          congr 1
          unfold u
          rw [if_neg hj']
          unfold i; omega
  have hinit : good 0 1 := by
    intro j hj
    exact ⟨∅,by simp,by simp [show j = 0 by omega]⟩
  have hgall := run 15 _ 0 1 hc hinit
  have eq : (range (p-1)).image ((g:ZMod p)^·) = univ.erase 0 := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨pow_ne_zero _ gn,mem_univ _⟩
    · rw [card_image_of_injOn,card_range,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
      rw [← ho]
      simpa only [coe_range] using (pow_injOn_Iio_orderOf (x := (g:ZMod p)))
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (eq.symm ▸ mem_erase.mpr ⟨hx,mem_univ x⟩ :
    x ∈ (range (p-1)).image ((g:ZMod p)^·))
  rw [mem_range] at hj
  by_cases h : j < m
  · exact hgall j h
  obtain ⟨T,hT,he⟩ := hgall (j-m) (by omega)
  refine ⟨T,hT,?_⟩
  rw [he,← pow_mul,← pow_mul,show j*2=(j-m)*2+orderOf (g:ZMod p) by rw [ho]; omega,
      pow_add,pow_orderOf_eq_one,mul_one]

private def band (a b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → a ≤ p → p < b → ∃ d, rowOK p d = true

private lemma batchSound {k a d : ℕ} (hu : a + 2*k ≤ 12001) (ha : Odd a)
    (h : batchOK k a d = true) : band a (a + 2*k) := by
  induction k generalizing a d with
  | zero => intro p hp ho le lt; omega
  | succ k ih =>
    intro p hp ho le lt
    rw [batch_succ] at h
    by_cases e : p = a
    · subst p
      rw [if_pos ((primeB_iff (by omega)).mpr hp),Bool.and_eq_true] at h
      exact ⟨_,h.1⟩
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := ho
    have o : Odd (a+2) := ⟨i+1,by omega⟩
    split at h
    · rw [Bool.and_eq_true] at h
      exact ih (by omega) o h.2 p hp ⟨j,hj⟩ (by omega) (by omega)
    · exact ih (by omega) o h p hp ⟨j,hj⟩ (by omega) (by omega)

private lemma joinBand {a b c : ℕ} (h : band a b) (g : band b c) : band a c := by
  intro p hp ho le lt
  rcases lt_or_ge p b with e | e
  · exact h p hp ho le e
  · exact g p hp ho e lt


-- Gaps between consecutive entries of a decreasing list, in base 64.
private def chain : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, _ => decide (a ≤ b)
  | k+1, a, b, d =>
    let p := b - d%64
    primeB p && chain k a (p-1) (d/64)

private def lower (a b k : ℕ) : Prop :=
  a.primeCounting + k ≤ b.primeCounting

private lemma chain_sound {k a b d : ℕ} (hb : b < 32400) (h : chain k a b d = true) :
    lower a b k := by
  unfold lower
  induction k generalizing b d with
  | zero =>
    simp only [chain,decide_eq_true_eq] at h
    exact Nat.monotone_primeCounting h
  | succ k ih =>
    simp only [chain,Bool.and_eq_true] at h
    let p := b-d%64
    have hp : p.Prime := (primeB_iff (by unfold p; omega)).mp h.1
    have hpos := hp.two_le
    have hle : p ≤ b := Nat.sub_le ..
    have he : p.primeCounting = (p-1).primeCounting+1 := by
      change Nat.count Nat.Prime (p+1) = Nat.count Nat.Prime (p-1+1) + 1
      rw [Nat.count_succ,if_pos hp,show p-1+1=p by omega]
    have hi := ih (show p-1 < 32400 by omega) h.2
    apply le_trans _ (Nat.monotone_primeCounting hle)
    rw [he,← add_assoc]
    exact Nat.add_le_add_right hi _

private lemma joinLower {a b c i j : ℕ} (h : lower a b i) (g : lower b c j) :
    lower a c (i+j) := by
  unfold lower at *
  omega
-- Verified witnesses for all odd primes from 3 through 11999.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 120000000 in
private theorem small_band : band 3 12001 :=
  (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 3) (k := 6) (d := 0xc002000800000000000000000000000000000000000000000c002000400700000000000000000000000000000000000000000500080000000000000000000000000000000000000000100020004002000000000000000000000000000000000000000003000800000000000000000000000000000000000000000000200040030000000000000000000000000000000000000000020008000000000000000000000000000000000000000000000000400200000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000002) (by decide) ⟨1,rfl⟩ (by decide +kernel))
    (batchSound (a := 15) (k := 6) (d := 0xb0008000000000000000000000000000000000000080010002000400500000000000000000000000000000000000000c003000800000000000000000000000000000000000006000c002000400d00000000000000000000000000000000002000800200080000000000000000000000000000000000000000100020004007) (by decide) ⟨7,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 27) (k := 6) (d := 0x3000c002000800000000000000000000000000000000030005000c0020004011000000000000000000000000000000000000014003000800000000000000000000000000000000038007000c002000400b00000000000000000000000000000000000001c002000800000000000000000000000000000000000007000c002000400b) (by decide) ⟨13,rfl⟩ (by decide +kernel))
    (batchSound (a := 39) (k := 6) (d := 0x17000800000000000000000000000000000000038007000c002000401d00000000000000000000000000000000000001c003000800000000000000000000000000000000038007001000200040130000000000000000000000000000000000500080020008000000000000000000000000000000000340050010002000400b) (by decide) ⟨19,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 51) (k := 6) (d := 0x5000c00200080000000000000000000000000000000003c0070010002000402b00000000000000000000000000000000000000001d0008000000000000000000000000000001b0034007000c002000401700000000000000000000000000000000000003400200080000000000000000000000000000000004000800100020004013) (by decide) ⟨25,rfl⟩ (by decide +kernel))
    (batchSound (a := 63) (k := 6) (d := 0xc00300080020008000000000000000000000000000001a0034007000c002000400d00000000000000000000000000000000000001c005000800000000000000000000000000000190030006000c002000403500000000000000000000000000000000000002c0030008000000000000000000000000000001f004000800100020004029) (by decide) ⟨31,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 75) (k := 6) (d := 0x290008000000000000000000000000000001f003c008001000200040020000000000000000000000000000000000000340030008000000000000000000000000000001d00380070010002000402b) (by decide) ⟨37,rfl⟩ (by decide +kernel))
    (batchSound (a := 87) (k := 6) (d := 0x3000800200080020008000000000000000000000000000001c0034007001000200040250000000000000000000000000000000000b00080020008000000000000000000000000000001c0038007000c0020004013) (by decide) ⟨43,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 99) (k := 6) (d := 0xc003000c0020008000000000000000000000000000001c0038007000c002000400b0000000000000000000000000000000000000000350008000000000000000000000000000001b00300070010002000401f0000000000000000000000000000000000000440030008000000000000000000000000000001e0040008001000200040470000000000000000000000000000000000500140020008000000000000000000000000000001f003c00800100020004035) (by decide) ⟨49,rfl⟩ (by decide +kernel))
    (batchSound (a := 111) (k := 6) (d := 0x1c0020008002000800000000000000000000000000d001b0034007000c0020004025) (by decide) ⟨55,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 123) (k := 6) (d := 0x34005000800000000000000000000000000d001a00340050010002000406700000000000000000000000000000000007000c003000800000000000000000000000000d001a002c0070010002000401d) (by decide) ⟨61,rfl⟩ (by decide +kernel))
    (batchSound (a := 135) (k := 6) (d := 0x5c003000800000000000000000000000000d401b002c00800100020004013000000000000000000000000000000000110008002000800000000000000000000000000ac0150020007000c002000401d) (by decide) ⟨67,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 147) (k := 6) (d := 0xd000c002000800000000000000000000000000e001c0038007000c0020004035000000000000000000000000000000000050014003000800000000000000000000000000d801b00380070010002000403d000000000000000000000000000000000000094002000800000000000000000000000000bc016003000500100020004017) (by decide) ⟨73,rfl⟩ (by decide +kernel))
    (batchSound (a := 159) (k := 6) (d := 0x53000800000000000000000000000000f401e00400080010002000400d0000000000000000000000000000000c003000c003000800000000000000000000000000d401b00340070010002000401d) (by decide) ⟨79,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 171) (k := 6) (d := 0x14003000c002000800000000000000000000000000dc019003c0070010002000402f000000000000000000000000000000000000000059000800000000000000000000000000b8015002c007001000200040610000000000000000000000000000000000000ac002000800000000000000000000000000c401a0034006000c0020004035) (by decide) ⟨85,rfl⟩ (by decide +kernel))
    (batchSound (a := 183) (k := 6) (d := 0xc00200080020008002000800000000000000000000000000c80190030007000c002000402900000000000000000000000000000000000004c005000800000000000000000000000000cc01700380060010002000402f) (by decide) ⟨91,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 195) (k := 6) (d := 0xb000c003000800000000000000000000000000d801c0038007000c002000402900000000000000000000000000000000007001c002000800000000000000000000000000f001d003c00800100020004002) (by decide) ⟨97,rfl⟩ (by decide +kernel))
    (batchSound (a := 207) (k := 6) (d := 0x70014003000800000000000000000000000000f401e003c008001000200040a7) (by decide) ⟨103,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 219) (k := 6) (d := 0x13000c002000800000000000000000000006800c801c003400700100020004017000000000000000000000000000000000000000071000800000000000000000000000000f401f004000800100020004002000000000000000000000000000000000000094003000800000000000000000000006800cc01a003000700100020004017) (by decide) ⟨109,rfl⟩ (by decide +kernel))
    (batchSound (a := 231) (k := 6) (d := 0x5000c0020008002000800000000000000000000006400c4019002c0070010002000407f000000000000000000000000000000000000044007000800000000000000000000006500cc0170038007000c002000402f0000000000000000000000000000000001d0008002000800000000000000000000005c00bc0150030007000c0020004035) (by decide) ⟨115,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 243) (k := 6) (d := 0x50014005000800000000000000000000006800d401b002c0080010002000401d) (by decide) ⟨121,rfl⟩ (by decide +kernel))
    (batchSound (a := 255) (k := 6) (d := 0x83000800000000000000000000006200c40190030006000c002000401d000000000000000000002000800200080020008002000800000000000000000000006300bc0190034007000c0020004025) (by decide) ⟨127,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 267) (k := 6) (d := 0x17000c002000800000000000000000000006600cc0180038007000c002000406500000000000000000000000000000014003000c003000800000000000000000000006d00c801e003c0070010002000404700000000000000000000000000000000000010c0020008000000000000000000000052009c016002400500100020004047) (by decide) ⟨133,rfl⟩ (by decide +kernel))
    (batchSound (a := 279) (k := 6) (d := 0xbc003000800000000000000000000006800d00190034007000c00200040110000000000000000000000000000001c0050008002000800000000000000000000006500c40180038007000c0020004047) (by decide) ⟨139,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 291) (k := 6) (d := 0x124002000800000000000000000000005100a80140020007000c0020004067) (by decide) ⟨145,rfl⟩ (by decide +kernel))
    (batchSound (a := 303) (k := 6) (d := 0x340030008002000800000000000000000000006700cc01700380070010002000404300000000000000000000000000000000000007c005000800000000000000000000007200d801d003c0080010002000401f00000000000000000000000000000000011000c003000800000000000000000000005100a40140020006000c002000403d) (by decide) ⟨151,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 315) (k := 6) (d := 0x13c002000800000000000000000000006c00e001b003800700100020004047) (by decide) ⟨157,rfl⟩ (by decide +kernel))
    (batchSound (a := 327) (k := 6) (d := 0x7000c0020008002000800000000000000000000006500c801a0034006001000200040130000000000000000000000000000000000b0014003000800000000000000000000007800f001e003c007001000200040da) (by decide) ⟨163,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 339) (k := 6) (d := 0x1d000c002000800000000000000000000006400d001a0034006000c002000406b0000000000000000000000000000000000000000ad000800000000000000000000006800d801b00300070010002000402f) (by decide) ⟨169,rfl⟩ (by decide +kernel))
    (batchSound (a := 351) (k := 6) (d := 0xb3000800000000000000000000006800d001a0030007000c002000403b000000000000000000000000000b00080020008002000800000000000000000000007900f4020004000800100020004025) (by decide) ⟨175,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 363) (k := 6) (d := 0x1f000c002000800000000000000000000006300c40170034007000c00200040830000000000000000000000000000000000000f4003000800000000000000000000006b00d801b0034007000c0020004047) (by decide) ⟨181,rfl⟩ (by decide +kernel))
    (batchSound (a := 375) (k := 6) (d := 0xbf000800000000000000000000006000c40190034005001000200040290000000000000000000000000000001c003000c003000800000000000000000000007000e401c003400800100020004048) (by decide) ⟨187,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 387) (k := 6) (d := 0x2c003000c002000800000000000000000000007400e801b003c0080010002000406d000000000000000000000000000000000000184002000800000000000000000000006800d001a00280080010002000402b) (by decide) ⟨193,rfl⟩ (by decide +kernel))
    (batchSound (a := 399) (k := 6) (d := 0x440030008002000800000000000000000025004b00940100024006000c002000401d000000000000000000000000000500140020008002000800000000000000000000006b00d401b003000700100020004035) (by decide) ⟨199,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 411) (k := 6) (d := 0x1c005000c00200080000000000000000002e405c00bc0150030007000c002000404700000000000000000000000000000000000004c00b00080000000000000000002c005c00b40170030005000c00200040b5) (by decide) ⟨205,rfl⟩ (by decide +kernel))
    (batchSound (a := 423) (k := 6) (d := 0xc003000c0020008002000800000000000000000000007900f001d00400080010002000403d0000000000000000000000000000000000000ac005000800000000000000000000006f00dc01c003800600100020004047) (by decide) ⟨211,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 435) (k := 6) (d := 0x4400d00080000000000000000002ac05500ac0140028006000c00200040c1000000000000000000000000000000000000124003000800000000000000000032406400bc01a003800600100020004017) (by decide) ⟨217,rfl⟩ (by decide +kernel))
    (batchSound (a := 447) (k := 6) (d := 0x4c0030008002000800000000000000000032806500cc018003400600100020004067000000000000000000000001c0020008002000800200080000000000000000002e406000c0017002c007000c00200040d3) (by decide) ⟨223,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 459) (k := 6) (d := 0xe9000800000000000000000036806d00d801a0038007001000200040430000000000000000000000000000000000b001c003000800000000000000000035006a00d001a00340070010002000409d000000000000000000000000000000000170014002000800000000000000000028805400a40100034007000c002000417b) (by decide) ⟨229,rfl⟩ (by decide +kernel))
    (batchSound (a := 471) (k := 6) (d := 0xef00080000000000000000002f405d00bc018002c007000c002000402b) (by decide) ⟨235,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 483) (k := 6) (d := 0x7001c005000800000000000000000023c04800900100024005000c00200040430000000000000000000000000003000c003000c003000800000000000000000035c06900dc01b003800700100020004071) (by decide) ⟨241,rfl⟩ (by decide +kernel))
    (batchSound (a := 495) (k := 6) (d := 0xfb00080000000000000000002fc06000bc0180030006000c002000406700000000000000000000000000000000000014c003000800000000000000000033806800c8018003c007001000200040f1) (by decide) ⟨247,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 507) (k := 6) (d := 0x1fc002000800000000000000000033c06c00d801b0038007000c00200040e3) (by decide) ⟨253,rfl⟩ (by decide +kernel))
    (batchSound (a := 519) (k := 6) (d := 0x1d000c00300080000000000000000003f007d00fc02000400080010002000407f000000000000000000000000000000340050008002000800000000000000000029805300a40150024005000c002000404f) (by decide) ⟨259,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 531) (k := 6) (d := 0x5000c003000c00200080000000000000000002e405900c00180030005000c0020004053) (by decide) ⟨265,rfl⟩ (by decide +kernel))
    (batchSound (a := 543) (k := 6) (d := 0xd001c003000800000000000000000034006800c401b0038007000c002000403d) (by decide) ⟨271,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 555) (k := 6) (d := 0x119000800000000000000000032806500cc01900300060010002000408300000000000000000000000000000000000022c002000800000000000000000035806a00d401b003800600100020004029) (by decide) ⟨277,rfl⟩ (by decide +kernel))
    (batchSound (a := 567) (k := 6) (d := 0x3000c00200080020008002000800000000000000000034c06800cc01c003c00700100020004067000000000000000000000000000000000130014003000800000000000000000035006b00d801b0034007000c00200040fb000000000000000000000000000000000470008002000800000000000000000030806300c0019002c00700100020004053) (by decide) ⟨283,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 579) (k := 6) (d := 0x12500080000000000000000003c007a00f801f003c00800100020004067) (by decide) ⟨289,rfl⟩ (by decide +kernel))
    (batchSound (a := 591) (k := 6) (d := 0x500140030008002000800000000000000000032c06600c801700340080010002000404900000000000000000000000000000000000005c00d00080000000000000000002f805d00c80190030006000c002000402b000000000000000000000000000000940020008002000800000000000000000035006d00d401c0038007000c00200040ef) (by decide) ⟨295,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 603) (k := 6) (d := 0x44003000c00200080000000000000000002b805800a80140030007000c002000407f000000000000000000000000000000000000194003000800000000000000000038007000e001c0038007000c002000401d) (by decide) ⟨301,rfl⟩ (by decide +kernel))
    (batchSound (a := 615) (k := 6) (d := 0x19c003000800000000000000000035806b00d001b0038007000c00200040430000000000000000000000000000002c007000800200080000000000000000003c007700f801f003c008001000200040c1) (by decide) ⟨307,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 627) (k := 6) (d := 0x1c005000c003000800000000000000000027804f009c0140024005000c00200040e9) (by decide) ⟨313,rfl⟩ (by decide +kernel))
    (batchSound (a := 639) (k := 6) (d := 0x4c011000800000000000000000037006e00dc019003c0070010002000402f0000000000000000000000000000000000001ac00300080000000000000000003b407600ec01e003c007001000200040b3000000000000000000005000800200080020008002000800000000000000000033c06600d001c00380060010002000406b) (by decide) ⟨319,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 651) (k := 6) (d := 0x2c005000c002000800000000000000000030806100c00170030007000c00200041150000000000000000000000000000000000000bc007000800000000000000000038807000e401c0038007001000200040c500000000000000000000000000000000000028c002000800000000000000000030806100c40170030007000c0020004053) (by decide) ⟨325,rfl⟩ (by decide +kernel))
    (batchSound (a := 663) (k := 6) (d := 0x1c00300080020008002000800000000000000000030006200c001800300060010002000403d) (by decide) ⟨331,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 675) (k := 6) (d := 0x7c00b00080000000000000000003e007c00fc02000400080010002000417b0000000000000000000000000000000000d0034002000800000000000000000038407100d401e003800800100020004002) (by decide) ⟨337,rfl⟩ (by decide +kernel))
    (batchSound (a := 687) (k := 6) (d := 0x170014003000800000000000000000032006400c40170038007000c002000409d) (by decide) ⟨343,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 699) (k := 6) (d := 0x3b000c002000800000000000000000036406d00d801c0038007000c002000401f0000000000000000000000000000001c0050014002000800000000000000000033c06500d001b0034007000c0020004119) (by decide) ⟨349,rfl⟩ (by decide +kernel))
    (batchSound (a := 711) (k := 6) (d := 0x16700080000000000000000002e405d00bc0150030006001000200040e5) (by decide) ⟨355,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 723) (k := 6) (d := 0x3d000c002000800000000000000000032406300cc01900340050010002000402b0000000000000000000000000000000000b002c00300080000000000000000003e807e00fc01f00400080010002000413d) (by decide) ⟨361,rfl⟩ (by decide +kernel))
    (batchSound (a := 735) (k := 6) (d := 0xd4007000800000000000000114022c04700780130024006000c002000403b00000000000000000000000000000000029000c003000800000000000000132026404d00900140028005000c00200040e9) (by decide) ⟨367,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 747) (k := 6) (d := 0x7000c003000c00200080000000000000014a0294052009c0130030006000c0020004047000000000000000000000000000000140050014003000800000000000000000036006c00d801b0034007000c0020004065) (by decide) ⟨373,rfl⟩ (by decide +kernel))
    (batchSound (a := 759) (k := 6) (d := 0xc002000800200080020008002000800000000000000132026404b009c0130020005000c002000406b0000000000000000000000000000004c005000800200080000000000000014d029805300a80150024005000c002000407f) (by decide) ⟨379,rfl⟩ (by decide +kernel))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 771) (k := 6) (d := 0x304002000800000000000000000037406e00dc01c003800600100020004002) (by decide) ⟨385,rfl⟩ (by decide +kernel))
    (batchSound (a := 783) (k := 6) (d := 0x20c003000800000000000000000034006800cc01a0034007000c00200040e9) (by decide) ⟨391,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 795) (k := 6) (d := 0x31c002000800000000000000000038807000e001c003c00700100020004035) (by decide) ⟨397,rfl⟩ (by decide +kernel))
    (batchSound (a := 807) (k := 6) (d := 0x5000c003000c00300080000000000000013a0260051009c0130028007000c00200040fb00000000000000000000000000000000065000800200080000000000000016a02cc05b00b8016002c005001000200040b5) (by decide) ⟨403,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 819) (k := 6) (d := 0x5c003000c0020008000000000000001420284050009c0150024005000c00200040950000000000000000000000000000000000000ec007000800000000000000190032006400c8017002c0080010002000400200000000000000000000000000000000000022400300080000000000000015302a405500a401500240060010002000402f000000000000000000000000000000000290014002000800000000000000000039c07300e001e00380080010002000403b) (by decide) ⟨409,rfl⟩ (by decide +kernel))
    (batchSound (a := 831) (k := 6) (d := 0x1a300080000000000000000003b807a00e8020004000800100020004067) (by decide) ⟨415,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 843) (k := 6) (d := 0x47000c00200080000000000000017b02f405d00c40190030006000c0020004061) (by decide) ⟨421,rfl⟩ (by decide +kernel))
    (batchSound (a := 855) (k := 6) (d := 0x1af00080000000000000017702f005e00bc0180028007000c00200040590000000000000000000000000000000000d002c00300080000000000000017302e405e00b40170030007000c00200040530000000000000000000000000000000006b000800200080000000000000016e02e805b00bc01800280060010002000403b) (by decide) ⟨427,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 867) (k := 6) (d := 0x49000c0020008000000000000001b1036006d00d801b0038006001000200040df) (by decide) ⟨433,rfl⟩ (by decide +kernel))
    (batchSound (a := 879) (k := 6) (d := 0x1bb00080000000000000015f02c805900980190030006001000200040350000000000000000000000000000001c007000c00300080000000000000017a02f405e00bc018002c006000c002000402b000000000000000000000000000b00140020008002000800000000000000000038807200e401a00400080010002000407f) (by decide) ⟨439,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 891) (k := 6) (d := 0x0) (by decide) ⟨445,rfl⟩ (by decide +kernel))
    (batchSound (a := 903) (k := 6) (d := 0xd001c005000800000000000000000038807000e801c003c0080010002000426b00000000000000000000000000000000000025c0030008000000000000001c0038007200e001d003400800100020004049) (by decide) ⟨451,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 915) (k := 6) (d := 0x44003000c0030008000000000000001400284051009c013002c005000c002000401f) (by decide) ⟨457,rfl⟩ (by decide +kernel))
    (batchSound (a := 927) (k := 6) (d := 0xd000c0030008002000800000000000000193032006600c801a0034006000c0020004071000000000000000000000000001d0008002000800200080000000000000016a02d005700bc0180028007000c0020004043) (by decide) ⟨463,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 939) (k := 6) (d := 0xac00b0008000000000000001b3036406c00d801c00380060010002000403d0000000000000000000000000000000002f0014002000800000000000000195032406600c801a0034007000c00200040ef) (by decide) ⟨469,rfl⟩ (by decide +kernel))
    (batchSound (a := 951) (k := 6) (d := 0x4400700080020008000000000000001d403a807500dc01e0040008001000200040a7) (by decide) ⟨475,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 963) (k := 6) (d := 0x1840050008000000000000001ce03a007100f001e003c007001000200040a300000000000000000000000000000000017001c0030008000000000000001ac035006c00d001b00340080010002000424b) (by decide) ⟨481,rfl⟩ (by decide +kernel))
    (batchSound (a := 975) (k := 6) (d := 0x1eb0008000000000000001bb037807000e001c0038007000c0020004049000000000000000000000000000000f4002000800200080000000000000017402e805c00ac0180034007000c002000404f) (by decide) ⟨487,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 987) (k := 6) (d := 0x53000c0020008000000000000001de03b407700f401f003c008001000200040b30000000000000000000000000000002c005000c00300080000000000000016902dc05c00b8017002800500100020004083) (by decide) ⟨493,rfl⟩ (by decide +kernel))
    (batchSound (a := 999) (k := 6) (d := 0x1c003000c0020008002000800000000000000188031006200bc01a002c007001000200040e9) (by decide) ⟨499,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 1011) (k := 6) (d := 0x44005000c00200080000000000000014c029804f00ac0110034007000c00200040250000000000000000000000000000000000000001fd000800000000000000191032806200d001a00300060010002000406700000000000000000000000000000000017002c0020008000000000000001f603e807e00f802000400080010002000403d) (by decide) ⟨505,rfl⟩ (by decide +kernel))
    (batchSound (a := 1023) (k := 6) (d := 0xac003000800200080000000000000017502ec05e00bc018002c005001000200040ef00000000000000000000000000000000000019c005000800000000000000198033806600cc01a00380060010002000403b) (by decide) ⟨511,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1035) (k := 6) (d := 0x2b4003000800000000000000185031006100c80180034006000c002000406b) (by decide) ⟨517,rfl⟩ (by decide +kernel))
    (batchSound (a := 1047) (k := 6) (d := 0x1c005001400300080000000000000016c02ec05e00ac0180034006001000200040c700000000000000000000000000000000083000800200080000000000000016702cc05a00b0017002800500100020004089) (by decide) ⟨523,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 1059) (k := 6) (d := 0x59000c00200080000000000000015802b405600ac0160028005000c00200040b50000000000000000000000000000000003b000c00300080000000000000013d027404f00a00130024006000c002000404f0000000000000000000000000000000003500140020008000000000000001a5034006900d801b0034007000c0020004065) (by decide) ⟨529,rfl⟩ (by decide +kernel))
    (batchSound (a := 1071) (k := 6) (d := 0x0) (by decide) ⟨535,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1083) (k := 6) (d := 0x34007000c00200080000000000000019b033c06700d401900340070010002000404f0000000000000000000000000000000000001b4005000800000000000000189031006200c00180038007000c002000403b0000000000000000000000000000000000002d4003000800000000000000199032c06700cc01a0034006000c0020004125) (by decide) ⟨541,rfl⟩ (by decide +kernel))
    (batchSound (a := 1095) (k := 6) (d := 0x740130008000000000000001eb03d807a00f002000400080010002000406500000000000000000000000000000000089000800200080000000000000019e033806700d401b0034006001000200040ad) (by decide) ⟨547,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 1107) (k := 6) (d := 0x7c003000c00200080000000000000019c033806700cc01900340070010002000407f00000000000000000000000000000000000045400200080000000000000017102e805c00bc017002800600100020004133) (by decide) ⟨553,rfl⟩ (by decide +kernel))
    (batchSound (a := 1119) (k := 6) (d := 0xbc00300080020008000000000000001c8039007200e401b003c0070010002000410700000000000000000000000000000000011002c003000800000000000000194032806200d0019003000700100020004025) (by decide) ⟨559,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1131) (k := 6) (d := 0x0) (by decide) ⟨565,rfl⟩ (by decide +kernel))
    (batchSound (a := 1143) (k := 6) (d := 0xc00300080020008002000800200080000000000000019c033406700d001a0034006000c002000405300000000000000000000000000000000017001400500080000000000000017502ec05d00b8018002c006000c00200041af) (by decide) ⟨571,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 1155) (k := 6) (d := 0x14c00700080000000000000016f02dc05c00bc016002800700100020004043) (by decide) ⟨577,rfl⟩ (by decide +kernel))
    (batchSound (a := 1167) (k := 6) (d := 0x34005000c00300080000000000000018e031406300cc0190034006000c0020004151) (by decide) ⟨583,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1179) (k := 6) (d := 0x2510008000000000000001b9037006e00dc01b00340080010002000404f0000000000000000000000000000000003b001400200080000000000000015702c805700b001500340050010002000406d) (by decide) ⟨589,rfl⟩ (by decide +kernel))
    (batchSound (a := 1191) (k := 6) (d := 0x14005000c002000800200080000000000000015c02c005600ac015003000600100020004025000000000000000000000000000000000950008002000800000000000000187030c05e00c80170034008001000200040bf) (by decide) ⟨595,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 1203) (k := 6) (d := 0x65000c00200080000000000000016802d405a00b4017002c005000c0020004059) (by decide) ⟨601,rfl⟩ (by decide +kernel))
    (batchSound (a := 1215) (k := 6) (d := 0xbc00d0008000000000000001b5036c06d00dc01b00300080010002000406d000000000000000000000004c00200080020008002000800000000000000199032c06800d001a0034005001000200040fb) (by decide) ⟨607,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1227) (k := 6) (d := 0x67000c0020008000000000000001a4034806900d001b0034007000c00200040e50000000000000000000000000000000002900140030008000000000000001cf039c07200e001e0040008001000200040350000000000000000000000000000000000004cc00200080000000000000015802b005500ac014002c007000c00200040c1) (by decide) ⟨613,rfl⟩ (by decide +kernel))
    (batchSound (a := 1239) (k := 6) (d := 0x340030008002000800200080000000000000015802b405700a00170030005000c002000403d) (by decide) ⟨619,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 1251) (k := 6) (d := 0x94011000800000000000000198033006600cc0190034006000c0020004059) (by decide) ⟨625,rfl⟩ (by decide +kernel))
    (batchSound (a := 1263) (k := 6) (d := 0x0) (by decide) ⟨631,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1275) (k := 6) (d := 0x281000800000000000000181030405d00c80180034006000c002000404300000000000000000000000000000000047000c003000800000000000000189031006100b801b0034006001000200041610000000000000000000000000000000001d002c0020008000000000000001cb039807300e401d003400800100020004047) (by decide) ⟨637,rfl⟩ (by decide +kernel))
    (batchSound (a := 1287) (k := 6) (d := 0x3000c003000c002000800200080000000000000015902b805300b401700240060010002000403b0000000000000000000000000000000002b00140030008000000000008f011a024404600780160028006000c00200040f10000000000000000000000000000005c007000800200080000000000000017d02fc06000b801900240080010002000406d) (by decide) ⟨643,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 1299) (k := 6) (d := 0x28d0008000000000000001b2036406b00dc0190038008001000200040020000000000000000000000000000000001f001c003000800000000000000187030406300c80190030006000c00200040fb000000000000000000000000000000340050014002000800000000000000194032806400c801a00340050010002000409d) (by decide) ⟨649,rfl⟩ (by decide +kernel))
    (batchSound (a := 1311) (k := 6) (d := 0xb001400300080020008000000000000001e703c807a00f401f003c0080010002000408b00000000000000000000000000000000000000029300080000000000000015b02b805600ac0160028006000c0020004071) (by decide) ⟨655,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1323) (k := 6) (d := 0x1100340030008000000000000001b4036406f00dc01c0038007000c002000420b) (by decide) ⟨661,rfl⟩ (by decide +kernel))
    (batchSound (a := 1335) (k := 6) (d := 0x0) (by decide) ⟨667,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 1347) (k := 6) (d := 0x0) (by decide) ⟨673,rfl⟩ (by decide +kernel))
    (batchSound (a := 1359) (k := 6) (d := 0x2ab00080000000000000016702d005a00b4015002c006000c002000410d0000000000000000000000000011001400200080020008000000000000001cc038c07200ec01e003c00800100020004083) (by decide) ⟨679,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1371) (k := 6) (d := 0x5c005000c0020008000000000000001ae036006c00d801800380080010002000403b0000000000000000000000000000001c007001c0020008000000000000001cc03a007300ec01d003800800100020004191) (by decide) ⟨685,rfl⟩ (by decide +kernel))
    (batchSound (a := 1383) (k := 6) (d := 0x0) (by decide) ⟨691,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 1395) (k := 6) (d := 0x3a40030008000000000000001d203a807600f001e003c00700100020004133) (by decide) ⟨697,rfl⟩ (by decide +kernel))
    (batchSound (a := 1407) (k := 6) (d := 0xb000800200080020008002000800000000000000190032806200d00190038007000c00200040ef) (by decide) ⟨703,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1419) (k := 6) (d := 0x44007000c00200080000000000000019f034406700d4019003c0070010002000406700000000000000000000000000000000000007c017000800000000000a28145028c0520098016002c005000c00200040590000000000000000000000000000000004f000c003000800000000000ad815a02b405700ac0150028007000c002000402b) (by decide) ⟨709,rfl⟩ (by decide +kernel))
    (batchSound (a := 1431) (k := 6) (d := 0x2cf000800000000000a7c15202a405500a801500240070010002000413d000000000000000000000000000000000b30008002000800000000000000190032806600d00180038008001000200040ef) (by decide) ⟨715,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 1443) (k := 6) (d := 0x2c00b000c0020008000000000000001c6038807200e801d00380070010002000407f0000000000000000000000000000000001d0014005000800000000000a2c1480290051009c0160024005001000200040ef0000000000000000000000000000000000003c4003000800000000000b3816902cc05800b8014003800600100020004029) (by decide) ⟨721,rfl⟩ (by decide +kernel))
    (batchSound (a := 1455) (k := 6) (d := 0xc003000c003000c003000800000000000000181030405f00bc019003800600100020004071) (by decide) ⟨727,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1467) (k := 6) (d := 0x1c0070014003000800000000000000193032006300d001800380080010002000402b) (by decide) ⟨733,rfl⟩ (by decide +kernel))
    (batchSound (a := 1479) (k := 6) (d := 0x1f000c00200080020008000000000000001d703ac07700f001e00380080010002000406b0000000000000000000000000000000000000002e70008000000000000001ca039407300e801c00380080010002000404f000000000000000000000000000000000130034003000800000000000b6416d02d805a00ac01600380060010002000402b0000000000000000000000000000009400500080020008000000000000001cc039807300e401d003800700100020004047) (by decide) ⟨739,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 1491) (k := 6) (d := 0x1ac007000800000000000b7417102e805d00b80170028007000c00200040830000000000000000000000000000000000005d40020008000000000000001e103c407800f401d004000800100020004097) (by decide) ⟨745,rfl⟩ (by decide +kernel))
    (batchSound (a := 1503) (k := 6) (d := 0x25c005000800000000000a7414c02a005400a40140028006001000200040a7) (by decide) ⟨751,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1515) (k := 6) (d := 0x2f90008000000000000001a9035406800d401b003400800100020004047) (by decide) ⟨757,rfl⟩ (by decide +kernel))
    (batchSound (a := 1527) (k := 6) (d := 0x44005000c003000800000000000aa815502ac05500ac01500240050010002000403d) (by decide) ⟨763,rfl⟩ (by decide +kernel)))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 1539) (k := 6) (d := 0xac003000c002000800000000000adc15b02b805700ac016002400500100020004175000000000000000000000000000000000000404003000800000000000a9c15302ac05500ac01400280050010002000402b) (by decide) ⟨769,rfl⟩ (by decide +kernel))
    (batchSound (a := 1551) (k := 6) (d := 0xa4013000800000000000a8c15602a805600ac0150028005000c00200040890000000000000000000000000000018400200080020008000000000000001e703dc07b00f801f003c00800100020004049) (by decide) ⟨775,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1563) (k := 6) (d := 0x2740050008000000000000001b8036806f00dc01a0038008001000200040bf00000000000000000000000000000074003000c0030008000000000000001ce03a407400ec01d003c00700100020004355) (by decide) ⟨781,rfl⟩ (by decide +kernel))
    (batchSound (a := 1575) (k := 6) (d := 0x1c40070008000000000000001ab035c06c00d801b0038007000c00200040c100000000000000000000000000000000000041c003000800000000000000192032c06500d001a002800800100020004071) (by decide) ⟨787,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 1587) (k := 6) (d := 0x4c007000c002000800000000000b7816f02dc05d00b00180030006000c0020004097) (by decide) ⟨793,rfl⟩ (by decide +kernel))
    (batchSound (a := 1599) (k := 6) (d := 0x10c00300080020008000000000000001e403d007b00f402000400080010002000403d00000000000000000000000000000000000012400b0008000000000000001b9037806900e801c003c008001000200040610000000000000000000050014002000800200080020008000000000000001c1038407100e001d003800700100020004083) (by decide) ⟨799,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1611) (k := 6) (d := 0x14003000c003000c002000800000000000c6418f032006400c80160034007001000200040610000000000000000000000000000000000000003290008000000000008cc117023804500780140030005000c00200041010000000000000000000000000000000001f00340020008000000000000001d503b407400e801f00400080010002000404f) (by decide) ⟨805,rfl⟩ (by decide +kernel))
    (batchSound (a := 1623) (k := 6) (d := 0x43c003000800000000000a5814b028c05400a0016002c005000c0020004139) (by decide) ⟨811,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 1635) (k := 6) (d := 0x664002000800000000000000199033406600c8018003c00700100020004175) (by decide) ⟨817,rfl⟩ (by decide +kernel))
    (batchSound (a := 1647) (k := 6) (d := 0x17000c00300080020008000000000000001b3036806d00d401a003c00700100020004071) (by decide) ⟨823,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1659) (k := 6) (d := 0x8b000c0020008000000000000001ea03d407a00f401e0040008001000200040e500000000000000000000000000000000011001c007000800000000000bc417802f005e00bc017002c007000c00200040df000000000000000000000000000000000000454003000800000000000ce019f033c06800d001a00340050010002000402f) (by decide) ⟨829,rfl⟩ (by decide +kernel))
    (batchSound (a := 1671) (k := 6) (d := 0x0) (by decide) ⟨835,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 1683) (k := 6) (d := 0xbc003000c002000800000000000b0016002c005600a8018002400800100020004199) (by decide) ⟨841,rfl⟩ (by decide +kernel))
    (batchSound (a := 1695) (k := 6) (d := 0x46c003000800000000000c4818a030c06200c001a0034007000c00200044eb0000000000000000000000000035000800200080020008000000000000001a8035006900d401900340080010002000410d) (by decide) ⟨847,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1707) (k := 6) (d := 0x3d001c0020008000000000000001ed03dc07a00f801f0040008001000200040b3) (by decide) ⟨853,rfl⟩ (by decide +kernel))
    (batchSound (a := 1719) (k := 6) (d := 0x29001c0030008000000000009dc13b027804b00980130034007000c0020004097000000000000000000000000000000ac0050008002000800000000000c20183030406200bc019002c007001000200040f1) (by decide) ⟨859,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 1731) (k := 6) (d := 0x74005000c0020008000000000000001eb03d807b00f401e00400080010002000403d0000000000000000000000000000000000006c4002000800000000000b6016c02d805a00b401700280060010002000404f) (by decide) ⟨865,rfl⟩ (by decide +kernel))
    (batchSound (a := 1743) (k := 6) (d := 0x1240030008002000800000000000c44188031006200c401900300050010002000404300000000000000000000000000000000061000c003000800000000000d241a6034c06800d801b0038007000c0020004097) (by decide) ⟨871,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1755) (k := 6) (d := 0x4940030008000000000000001be038006e00e401c003800700100020004223) (by decide) ⟨877,rfl⟩ (by decide +kernel))
    (batchSound (a := 1767) (k := 6) (d := 0x25000c0020008002000800000000000cf819e034006500d401a0038007000c0020004115) (by decide) ⟨883,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 1779) (k := 6) (d := 0x95000c0020008000000000000001cc039807200e401d00380080010002000417b0000000000000000000000000000000000000bc013000800000000000cac195032c06500cc0170038007000c002000404f000000000000000000000000000b000c003000c003000800000000000b5416a02d405800bc0170030005000c0020004061) (by decide) ⟨889,rfl⟩ (by decide +kernel))
    (batchSound (a := 1791) (k := 6) (d := 0x14005000c0030008002000800000000000c6818d031c06300cc0180034007000c00200040f1) (by decide) ⟨895,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1803) (k := 6) (d := 0x2d4005000800000000000be417c02f805d00c80170034007000c0020004059) (by decide) ⟨901,rfl⟩ (by decide +kernel))
    (batchSound (a := 1815) (k := 6) (d := 0x38f000800000000000b6416c02d805b00ac0180030006000c002000408b) (by decide) ⟨907,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 1827) (k := 6) (d := 0x3d0014003000800000000000bac17502ec05d00bc0150030006001000200040d3) (by decide) ⟨913,rfl⟩ (by decide +kernel))
    (batchSound (a := 1839) (k := 6) (d := 0x11c00d000800000000000d3c1a8035006a00d001b002c00800100020004065) (by decide) ⟨919,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1851) (k := 6) (d := 0x7c005000c002000800000000000af415e02c005800a00180030005000c0020004259) (by decide) ⟨925,rfl⟩ (by decide +kernel))
    (batchSound (a := 1863) (k := 6) (d := 0x34003000c0020008002000800000000000bd417b02f405f00c00170030006000c002000413d00000000000000000000000000000000011002c005000800000000000c0818202fc06200c40190030006000c002000406b0000000000000000000000000000000000004dc0030008000000000000001db03b007700f001e003800800100020004067) (by decide) ⟨931,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 1875) (k := 6) (d := 0x4e4003000800000000000bf017f02ec06300b80190038007000c00200040b500000000000000000000000000000000043001c002000800000000000e741ce039807200e801e003c00800100020004002) (by decide) ⟨937,rfl⟩ (by decide +kernel))
    (batchSound (a := 1887) (k := 6) (d := 0x3b00080020008002000800000000000a34147028405200a80130024007000c0020004095) (by decide) ⟨943,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1899) (k := 6) (d := 0x3b9000800000000000d501a8035406d00d401b0034008001000200040590000000000000000000000000000004c0050014002000800000000000afc16002c005800b00150030005000c00200040ad) (by decide) ⟨949,rfl⟩ (by decide +kernel))
    (batchSound (a := 1911) (k := 6) (d := 0xef0008002000800000000000c6018f031c06300c80190034006000c00200041e7) (by decide) ⟨955,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 1923) (k := 6) (d := 0x5c007000c002000800000000000cd419a033c06700c401b0038007000c002000406b0000000000000000000000000000000000003040050008000000000007d00f901fc03f00600130024005000c0020004059) (by decide) ⟨961,rfl⟩ (by decide +kernel))
    (batchSound (a := 1935) (k := 6) (d := 0x0) (by decide) ⟨967,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1947) (k := 6) (d := 0x340050014003000800000000000000200040008001000200040008001000200040f100000000000000000000000000000000000079c002000800000000000c5418a031406200c80160038007000c00200040b3) (by decide) ⟨973,rfl⟩ (by decide +kernel))
    (batchSound (a := 1959) (k := 6) (d := 0x0) (by decide) ⟨979,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 1971) (k := 6) (d := 0xac017000800000000000cd0199033406900cc0190038007001000200040970000000000000000000000000000000001d0044002000800000000000c0017d030806000c401500300080010002000408b) (by decide) ⟨985,rfl⟩ (by decide +kernel))
    (batchSound (a := 1983) (k := 6) (d := 0x14c0030008002000800000000000bb817302f805c00c40180030006000c002000410d00000000000000000000000000000000000052c003000800000000000dc01b8036c06d00e401e0038008001000200040c1) (by decide) ⟨991,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 1995) (k := 6) (d := 0xd002c007000800000000000b9c17402e005e00bc017002c0050010002000408b00000000000000000000000000000094003000c003000800000000000cfc19e034006700d001a00380060010002000402f0000000000000000000000000000000000007cc002000800000000000c88192032406500c401a0034005001000200040b3) (by decide) ⟨997,rfl⟩ (by decide +kernel))
    (batchSound (a := 2007) (k := 6) (d := 0x7000c00300080020008002000800000000000c5018b031406200cc0190034007000c00200040df000000000000000000000000000000000430014003000800000000000af815f02bc05800b00160028005000c0020004049) (by decide) ⟨1003,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 2019) (k := 6) (d := 0x3400d000c002000800000000000e201c5038c07100e401c00340080010002000403b0000000000000000000000000000000000000003f5000800000000000d3c1a6034c06b00d801b00300070010002000404f) (by decide) ⟨1009,rfl⟩ (by decide +kernel))
    (batchSound (a := 2031) (k := 6) (d := 0x3fb000800000000000ef01df03b007900f401d00400080010002000409d) (by decide) ⟨1015,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2043) (k := 6) (d := 0x13000c003000c002000800000000000bb017602ec05d00b40180030006000c0020004035) (by decide) ⟨1021,rfl⟩ (by decide +kernel))
    (batchSound (a := 2055) (k := 6) (d := 0x407000800000000000df81bf037c07000e001c00340070010002000404f) (by decide) ⟨1027,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 2067) (k := 6) (d := 0x2f002c002000800000000000a7814c02a805500a801400240060010002000409d) (by decide) ⟨1033,rfl⟩ (by decide +kernel))
    (batchSound (a := 2079) (k := 6) (d := 0x1d000c0030008002000800000000000a28145029005200a0013002c006000c0020004049000000000000000000000000000000000000254007000800000000000ab015702ac05600a40110038007000c002000409700000000000000000000000000000000000056c003000800000000000bd817d02ec06000c4018002c00600100020004049000000000000000000000003400500080020008002000800000000000ae815c02b805700a80170030005000c0020004067) (by decide) ⟨1039,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2091) (k := 6) (d := 0x419000800000000000c0c17e030806100bc01a003400600100020004151) (by decide) ⟨1045,rfl⟩ (by decide +kernel))
    (batchSound (a := 2103) (k := 6) (d := 0xb000c00200080020008002000800000000000c5018a030c06400c001900340060010002000406b00000000000000000000000000000000000034c005000800000000000f1c1e403c007800f801e00400080010002000409d) (by decide) ⟨1051,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 2115) (k := 6) (d := 0x0) (by decide) ⟨1057,rfl⟩ (by decide +kernel))
    (batchSound (a := 2127) (k := 6) (d := 0x1640030008002000800000000000b0c16302c405500b80170030005000c002000417f000000000000000000000000000000000470014003000800000000000d5c1a9035806c00d801b0034007000c00200041990000000000000000000000000013001c0020008002000800000000000de01b9037c07000e0019003c008001000200040c5) (by decide) ⟨1063,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2139) (k := 6) (d := 0x44007000c0030008000000000009ac131027804d009801100340050010002000406b0000000000000000000000000000000006b0014002000800000000000f6c1ed03d007c00fc01f00400080010002000408b) (by decide) ⟨1069,rfl⟩ (by decide +kernel))
    (batchSound (a := 2151) (k := 6) (d := 0x5000c003000c0020008002000800000000000c9c195032806500cc0170038007000c00200042390000000000000000000000000000000010d0008002000800000000000abc15602bc05700ac0150030005000c0020004061) (by decide) ⟨1075,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 2163) (k := 6) (d := 0x0) (by decide) ⟨1081,rfl⟩ (by decide +kernel))
    (batchSound (a := 2175) (k := 6) (d := 0x2c00b000c003000800000000000c4418c031806300c4018002c007001000200040a7) (by decide) ⟨1087,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2187) (k := 6) (d := 0x0) (by decide) ⟨1093,rfl⟩ (by decide +kernel))
    (batchSound (a := 2199) (k := 6) (d := 0x44f000800000000000be417b02f005f00c4019002c007000c00200042330000000000000000000000000000000000005bc003000800000000000c10182030006100c0017002c007001000200040d3) (by decide) ⟨1099,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 2211) (k := 6) (d := 0x94005000c002000800000000000c98193032406400cc01800340070010002000416f0000000000000000000000000000000004f001c002000800000000000bf017b030005c00bc0180038008001000200040e3) (by decide) ⟨1105,rfl⟩ (by decide +kernel))
    (batchSound (a := 2223) (k := 6) (d := 0x0) (by decide) ⟨1111,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2235) (k := 6) (d := 0xec013000800000000000ed81d703bc07700ec01e0040008001000200040c10000000000000000000000000000000000005d4003000800000000000d901b3036406c00d801c0030008001000200040830000000000000000000000000000000002b0034002000800000000000a6814f02a405400a40110034006001000200040e9) (by decide) ⟨1117,rfl⟩ (by decide +kernel))
    (batchSound (a := 2247) (k := 6) (d := 0x50014005000c003000800000000000e941d203a407600f001e003c00700100020004185) (by decide) ⟨1123,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 2259) (k := 6) (d := 0x1c003000c003000c002000800000000000b0816202bc05900b401700280070010002000408300000000000000000000000000000000000019c00b000800000000000bd417b02f005d00c401a0030007000c0020004053) (by decide) ⟨1129,rfl⟩ (by decide +kernel))
    (batchSound (a := 2271) (k := 6) (d := 0x1300140030008002000800000000000cf819f033c06700c001c003800700100020004083000000000000000000000000004700080020008002000800000000000c34182031006400c80190030006000c0020004053) (by decide) ⟨1135,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2283) (k := 6) (d := 0xbf000c002000800000000000c94193032406300c401a0038007000c002000433d0000000000000000000000000000000007f000c003000800000000000e3c1c8039006800f80200040008001000200040e9) (by decide) ⟨1141,rfl⟩ (by decide +kernel))
    (batchSound (a := 2295) (k := 6) (d := 0xa40070008002000800000000000dbc1b8037006e00d801b003400800100020004053) (by decide) ⟨1147,rfl⟩ (by decide +kernel))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 2307) (k := 6) (d := 0x2c0070014003000800000000000bc417502ec06000a801b003400800100020004527000000000000000000000000000000000000904002000800000000000dd81b9037406f00e001c003c00700100020004061) (by decide) ⟨1153,rfl⟩ (by decide +kernel))
    (batchSound (a := 2319) (k := 6) (d := 0x0) (by decide) ⟨1159,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2331) (k := 6) (d := 0xd0014003000c002000800000000000cfc1a0034006600d401a0034007000c00200040a300000000000000000000000000000000000029c00700080000000000098c131026404b00940140020007000c002000413900000000000000000000000000000000035002c002000800000000000c3c188030806300c40190030006000c0020004067) (by decide) ⟨1165,rfl⟩ (by decide +kernel))
    (batchSound (a := 2343) (k := 6) (d := 0x2f0014005000800000000000b3016702d405900b80150030007000c0020004059000000000000000000000000000000000170044003000800000000000c40187031406300c001300400080010002000410d) (by decide) ⟨1171,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 2355) (k := 6) (d := 0x1f004c002000800000000000990133026404800a40120024007000c0020004133) (by decide) ⟨1177,rfl⟩ (by decide +kernel))
    (batchSound (a := 2367) (k := 6) (d := 0x2c003000c0030008002000800000000000b4016402d805a00a80190030006000c00200041070000000000000000000000000000000004f0014003000800000003d907b40f701f003d007000e0024005000c00200041eb) (by decide) ⟨1183,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2379) (k := 6) (d := 0xc7000c002000800000000000adc15a02b405600b00140030007000c00200040a3000000000000000000000000000000000000634003000800000000000c7c18d032c06300d001a0030007000c00200041c1000000000000000000000000000000440070014002000800000000000c8418f033006400d001a0030007000c00200040a7) (by decide) ⟨1189,rfl⟩ (by decide +kernel))
    (batchSound (a := 2391) (k := 6) (d := 0x1b400b0008000000048108f41230244049008c0110020006000c00200040670000000000000000000000000000005c00d0008002000800000000000ab415402b405700ac01600240050010002000410d) (by decide) ⟨1195,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 2403) (k := 6) (d := 0x3c4005000800000000000bf417d02f406200c40170034006000c002000406d) (by decide) ⟨1201,rfl⟩ (by decide +kernel))
    (batchSound (a := 2415) (k := 6) (d := 0x2b4007000800000000000d6c1ae035c06b00d001b0034008001000200040a70000000000000000000000000000025c0020008002000800000000000ef41df03bc07800f001d003c00800100020004067) (by decide) ⟨1207,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2427) (k := 6) (d := 0x74007000c0020008000000000009f413f028004b0098016002c0060010002000410f) (by decide) ⟨1213,rfl⟩ (by decide +kernel))
    (batchSound (a := 2439) (k := 6) (d := 0x4c7000800000000000c38184031806200cc01900340050010002000407f000000000000000000000000000000f40050008002000800000000000fa01f303ec07d00fc01f00400080010002000407f) (by decide) ⟨1219,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 2451) (k := 6) (d := 0x4cd000800000000000c9c193032806500c401a003400500100020004095) (by decide) ⟨1225,rfl⟩ (by decide +kernel))
    (batchSound (a := 2463) (k := 6) (d := 0x19c0030008002000800000000000eb41d503b407700ec01c00400080010002000404300000000000000000000000000000000089000c003000800000000000e341c8038807400e001d00400080010002000415b) (by decide) ⟨1231,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2475) (k := 6) (d := 0x9ac002000800000000000e1c1c3038806b00ec01e003800800100020004061) (by decide) ⟨1237,rfl⟩ (by decide +kernel))
    (batchSound (a := 2487) (k := 6) (d := 0x0) (by decide) ⟨1243,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 2499) (k := 6) (d := 0x8b000c003000800000000000da81b5035407000e401c003800700100020004223) (by decide) ⟨1249,rfl⟩ (by decide +kernel))
    (batchSound (a := 2511) (k := 6) (d := 0x1c005000c0030008002000800000000000e681cb03a407600ec01e003c007001000200040e3) (by decide) ⟨1255,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2523) (k := 6) (d := 0x17002c005000800000000000c80190031806500c80170038007000c00200041c9) (by decide) ⟨1261,rfl⟩ (by decide +kernel))
    (batchSound (a := 2535) (k := 6) (d := 0xa401f000800000000000d401af036406b00dc01c003800600100020004115000000000000000000000000000000bc003000c003000800000000000c5818a031806100c80170038007000c002000426b) (by decide) ⟨1267,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 2547) (k := 6) (d := 0x11c003000c002000800000000000e741cd03a007100ec01e0038008001000200040e3000000000000000000000000000000440050014003000800000000000b5816a02d805800b80180028007001000200041f300000000000000000000000000000034007001c002000800000000000edc1da03b807600f001e003c008001000200040d3) (by decide) ⟨1273,rfl⟩ (by decide +kernel))
    (batchSound (a := 2559) (k := 6) (d := 0x0) (by decide) ⟨1279,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2571) (k := 6) (d := 0x509000800000000000ccc199033406600cc01a0030007000c0020004061) (by decide) ⟨1285,rfl⟩ (by decide +kernel))
    (batchSound (a := 2583) (k := 6) (d := 0xc003000c00300080020008002000800000000000a8c14f02a0056008c01900300060010002000407f00000000000000000000000000000000025001c005000800000000000dac1b5036806e00c801e00380080010002000414b) (by decide) ⟨1291,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 2595) (k := 6) (d := 0x0) (by decide) ⟨1297,rfl⟩ (by decide +kernel))
    (batchSound (a := 2607) (k := 6) (d := 0x1b40030008002000800000000000ca8194032006700c80190038007000c00200041bb0000000000000000000000000000028c0020008002000800000000000d241a5034006a00cc01c0034007001000200040f1) (by decide) ⟨1303,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2619) (k := 6) (d := 0x8300140020008000000049109201230248046009800f003000500100020004115) (by decide) ⟨1309,rfl⟩ (by decide +kernel))
    (batchSound (a := 2631) (k := 6) (d := 0xbc0070008002000800000000000ae415b02c005600b40150030005000c002000410f) (by decide) ⟨1315,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 2643) (k := 6) (d := 0x7001c003000c003000800000004d309a0135026004b00940160028007000c0020004137) (by decide) ⟨1321,rfl⟩ (by decide +kernel))
    (batchSound (a := 2655) (k := 6) (d := 0xb002c00b000800000000000e441c9039407300e801c003c0070010002000406d0000000000000000000000000000000000006ec003000800000000000d4c1aa035406900d8019003800800100020004209000000000000000000000000005300080020008002000800000000000c9c193032406400cc0190034007000c00200041af) (by decide) ⟨1327,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2667) (k := 6) (d := 0xdf000c002000800000000000bbc17802f005c00c00170030006000c0020004257000000000000000000000000000000000590014003000800000005000a0413f028404f0094015002c005001000200040fb) (by decide) ⟨1333,rfl⟩ (by decide +kernel))
    (batchSound (a := 2679) (k := 6) (d := 0x1c003000800200080020008002000800000000000ce819a033c06800d001a00340060010002000404700000000000000000000000000000000000013c011000800000000000b2016702cc05900b4017002c005000c002000406b00000000000000000000000000000000095000c003000800000000000e241c5038c07100e001c003c007001000200040c1) (by decide) ⟨1339,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 2691) (k := 6) (d := 0x11c013000800000000000b4816902d405a00b001700240070010002000411b000000000000000000000000000000000000a84002000800000000000f781ee03d807b00fc020004000800100020004002) (by decide) ⟨1345,rfl⟩ (by decide +kernel))
    (batchSound (a := 2703) (k := 6) (d := 0x1c40030008002000800000000000aac15802b005600a80120034006000c00200040c500000000000000000000000000000000000043c005000800000000000cdc19c033806400d001b00300070010002000407f00000000000000000000000000000000029002c003000800000005300a6014c029c05400900180030005000c00200040b3) (by decide) ⟨1351,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2715) (k := 6) (d := 0x97000c003000800000000000d281aa035006b00d401b0034007001000200041a5) (by decide) ⟨1357,rfl⟩ (by decide +kernel))
    (batchSound (a := 2727) (k := 6) (d := 0x340070014003000800000000000ed01db03b407700ec01e003c007001000200042a50000000000000000000000000000007c00b0008002000800000000000ae015d02bc05600a00170034006000c0020004137) (by decide) ⟨1363,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 2739) (k := 6) (d := 0xe5000c002000800000000000c5018b031406200c80180030007000c00200040470000000000000000000000000000000008900140020008000000052b0a5c14a029805000a4017002c005000c00200040b5) (by decide) ⟨1369,rfl⟩ (by decide +kernel))
    (batchSound (a := 2751) (k := 6) (d := 0xac00200080020008002000800000000000dc01b5037007000e001c00300080010002000407f) (by decide) ⟨1375,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2763) (k := 6) (d := 0x734003000800000000000bf017f030006000c00160034006001000200040b3) (by decide) ⟨1381,rfl⟩ (by decide +kernel))
    (batchSound (a := 2775) (k := 6) (d := 0x15b0008002000800000000000c1c182030406200c00170034007000c00200041cf) (by decide) ⟨1387,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 2787) (k := 6) (d := 0xe9000c002000800000000000d801b1036406c00d801c0038007000c002000408b0000000000000000000000000000007c005000c003000800000000000c4c188031806200c40190030007000c002000404f000000000000000000000000000000000290044002000800000000000f2c1e603cc07800f401e00400080010002000406b) (by decide) ⟨1393,rfl⟩ (by decide +kernel))
    (batchSound (a := 2799) (k := 6) (d := 0x74c003000800000005020a04141028004f009c0160024006000c002000413d000000000000000000000001c005001400200080020008000000055d0ab415802a805700a80160024007000c002000406d) (by decide) ⟨1399,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2811) (k := 6) (d := 0x581000800000000000c0818102fc06100c4018002c007000c002000406b) (by decide) ⟨1405,rfl⟩ (by decide +kernel))
    (batchSound (a := 2823) (k := 6) (d := 0x3b000c0020008002000800000000000cfc1a0034006700d001a0034007000c002000415b) (by decide) ⟨1411,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 2835) (k := 6) (d := 0x1d001c007000800000000000ec01d803b007500ec01e00380080010002000407f000000000000000000000000000000000000b140020008000000049b0934127024004c00980120028005000c002000406b) (by decide) ⟨1417,rfl⟩ (by decide +kernel))
    (batchSound (a := 2847) (k := 6) (d := 0x11001c0030008002000800000000000d581ad035806c00d401b0034007001000200040470000000000000000000000000000004c0050014003000800000000000cac197032c06600c001a0030008001000200041a5) (by decide) ⟨1423,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2859) (k := 6) (d := 0x3400b0014002000800000000000da01b1037006e00dc01b0034007001000200040e9) (by decide) ⟨1429,rfl⟩ (by decide +kernel))
    (batchSound (a := 2871) (k := 6) (d := 0x59f000800000000000e5c1cf039c07400e401d003c007001000200040e3) (by decide) ⟨1435,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 2883) (k := 6) (d := 0x250034003000800000000000b8c17302d005f00bc018003000500100020004089) (by decide) ⟨1441,rfl⟩ (by decide +kernel))
    (batchSound (a := 2895) (k := 6) (d := 0x5ab000800000000000f181e403c407700f801f003c00800100020004061000000000000000000000000000002d400200080020008000000051f0a381460294053009c0150028007000c002000415d) (by decide) ⟨1447,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2907) (k := 6) (d := 0x3000c003000c003000c002000800000000000ba417502e805d00b401900280070010002000403d000000000000000000000000000000000000b5c002000800000000000b9c17402d405e00c00180028007001000200040a7) (by decide) ⟨1453,rfl⟩ (by decide +kernel))
    (batchSound (a := 2919) (k := 6) (d := 0x13002c007000800000000000f401eb03d807b00f401f003c008001000200040d3) (by decide) ⟨1459,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 2931) (k := 6) (d := 0x1c400d0008000000059d0b5c16b02d805800b8018002c006000c0020004061) (by decide) ⟨1465,rfl⟩ (by decide +kernel))
    (batchSound (a := 2943) (k := 6) (d := 0x29000c0030008002000800000000000bec17a030006000c00150038006001000200040c7) (by decide) ⟨1471,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 2955) (k := 6) (d := 0x5c9000800000000000cc0198033006500c401a0038007000c0020004083000000000000000000000000000000000000b8c002000800000000000ef81df03bc07800f001e003800800100020004071) (by decide) ⟨1477,rfl⟩ (by decide +kernel))
    (batchSound (a := 2967) (k := 6) (d := 0xb0014003000c003000800000000000d301a4034806900d801b0038007000c002000407f000000000000000000000000000000d40070008002000800000004c809b0135026404e009c011002c006000c00200041cf) (by decide) ⟨1483,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 2979) (k := 6) (d := 0x0) (by decide) ⟨1489,rfl⟩ (by decide +kernel))
    (batchSound (a := 2991) (k := 6) (d := 0x1400500140030008002000800000005550ab015702ac056009c0170030005000c00200040530000000000000000000000000000000000000005db000800000005b40b7016e02d805b00bc016002c0060010002000406b) (by decide) ⟨1495,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3003) (k := 6) (d := 0x2b001c0050008000000044008701110218044008800f0030005001000200040c5) (by decide) ⟨1501,rfl⟩ (by decide +kernel))
    (batchSound (a := 3015) (k := 6) (d := 0x5e7000800000000000f401e503d407a00f00200040008001000200040ef0000000000000000000000000000000000007dc0030008000000059b0b5016a02c405a00c00160030007000c00200041f7) (by decide) ⟨1507,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 3027) (k := 6) (d := 0x5c00b000c002000800000000000c04182030006100c4019002c007000c00200041eb) (by decide) ⟨1513,rfl⟩ (by decide +kernel))
    (batchSound (a := 3039) (k := 6) (d := 0x1fc0030008002000800000000000d481a9035406b00d801b0034007000c00200040e5000000000000000000000004c005000800200080020008000000047808f01200240046009400f0024006000c00200040e9) (by decide) ⟨1519,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3051) (k := 6) (d := 0x110014003000c002000800000005900b2016402c805a00a8016002c007001000200040e5) (by decide) ⟨1525,rfl⟩ (by decide +kernel))
    (batchSound (a := 3063) (k := 6) (d := 0x49001c003000800000000000e0c1c1038406f00dc01b004000800100020004137) (by decide) ⟨1531,rfl⟩ (by decide +kernel))))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 3075) (k := 6) (d := 0x10c017000800000000000c6c18e030c06500cc0190030006001000200040020000000000000000000000000013000c003000c003000800000005420a8414e02a405300ac0120030007000c0020004049) (by decide) ⟨1537,rfl⟩ (by decide +kernel))
    (batchSound (a := 3087) (k := 6) (d := 0x3040020008002000800000000000d801b0036006b00d401b003c00700100020004083) (by decide) ⟨1543,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3099) (k := 6) (d := 0x94007000c002000800000004c10978132026404d00940140020005000c002000415b) (by decide) ⟨1549,rfl⟩ (by decide +kernel))
    (batchSound (a := 3111) (k := 6) (d := 0x34005000c0020008002000800000005960b3016002d405c00b80160030005000c0020004095000000000000000000000000000000000000000617000800000005750af815d02bc05400bc015003000600100020004071) (by decide) ⟨1555,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 3123) (k := 6) (d := 0x0) (by decide) ⟨1561,rfl⟩ (by decide +kernel))
    (batchSound (a := 3135) (k := 6) (d := 0x7001c00200080020008002000800000005c80b9817302e405d00b8016002800700100020004125) (by decide) ⟨1567,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3147) (k := 6) (d := 0x0) (by decide) ⟨1573,rfl⟩ (by decide +kernel))
    (batchSound (a := 3159) (k := 6) (d := 0xb000c00300080020008002000800000000000d881b2035c06b00e001b00380080010002000408b00000000000000000000000000000000000000062f000800000005d10b9c17602ec05a00c40150038006001000200040710000000000000000000000000000000001f00440030008000000061a0c34186030c06200c0018003400500100020004061) (by decide) ⟨1579,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 3171) (k := 6) (d := 0xd4005000c002000800000005650ac815902b805700b0013002c00600100020004059) (by decide) ⟨1585,rfl⟩ (by decide +kernel))
    (batchSound (a := 3183) (k := 6) (d := 0x1d002c005000800000005cf0b9417502e805b00bc017002c007001000200040df000000000000000000000000000000ec003000c003000800000004e109c0137027004d00a00130020007000c0020004095) (by decide) ⟨1591,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3195) (k := 6) (d := 0x641000800000006280c4418b031806300b801b002c0080010002000408b) (by decide) ⟨1597,rfl⟩ (by decide +kernel))
    (batchSound (a := 3207) (k := 6) (d := 0x43000c0020008002000800000005a50b4c16902d005a00b0018002c006000c002000403b0000000000000000000000000000000019100080020008000000063c0c7818f031c06100cc0180038007000c0020004071) (by decide) ⟨1603,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 3219) (k := 6) (d := 0x10d000c002000800000000000d541ac035c06c00d001c0038006001000200040bf0000000000000000000000000000005c00700140020008000000063e0c7c191031c06500c801a0034006000c0020004065) (by decide) ⟨1609,rfl⟩ (by decide +kernel))
    (batchSound (a := 3231) (k := 6) (d := 0x0) (by decide) ⟨1615,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3243) (k := 6) (d := 0x10f000c002000800000000000e141c3039006e00e801d003c008001000200040d3000000000000000000000000000000340050014005000800000005c20b8817102e005b00b80180030005000c00200040b5) (by decide) ⟨1621,rfl⟩ (by decide +kernel))
    (batchSound (a := 3255) (k := 6) (d := 0xb5000c0030008000000063c0c70190031806500c401800340070010002000403d0000000000000000000000000000009400b0008002000800000000000e501c9039407200e401c004000800100020004167) (by decide) ⟨1627,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 3267) (k := 6) (d := 0x6d0014003000800000005220a44145029805100a80140030005000c0020004239) (by decide) ⟨1633,rfl⟩ (by decide +kernel))
    (batchSound (a := 3279) (k := 6) (d := 0x0) (by decide) ⟨1639,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3291) (k := 6) (d := 0xb0014005000c002000800000005820b0816002b005800bc0150030007000c0020004125000000000000000000000000000000000000184011000800000006270c4018b031c06400c80180034007000c0020004175) (by decide) ⟨1645,rfl⟩ (by decide +kernel))
    (batchSound (a := 3303) (k := 6) (d := 0x5c003000c0020008002000800000000000da81bb037006d00dc01d003c007001000200040530000000000000000000000000000000001d004c0030008000000061a0c30186030c06000c40190034007000c0020004059) (by decide) ⟨1651,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 3315) (k := 6) (d := 0x25c00b000800000000000ec01d703b007600e401e0040008001000200040020000000000000000000000000000000004f001c003000800000000000f881f303e407d00f801f0040008001000200040c5) (by decide) ⟨1657,rfl⟩ (by decide +kernel))
    (batchSound (a := 3327) (k := 6) (d := 0x94005000c003000800000000000dc41ba037006f00d001e003c008001000200040a3000000000000000034002000800200080020008002000800000000000dd01ba037406b00e401a003c008001000200040bf) (by decide) ⟨1663,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3339) (k := 6) (d := 0x3bc007000800000000000f501ea03d407900f801f003c008001000200043cb0000000000000000000000000000000000008b4003000800000005490a9015102a405300b00150028006000c0020004095) (by decide) ⟨1669,rfl⟩ (by decide +kernel))
    (batchSound (a := 3351) (k := 6) (d := 0x7001400300080020008002000800000005650ad015a02b405700b00160028005000c002000403d000000000000000000000000000000000000124017000800000005e00bbc17b02f005f00b8019002c007000c0020004175) (by decide) ⟨1675,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 3363) (k := 6) (d := 0x119000c002000800000005080a14142028805100940150028006000c002000413d000000000000000000000000000000000000544005000800000000000d9c1b1036c06d00d801a003800800100020004269) (by decide) ⟨1681,rfl⟩ (by decide +kernel))
    (batchSound (a := 3375) (k := 6) (d := 0x0) (by decide) ⟨1687,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3387) (k := 6) (d := 0x7100140030008000000063e0c78192032406400c801a0030007000c00200041190000000000000000000000000000002c00b001c002000800000005d30ba017602ec05900c00190030006000c00200040b5) (by decide) ⟨1693,rfl⟩ (by decide +kernel))
    (batchSound (a := 3399) (k := 6) (d := 0x20c00d0008000000055c0ac015902ac05700a8014002c007000c00200040bf) (by decide) ⟨1699,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 3411) (k := 6) (d := 0xd54002000800000005610abc15202c005600a80170030006000c00200040c1) (by decide) ⟨1705,rfl⟩ (by decide +kernel))
    (batchSound (a := 3423) (k := 6) (d := 0xd002c0030008002000800000005380a6814e029c05300a8015002400600100020004265) (by decide) ⟨1711,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3435) (k := 6) (d := 0x0) (by decide) ⟨1717,rfl⟩ (by decide +kernel))
    (batchSound (a := 3447) (k := 6) (d := 0x3000c003000800200080020008002000800000000000dcc1b9037006f00dc01c0038007000c002000416f000000000000000000000000000000001af0008002000800000000000f7c1ee03e407d00f802000400080010002000407f) (by decide) ⟨1723,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 3459) (k := 6) (d := 0x44011000c002000800000006ad0d5c1aa035c06b00d401b0034007001000200041250000000000000000000000000000000000000006c50008000000061b0c38186031006200c40160038007000c002000408b000000000000000000000000000000000000904003000800000005290a7014d029c05400a80160024005001000200041c9000000000000000000000000000000000ad0014002000800000005820af816202c405700b8015002c007000c00200040e9) (by decide) ⟨1729,rfl⟩ (by decide +kernel))
    (batchSound (a := 3471) (k := 6) (d := 0x0) (by decide) ⟨1735,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3483) (k := 6) (d := 0x574005000800000000000ee01db03bc07700f001e003c007001000200041f3) (by decide) ⟨1741,rfl⟩ (by decide +kernel))
    (batchSound (a := 3495) (k := 6) (d := 0x35002c003000800000006380c7018c031c06500c001a00380060010002000404f) (by decide) ⟨1747,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 3507) (k := 6) (d := 0x125000c002000800000005b80b6816e02dc05b00b4018003000500100020004089000000000000000000000000000d0014003000c0030008000000052e0a5c14c0290053009001500380070010002000417f) (by decide) ⟨1753,rfl⟩ (by decide +kernel))
    (batchSound (a := 3519) (k := 6) (d := 0x1c007000c0030008002000800000006100c1c184030805f00c001a00340050010002000423b0000000000000000000000000000000000000ac029000800000006740cec19e033c06700cc019003800600100020004089) (by decide) ⟨1759,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3531) (k := 6) (d := 0xec005000c002000800000005aa0b6c16b02dc05c00b80160030006000c00200040430000000000000000000000000000000000000f401d000800000006b80d741aa036406c00dc01c0038006001000200040fb000000000000000000000000000000000000dcc002000800000005ee0bdc175030805e00c8019003000600100020004002) (by decide) ⟨1765,rfl⟩ (by decide +kernel))
    (batchSound (a := 3543) (k := 6) (d := 0xc5000c003000800000000000e281c5039007300e401c003c00700100020004281) (by decide) ⟨1771,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 3555) (k := 6) (d := 0x9440030008000000067b0cf019f034006600cc01c0030008001000200040970000000000000000000000000000000007f001c002000800000006ca0d9c1b4036806d00d801a0038007001000200041c9) (by decide) ⟨1777,rfl⟩ (by decide +kernel))
    (batchSound (a := 3567) (k := 6) (d := 0x440070014003000800000006f10ddc1bc037c06f00e001c00380060010002000410d) (by decide) ⟨1783,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3579) (k := 6) (d := 0xc7000c003000800000006b70d701ac035406b00e001c003000800100020004481000000000000000000000000000000000b300140020008000000065c0ca8198033406600c401b0034007000c00200040c7) (by decide) ⟨1789,rfl⟩ (by decide +kernel))
    (batchSound (a := 3591) (k := 6) (d := 0x1c100080020008000000062c0c5818b031406100cc019003400500100020004199) (by decide) ⟨1795,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 3603) (k := 6) (d := 0xac007000c002000800000006c20d841b1035806d00dc01c0038006001000200041cf0000000000000000000000000000000000009640030008000000046e08dc11c023804100900140024005000c00200040d3) (by decide) ⟨1801,rfl⟩ (by decide +kernel))
    (batchSound (a := 3615) (k := 6) (d := 0x7130008000000060d0c1818102f806400c801900300050010002000408b000000000000000000000000007100080020008002000800000000000e441c7038c07200ec01d003c008001000200041d3) (by decide) ⟨1807,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3627) (k := 6) (d := 0x194003000c002000800000006850d081a3034006600d80170040008001000200041850000000000000000000000000000002c00b0014003000800000006a00d381a8035006a00d4017004000800100020004257) (by decide) ⟨1813,rfl⟩ (by decide +kernel))
    (batchSound (a := 3639) (k := 6) (d := 0x97c003000800000006580cbc197033006600c40190038007000c0020004067) (by decide) ⟨1819,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 3651) (k := 6) (d := 0xec01f000800000006d30d9c1b7036c06c00e001c00380060010002000408b) (by decide) ⟨1825,rfl⟩ (by decide +kernel))
    (batchSound (a := 3663) (k := 6) (d := 0x44003000c00300080020008000000053b0a7014f029805400ac0130034007000c00200040e30000000000000000000000000000000000005bc0050008000000056f0ad415d02b405800a8017002c005000c0020004293) (by decide) ⟨1831,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3675) (k := 6) (d := 0xe5c002000800000007220e3c1c7038c07400ec01c003c00800100020004095) (by decide) ⟨1837,rfl⟩ (by decide +kernel))
    (batchSound (a := 3687) (k := 6) (d := 0x2c007000c0020008002000800000006510ca4195032006700c801a002c008001000200040d3000000000000000000000000000000a4005000c003000800000000000e841d0039807100f00200040008001000200041a5) (by decide) ⟨1843,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 3699) (k := 6) (d := 0x19c003000c0020008000000047b08f01200238047008c00f002c007000c002000415b000000000000000000000000000000940050014002000800000005610abc15902b805700b00140030005000c00200040fb) (by decide) ⟨1849,rfl⟩ (by decide +kernel))
    (batchSound (a := 3711) (k := 6) (d := 0xd003400b000800000005310a6814d029805200ac014002c005000c002000423b) (by decide) ⟨1855,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3723) (k := 6) (d := 0x137000c0020008000000061d0c34189030806400c80170034007000c00200040e90000000000000000000000000017000c003000c003000800000005af0b6416d02d805a00b00180030006000c002000408b) (by decide) ⟨1861,rfl⟩ (by decide +kernel))
    (batchSound (a := 3735) (k := 6) (d := 0x59001c003000800000004fc09f8140028004f00a00140024005000c00200041cd) (by decide) ⟨1867,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 3747) (k := 6) (d := 0x0) (by decide) ⟨1873,rfl⟩ (by decide +kernel))
    (batchSound (a := 3759) (k := 6) (d := 0x2740030008002000800000006c20d841b0035c06c00dc01b0030008001000200040b5000000000000000000000000000000000000434007000800000005050a08142028404e00a00150024005001000200040d3000000000000000000000000002f00140020008002000800000006150c2c186031006200c4018002c007000c0020004265) (by decide) ⟨1879,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3771) (k := 6) (d := 0x761000800000004840910120023c04a009400f0024007000c0020004209) (by decide) ⟨1885,rfl⟩ (by decide +kernel))
    (batchSound (a := 3783) (k := 6) (d := 0x4f000c0020008002000800000000000f681ee03d807b00f4020004000800100020004061) (by decide) ⟨1891,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 3795) (k := 6) (d := 0x76d0008000000069b0d3c1a8035406b00d00190038008001000200040ef000000000000000000000000000000000490034002000800000006140c24181031406100c401800380060010002000409d) (by decide) ⟨1897,rfl⟩ (by decide +kernel))
    (batchSound (a := 3807) (k := 6) (d := 0x0) (by decide) ⟨1903,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3819) (k := 6) (d := 0x34007001c003000800000004cc09b8135027404d0090015002c006000c00200041fd000000000000000000000000000000000bf0014002000800000006dd0dbc1b8036c06c00e401b003c007001000200040c5) (by decide) ⟨1909,rfl⟩ (by decide +kernel))
    (batchSound (a := 3831) (k := 6) (d := 0x1df0008002000800000006920d2c1a5034c06700d401b003400700100020004095) (by decide) ⟨1915,rfl⟩ (by decide +kernel))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 3843) (k := 6) (d := 0x1ac003000c002000800000006680cc8198033806800d00180038007000c002000442d0000000000000000000000000000002c0070014005000800000007710ee41da03bc07800ec01e003c008001000200040c7000000000000000000000000000000000000a04003000800000005840b0c16202c005600b80160028007000c00200040a7) (by decide) ⟨1921,rfl⟩ (by decide +kernel))
    (batchSound (a := 3855) (k := 6) (d := 0x78b0008000000063a0c7c18f031806500cc0190030007000c002000420b) (by decide) ⟨1927,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3867) (k := 6) (d := 0x4c011000c0020008000000076d0ed01dc03b407200fc01f00400080010002000423b) (by decide) ⟨1933,rfl⟩ (by decide +kernel))
    (batchSound (a := 3879) (k := 6) (d := 0xc003000c003000c0020008002000800000007140e2c1c4039007100e401d0038007001000200040b3000000000000000000000000000001840050008002000800000000000f2c1e503c407900f8020004000800100020004083) (by decide) ⟨1939,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 3891) (k := 6) (d := 0x0) (by decide) ⟨1945,rfl⟩ (by decide +kernel))
    (batchSound (a := 3903) (k := 6) (d := 0x17004400500080000000442087c1110224044008c0110020005000c00200040df0000000000000000000000000000007c007000c003000800000007820f041de03c407800f001f003c008001000200040e9) (by decide) ⟨1951,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3915) (k := 6) (d := 0xd4025000800000007140e241c3039007200e001c003c007001000200040bf000000000000000000000000000000000000a34003000800000004ed09e013c027804c008c017002c006000c00200041af00000000000000000000000000000000059002c002000800000005c70b9417202e005c00bc016003000600100020004095) (by decide) ⟨1957,rfl⟩ (by decide +kernel))
    (batchSound (a := 3927) (k := 6) (d := 0x830014003000800000007320e601cb039407500e801d003c00700100020004065000000000000000000000000000000001eb0008002000800000005e30bd017a02e806000a801b0034007000c0020004095) (by decide) ⟨1963,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 3939) (k := 6) (d := 0x7b5000800000006ad0d5c1a9035c06b00d401b00300080010002000400200000000000000000000000000000124003000c0030008000000074b0e701d703a007700f401e0040008001000200040e3) (by decide) ⟨1969,rfl⟩ (by decide +kernel))
    (batchSound (a := 3951) (k := 6) (d := 0x0) (by decide) ⟨1975,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 3963) (k := 6) (d := 0xa54003000800000005320a6414d029c05100ac0130030005000c002000417b) (by decide) ⟨1981,rfl⟩ (by decide +kernel))
    (batchSound (a := 3975) (k := 6) (d := 0x0) (by decide) ⟨1987,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 3987) (k := 6) (d := 0xf94002000800000005cd0b9817302e405c00c0016002c007001000200040d3) (by decide) ⟨1993,rfl⟩ (by decide +kernel))
    (batchSound (a := 3999) (k := 6) (d := 0x7d3000800000006180c2c182031006400c00170038007001000200041390000000000000000000000000000000001d005c003000800000005990b3016602d005a00a4017002c007001000200040a3000000000000000000005001400500080020008002000800000007370e701ca03a007400ec01b00400080010002000435b) (by decide) ⟨1999,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4011) (k := 6) (d := 0x10c005000c002000800000006ee0dc41c0037c07000dc01d00380080010002000417f00000000000000000000000000000000029001c0070008000000056d0adc15a02b4058009c0170030007000c002000407f0000000000000000000000000000000003b0044002000800000006240c4c187031806300c00190030007000c0020004095) (by decide) ⟨2005,rfl⟩ (by decide +kernel))
    (batchSound (a := 4023) (k := 6) (d := 0x3d002c0030008000000079a0f341e503d007800f801e0040008001000200040a7) (by decide) ⟨2011,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 4035) (k := 6) (d := 0x0) (by decide) ⟨2017,rfl⟩ (by decide +kernel))
    (batchSound (a := 4047) (k := 6) (d := 0xd003400300080020008000000059e0b3816502cc05900b801600300070010002000406d0000000000000000000000014005000c003000c003000800000007570eb01d603b007500e401f003c008001000200040590000000000000000000000000017002c0020008002000800000005e70bc817a02f405f00bc0170030006000c00200040fb) (by decide) ⟨2023,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4059) (k := 6) (d := 0x0) (by decide) ⟨2029,rfl⟩ (by decide +kernel))
    (batchSound (a := 4071) (k := 6) (d := 0x7f7000800000007910f141e503c807900f801f003c00800100020004175000000000000000000000000000000001fd0008002000800000005b80b7417002e005c00b80170028006000c00200040df) (by decide) ⟨2035,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 4083) (k := 6) (d := 0x7c00b000c002000800000007130e281c4038c07200e401b003c00700100020004061000000000000000000000000000000000000664005000800000006c60d901b0036806d00d8019003c0080010002000415d) (by decide) ⟨2041,rfl⟩ (by decide +kernel))
    (batchSound (a := 4095) (k := 6) (d := 0xaac003000800000006e90dd01ba037806900e801d003800800100020004065) (by decide) ⟨2047,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4107) (k := 6) (d := 0x890014003000800000005620ac015702b405700a4017002800500100020004161) (by decide) ⟨2053,rfl⟩ (by decide +kernel))
    (batchSound (a := 4119) (k := 6) (d := 0xac003000800200080020008000000063e0c7c190032006400c401900340050010002000406d00000000000000000000000000000000000000080f0008000000050c0a18143027805000a0014002c0060010002000409d) (by decide) ⟨2059,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 4131) (k := 6) (d := 0x815000800000006170c2c183031006300c40180034006000c00200040e3000000000000000000000000000000000001024002000800000006b50d701ad035806900e001b003400800100020004107) (by decide) ⟨2065,rfl⟩ (by decide +kernel))
    (batchSound (a := 4143) (k := 6) (d := 0x2b40030008002000800000005fe0c0017f030006000c40190024008001000200040a7) (by decide) ⟨2071,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4155) (k := 6) (d := 0xb001c003000c0030008000000060c0c10184030805800d401900380060010002000405900000000000000000000000000000000000103c002000800000005e50bc817a02f005e00bc01500300080010002000407f) (by decide) ⟨2077,rfl⟩ (by decide +kernel))
    (batchSound (a := 4167) (k := 6) (d := 0x74003000c0020008002000800000005d70ba817502ec05e00bc015002c0080010002000413d) (by decide) ⟨2083,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 4179) (k := 6) (d := 0x0) (by decide) ⟨2089,rfl⟩ (by decide +kernel))
    (batchSound (a := 4191) (k := 6) (d := 0x1c00500140030008002000800000006050c0818202fc06000b001b0038006001000200040e5) (by decide) ⟨2095,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4203) (k := 6) (d := 0x694005000800000005e10bc817702f805d00b8018003400600100020004137) (by decide) ⟨2101,rfl⟩ (by decide +kernel))
    (batchSound (a := 4215) (k := 6) (d := 0x25004c003000800000006400c7c18d032006600c801a0030007000c00200040530000000000000000000000000000007c01100080020008000000068f0d1c1a2034806a00d001a003400700100020004101) (by decide) ⟨2107,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 4227) (k := 6) (d := 0xbc005000c003000800000005c50b8c17002e405c00bc0140034007000c002000404f00000000000000000000000000000000097001c002000800000006670ce419d033406800d001a0030007000c00200041eb) (by decide) ⟨2113,rfl⟩ (by decide +kernel))
    (batchSound (a := 4239) (k := 6) (d := 0x65001c003000800000006f20de41b6038007000e401d0038007001000200042bd0000000000000000000000000035001400200080020008000000076c0ed01dc03a807600f801f003c008001000200040a3) (by decide) ⟨2119,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4251) (k := 6) (d := 0x11c005000c002000800000006e60db41b8038006d00e801c003c007001000200041670000000000000000000000000000000000000008510008000000052c0a5414a029405200a40170024007000c00200040e900000000000000000000000000000000000109c002000800000006360c6c18d031406100cc01a003800600100020004377) (by decide) ⟨2125,rfl⟩ (by decide +kernel))
    (batchSound (a := 4263) (k := 6) (d := 0x59000c0020008002000800000005340a6814c02a005200ac0130030005000c00200040490000000000000000000000000000000003d001c005000800000005790ae815e02c005800b0017002c005000c0020004139) (by decide) ⟨2131,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 4275) (k := 6) (d := 0x85d0008000000069f0d341a9034806900d801c0034007001000200040ad) (by decide) ⟨2137,rfl⟩ (by decide +kernel))
    (batchSound (a := 4287) (k := 6) (d := 0x2cc0030008002000800000004920924122024c04a009000f0030005000c0020004115000000000000000000000010c00200080020008002000800000004ff0a00141028005100a0011002c006000c002000415d) (by decide) ⟨2143,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4299) (k := 6) (d := 0x0) (by decide) ⟨2149,rfl⟩ (by decide +kernel))
    (batchSound (a := 4311) (k := 6) (d := 0x0) (by decide) ⟨2155,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 4323) (k := 6) (d := 0x67001c003000800000005690acc15b02b405800b00120034005001000200040fb) (by decide) ⟨2161,rfl⟩ (by decide +kernel))
    (batchSound (a := 4335) (k := 6) (d := 0xf1000c003000800000004af095c129026404700a0013002c005000c00200040670000000000000000000000000000043c0020008002000800000005360a6814802a005100b40170024007000c002000409d) (by decide) ⟨2167,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4347) (k := 6) (d := 0xb002c003000c002000800000006110c1c186030806100c80160038007000c00200040c10000000000000000000000000000000000010fc0020008000000059f0b4016402d805b00a8018002c007000c002000415d) (by decide) ⟨2173,rfl⟩ (by decide +kernel))
    (batchSound (a := 4359) (k := 6) (d := 0xb5c003000800000005a90b4816b02d405900b4015003800600100020004175) (by decide) ⟨2179,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 4371) (k := 6) (d := 0x1114002000800000006cd0d941b4036806d00d801b0038006001000200040c7) (by decide) ⟨2185,rfl⟩ (by decide +kernel))
    (batchSound (a := 4383) (k := 6) (d := 0x6dc005000800000006010c0417f030806100bc018002c00700100020004107) (by decide) ⟨2191,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4395) (k := 6) (d := 0x9d001c002000800000005780af015e02b805800a0018002c0050010002000408b) (by decide) ⟨2197,rfl⟩ (by decide +kernel))
    (batchSound (a := 4407) (k := 6) (d := 0x740130008002000800000006510cb0196032006600d0014004000800100020004137) (by decide) ⟨2203,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 4419) (k := 6) (d := 0x43002c003000800000005ff0c04181030405f00c4016002c008001000200040610000000000000000000000000000004400d0014002000800000004820900118024804c009400f0030005000c00200040df) (by decide) ⟨2209,rfl⟩ (by decide +kernel))
    (batchSound (a := 4431) (k := 6) (d := 0x2500140030008002000800000004da09b4136026404e008c0110038006001000200040b5) (by decide) ⟨2215,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4443) (k := 6) (d := 0x5900140050008000000064a0c98193032406500b801b0038007000c00200043c70000000000000000000000000000004c00d000c003000800000005b10b6016c02d805500b801a0034006000c00200040a3) (by decide) ⟨2221,rfl⟩ (by decide +kernel))
    (batchSound (a := 4455) (k := 6) (d := 0x184017000800000006a60d501a9035c06b00d001c0030008001000200041a50000000000000000000000000000000022d0008002000800000005930b2816502c405b00b001700300050010002000411b) (by decide) ⟨2227,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 4467) (k := 6) (d := 0x0) (by decide) ⟨2233,rfl⟩ (by decide +kernel))
    (batchSound (a := 4479) (k := 6) (d := 0x14c003000c003000800000005700adc15b02bc05400b401300300080010002000437100000000000000001c005000800200080020008002000800000006b70d701ae035c06c00d001b0038007001000200040a3) (by decide) ⟨2239,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4491) (k := 6) (d := 0x118c002000800000005e90bd417a02f405f00bc018002800700100020004119) (by decide) ⟨2245,rfl⟩ (by decide +kernel))
    (batchSound (a := 4503) (k := 6) (d := 0xbc00300080020008002000800000007530ea41d403a007600e801f003c0080010002000420b000000000000000000000000000000000000bbc003000800000007920f181e103c407c00fc0200040008001000200042f5) (by decide) ⟨2251,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 4515) (k := 6) (d := 0x130044007000800000006050c1c184030006000c40170034007001000200041fd000000000000000000000000000000000fb000c003000800000006350c6818e031406100d00190034007000c00200040490000000000000000000000000000000000011a4002000800000005b60b6816d02d005d00b801800300050010002000411b) (by decide) ⟨2257,rfl⟩ (by decide +kernel))
    (batchSound (a := 4527) (k := 6) (d := 0x0) (by decide) ⟨2263,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4539) (k := 6) (d := 0x17b000c002000800000005bf0b7017202e005d00a80180034007000c002000406b0000000000000000000000000000000000000008e1000800000005ea0bdc17a02ec05f00c4018003400500100020004097) (by decide) ⟨2269,rfl⟩ (by decide +kernel))
    (batchSound (a := 4551) (k := 6) (d := 0x4c005000c0020008002000800000006b40d741ae035806d00cc01c003c007001000200040a7) (by decide) ⟨2275,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 4563) (k := 6) (d := 0xbe40030008000000068f0d201a2034c06900c401a0040008001000200043b9) (by decide) ⟨2281,rfl⟩ (by decide +kernel))
    (batchSound (a := 4575) (k := 6) (d := 0x13c01d000800000006f90de41bf037c06f00d801f003c00800100020004119) (by decide) ⟨2287,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4587) (k := 6) (d := 0x17f000c002000800000005570ac015a02c005800ac0140030006000c002000423300000000000000000000000000110014003000c003000800000007150e341c7039006f00e401c0040008001000200040c1) (by decide) ⟨2293,rfl⟩ (by decide +kernel))
    (batchSound (a := 4599) (k := 6) (d := 0x3b00340030008000000060d0c0c183030006300c401a002c00700100020004257) (by decide) ⟨2299,rfl⟩ (by decide +kernel)))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 4611) (k := 6) (d := 0xb001c005000c002000800000006010c0017f02f805d00d001a0028008001000200040c1) (by decide) ⟨2305,rfl⟩ (by decide +kernel))
    (batchSound (a := 4623) (k := 6) (d := 0x0) (by decide) ⟨2311,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4635) (k := 6) (d := 0x34c00b000800000006630cc8198033406500cc019003800600100020004283000000000000000000000000000000000000c14003000800000005080a14142028c051009401500280060010002000425f0000000000000000000000000000000003d004c002000800000006580cb0195032006500d401a002c00800100020004125) (by decide) ⟨2317,rfl⟩ (by decide +kernel))
    (batchSound (a := 4647) (k := 6) (d := 0x61000c00200080020008000000051f0a30146029805300a00160028005001000200040470000000000000000000000000000007c0050014003000800000005c90b9817302e005c00bc017002c007000c002000425f0000000000000000000000000000014c0070008002000800000006920d2c1a7034c06700d801b0038007000c00200040e5) (by decide) ⟨2323,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 4659) (k := 6) (d := 0x94007000c003000800000007790eec1de03b807900f001d004000800100020004061) (by decide) ⟨2329,rfl⟩ (by decide +kernel))
    (batchSound (a := 4671) (k := 6) (d := 0x923000800000007c50f901f303dc07d00fc0200040008001000200040b3000000000000000000000012400200080020008002000800000006340c6818e031c06000c001a00380070010002000410f) (by decide) ⟨2335,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4683) (k := 6) (d := 0x43001c005000800000005680ad015902a005a00b40130030007000c00200040d3) (by decide) ⟨2341,rfl⟩ (by decide +kernel))
    (batchSound (a := 4695) (k := 6) (d := 0x92f0008000000056d0adc15a02b805700b00160024006000c0020004095) (by decide) ⟨2347,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 4707) (k := 6) (d := 0x0) (by decide) ⟨2353,rfl⟩ (by decide +kernel))
    (batchSound (a := 4719) (k := 6) (d := 0x3140030008002000800000006110c1818502f006500c80190030006001000200040e9000000000000000000000000000000000000c4c003000800000005c00b7416f02e005c00c0018002c007000c0020004071000000000000000000000000003b00140020008002000800000005780ae416002b405900a80180028007000c00200041af) (by decide) ⟨2359,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4731) (k := 6) (d := 0x3400d001c002000800000006040c0817f030406100bc0160038007000c002000428d) (by decide) ⟨2365,rfl⟩ (by decide +kernel))
    (batchSound (a := 4743) (k := 6) (d := 0x4c0050014005000800000006820cf81a1034006a00d001b0034007000c002000428d) (by decide) ⟨2371,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 4755) (k := 6) (d := 0x3d00340030008000000066e0cdc195033c06900d401a0034006001000200040e9) (by decide) ⟨2377,rfl⟩ (by decide +kernel))
    (batchSound (a := 4767) (k := 6) (d := 0x0) (by decide) ⟨2383,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4779) (k := 6) (d := 0x13001c003000c0020008000000061e0c3c187030806300c4016003c00700100020004067000000000000000000000000000000000000000959000800000005f80bf417f02fc05f00bc0190030006000c002000409d000000000000000000000000000000000000c740030008000000060e0c1c183030005e00c401b002c00800100020004061) (by decide) ⟨2389,rfl⟩ (by decide +kernel))
    (batchSound (a := 4791) (k := 6) (d := 0x14005000c002000800200080020008000000077b0efc1dd03c007800f401e003c0080010002000404700000000000000000000000000000000000000095f000800000006df0dac1ba036007100dc01b003c0080010002000407f000000000000000000000000000000002570008002000800000005ff0c00180030406000c00180030006000c0020004191) (by decide) ⟨2395,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 4803) (k := 6) (d := 0x191000c0020008000000056f0adc15c02b005800ac0160030005000c00200040a3) (by decide) ⟨2401,rfl⟩ (by decide +kernel))
    (batchSound (a := 4815) (k := 6) (d := 0x2b001c0020008002000800000006a80d441a9036006a00d801b0034008001000200040df) (by decide) ⟨2407,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4827) (k := 6) (d := 0x5c0070014003000800000005fe0bfc17f030005e00c001800340050010002000485d) (by decide) ⟨2413,rfl⟩ (by decide +kernel))
    (batchSound (a := 4839) (k := 6) (d := 0x0) (by decide) ⟨2419,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 4851) (k := 6) (d := 0x5000c003000c003000c002000800000006880d0c1a3034406900d401a0034006001000200042d7) (by decide) ⟨2425,rfl⟩ (by decide +kernel))
    (batchSound (a := 4863) (k := 6) (d := 0x79c005000800000006440c88191031806600cc01700300080010002000408b) (by decide) ⟨2431,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4875) (k := 6) (d := 0x35005c002000800000006b40d681ab035c06900d001d003800800100020004115) (by decide) ⟨2437,rfl⟩ (by decide +kernel))
    (batchSound (a := 4887) (k := 6) (d := 0xbc00d0008002000800000006d70da41b6036c06d00e001b003800800100020004151) (by decide) ⟨2443,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 4899) (k := 6) (d := 0x199000c002000800000005630ac415902b405500b0015002c005000c00200040610000000000000000000000000000000002b004c003000800000006a80d4c1ac034806a00e001c0038006001000200041f3) (by decide) ⟨2449,rfl⟩ (by decide +kernel))
    (batchSound (a := 4911) (k := 6) (d := 0x99b000800000006250c4418a031406200c00190030007000c00200040e5) (by decide) ⟨2455,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4923) (k := 6) (d := 0x224003000c002000800000006ae0d641ac035806a00d8019003c007001000200041070000000000000000000000000000000001d0044005000800000005600abc15602a805700ac0160030006000c00200040df) (by decide) ⟨2461,rfl⟩ (by decide +kernel))
    (batchSound (a := 4935) (k := 6) (d := 0x584007000800000005cc0b9817302e405d00ac017002c00800100020004239000000000000000000000000000000002690008002000800000006140c28182030c06000c80190030007000c00200040e9) (by decide) ⟨2467,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 4947) (k := 6) (d := 0xec007000c0020008000000060c0c08185030806300c40180030007000c00200040fb000000000000000000000000000b0014005000c003000800000007780ee81dc03c407700f401e003c008001000200047d3) (by decide) ⟨2473,rfl⟩ (by decide +kernel))
    (batchSound (a := 4959) (k := 6) (d := 0x5c003000c0030008002000800000006170c20188030406300c80170034007000c00200042c50000000000000000000000000000000000002fc00d000800000005af0b7016902d805f00bc0180028007000c00200040a7) (by decide) ⟨2479,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 4971) (k := 6) (d := 0x71002c002000800000006510ca8195032c06500cc019003000600100020004002) (by decide) ⟨2485,rfl⟩ (by decide +kernel))
    (batchSound (a := 4983) (k := 6) (d := 0x34003000800200080020008002000800000006540cac196031c06500d401900300080010002000406100000000000000000000000000000000115000c003000800000006fa0dfc1bf037c07100e001c003800700100020004209) (by decide) ⟨2491,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 4995) (k := 6) (d := 0xf4029000800000007160e181c8038c07200e401d00380070010002000408300000000000000000000000000000044007001c003000800000004f109e013b027804f00a00140024005000c0020004047) (by decide) ⟨2497,rfl⟩ (by decide +kernel))
    (batchSound (a := 5007) (k := 6) (d := 0xa70014003000800000005300a6414c0288055009c016002c00600100020004125000000000000000000000000000004e400200080020008000000051e0a3c1470290051009c0130030006000c00200040e5) (by decide) ⟨2503,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5019) (k := 6) (d := 0x1f000c003000c003000800000005e40bc017902ec06000c00180030005000c0020004067000000000000000000000000000000000fb0014002000800000006440c94193032406500c8019003400500100020004445) (by decide) ⟨2509,rfl⟩ (by decide +kernel))
    (batchSound (a := 5031) (k := 6) (d := 0x39400b000800000005320a7014b029c05400a4016002c005000c00200041af) (by decide) ⟨2515,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 5043) (k := 6) (d := 0x650014005000800000006e40dbc1b9037806f00d001e003800800100020004095) (by decide) ⟨2521,rfl⟩ (by decide +kernel))
    (batchSound (a := 5055) (k := 6) (d := 0x119000c0030008000000053d0a7414e029c05400b00110034007000c0020004061) (by decide) ⟨2527,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5067) (k := 6) (d := 0x2f000c003000c002000800000006270c4418b031806100c80180034007001000200042e7) (by decide) ⟨2533,rfl⟩ (by decide +kernel))
    (batchSound (a := 5079) (k := 6) (d := 0x9ef0008000000062c0c5818b031806300c40160038006001000200040ad000000000000000000000000000001fc0050008002000800000005a90b5016802dc05a00b0016002c008001000200040fb) (by decide) ⟨2539,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 5091) (k := 6) (d := 0x110014005000c002000800000006520ca4193033006300cc01b0034007001000200040590000000000000000000000000000000000000009f50008000217842f086010b0204045008800e0030005000c0020004101) (by decide) ⟨2545,rfl⟩ (by decide +kernel))
    (batchSound (a := 5103) (k := 6) (d := 0x47000c0030008002000800000005700ad015e02bc05500b00140034005001000200040c700000000000000000000000000000000025005c0030008000000053f0a7c14f02a005300a80160028005000c00200040a3) (by decide) ⟨2551,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5115) (k := 6) (d := 0xd54003000800000005b30b6c16e02dc05900b80160034006000c0020004071) (by decide) ⟨2557,rfl⟩ (by decide +kernel))
    (batchSound (a := 5127) (k := 6) (d := 0x0) (by decide) ⟨2563,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 5139) (k := 6) (d := 0x14c01f000800000007900f241e503c807800f401f003c0080010002000415b) (by decide) ⟨2569,rfl⟩ (by decide +kernel))
    (batchSound (a := 5151) (k := 6) (d := 0x5c007000800200080020008000000067c0cf4199034c06800d401b0038006001000200040df) (by decide) ⟨2575,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5163) (k := 6) (d := 0x2f002c0050008000000051f0a38149029005300a00140028006000c0020004133000000000000000000000000000000a4007000c003000800000006900d201a4034006a00d40190038007000c00200040b3) (by decide) ⟨2581,rfl⟩ (by decide +kernel))
    (batchSound (a := 5175) (k := 6) (d := 0xd7c003000800000006b50d641af035806c00d801a003400800100020004067) (by decide) ⟨2587,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 5187) (k := 6) (d := 0x1b1000c002000800000006080c10182030405e00c4019003000500100020004065000000000000000000000000000000000001444002000800000007bf0f8c1f203e407d00f801f00400080010002000415b) (by decide) ⟨2593,rfl⟩ (by decide +kernel))
    (batchSound (a := 5199) (k := 6) (d := 0x1f001c00300080020008000000053b0a7814b02a005600ac0150024006000c00200041bb) (by decide) ⟨2599,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5211) (k := 6) (d := 0x0) (by decide) ⟨2605,rfl⟩ (by decide +kernel))
    (batchSound (a := 5223) (k := 6) (d := 0x6d000c0020008002000800000006970d281a0035806b00d801b00340060010002000410f00000000000000000000000000000000000082c0050008000000055a0ab015802b005100b0017002c006000c00200040a30000000000000000000000000000000004300340030008000000057c0af415e02a405c00b80170024007001000200042a1) (by decide) ⟨2611,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 5235) (k := 6) (d := 0x4400b001c002000800000007010e081c1037c07000e001d003400800100020004089) (by decide) ⟨2617,rfl⟩ (by decide +kernel))
    (batchSound (a := 5247) (k := 6) (d := 0x0) (by decide) ⟨2623,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5259) (k := 6) (d := 0x1070014002000800000006cf0da41b3036806a00e001b003c00800100020004139) (by decide) ⟨2629,rfl⟩ (by decide +kernel))
    (batchSound (a := 5271) (k := 6) (d := 0xb001400300080020008002000800000005eb0bd417702fc05f00c00180030005001000200040c70000000000000000000000000000000001d00340070008000250049f0940129025004900980110024005000c00200040e9000000000000000000000000000000002930008002000800000007120e201c5038c07000e801d003400800100020004095) (by decide) ⟨2635,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 5283) (k := 6) (d := 0x0) (by decide) ⟨2641,rfl⟩ (by decide +kernel))
    (batchSound (a := 5295) (k := 6) (d := 0x3c400b000800000007340e641cd039c07300e801c0038008001000200040830000000000000000000000000000052c0020008002000800000005920b3416802cc05800b801300380060010002000408b) (by decide) ⟨2647,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5307) (k := 6) (d := 0x14bc002000800000005ff0bf4181030006000bc014003800800100020004191) (by decide) ⟨2653,rfl⟩ (by decide +kernel))
    (batchSound (a := 5319) (k := 6) (d := 0xddc003000800025084a10940126025404b009000f0030005000c0020004115) (by decide) ⟨2659,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 5331) (k := 6) (d := 0x2b007c0020008000000055b0ac415702b005700ac01300300050010002000415b) (by decide) ⟨2665,rfl⟩ (by decide +kernel))
    (batchSound (a := 5343) (k := 6) (d := 0x6b0014005000800000005550aac15502ac05300b00150028006000c0020004095000000000000000000000002c003000c003000c0030008000000054b0a8015402ac05500ac015002c005000c00200040c1) (by decide) ⟨2671,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5355) (k := 6) (d := 0x0) (by decide) ⟨2677,rfl⟩ (by decide +kernel))
    (batchSound (a := 5367) (k := 6) (d := 0x0) (by decide) ⟨2683,rfl⟩ (by decide +kernel))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 5379) (k := 6) (d := 0xa85000800000005570ab015302ac05400a00180030007000c00200040950000000000000000000000000000000010d0014002000800000005c50b9017202dc05d00b0018003400500100020004133) (by decide) ⟨2689,rfl⟩ (by decide +kernel))
    (batchSound (a := 5391) (k := 6) (d := 0xa8b000800000007380e681cf039807400e001e003c008001000200040b3000000000000000000000000000005440020008002000800021dc43c087410e02100440070016002800500100020004125) (by decide) ⟨2695,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5403) (k := 6) (d := 0xa400b000c0020008000000060a0c20184030406100c4019002800700100020004161000000000000000000000000000000000350044003000800000007540ea81d503a407400f001d003c008001000200041b7) (by decide) ⟨2701,rfl⟩ (by decide +kernel))
    (batchSound (a := 5415) (k := 6) (d := 0xac007000c0030008000000064e0c9c191032806500c401a0038007000c0020004061000000000000000000000000000000002a50008002000800000006e70ddc1ba036c07000e4019004000800100020004269) (by decide) ⟨2707,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 5427) (k := 6) (d := 0x25c003000c002000800000005c30b8817002e405d00ac0180034006000c0020004209000000000000000000000000000000000b50014003000800000005820b0415e02bc05800bc012003800700100020004119) (by decide) ⟨2713,rfl⟩ (by decide +kernel))
    (batchSound (a := 5439) (k := 6) (d := 0x38c00300080020008000000074a0e8c1d203ac07600dc02000400080010002000411b000000000000000000000000000000000000e2c003000800000005a10b3816902d405a00b00150034006000c00200040c1000000000000000000011001400200080020008002000800000005c60b9017302d805e00b8019002c007000c0020004083) (by decide) ⟨2719,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5451) (k := 6) (d := 0x0) (by decide) ⟨2725,rfl⟩ (by decide +kernel))
    (batchSound (a := 5463) (k := 6) (d := 0x88c005000800000005d00bb417702ec05e00bc017002c006000c002000432b) (by decide) ⟨2731,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 5475) (k := 6) (d := 0xab50008000000056e0ae415c02bc05700b00160020007000c002000408900000000000000000000000000000000053002c003000800025744ad095412b025c04b008c0120030006000c00200040710000000000000000000000000000000002500940020008000000060c0c14185030c06100b40190038006001000200041d3) (by decide) ⟨2737,rfl⟩ (by decide +kernel))
    (batchSound (a := 5487) (k := 6) (d := 0x0) (by decide) ⟨2743,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5499) (k := 6) (d := 0xac1000800000005a20b4c16902cc05b00b4018002c0050010002000408b00000000000000000000000000000000083001c003000800000005f10be017c02fc05e00c4017003400500100020004137000000000000000000000000000b00140050014002000800000006850d001a0034806700d4018003c008001000200041bb) (by decide) ⟨2749,rfl⟩ (by decide +kernel))
    (batchSound (a := 5511) (k := 6) (d := 0x5c005000c00200080020008000000078e0f1c1e203cc07900f001f003c0080010002000405900000000000000000000000000000000000016401f000800000005bb0b7416e02d805c00bc0170030006001000200040a3) (by decide) ⟨2755,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 5523) (k := 6) (d := 0x4f001c005000800000005b80b7016e02dc05b00ac01800280070010002000409700000000000000000000000000000000133000c00300080002adc55c0ab815702a805500b0014002c005001000200041a3) (by decide) ⟨2761,rfl⟩ (by decide +kernel))
    (batchSound (a := 5535) (k := 6) (d := 0x0) (by decide) ⟨2767,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5547) (k := 6) (d := 0x1cf000c002000800000007be0f841f003e007a00fc0200040008001000200040df) (by decide) ⟨2773,rfl⟩ (by decide +kernel))
    (batchSound (a := 5559) (k := 6) (d := 0x1d000c00200080020008002000800000005db0bb017402f805d00b80190030006001000200041a50000000000000000000000000000019c003000c003000800000006c30d901b3035806e00d001d0038008001000200040ad) (by decide) ⟨2779,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 5571) (k := 6) (d := 0x1f0014003000c0020008000000059a0b3416502cc05a00ac017002800700100020004053000000000000000000000000000000000c7001c002000800000006870d101a2034406800cc01b0034007001000200040e3) (by decide) ⟨2785,rfl⟩ (by decide +kernel))
    (batchSound (a := 5583) (k := 6) (d := 0x2b0034005000800025744ad096012c025004900940150024005000c00200043a1) (by decide) ⟨2791,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5595) (k := 6) (d := 0x0) (by decide) ⟨2797,rfl⟩ (by decide +kernel))
    (batchSound (a := 5607) (k := 6) (d := 0x0) (by decide) ⟨2803,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 5619) (k := 6) (d := 0xea4003000800000006dd0dbc1b9037006e00d401d00380070010002000422d) (by decide) ⟨2809,rfl⟩ (by decide +kernel))
    (batchSound (a := 5631) (k := 6) (d := 0x2f0014003000800200080002b0c5620acc15902b405600a40170028006000c00200040c7000000000000000000000000000000000000000b03000800000006f20de81ba037407100d801e0038008001000200040bf) (by decide) ⟨2815,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5643) (k := 6) (d := 0x274003000c0020008000000067c0cf419f034006700c801b003400700100020004199000000000000000000000000000000000710014005000800000006080c00183030806100b801a002c0070010002000413d000000000000000000000000000000000000eb400300080001fe83fd07f8100020003e00740110020005000c0020004199) (by decide) ⟨2821,rfl⟩ (by decide +kernel))
    (batchSound (a := 5655) (k := 6) (d := 0x29005c003000800000005b00b6416902dc05b00bc0170030006000c00200040b3000000000000000000000000000001940070008002000800000005f90bd817e030806200c0019002c007000c002000408b) (by decide) ⟨2827,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 5667) (k := 6) (d := 0x6d003400200080002acc5590ab015602b005600a80150024007000c00200040ef) (by decide) ⟨2833,rfl⟩ (by decide +kernel))
    (batchSound (a := 5679) (k := 6) (d := 0x4f000c0030008002000800000005b30b6417002e005c00b8016002800600100020004199000000000000000000000000000000000000ecc0030008000000065a0cb8196032806700cc01a0030007000c00200041c9) (by decide) ⟨2839,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5691) (k := 6) (d := 0x130014005000c002000800000006f10dec1c0038007000dc01c0034008001000200040c500000000000000000000000000000000000163c002000800000006060c1017e02fc06000b401d0038007001000200041df) (by decide) ⟨2845,rfl⟩ (by decide +kernel))
    (batchSound (a := 5703) (k := 6) (d := 0x8ec005000800000006160c2c185030806100c00170034007001000200041b7) (by decide) ⟨2851,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 5715) (k := 6) (d := 0x16540020008000247c4900920124023c04600900140024007000c002000422d) (by decide) ⟨2857,rfl⟩ (by decide +kernel))
    (batchSound (a := 5727) (k := 6) (d := 0x3bc0030008002000800000006d50dac1b5036006c00e001c0038008001000200040ad) (by decide) ⟨2863,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5739) (k := 6) (d := 0x1df000c0020008000000069b0d3c1a6034c06a00d401b0030008001000200041070000000000000000000000000000007400b000c00300080002c8c5920b2816602c805900b4014002c00700100020004053000000000000000000000000000000a40070014002000800000006700ce019a033c06700d001a0030006001000200041b7) (by decide) ⟨2869,rfl⟩ (by decide +kernel))
    (batchSound (a := 5751) (k := 6) (d := 0x0) (by decide) ⟨2875,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 5763) (k := 6) (d := 0x0) (by decide) ⟨2881,rfl⟩ (by decide +kernel))
    (batchSound (a := 5775) (k := 6) (d := 0x3b001c00700080002bc05770aec15f02b405900a8015003000600100020004089000000000000000000000000000001ac003000c0030008000000079b0f341e603d007500fc020004000800100020004059) (by decide) ⟨2887,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5787) (k := 6) (d := 0xc10014003000800000006d70db41b6036c06e00dc01c00340070010002000417b) (by decide) ⟨2893,rfl⟩ (by decide +kernel))
    (batchSound (a := 5799) (k := 6) (d := 0xb5700080002d245a50b5016802b805f00bc0170030005001000200041e7000000000000000000000000001d00140050008002000800000007550eac1d703ac07500e801e003c008001000200044c7) (by decide) ⟨2899,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 5811) (k := 6) (d := 0x184005000c002000800028e451c0a44146029405200980160028007000c00200040670000000000000000000000000000000000016b4002000800000006590ccc19a032806800d00180038007000c002000408b) (by decide) ⟨2905,rfl⟩ (by decide +kernel))
    (batchSound (a := 5823) (k := 6) (d := 0xf2c003000800000006130c2418502f006100d001a00300060010002000417b) (by decide) ⟨2911,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5835) (k := 6) (d := 0x1fc01700080002afc55e0ac415802ac05600ac0130030006001000200040020000000000000000000000000000000008b001c0030008000000074a0ea01d203a807600e401e003c00800100020004061) (by decide) ⟨2917,rfl⟩ (by decide +kernel))
    (batchSound (a := 5847) (k := 6) (d := 0xf400300080020008002000800000005e10bc817902f005a00c40190030006000c00200041a5000000000000000000000000000d0014005000c003000800000006050c10182030406100bc016003800600100020004269000000000000000000000000000000ac0110008002000800027a44f609ec13c027804d00a4014002c005000c00200040c7) (by decide) ⟨2923,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 5859) (k := 6) (d := 0x28c003000c00200080002bc45770af815f02a005900b0014003c007001000200040df00000000000000000000000000000000000068c0070008000000073e0e741d003a007200e001f004000800100020004209000000000000000000000000000000001250014002000800000005c30b8817102e405a00c00170024008001000200041cf) (by decide) ⟨2929,rfl⟩ (by decide +kernel))
    (batchSound (a := 5871) (k := 6) (d := 0x1c00700140030008002000800000006c00d841b1035c06d00d001c0038007001000200040e3000000000000000000000000000000000000000b7b00080002dd45b90b7816e02d805c00a001b0034007000c00200040f1) (by decide) ⟨2935,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5883) (k := 6) (d := 0x0) (by decide) ⟨2941,rfl⟩ (by decide +kernel))
    (batchSound (a := 5895) (k := 6) (d := 0x38c00d00080002bf857b0b0816202c405800b0017002c005000c00200040c10000000000000000000000000000010c00b000800200080002df05be0b7016c02e805e00b80130034008001000200041f3) (by decide) ⟨2947,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 5907) (k := 6) (d := 0x0) (by decide) ⟨2953,rfl⟩ (by decide +kernel))
    (batchSound (a := 5919) (k := 6) (d := 0xb930008000287c5100a18141029005100a8012002c00500100020004097000000000000000000000000000000bc007000c003000800000006ca0d9c1b5036006e00dc01b0038007001000200040b5) (by decide) ⟨2959,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5931) (k := 6) (d := 0xb9900080002d8c5ad0b6816d02d805d00b80140034007000c00200040e9) (by decide) ⟨2965,rfl⟩ (by decide +kernel))
    (batchSound (a := 5943) (k := 6) (d := 0x1f000c0020008002000800200080002a3c5470a9015002a805500a80150020007000c00200041fd) (by decide) ⟨2971,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 5955) (k := 6) (d := 0x0) (by decide) ⟨2977,rfl⟩ (by decide +kernel))
    (batchSound (a := 5967) (k := 6) (d := 0x0) (by decide) ⟨2983,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 5979) (k := 6) (d := 0x12402900080002dac5b80b6416f02d805d00b8017002c005001000200040950000000000000000000000000000005c00d001400200080002e0c5c20b8017102e005b00b8016003000600100020004095) (by decide) ⟨2989,rfl⟩ (by decide +kernel))
    (batchSound (a := 5991) (k := 6) (d := 0x0) (by decide) ⟨2995,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 6003) (k := 6) (d := 0x9640050008000000066e0ce819c033806800cc01b0034007000c00200041070000000000000000000000000000003400b001c003000800000006b60d781af035c06900dc01c0038007000c002000418d) (by decide) ⟨3001,rfl⟩ (by decide +kernel))
    (batchSound (a := 6015) (k := 6) (d := 0x0) (by decide) ⟨3007,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6027) (k := 6) (d := 0x1f7000c0020008000000061b0c1418b031806300c40140038008001000200041b700000000000000000000000000000000089002c002000800028e051c0a40147029005100a400f0038007000c00200041f3) (by decide) ⟨3013,rfl⟩ (by decide +kernel))
    (batchSound (a := 6039) (k := 6) (d := 0xbcf0008000000070b0e181c1037c07300e401b003c0080010002000415100000000000000000000000000000000035004c00300080002c7c5900b1c16502cc05700b0017002c007000c0020004071) (by decide) ⟨3019,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 6051) (k := 6) (d := 0x5900440020008000000066b0ce019c033406400d401a0038007000c0020004095) (by decide) ⟨3025,rfl⟩ (by decide +kernel))
    (batchSound (a := 6063) (k := 6) (d := 0x17002c0030008002000800000006490c98193032c06300c401c0038007000c002000415b00000000000000000000000000000000151000c003000800000006da0db41b5037006d00e001c0038007001000200042cf) (by decide) ⟨3031,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6075) (k := 6) (d := 0xfd400300080002be057c0b0015e02b405900b00160028008001000200040d3) (by decide) ⟨3037,rfl⟩ (by decide +kernel))
    (batchSound (a := 6087) (k := 6) (d := 0x74007001400300080002f905f20bd017f02f406100bc0170034007000c0020004265000000000000000000000000000000002f90008002000800028b05120a38146028805300a4013002c005000c002000409d) (by decide) ⟨3043,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 6099) (k := 6) (d := 0xf400500140020008000000060a0c18182030806000ac01a003c00700100020004095) (by decide) ⟨3049,rfl⟩ (by decide +kernel))
    (batchSound (a := 6111) (k := 6) (d := 0x44005000c00300080020008000000069f0d401a6034806a00d801a0038008001000200042cf00000000000000000000000000bf000800200080020008000000074c0e9c1d203a007600ec01d003c00800100020004101) (by decide) ⟨3055,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6123) (k := 6) (d := 0x124007000c00200080002e185c10b8816e02d406200bc0190028008001000200042d700000000000000000000000000000000000099400500080002a7454f0aa015202a005600a40130038007000c0020004097) (by decide) ⟨3061,rfl⟩ (by decide +kernel))
    (batchSound (a := 6135) (k := 6) (d := 0x14c025000800000007280e4c1c8038407600ec01d003800800100020004095) (by decide) ⟨3067,rfl⟩ (by decide +kernel)))))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 6147) (k := 6) (d := 0xa4005001400300080002b245630ac815002c005900ac017002c007000c002000406d) (by decide) ⟨3073,rfl⟩ (by decide +kernel))
    (batchSound (a := 6159) (k := 6) (d := 0x4f0034003000800000007ae0f601e903e007d00f801f0040008001000200041d3) (by decide) ⟨3079,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6171) (k := 6) (d := 0x181c00200080002dd45b90b6816f02e005c00b40160038006001000200040a3) (by decide) ⟨3085,rfl⟩ (by decide +kernel))
    (batchSound (a := 6183) (k := 6) (d := 0x0) (by decide) ⟨3091,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 6195) (k := 6) (d := 0x6ec00700080002c305880b1015f02cc05600b8017002c006000c002000425900000000000000000000000000000000000102400300080002b7456f0adc15c02b805700a40160028007000c0020004115000000000000000000000000000000000001834002000800000006eb0de01ba037c07000dc01b003c00700100020004133) (by decide) ⟨3097,rfl⟩ (by decide +kernel))
    (batchSound (a := 6207) (k := 6) (d := 0x25001c003000800200080002d945b10b5816f02e005c00ac01900280070010002000405900000000000000000000000000170014003000c003000800000006930d201a5034006b00d401b002c00800100020004065) (by decide) ⟨3103,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6219) (k := 6) (d := 0x2b4003000c0020008000000070c0e1c1c1038c07100e401a003c0080010002000489f000000000000000000000000000000001370014002000800000006e40dcc1bb037806c00e401c003c0070010002000414b) (by decide) ⟨3109,rfl⟩ (by decide +kernel))
    (batchSound (a := 6231) (k := 6) (d := 0x0) (by decide) ⟨3115,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 6243) (k := 6) (d := 0x15b000c00300080002ee85e10bcc17902ec05f00c00170030006000c002000435f) (by decide) ⟨3121,rfl⟩ (by decide +kernel))
    (batchSound (a := 6255) (k := 6) (d := 0x19401f000800028245030a0c142028404d009c014002c006001000200041a5000000000000000000000000001700440020008002000800000006d00da01b4036806c00e001c0038007000c0020004119) (by decide) ⟨3127,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6267) (k := 6) (d := 0x20b000c0020008000286050d0a18141028405200a4014002c005000c00200044070000000000000000000000000000004c00b001400300080002e245c30b9017202e005a00c00140038007000c002000405900000000000000000000000000000000000187c00200080002ac055a0aa415702ac05700ac016002800500100020004101) (by decide) ⟨3133,rfl⟩ (by decide +kernel))
    (batchSound (a := 6279) (k := 6) (d := 0x70400700080002a185450a9415102a405400a80120034007000c00200040f1) (by decide) ⟨3139,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 6291) (k := 6) (d := 0x1c0050014003000c00200080002c3c58b0b1416202c805500bc016002c0060010002000406b00000000000000000000000000000000000010c02f000800030246050c04181030005d00cc019002c007001000200040f1) (by decide) ⟨3145,rfl⟩ (by decide +kernel))
    (batchSound (a := 6303) (k := 6) (d := 0x9dc005000800000007750ef41de03b807800f001f003c008001000200040c1) (by decide) ⟨3151,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6315) (k := 6) (d := 0x1b401d000800000006380c58192032006400cc0160034008001000200041f30000000000000000000000000000000000018ac0020008000000069d0d441a8035806a00d8019003c00700100020004097) (by decide) ⟨3157,rfl⟩ (by decide +kernel))
    (batchSound (a := 6327) (k := 6) (d := 0x2c003000c0020008002000800200080002cd859c0b3816802d405a00b401700240060010002000422d000000000000000000000000000001c40070008002000800000006c50d8c1b1036406d00d801c0038007000c00200041a5) (by decide) ⟨3163,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 6339) (k := 6) (d := 0x97001c0030008000295c52c0a5c148029405400a00170024007000c0020004577) (by decide) ⟨3169,rfl⟩ (by decide +kernel))
    (batchSound (a := 6351) (k := 6) (d := 0x350014003000800200080002cac5950b2016702cc05800b40170030005000c002000429500000000000000000000000000000000011004400b0008000285050b0a28143029005200a00110030005001000200040ad000000000000000000000000000006340020008002000800000006510ca4195033006600c401a0030007001000200041b7) (by decide) ⟨3175,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6363) (k := 6) (d := 0x3b000c003000c002000800029e853e0a7c14d02a005500a00160028005001000200041bb00000000000000000000000000000000000109400300080002eb85d60bac17602e805d00c0017002c00600100020004059) (by decide) ⟨3181,rfl⟩ (by decide +kernel))
    (batchSound (a := 6375) (k := 6) (d := 0x109c00300080002a7c54e0aa415402a805300a80160030005000c002000406d) (by decide) ⟨3187,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 6387) (k := 6) (d := 0xa400d000c0020008000000066a0cd019b033406700d001a0028008001000200040e30000000000000000000000000000000000018f4002000800026904d10998135026404300a80160030008001000200040a3) (by decide) ⟨3193,rfl⟩ (by decide +kernel))
    (batchSound (a := 6399) (k := 6) (d := 0x0) (by decide) ⟨3199,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6411) (k := 6) (d := 0x1ac005000c002000800030b86170c2c185030c06200bc0190034006000c0020004167) (by decide) ⟨3205,rfl⟩ (by decide +kernel))
    (batchSound (a := 6423) (k := 6) (d := 0x11001c003000c003000800000006a20d401a9034c06800dc01a00340080010002000415b) (by decide) ⟨3211,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 6435) (k := 6) (d := 0x0) (by decide) ⟨3217,rfl⟩ (by decide +kernel))
    (batchSound (a := 6447) (k := 6) (d := 0xac00500140030008000000076d0ee01dc03bc07700f001d003c00800100020004115000000000000000000000000001f0034002000800200080002b5056a0ad015b02b405700ac0150028006000c002000448b) (by decide) ⟨3223,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6459) (k := 6) (d := 0xb001c007000c002000800000006e40dc41b9037406f00dc01b0038007001000200040b5) (by decide) ⟨3229,rfl⟩ (by decide +kernel))
    (batchSound (a := 6471) (k := 6) (d := 0x14003000c003000c0020008002000800030446090c10183030006200b801a0028008001000200041b7000000000000000000000000000000003290008002000800030c061b0c38185030c05f00c401b003000700100020004095) (by decide) ⟨3235,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 6483) (k := 6) (d := 0x3b002c00500080002e585cd0b9c17202e805d00bc01200380070010002000422d) (by decide) ⟨3241,rfl⟩ (by decide +kernel))
    (batchSound (a := 6495) (k := 6) (d := 0x0) (by decide) ⟨3247,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6507) (k := 6) (d := 0x0) (by decide) ⟨3253,rfl⟩ (by decide +kernel))
    (batchSound (a := 6519) (k := 6) (d := 0x4400300080020008002000800200080002d0459f0b4416902cc05b00b4016002c006000c00200041cd0000000000000000000000000000028c00500080020008000000074c0e901d303a407600ec01d0038008001000200040c1) (by decide) ⟨3259,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 6531) (k := 6) (d := 0x0) (by decide) ⟨3265,rfl⟩ (by decide +kernel))
    (batchSound (a := 6543) (k := 6) (d := 0x34007000c0030008002000800027dc4fc09f013e027005400a80120028006001000200041cf0000000000000000000000000000000008300140050008000299c5340a6814e029c05200a40160024006000c002000436d00000000000000000000000000000000000110c0030008000327c6500ca0194031c06100d801b003400600100020004377) (by decide) ⟨3271,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6555) (k := 6) (d := 0x304011000800031f863c0c88193031806700c801a0034006001000200040a3) (by decide) ⟨3277,rfl⟩ (by decide +kernel))
    (batchSound (a := 6567) (k := 6) (d := 0x89000c0020008002000800026e44dd09bc136027404d00a00120020007000c002000410f00000000000000000000000000000124005000c0030008000288450e0a28145028804f00a00160028005000c002000406b00000000000000000000000000000000335000800200080002d545a90b5816a02d005b00b40180024007001000200042f9) (by decide) ⟨3283,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 6579) (k := 6) (d := 0xbc00700140020008000000067f0d041a1034406800cc01a0030008001000200040c5) (by decide) ⟨3289,rfl⟩ (by decide +kernel))
    (batchSound (a := 6591) (k := 6) (d := 0xce30008000000068d0d181a1034c06a00d001a00340070010002000409d) (by decide) ⟨3295,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6603) (k := 6) (d := 0x16f000c0030008000000077c0efc1df03c007800f001e0038008001000200040c1) (by decide) ⟨3301,rfl⟩ (by decide +kernel))
    (batchSound (a := 6615) (k := 6) (d := 0x113c003000800000006880d081a2034406900d001a0038007000c00200040c7) (by decide) ⟨3307,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 6627) (k := 6) (d := 0x13c007000c002000800027c04f809f013c028004a00ac012002400800100020004233) (by decide) ⟨3313,rfl⟩ (by decide +kernel))
    (batchSound (a := 6639) (k := 6) (d := 0x0) (by decide) ⟨3319,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6651) (k := 6) (d := 0x250014003000c002000800031d462e0c8818d032806600c801a0038007001000200040df000000000000000000000000000000000000000d0100080002e5c5cc0b9c16f02e805f00b80160034007000c002000443f0000000000000000000000000000000000019fc002000800000006aa0d581ab035806b00c001d003c0070010002000418d) (by decide) ⟨3325,rfl⟩ (by decide +kernel))
    (batchSound (a := 6663) (k := 6) (d := 0x8b000c0020008002000800000006d10da01af035807100e801c003c00700100020004259) (by decide) ⟨3331,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 6675) (k := 6) (d := 0xd4007000c003000800000006ff0e001c0038007000e001c0038007000c002000416f) (by decide) ⟨3337,rfl⟩ (by decide +kernel))
    (batchSound (a := 6687) (k := 6) (d := 0xdf0014003000800026784cf09a0133026004e00900130030005000c002000406b000000000000000000000004c00b00080020008002000800026b44d109b8137025c04c00a001500280050010002000415d) (by decide) ⟨3343,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6699) (k := 6) (d := 0xac00d000c002000800032306460c84192031806600c801a0030007001000200041eb000000000000000000000000000000000001174003000800020dc41b083810701f4045008400f0024005000c00200045270000000000000000000000000000010c005001400200080002bb45770aec15e02b405400b40180030005000c00200041df) (by decide) ⟨3349,rfl⟩ (by decide +kernel))
    (batchSound (a := 6711) (k := 6) (d := 0xd1f00080002d1c5a30b4816902cc055009c01d003800700100020004239) (by decide) ⟨3355,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 6723) (k := 6) (d := 0x11002c003000c0020008000246848d091812302440490080013002c005000c002000415d) (by decide) ⟨3361,rfl⟩ (by decide +kernel))
    (batchSound (a := 6735) (k := 6) (d := 0x694002000800200080002eb45d50ba817702ec05e00bc0180030005000c0020004101) (by decide) ⟨3367,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6747) (k := 6) (d := 0x0) (by decide) ⟨3373,rfl⟩ (by decide +kernel))
    (batchSound (a := 6759) (k := 6) (d := 0x5c007001c003000800029d853c0a7015002a805200b00150028006000c0020004067000000000000000000000000000d0034005000800200080002ac45590aa415902a805800ac0150030005000c002000422d) (by decide) ⟨3379,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 6771) (k := 6) (d := 0x1c4005000c0020008000304460a0c04185030806100c0019003000500100020004067000000000000000000000000000000000000000d3d0008000328464c0cac192033006500c801a0038006001000200040a7) (by decide) ⟨3385,rfl⟩ (by decide +kernel))
    (batchSound (a := 6783) (k := 6) (d := 0x46c0030008002000800034a46940d281a5034406a00d401a00300080010002000422300000000000000000000000000000000061001c005000800029f45470a8c15402a805400a40160024007000c002000420b) (by decide) ⟨3391,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6795) (k := 6) (d := 0x2cc013000800034186820d001a2032806c00d801b0034007000c00200041df) (by decide) ⟨3397,rfl⟩ (by decide +kernel))
    (batchSound (a := 6807) (k := 6) (d := 0x0) (by decide) ⟨3403,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 6819) (k := 6) (d := 0x239000c002000800032786510c9c195032806300d00180038007000c002000432b000000000000000000000000000000000000000d55000800000007330e641ca038c07600e801d0040008001000200040950000000000000000000000000000000017b000c00300080002ad455b0aa815802a405800a4016002c006001000200040bf) (by decide) ⟨3409,rfl⟩ (by decide +kernel))
    (batchSound (a := 6831) (k := 6) (d := 0x4c005000c0030008002000800035086a20d441a7034c06800e001c003800600100020004137000000000000000000000000003d001c0020008002000800025184a20940128022804f00a40140024006000c00200040bf) (by decide) ⟨3415,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6843) (k := 6) (d := 0x0) (by decide) ⟨3421,rfl⟩ (by decide +kernel))
    (batchSound (a := 6855) (k := 6) (d := 0x12402f0008000315c62b0c5418b030c06400bc01b003400600100020004295000000000000000000000000000000003590008002000800000007960f341e303d407900f00200040008001000200041bb) (by decide) ⟨3427,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 6867) (k := 6) (d := 0xe5001400300080002b185630ac415902b005500b0014002c006000c002000406500000000000000000000000000000000065004400200080002e785ce0b9817302f005c00c00170030005001000200041cd) (by decide) ⟨3433,rfl⟩ (by decide +kernel))
    (batchSound (a := 6879) (k := 6) (d := 0x25007c003000800000006fa0df01bd038407000e001a004000800100020004115) (by decide) ⟨3439,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6891) (k := 6) (d := 0xd7900080002e245c30b8c17202e005900c00160034007000c0020004107) (by decide) ⟨3445,rfl⟩ (by decide +kernel))
    (batchSound (a := 6903) (k := 6) (d := 0xacc005000800000007180e341c7038c07200dc01e003c007001000200041670000000000000000000000000000000000011fc00300080002f205e40bc817402ec06000c4014003c00700100020004065) (by decide) ⟨3451,rfl⟩ (by decide +kernel))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 6915) (k := 6) (d := 0x4c00d001c002000800027144e309c0137027c04f009c0120024007000c00200042c5) (by decide) ⟨3457,rfl⟩ (by decide +kernel))
    (batchSound (a := 6927) (k := 6) (d := 0x0) (by decide) ⟨3463,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6939) (k := 6) (d := 0x304003000c00200080002d645ab0b5c16b02d805800bc016002c0060010002000413300000000000000000000000000000000000025c017000800000007940f281e203cc07a00f401e0040008001000200040b3) (by decide) ⟨3469,rfl⟩ (by decide +kernel))
    (batchSound (a := 6951) (k := 6) (d := 0x74005000c002000800200080002e605ca0b9417402e805d00b8018002c006000c00200041cd00000000000000000000000000000000047001c007000800000006da0db81b7036006e00d001f003c0080010002000415d) (by decide) ⟨3475,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 6963) (k := 6) (d := 0x290044005000800032106410c84192032406300c801a003400500100020004233000000000000000000000000002b000c003000c0030008000324c6490c94192031406500d001a003400600100020004397) (by decide) ⟨3481,rfl⟩ (by decide +kernel))
    (batchSound (a := 6975) (k := 6) (d := 0xda300080002dac5b60b6c16d02dc05b00b00180028007000c00200040bf00000000000000000000001b4002000800200080020008000344468b0d181a3034006700d801a0038007000c00200041c9) (by decide) ⟨3487,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 6987) (k := 6) (d := 0xd400b000c0020008000295452f0a5c14c029005100a40130030007001000200040e3000000000000000000000000000000000e900140030008000326864a0c9c194031c06600d001a003400600100020004251) (by decide) ⟨3493,rfl⟩ (by decide +kernel))
    (batchSound (a := 6999) (k := 6) (d := 0x1c00500140050008002000800028e451b0a3c145029405100a80150020006000c002000411b) (by decide) ⟨3499,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 7011) (k := 6) (d := 0x1d002c00b0008000287050b0a18144028c05000a80140020007000c0020004107000000000000000000000000000000000001b64002000800032486490c90191032406300c001c0030008001000200040b3) (by decide) ⟨3505,rfl⟩ (by decide +kernel))
    (batchSound (a := 7023) (k := 6) (d := 0x124c00300080002bc45790ae816002c405600b80170024007000c0020004277) (by decide) ⟨3511,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7035) (k := 6) (d := 0x7dc007000800000007560ea41d703ac07600ec01d003c007001000200041150000000000000000000000000000005c011000c00300080002f1c5e20bd417702f806000a801a003800600100020004089) (by decide) ⟨3517,rfl⟩ (by decide +kernel))
    (batchSound (a := 7047) (k := 6) (d := 0x7001c003000c002000800200080002b105600ac815b02b4057009c017003000500100020004199) (by decide) ⟨3523,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 7059) (k := 6) (d := 0x7c013000c00200080002f005df0bc017902f405d00b0018003800600100020004059) (by decide) ⟨3529,rfl⟩ (by decide +kernel))
    (batchSound (a := 7071) (k := 6) (d := 0xdd300080002e845d00b9417302e806000bc0180028007001000200043a9) (by decide) ⟨3535,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7083) (k := 6) (d := 0x0) (by decide) ⟨3541,rfl⟩ (by decide +kernel))
    (batchSound (a := 7095) (k := 6) (d := 0x10c03500080002e905d50ba817502dc05c00b801a0034007000c00200041c9) (by decide) ⟨3547,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 7107) (k := 6) (d := 0x1bc400200080002ce859c0b3816802c405800bc0180028007000c00200040bf) (by decide) ⟨3553,rfl⟩ (by decide +kernel))
    (batchSound (a := 7119) (k := 6) (d := 0xb000c003000c0030008002000800037846f00ddc1b9038007100e001c0038007001000200040710000000000000000000000000000000000007f4007000800031886310c6c18d031c06300c40180030007001000200040b5000000000000000000000000005900140020008002000800035086a20d401aa035406900d401b0038007000c00200041cf) (by decide) ⟨3559,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7131) (k := 6) (d := 0x0) (by decide) ⟨3565,rfl⟩ (by decide +kernel))
    (batchSound (a := 7143) (k := 6) (d := 0x3400b0014005000800031a46310c7418f032006200c401a0030007001000200040b5) (by decide) ⟨3571,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 7155) (k := 6) (d := 0x12a4003000800000007220e401c7039407300e401d003800700100020004067) (by decide) ⟨3577,rfl⟩ (by decide +kernel))
    (batchSound (a := 7167) (k := 6) (d := 0x1700340030008002000800033986780cf419d033406900d4019003400700100020004133) (by decide) ⟨3583,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7179) (k := 6) (d := 0xe09000800028a05120a28146028c04f00a8012002c006000c002000410d) (by decide) ⟨3589,rfl⟩ (by decide +kernel))
    (batchSound (a := 7191) (k := 6) (d := 0x7c01d000800200080002d5c5aa0b4416e02d805c00b80170024007000c00200040df) (by decide) ⟨3595,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 7203) (k := 6) (d := 0x259000c002000800029e453a0a7814f029005700a4017002c005000c00200040df00000000000000000000000000000000067001c005000800029345290a4814b029c05300a4013002c006000c00200041250000000000000000000000000000000000012c4003000800026544cd0994133026804d008c015002400500100020004137) (by decide) ⟨3601,rfl⟩ (by decide +kernel))
    (batchSound (a := 7215) (k := 6) (d := 0x191000c00300080002f405ed0bd817b02ec05d00c40190030007000c0020004347) (by decide) ⟨3607,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7227) (k := 6) (d := 0x43000c003000c002000800032d465a0cb4197032406700c001b0038006001000200040590000000000000000000000000000000008b0034002000800028345040a1413f028804e00a8015002c005000c002000411b) (by decide) ⟨3613,rfl⟩ (by decide +kernel))
    (batchSound (a := 7239) (k := 6) (d := 0xe2700080002bd457c0b0016002b805900b0016002c00500100020004251000000000000000000000000000000000470044003000800031406290c54187031c06200c80170038006001000200040d3) (by decide) ⟨3619,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 7251) (k := 6) (d := 0x94007001c0020008000286c50f0a14143028c05200a00100034006000c00200040df) (by decide) ⟨3625,rfl⟩ (by decide +kernel))
    (batchSound (a := 7263) (k := 6) (d := 0x0) (by decide) ⟨3631,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7275) (k := 6) (d := 0x52c00b000800000007510e941d503b007500ec01e003c007001000200040c1) (by decide) ⟨3637,rfl⟩ (by decide +kernel))
    (batchSound (a := 7287) (k := 6) (d := 0x4c003000800200080020008002000800032fc65e0cc4198033006500d00180038006001000200040c5) (by decide) ⟨3643,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 7299) (k := 6) (d := 0x1d001c003000c002000800038f471c0e441c7039407300e401b003c0080010002000408300000000000000000000000000000000000046400d00080002f0c5e00bd417902f405f00b40170038007000c0020004097) (by decide) ⟨3649,rfl⟩ (by decide +kernel))
    (batchSound (a := 7311) (k := 6) (d := 0x3d001400300080020008000237046e08e011c023004600940100024005000c0020004071) (by decide) ⟨3655,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7323) (k := 6) (d := 0xbc00d000c0020008000308460f0c28185030806100c40170034006000c00200041a3000000000000000000000000000000000000b74005000800030c86180c30187031006100c0019003400500100020004241) (by decide) ⟨3661,rfl⟩ (by decide +kernel))
    (batchSound (a := 7335) (k := 6) (d := 0x0) (by decide) ⟨3667,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 7347) (k := 6) (d := 0x7001c0050014003000800034bc6980d341a6034c06a00d40180034008001000200040c1000000000000000000000000000000000a7002c0020008000000073d0e701d1039c07100ec01f003c00800100020004313) (by decide) ⟨3673,rfl⟩ (by decide +kernel))
    (batchSound (a := 7359) (k := 6) (d := 0x4cc003000800200080002d345ac0b5016602e405a00c001600340050010002000408b) (by decide) ⟨3679,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7371) (k := 6) (d := 0x0) (by decide) ⟨3685,rfl⟩ (by decide +kernel))
    (batchSound (a := 7383) (k := 6) (d := 0xb001c003000800200080020008000316862d0c58181031c06500d4018003800700100020004185) (by decide) ⟨3691,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 7395) (k := 6) (d := 0x0) (by decide) ⟨3697,rfl⟩ (by decide +kernel))
    (batchSound (a := 7407) (k := 6) (d := 0x67000c0030008002000800021a4435086410c021c04300740120028006000c00200041bb0000000000000000000000000000004c00d001400300080002e405c80b9417102e805700c4019002c007000c0020004125) (by decide) ⟨3703,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7419) (k := 6) (d := 0x0) (by decide) ⟨3709,rfl⟩ (by decide +kernel))
    (batchSound (a := 7431) (k := 6) (d := 0x3a1000800200080002fa45f50bec17e02f806000c00140034008001000200040b3) (by decide) ⟨3715,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 7443) (k := 6) (d := 0x950014005000800029085220a401480290053008c017002c007000c002000424b) (by decide) ⟨3721,rfl⟩ (by decide +kernel))
    (batchSound (a := 7455) (k := 6) (d := 0x71002c003000800032b46560cac197032806600c401b0030008001000200041eb00000000000000000000000000e90008002000800200080002a7c5510a9415302b405400b0014002c007000c0020004137) (by decide) ⟨3727,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7467) (k := 6) (d := 0x164007000c00200080002f685ec0bcc17c02ec06000c40180034007000c002000438b) (by decide) ⟨3733,rfl⟩ (by decide +kernel))
    (batchSound (a := 7479) (k := 6) (d := 0x34003000c00200080020008002000800028845110a241450284052009c0120030006000c00200040fb00000000000000000000000000000000000031401300080002c245840b0416002c805800b40150028007000c00200041f70000000000000000000000000011002c0050008002000800028485090a18143028005100980160028005000c00200043a9) (by decide) ⟨3739,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 7491) (k := 6) (d := 0x28c017000800032946530ca4195032806400cc0190034007000c002000411b) (by decide) ⟨3745,rfl⟩ (by decide +kernel))
    (batchSound (a := 7503) (k := 6) (d := 0x22c003000c0030008000300c5fe0c04181030406100b8019002c0070010002000414b) (by decide) ⟨3751,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7515) (k := 6) (d := 0xeb100080002c485880b1016302c805800b40160024007000c002000410f000000000000000000000000000000000001d5c00200080002c6058a0b0816602cc05900a40170030006001000200040b5) (by decide) ⟨3757,rfl⟩ (by decide +kernel))
    (batchSound (a := 7527) (k := 6) (d := 0x9d000c0020008002000800033b46770cf019d033c06600d40190038007000c00200041c1000000000000000000000000000000003ad00080020008000295052b0a5414a0298053009c016002800600100020004115) (by decide) ⟨3763,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 7539) (k := 6) (d := 0x94011000c002000800026184c2098812d026804c009c0100030005000c00200040610000000000000000000000000000002c007001c00700080002e645cf0b9017702d406000c4018002c007000c00200040df0000000000000000000000000000007400d0014002000800025204a30940128025c04c008c0110030005000c002000420b) (by decide) ⟨3769,rfl⟩ (by decide +kernel))
    (batchSound (a := 7551) (k := 6) (d := 0x70014003000c0030008002000800038287040e081c4038806e00e401d003c007001000200045d1000000000000000000000000000000000000000ec3000800025ec4ba0984129026404f00a00110024006001000200040ad) (by decide) ⟨3775,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7563) (k := 6) (d := 0x277000c002000800032c865a0cb0196033006600cc0180034007000c00200043fd) (by decide) ⟨3781,rfl⟩ (by decide +kernel))
    (batchSound (a := 7575) (k := 6) (d := 0x37c011000800032d065b0cb8197033006400d001a0034006000c00200040df000000000000000000000000000000003b30008002000800029a05350a6c14d028c05500ac015002400500100020004097) (by decide) ⟨3787,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 7587) (k := 6) (d := 0x5c00b001400300080002c785940b2816502c405a00b00150030006000c002000407f0000000000000000000000000000000010f001c00200080002cfc5a00b3816802cc05b00ac0170030007000c00200040e5) (by decide) ⟨3793,rfl⟩ (by decide +kernel))
    (batchSound (a := 7599) (k := 6) (d := 0xedb000800026e44dd09c4137027004e00a00100028007000c0020004281000000000000000000000000000000000b5001c003000800030186070c0c182030405f00c00180034006000c002000420b) (by decide) ⟨3799,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7611) (k := 6) (d := 0x1fc005000c00200080002eec5dc0bc017702f405d00c0018002400700100020004175) (by decide) ⟨3805,rfl⟩ (by decide +kernel))
    (batchSound (a := 7623) (k := 6) (d := 0x0) (by decide) ⟨3811,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 7635) (k := 6) (d := 0xeed000800039f47400e781d1039807200f001e003c008001000200042e700000000000000000000000000000000043004c003000800034086820d041a0033c06900cc01b003400700100020004397) (by decide) ⟨3817,rfl⟩ (by decide +kernel))
    (batchSound (a := 7647) (k := 6) (d := 0xef0008002000800200080002e005be0b7417302dc05b00b80180034006001000200040a7) (by decide) ⟨3823,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7659) (k := 6) (d := 0x47000c003000c00200080002dc85b30b7c16f02dc05c00bc0150034006000c002000406d) (by decide) ⟨3829,rfl⟩ (by decide +kernel))
    (batchSound (a := 7671) (k := 6) (d := 0x14003000800200080020008002000800200080002c145800b0816002c005800b40150028007001000200042a5000000000000000000000000000002240070008002000800033e467d0cf819f034006800cc01a0034006001000200040df) (by decide) ⟨3835,rfl⟩ (by decide +kernel)))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 7683) (k := 6) (d := 0xc0400500080001f3c3e907cc0fb01ec03e007400f0024006000c002000441b000000000000000000000000000000f4007000c00300080002b105620ac415802b005300b4014002800700100020004083) (by decide) ⟨3841,rfl⟩ (by decide +kernel))
    (batchSound (a := 7695) (k := 6) (d := 0xf0b000800021c8438087410e021c043008800e0020006000c00200040df00000000000000000000000000000000000140c00300080002f545ec0bd817b02ec05800cc0190038007000c002000406d) (by decide) ⟨3847,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7707) (k := 6) (d := 0x283000c00200080002fe05fe0bec181030406000c0016003000700100020004065) (by decide) ⟨3853,rfl⟩ (by decide +kernel))
    (batchSound (a := 7719) (k := 6) (d := 0xf170008000346c68c0d041a6034806700dc01c0034007001000200040c7000000000000000000000000000d002c003000c00300080002d1c5a30b4816702d805b00a40190024008001000200043b3) (by decide) ⟨3859,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 7731) (k := 6) (d := 0x2b0014003000c00200080002f205e40bc017b02ec06000bc017003400500100020004313) (by decide) ⟨3865,rfl⟩ (by decide +kernel))
    (batchSound (a := 7743) (k := 6) (d := 0x130044003000800200080003b0075e0ec41d703b407700ec01d00400080010002000414b) (by decide) ⟨3871,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7755) (k := 6) (d := 0x1af000c003000800033e867b0cf819f034806900cc01b0034007000c002000455700000000000000000000000000000000115001c0020008000335c6710cd019b034006600d801a0038006001000200040b5) (by decide) ⟨3877,rfl⟩ (by decide +kernel))
    (batchSound (a := 7767) (k := 6) (d := 0x0) (by decide) ⟨3883,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 7779) (k := 6) (d := 0xec00b000c0020008000322c6460c88191032406200d0018003400700100020004089) (by decide) ⟨3889,rfl⟩ (by decide +kernel))
    (batchSound (a := 7791) (k := 6) (d := 0x79c0020008002000800035386a60d4c1a9035006c00c801d0038007001000200040e5) (by decide) ⟨3895,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7803) (k := 6) (d := 0x0) (by decide) ⟨3901,rfl⟩ (by decide +kernel))
    (batchSound (a := 7815) (k := 6) (d := 0xf4700080003b187630ebc1da03b007600f001e003c007001000200040c5000000000000000000000000000000003d10008002000800031bc63a0c7018e032006200c8019002c00800100020004161) (by decide) ⟨3907,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 7827) (k := 6) (d := 0x67004c002000800037e86ff0e001bf037806e00ec01b0040008001000200041cd) (by decide) ⟨3913,rfl⟩ (by decide +kernel))
    (batchSound (a := 7839) (k := 6) (d := 0x7001c00500080020008002000800032306460c88191032806500c80180034007000c0020004133) (by decide) ⟨3919,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7851) (k := 6) (d := 0x970034002000800031e063c0c6818e032806400cc0170034007001000200040ad) (by decide) ⟨3925,rfl⟩ (by decide +kernel))
    (batchSound (a := 7863) (k := 6) (d := 0x29000c002000800200080020008000362c6c40d801b4036006e00d401c003c007001000200046110000000000000000000000000000005c013000c003000800033406640cd819a033806700c801a0034007000c00200042f9) (by decide) ⟨3931,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 7875) (k := 6) (d := 0x8cc0070008000383c7080e0c1c2037406f00e401f003c008001000200040c1000000000000000000000000000000000650034003000800030c861b0c30185031405e00cc01a00300060010002000442d000000000000000000000000000000000b3002c0020008000349c6930d2c1a5034806a00cc01a0034008001000200040e9) (by decide) ⟨3937,rfl⟩ (by decide +kernel))
    (batchSound (a := 7887) (k := 6) (d := 0x0) (by decide) ⟨3943,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7899) (k := 6) (d := 0x10c03b000800031006160c4c18d031006100d00190034007000c00200041e70000000000000000000000000000013c005001400200080002b9c5730ad815a02b805600c0018002400700100020004133) (by decide) ⟨3949,rfl⟩ (by decide +kernel))
    (batchSound (a := 7911) (k := 6) (d := 0x1ac025000800026384c80988132026c04c00980150028005000c0020004119) (by decide) ⟨3955,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 7923) (k := 6) (d := 0x295000c002000800038887120e241c3037c06f00f001e003c007001000200042d70000000000000000000000000000000000014a400300080002a7854e0a9c15302a805500b00110034007000c002000424b) (by decide) ⟨3961,rfl⟩ (by decide +kernel))
    (batchSound (a := 7935) (k := 6) (d := 0x7c0020008002000800200080020008000385470b0e081c5038c06f00e801a0040008001000200041e7) (by decide) ⟨3967,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7947) (k := 6) (d := 0xd4005001400300080003c6078d0f081e403d007500fc020004000800100020004463000000000000000000000000000000000001f0c002000800034346870cf41a4034806500dc01c0038007000c00200041a3) (by decide) ⟨3973,rfl⟩ (by decide +kernel))
    (batchSound (a := 7959) (k := 6) (d := 0x14bc00300080002cbc5980b30165029c06000c001700280070010002000417b) (by decide) ⟨3979,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 7971) (k := 6) (d := 0x0) (by decide) ⟨3985,rfl⟩ (by decide +kernel))
    (batchSound (a := 7983) (k := 6) (d := 0x94003000c0030008002000800035846af0d681ab035c06800d401d003c007001000200041e7) (by decide) ⟨3991,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 7995) (k := 6) (d := 0x0) (by decide) ⟨3997,rfl⟩ (by decide +kernel))
    (batchSound (a := 8007) (k := 6) (d := 0xa7000c0020008002000800030a86150c28185030406400c80180030007000c002000414b00000000000000000000000000000164005000c003000800037e06ff0e001bd038006f00e001c00400080010002000413d000000000000000000000000000d002c0070008002000800030906110c20186030c06200c0018003400500100020004115) (by decide) ⟨4003,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 8019) (k := 6) (d := 0x0) (by decide) ⟨4009,rfl⟩ (by decide +kernel))
    (batchSound (a := 8031) (k := 6) (d := 0xfb300080002cf85a00b3416a02d405900b001400340070010002000410f) (by decide) ⟨4015,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8043) (k := 6) (d := 0xf400b000c00200080002d985b60b6416d02c405f00c0018002400700100020004199) (by decide) ⟨4021,rfl⟩ (by decide +kernel))
    (batchSound (a := 8055) (k := 6) (d := 0x4f0044003000800031486280c5418b031406300c00190034006000c0020004133) (by decide) ⟨4027,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 8067) (k := 6) (d := 0x1f840020008000234c46a08d4117023804400900110024006001000200040ad) (by decide) ⟨4033,rfl⟩ (by decide +kernel))
    (batchSound (a := 8079) (k := 6) (d := 0x544003000800200080002cdc59c0b2816902d405a00b4015002c007000c00200043e50000000000000000000000000000000000004dc00d0008000364c6c80dac1b7037006d00d401c003c0070010002000409d0000000000000000000000000065001400200080020008000276c4ed09dc13e027805000980120028007000c0020004137) (by decide) ⟨4039,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8091) (k := 6) (d := 0x50014003000c003000c00200080002498495091c12602500490080014002c005000c002000407100000000000000000000000000000044011001c002000800030386060c1018202fc05f00c401a003000700100020004139) (by decide) ⟨4045,rfl⟩ (by decide +kernel))
    (batchSound (a := 8103) (k := 6) (d := 0xcac0050008000324864d0c98194032406400cc0170038007001000200040e9) (by decide) ⟨4051,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 8115) (k := 6) (d := 0x20c01f0008000319462f0c5c183033006700c4018004000800100020004119000000000000000000000000000000000001fb400200080002f685ee0be017a02f805e00c40180030005001000200040b5) (by decide) ⟨4057,rfl⟩ (by decide +kernel))
    (batchSound (a := 8127) (k := 6) (d := 0x0) (by decide) ⟨4063,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8139) (k := 6) (d := 0xfe90008000288450e0a24144028405000a8013002c005001000200040b5) (by decide) ⟨4069,rfl⟩ (by decide +kernel))
    (batchSound (a := 8151) (k := 6) (d := 0x11001400300080020008002000800032f065a0cbc199032006600d801900380070010002000415d) (by decide) ⟨4075,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 8163) (k := 6) (d := 0x2b004c005000800029a85320a6c14c02a005300a4015002c0050010002000417f00000000000000000000000000000000000154400300080002c5858f0b1016302d005900b4017002c005000c00200043c7) (by decide) ⟨4081,rfl⟩ (by decide +kernel))
    (batchSound (a := 8175) (k := 6) (d := 0x2f007400300080002b7856d0ad416102bc05800b00170024007000c00200043df) (by decide) ⟨4087,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8187) (k := 6) (d := 0xd001c005000c0030008000249c4930920125024c04800980130020005000c0020004259) (by decide) ⟨4093,rfl⟩ (by decide +kernel))
    (batchSound (a := 8199) (k := 6) (d := 0x13000c003000c0020008002000800036046c10d841ad036806d00d801c00340070010002000410d) (by decide) ⟨4099,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 8211) (k := 6) (d := 0x224005000c00200080002c3c58a0b1416202c405600a80170038007000c002000410100000000000000000000000000000000000092c007000800026684d009a8132026804e00a00130020006000c00200040c1) (by decide) ⟨4105,rfl⟩ (by decide +kernel))
    (batchSound (a := 8223) (k := 6) (d := 0x1c007001c0030008002000800025404a3095c12b025804800980120028006000c002000415b000000000000000000000000000000000000cdc00500080002ccc59a0b3016302d405b00b40120030008001000200040e3) (by decide) ⟨4111,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8235) (k := 6) (d := 0x4f400d00080002b2c5660ac815602bc05800a80170024006001000200042e7000000000000000000000000000000000470074002000800039007200e401c8039007100e001e0038008001000200040c7) (by decide) ⟨4117,rfl⟩ (by decide +kernel))
    (batchSound (a := 8247) (k := 6) (d := 0x0) (by decide) ⟨4123,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 8259) (k := 6) (d := 0xd400d000c00200080002c505870b1c15e02c805b00a001800380060010002000407f0000000000000000000000044003000c003000c00300080002fc05f70bec17e030006000c0018002800600100020004139) (by decide) ⟨4129,rfl⟩ (by decide +kernel))
    (batchSound (a := 8271) (k := 6) (d := 0x2f002c0020008002000800031106220c44188030806300c80180034006001000200041df) (by decide) ⟨4135,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8283) (k := 6) (d := 0x2b3000c002000800029e053c0a7814f029c05400a80140020007000c00200042a1000000000000000000000000000000000000cf40050008000323c6490c8c191032806500cc018002c008001000200041390000000000000000000000000000000000015940030008000317462f0c5c18c031806300c40190034006000c002000415d) (by decide) ⟨4141,rfl⟩ (by decide +kernel))
    (batchSound (a := 8295) (k := 6) (d := 0xf4011000800200080002e245c30b8017402e805b00bc0160034007001000200040a3) (by decide) ⟨4147,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 8307) (k := 6) (d := 0x2c007000c003000c00200080002a905520aa415302a405600a40170024006001000200041d30000000000000000000000000000000011500140030008000295852a0a6014b02a005400940170030005000c00200040df) (by decide) ⟨4153,rfl⟩ (by decide +kernel))
    (batchSound (a := 8319) (k := 6) (d := 0x56c00300080020008000395872a0e581ca039807200e401d003c007001000200043fd) (by decide) ⟨4159,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8331) (k := 6) (d := 0x0) (by decide) ⟨4165,rfl⟩ (by decide +kernel))
    (batchSound (a := 8343) (k := 6) (d := 0x1d000c00300080020008002000800030686100c20182030c06100c0019002c006001000200042e7) (by decide) ⟨4171,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 8355) (k := 6) (d := 0x1c402500080002dac5b40b5c16b02ec05d00ac019003400500100020004449) (by decide) ⟨4177,rfl⟩ (by decide +kernel))
    (batchSound (a := 8367) (k := 6) (d := 0x574003000800200080002c445890b0016302c805900b40150024008001000200040e50000000000000000000000000000082c002000800200080002d2c5a70b4c16602dc05b00b80140034006000c0020004167) (by decide) ⟨4183,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8379) (k := 6) (d := 0x3a4003000c00200080003d607ae0f581eb03d807900fc01f00400080010002000418d00000000000000000000000000000000000095c007000800029e453a0a84150029805100b00160030005000c0020004125) (by decide) ⟨4189,rfl⟩ (by decide +kernel))
    (batchSound (a := 8391) (k := 6) (d := 0x0) (by decide) ⟨4195,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 8403) (k := 6) (d := 0x0) (by decide) ⟨4201,rfl⟩ (by decide +kernel))
    (batchSound (a := 8415) (k := 6) (d := 0x10730008000334866a0cd019c033806700cc01a002c007001000200042230000000000000000000000000000000003d005c00300080002b045600ac415802ac05700a8013002c007001000200040ef) (by decide) ⟨4207,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8427) (k := 6) (d := 0x1190014003000800031e46420c90191032006400cc01a003000600100020004065000000000000000000000000000000ac007001c00200080002cb45960b2c15d02dc05c00b40180028007000c0020004665) (by decide) ⟨4213,rfl⟩ (by decide +kernel))
    (batchSound (a := 8439) (k := 6) (d := 0x19c02900080002ef45df0bc017502f405e00b40190030006001000200040bf0000000000000000000000000000010c007000c003000800033206650cc4195034006800c401b0034007001000200041a3) (by decide) ⟨4219,rfl⟩ (by decide +kernel))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 8451) (k := 6) (d := 0x2f0014003000c0020008000335c66d0cd419b033c06700d0016003c007001000200042d7) (by decide) ⟨4225,rfl⟩ (by decide +kernel))
    (batchSound (a := 8463) (k := 6) (d := 0x530044003000800035286a50d501a9035406b00d001b003800600100020004503) (by decide) ⟨4231,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8475) (k := 6) (d := 0x0) (by decide) ⟨4237,rfl⟩ (by decide +kernel))
    (batchSound (a := 8487) (k := 6) (d := 0x0) (by decide) ⟨4243,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 8499) (k := 6) (d := 0x1100140050014002000800027104e109c4134027c04e0088016003000500100020004301) (by decide) ⟨4249,rfl⟩ (by decide +kernel))
    (batchSound (a := 8511) (k := 6) (d := 0x4700140030008002000800032006410c84190032006300cc0190030007000c00200041cf000000000000000000013001c00200080020008002000800028345080a1813f028c05200a40100030005001000200040b5) (by decide) ⟨4255,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8523) (k := 6) (d := 0x74007001c003000800026cc4d809b8135026c04f00980130028005000c0020004107) (by decide) ⟨4261,rfl⟩ (by decide +kernel))
    (batchSound (a := 8535) (k := 6) (d := 0x10af000800034246840d0c1a2033c06900d40190038006001000200041eb00000000000000000000000000000000000163c003000800032886500ca8191033006100d4019003c0070010002000410d0000000000000000000000000000018400b0008002000800033f067d0cfc19f033806800d401b0034007000c002000418d) (by decide) ⟨4267,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 8547) (k := 6) (d := 0x0) (by decide) ⟨4273,rfl⟩ (by decide +kernel))
    (batchSound (a := 8559) (k := 6) (d := 0x164c003000800030186010c0817e02ec06400c401b0034007000c00200040d3) (by decide) ⟨4279,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8571) (k := 6) (d := 0xd002c005000c002000800026404c90990128027804d009c0150024006000c00200041f300000000000000000000000000000000000217c00200080002c6c58c0b1816402c805700b40110038008001000200040d3) (by decide) ⟨4285,rfl⟩ (by decide +kernel))
    (batchSound (a := 8583) (k := 6) (d := 0x0) (by decide) ⟨4291,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 8595) (k := 6) (d := 0x16640030008000315862b0c5c18c031405f00d001a002c008001000200040fb00000000000000000000000000000000133001c00200080003a5c74d0e981d203a407600ec01d003c007001000200040c1) (by decide) ⟨4297,rfl⟩ (by decide +kernel))
    (batchSound (a := 8607) (k := 6) (d := 0x10d00080020008002000800039a47390e7c1d0039007200f001f003c00800100020004125) (by decide) ⟨4303,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8619) (k := 6) (d := 0x2cf000c00200080002e845d00ba017502e405e00bc017002c006000c002000406500000000000000000000000000000000000038c0130008000317c6310c6018b031406400c40180038007000c00200040e3000000000000000000000000000000001df000c00300080002a3c5470a9015202a404e00b40140034005001000200042f9) (by decide) ⟨4309,rfl⟩ (by decide +kernel))
    (batchSound (a := 8631) (k := 6) (d := 0x5000c003000c0020008002000800200080002e905d20bb017702e805e00b80150030008001000200040e3) (by decide) ⟨4315,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 8643) (k := 6) (d := 0x83002c0030008000369c6d10dac1b3036406f00e001c0038007000c00200041c1) (by decide) ⟨4321,rfl⟩ (by decide +kernel))
    (batchSound (a := 8655) (k := 6) (d := 0x11c03d000800029c45390a7814f029c05400a8010003400500100020004119) (by decide) ⟨4327,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8667) (k := 6) (d := 0x3c4003000c0020008000377c6ef0de01ba037007100d401e003c007001000200042e3000000000000000000000000000000000c5002c00200080003a4074a0e901d203a007100f001f0040008001000200042d7) (by decide) ⟨4333,rfl⟩ (by decide +kernel))
    (batchSound (a := 8679) (k := 6) (d := 0xb5000c002000800200080002dfc5c00b8017102c405e00bc01900340050010002000407f000000000000000000000000001f001c005000800200080003b9076f0ee81da03bc07900f001d0040008001000200041cd) (by decide) ⟨4339,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 8691) (k := 6) (d := 0x10fd000800030e861a0c40182030c06500cc0180034007000c00200042a50000000000000000000000000000000003500a400200080002ed45d90bb417802e805c00c4018003800600100020004002) (by decide) ⟨4345,rfl⟩ (by decide +kernel))
    (batchSound (a := 8703) (k := 6) (d := 0x2c00b000c00300080020008000240048108f0121024404a00840100030006000c002000425f0000000000000000000000000000000000016ac003000800032a86550c98193032806900d001a0034007000c002000408b) (by decide) ⟨4351,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8715) (k := 6) (d := 0x16b4003000800027084e009c8137027404f009c010002c006000c0020004355) (by decide) ⟨4357,rfl⟩ (by decide +kernel))
    (batchSound (a := 8727) (k := 6) (d := 0xd001c0030008002000800200080002eb45d80ba817702e405800c801a00300060010002000455d00000000000000000000000000000184005000c003000800030006010bf4181030405e00c80160038007000c0020004259) (by decide) ⟨4363,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 8739) (k := 6) (d := 0x1115000800038c87250e501ca039407300dc01e003c007001000200040ad0000000000000000000000000000005c0130014002000800030f86200c40188030c06400c40190034006000c00200040b5) (by decide) ⟨4369,rfl⟩ (by decide +kernel))
    (batchSound (a := 8751) (k := 6) (d := 0x490014003000800200080002b9c5740ae815e02bc05600ac01100340080010002000406d0000000000000000000000000000088c002000800200080002fe85fd0be4182030405f00b8019002c00800100020004175) (by decide) ⟨4375,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8763) (k := 6) (d := 0x0) (by decide) ⟨4381,rfl⟩ (by decide +kernel))
    (batchSound (a := 8775) (k := 6) (d := 0x112700080002ccc59a0b3016702cc05800b40170030005000c00200040a70000000000000000000000000000004c00b001c00300080002a685550aa815302ac05600ac012003400500100020004107) (by decide) ⟨4387,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 8787) (k := 6) (d := 0x0) (by decide) ⟨4393,rfl⟩ (by decide +kernel))
    (batchSound (a := 8799) (k := 6) (d := 0x25004400700080003ec07d60fb01f603f007c01000200040008001000200040c50000000000000000000000000000028c003000c00300080002bec57d0af816002bc05400b4018002c006000c0020004119) (by decide) ⟨4399,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8811) (k := 6) (d := 0x1c0070014003000c002000800032986530ca4192033006500cc0190030008001000200044b100000000000000000000000000000000000000113900080002aa05590aac15602b005600a80160028005000c00200041eb) (by decide) ⟨4405,rfl⟩ (by decide +kernel))
    (batchSound (a := 8823) (k := 6) (d := 0xdcc0050008000347468f0d1419f034406d00d801b0034007001000200043fd) (by decide) ⟨4411,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 8835) (k := 6) (d := 0x1eb000c003000800039f87420e841d0039807200e802000400080010002000410f0000000000000000000000000000000002f00bc002000800036686ce0d981b1036c06c00e401b003800800100020004133) (by decide) ⟨4417,rfl⟩ (by decide +kernel))
    (batchSound (a := 8847) (k := 6) (d := 0x4f001c002000800200080002cec59e0b2816b02d005a00b0018002c007000c00200040f1) (by decide) ⟨4423,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8859) (k := 6) (d := 0x1f003400b000800032286440c88192032006400c401900300080010002000411b000000000000000000000000000000000d3001c00300080002bd05790aec15f02b805a00b4014003000500100020004151000000000000000000000000000000001bb0014002000800034c469b0d381a7034406a00d401b0038007000c00200040e3) (by decide) ⟨4429,rfl⟩ (by decide +kernel))
    (batchSound (a := 8871) (k := 6) (d := 0x0) (by decide) ⟨4435,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 8883) (k := 6) (d := 0x130034003000c00200080002cdc59b0b3416702d004f00bc01b0038007000c002000415b00000000000000000000000000000000000172400300080003a307460e8c1d2039c07600ec01c003c008001000200041a3) (by decide) ⟨4441,rfl⟩ (by decide +kernel))
    (batchSound (a := 8895) (k := 6) (d := 0x0) (by decide) ⟨4447,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8907) (k := 6) (d := 0x0) (by decide) ⟨4453,rfl⟩ (by decide +kernel))
    (batchSound (a := 8919) (k := 6) (d := 0x1f000c0030008002000800200080002fac5f50be4175031006100bc01a0034006000c002000423b00000000000000000000000000000000000173c00300080002cec59d0b3016802d405700b8018002c0050010002000409d) (by decide) ⟨4459,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 8931) (k := 6) (d := 0x254005000c00200080002c485890b0016502c805900b4015002c006000c00200041b10000000000000000000000000000007400b001c002000800035686b00d601aa035006c00d8019003c008001000200040e3) (by decide) ⟨4465,rfl⟩ (by decide +kernel))
    (batchSound (a := 8943) (k := 6) (d := 0xb300140050008000289450e0a30146028405000a40160024006000c0020004137) (by decide) ⟨4471,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 8955) (k := 6) (d := 0x1181000800036406c50d981b3036406c00dc01a0034008001000200040a7) (by decide) ⟨4477,rfl⟩ (by decide +kernel))
    (batchSound (a := 8967) (k := 6) (d := 0x5c00d00140030008000325c64a0c98192031c06700c80190038007000c0020004065000000000000000000000000000000ec0130008002000800029345270a4814a029404f00a8014002c007000c00200040e5) (by decide) ⟨4483,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 8979) (k := 6) (d := 0x0) (by decide) ⟨4489,rfl⟩ (by decide +kernel))
    (batchSound (a := 8991) (k := 6) (d := 0x50014005000c00300080020008000309060d0c20187030806300c40190030006000c00200040e300000000000000000000000000000000000066400b00080002fdc5fe0bfc17d030006100c40160030007001000200041fd) (by decide) ⟨4495,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9003) (k := 6) (d := 0x2ef000c002000800029085200a50146029805300a40160020007000c00200041b10000000000000000000000000000000003500440050008000306860a0c24184030806100c40170034005001000200041510000000000000000000000000000000004f004c003000800029bc53b0a6414d02ac055009401900300050010002000406d) (by decide) ⟨4501,rfl⟩ (by decide +kernel))
    (batchSound (a := 9015) (k := 6) (d := 0x0) (by decide) ⟨4507,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 9027) (k := 6) (d := 0x3d0094002000800035986ae0d681ae036006c00d801a0038007000c00200040e5) (by decide) ⟨4513,rfl⟩ (by decide +kernel))
    (batchSound (a := 9039) (k := 6) (d := 0x1d0034003000800200090f521e443d0874110021c04400780130020007000c002000444900000000000000000000000000000000089002c0030008000325064c0c9c191031406300dc01b00380060010002000410f00000000000000000000000000710014002000800200080002da45b50b6c16c02e005b00b80160030006000c00200041f7) (by decide) ⟨4519,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9051) (k := 6) (d := 0xa1c00700080002e2c5c80b9017102e005b00c00160028008001000200040fb) (by decide) ⟨4525,rfl⟩ (by decide +kernel))
    (batchSound (a := 9063) (k := 6) (d := 0x179c0030008000309860f0c30185030c06200c401900240080010002000426b) (by decide) ⟨4531,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 9075) (k := 6) (d := 0x0) (by decide) ⟨4537,rfl⟩ (by decide +kernel))
    (batchSound (a := 9087) (k := 6) (d := 0x194005000c0030008000337466d0ce019b033c06400d40190038007001000200040df) (by decide) ⟨4543,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9099) (k := 6) (d := 0x17002c003000c002000914c228c45508a8115022404600840110024005000c002000408b00000000000000000000000000000000029009400300080002fe46000c0018002fc06000c40170034006000c0020004167) (by decide) ⟨4549,rfl⟩ (by decide +kernel))
    (batchSound (a := 9111) (k := 6) (d := 0x0) (by decide) ⟨4555,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 9123) (k := 6) (d := 0x2f9000c002000800038bc7170e2c1c6039007200e001d0034008001000200041d3000000000000000000000000000d0034003000c00300080002c2c5860b0c16002b805400c00180030007000c002000426b) (by decide) ⟨4561,rfl⟩ (by decide +kernel))
    (batchSound (a := 9135) (k := 6) (d := 0x8ec002000800200080002e2c5c50b9017302d805e00b8019002c006001000200040b3) (by decide) ⟨4567,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9147) (k := 6) (d := 0x1b4007000c00200080002f8c5f00bdc17e02fc06000b801700340060010002000416f000000000000000000000000000000f4005001400300080002fc45f70be0181030406000a401b0038007001000200041a3) (by decide) ⟨4573,rfl⟩ (by decide +kernel))
    (batchSound (a := 9159) (k := 6) (d := 0x3940050008002000800032cc65a0cac198033406500c801a00380060010002000420b) (by decide) ⟨4579,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 9171) (k := 6) (d := 0x44005000c003000c00200080002b545690ae415d02b405700ac0150030006000c00200041910000000000000000000000000000000000023d400200080002ec85d80bb017602f005d00b40170034006001000200041bb) (by decide) ⟨4585,rfl⟩ (by decide +kernel))
    (batchSound (a := 9183) (k := 6) (d := 0x17ec003000800037bc6f90de41b9038807300e401b003c0080010002000423b) (by decide) ⟨4591,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9195) (k := 6) (d := 0x1ac02b0008000362c6c40d8c1b0036406d00d801a003c0070010002000417b00000000000000000000000000000124007000c003000800039a87350e6c1c903a407200f001d003c008001000200040e5) (by decide) ⟨4597,rfl⟩ (by decide +kernel))
    (batchSound (a := 9207) (k := 6) (d := 0x47f0008002000800033dc6830d0819f034006900d401900340070010002000423b) (by decide) ⟨4603,rfl⟩ (by decide +kernel))))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 9219) (k := 6) (d := 0xa4c007000904520844110824104020804100680120028006000c00200040c5000000000000000000000000000000001cd001400200080003a107400e881d103a007000f401d004000800100020004151) (by decide) ⟨4609,rfl⟩ (by decide +kernel))
    (batchSound (a := 9231) (k := 6) (d := 0x2c0070014003000800200080002d985b30b6416b02dc05c00a00170034008001000200044a300000000000000000000000000000000000025401f0008000343c6850d081a1034006b00d801900340080010002000414b) (by decide) ⟨4615,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9243) (k := 6) (d := 0x0) (by decide) ⟨4621,rfl⟩ (by decide +kernel))
    (batchSound (a := 9255) (k := 6) (d := 0x16400d0008002000800035306aa0d481ac034806d00d801b0038007000c0020004287) (by decide) ⟨4627,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 9267) (k := 6) (d := 0x305000c002000800029e853e0a80150029c05200ac014002c006001000200041b1) (by decide) ⟨4633,rfl⟩ (by decide +kernel))
    (batchSound (a := 9279) (k := 6) (d := 0x4400d001c00300080002d285a50b4816502d805c00b80170024006001000200040e500000000000000000001d00140020008002000800200080002a285490a94153029405600ac0150028007000c00200040bf) (by decide) ⟨4639,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9291) (k := 6) (d := 0x65005c00200080002efc5e10bc017802f005d00bc0180028007001000200041fd) (by decide) ⟨4645,rfl⟩ (by decide +kernel))
    (batchSound (a := 9303) (k := 6) (d := 0x4c007001c005000800030b46150c30186030c06100ac01700400080010002000415b) (by decide) ⟨4651,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 9315) (k := 6) (d := 0x13c03b0008000387070c0e241bd039c07400e801d00340080010002000417b0000000000000000000000000000000000018440030008000295c52b0a4814802a005400ac0150020007000c0020004089) (by decide) ⟨4657,rfl⟩ (by decide +kernel))
    (batchSound (a := 9327) (k := 6) (d := 0x6140030008002000800025e04bd095c132025404c00a40120028006001000200040e5) (by decide) ⟨4663,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9339) (k := 6) (d := 0xa4013000c0020008000316462e0c5c188031c06200cc0190034006000c0020004151000000000000000000000000000002b4003000c00300080002c285840b0c16002c405400bc017002c006000c00200040ef000000000000000000000000000000001d30014002000800028845120a20145028c05100980140024007001000200040b5) (by decide) ⟨4669,rfl⟩ (by decide +kernel))
    (batchSound (a := 9351) (k := 6) (d := 0x0) (by decide) ⟨4675,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 9363) (k := 6) (d := 0xea40050008000396872c0e581ca03a007400e801c00380080010002000415d) (by decide) ⟨4681,rfl⟩ (by decide +kernel))
    (batchSound (a := 9375) (k := 6) (d := 0x1250008002000800200080002af855e0ab815902b405700a8017002800500100020004293) (by decide) ⟨4687,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9387) (k := 6) (d := 0x74003000c003000c002000800037686ee0dd81bc037406c00e401d00380070010002000409500000000000000000000000000000000139001400300080002ec05d80bb017402e805a00c801a0034005001000200043fb) (by decide) ⟨4693,rfl⟩ (by decide +kernel))
    (batchSound (a := 9399) (k := 6) (d := 0x187c003000800031f463f0c84190030c06600cc01a003000700100020004071) (by decide) ⟨4699,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 9411) (k := 6) (d := 0x274005000c002000800026ec4dd09b8135026805000900130034006000c00200040670000000000000000000000000000000000004540110008000290c5260a4814a029405100a00160024005001000200040e5000000000000000000000000000000000b50034002000800030e061e0c3c187030c06200bc01a003000600100020004151) (by decide) ⟨4705,rfl⟩ (by decide +kernel))
    (batchSound (a := 9423) (k := 6) (d := 0x83000c0030008002000800032c865c0cbc196033006500c401b0038007000c00200042dd00000000000000000000000000000000029005c005000800025b84b80970126027004e009c010002800500100020004139) (by decide) ⟨4711,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9435) (k := 6) (d := 0x3400b002c00300080002f8c5f10bd417c030006000a801b0038007000c00200043d700000000000000000000000000000000151001c00200080003b187670ecc1d903a807300f8020004000800100020004002) (by decide) ⟨4717,rfl⟩ (by decide +kernel))
    (batchSound (a := 9447) (k := 6) (d := 0x0) (by decide) ⟨4723,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 9459) (k := 6) (d := 0x127d000800029c45390a7014b02a405100b00150028005001000200040c100000000000000000000000000000000053004c00300080002d1459b0b5016702dc05a00bc0170030005000c002000406b000000000000000000000000000000ac00b001400200080003bd877a0efc1df03c007800e801f003c008001000200040e3) (by decide) ⟨4729,rfl⟩ (by decide +kernel))
    (batchSound (a := 9471) (k := 6) (d := 0xa94007000800030186060c0c18202f805f00c401500400080010002000438f00000000000000009400200080020008002000800200080002e785cf0ba017402e805600c40190034006000c00200040fb) (by decide) ⟨4735,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9483) (k := 6) (d := 0x49003400500080002e045c00b8016c02e405e00a40190038007000c0020004373) (by decide) ⟨4741,rfl⟩ (by decide +kernel))
    (batchSound (a := 9495) (k := 6) (d := 0x4a300080020008000308c6110c28185030805f00c8019003000500100020004265) (by decide) ⟨4747,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 9507) (k := 6) (d := 0x13d00140030008000284450f0a1c143028c04e00a40150028006001000200042b3) (by decide) ⟨4753,rfl⟩ (by decide +kernel))
    (batchSound (a := 9519) (k := 6) (d := 0x440070014002000800200080002ce45a10b4816902cc05900b80130038007000c00200040b3) (by decide) ⟨4759,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9531) (k := 6) (d := 0x3ec0130008f771ef03de07bc0f201f403f007800f0020005000c00200041d300000000000000000000000000000000000253c002000800036846d00d941b5036c06e00dc01b0034007001000200040c1) (by decide) ⟨4765,rfl⟩ (by decide +kernel))
    (batchSound (a := 9543) (k := 6) (d := 0xbf001400500080002e1c5c10b8c17002e005e00a401a0030007001000200040bf0000000000000000000000000000000002b009400300080002a085410a7c15202a005400a80140028007000c0020004125) (by decide) ⟨4771,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 9555) (k := 6) (d := 0x0) (by decide) ⟨4777,rfl⟩ (by decide +kernel))
    (batchSound (a := 9567) (k := 6) (d := 0x0) (by decide) ⟨4783,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9579) (k := 6) (d := 0x12b9000800033286620cd019a033406600c801a0034006001000200040c5) (by decide) ⟨4789,rfl⟩ (by decide +kernel))
    (batchSound (a := 9591) (k := 6) (d := 0x5001400300080020008002000800200080002b005600ac015802b005400b0012003000600100020004551) (by decide) ⟨4795,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 9603) (k := 6) (d := 0x59000c003000c002000800032046400c8c194032c06300cc01a003000700100020004371) (by decide) ⟨4801,rfl⟩ (by decide +kernel))
    (batchSound (a := 9615) (k := 6) (d := 0x46c01100080002ff86010bf818102fc05d00cc018002c008001000200040c5000000000000000000000000000000000e5001c003000800035346ac0d541ab035806b00d401a0038006001000200041c1) (by decide) ⟨4807,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9627) (k := 6) (d := 0x1ac005000c0030008000287c5110a20144029005200a00140028005000c00200040a30000000000000000000000000000000005300740020008000328c6500ca0195032406500bc01c0038007001000200041a5) (by decide) ⟨4813,rfl⟩ (by decide +kernel))
    (batchSound (a := 9639) (k := 6) (d := 0x10c003000c002000800200080002adc55c0ab815402b405000b0017002c0070010002000406d00000000000000000000000000000000000191c00300080002f4c5ea0bc817c02e006000b801a0038007000c00200041b7) (by decide) ⟨4819,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 9651) (k := 6) (d := 0x17001c005000c002000800036fc6de0dd01b9037806f00dc01c00300080010002000421d) (by decide) ⟨4825,rfl⟩ (by decide +kernel))
    (batchSound (a := 9663) (k := 6) (d := 0x0) (by decide) ⟨4831,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9675) (k := 6) (d := 0x1934003000800030e46230c38188031806300c401600380080010002000421d0000000000000000000000000000000003b00a400200080002cdc59d0b3416802d005a00a40180030006000c00200043b9) (by decide) ⟨4837,rfl⟩ (by decide +kernel))
    (batchSound (a := 9687) (k := 6) (d := 0x19400300080020008002000923c248048a0928120025804a00940110020007000c0020004097000000000000000000000000000002b4007000800200080002a185430a7015302a40550098018002800600100020004313) (by decide) ⟨4843,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 9699) (k := 6) (d := 0x0) (by decide) ⟨4849,rfl⟩ (by decide +kernel))
    (batchSound (a := 9711) (k := 6) (d := 0x14003000c003000c003000800200080002c185890b0c15f02cc05a00b4013002c007001000200041670000000000000000000000000000000000001c402b0008000327864b0ca4191032c06700c401b00340060010002000413d) (by decide) ⟨4855,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9723) (k := 6) (d := 0x32b000c002000800033f867d0cfc1a1033c06900d001a0034006001000200040e3) (by decide) ⟨4861,rfl⟩ (by decide +kernel))
    (batchSound (a := 9735) (k := 6) (d := 0x1307000800026f44db09c01340278050009001400300060010002000418d0000000000000000000000000000000021d000c0030008000315c62c0c5018c031006300c40180034008001000200040f1) (by decide) ⟨4867,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 9747) (k := 6) (d := 0x261400200080002e505cc0b9817302e805e00b40160034006001000200041a5) (by decide) ⟨4873,rfl⟩ (by decide +kernel))
    (batchSound (a := 9759) (k := 6) (d := 0x25002c00300080020008000371c6e00dd41bb037806f00d801a00400080010002000406700000000000000000000000000000000000040401300080002cbc5970b2816702cc05400b40190034006000c00200042f9) (by decide) ⟨4879,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9771) (k := 6) (d := 0x28c005000c00200080002fcc5fb0bdc17f030406200ac01a0038007001000200041eb) (by decide) ⟨4885,rfl⟩ (by decide +kernel))
    (batchSound (a := 9783) (k := 6) (d := 0x59002c00500080002cd859e0b3c16702bc05b00bc0150028008001000200041cf000000000000000000000000000000000e9001c00300080002f945f30be417c02f805e00c4014003400800100020004373) (by decide) ⟨4891,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 9795) (k := 6) (d := 0x1d003400d000800031506280c5818a031806000cc015003800800100020004199) (by decide) ⟨4897,rfl⟩ (by decide +kernel))
    (batchSound (a := 9807) (k := 6) (d := 0x6640030008002000800026e44db09bc139028004d0098014002c0060010002000416f000000000000000000000000000001b4005000c00300080003d3c7a80f581e703dc07c00f801f004000800100020004287) (by decide) ⟨4903,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9819) (k := 6) (d := 0x34007000c003000c002000800030a86150c2c184030c05c00c801b003400600100020004067) (by decide) ⟨4909,rfl⟩ (by decide +kernel))
    (batchSound (a := 9831) (k := 6) (d := 0x13370008000339c66b0ce81a1034406800d40180038007001000200042b3000000000000000000000000000000004cd000800200080002b945790af015f02b805300b80130034008001000200040c1) (by decide) ⟨4915,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 9843) (k := 6) (d := 0xc50014005000800031206250c48188031406300bc01a0030007000c00200040e9) (by decide) ⟨4921,rfl⟩ (by decide +kernel))
    (batchSound (a := 9855) (k := 6) (d := 0x35007c003000800027784ee09dc13c0268051009801200300060010002000411b00000000000000002c00700080020008002000800200080002b3c56b0ad015b02b805700a40160030005000c00200040e5) (by decide) ⟨4927,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9867) (k := 6) (d := 0xbc0070014003000800032b06530cb8197032c06700c401a0038007000c0020004713) (by decide) ⟨4933,rfl⟩ (by decide +kernel))
    (batchSound (a := 9879) (k := 6) (d := 0x134f000800034b06960d241a2035406b00d401a0038007000c0020004185000000000000000000000000003d000c003000c0030008000328064d0c90199033006500d001a0028008001000200041a5) (by decide) ⟨4939,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 9891) (k := 6) (d := 0x2c0050014003000c002000800032306480c8c191032406300cc01b003000700100020004515) (by decide) ⟨4945,rfl⟩ (by decide +kernel))
    (batchSound (a := 9903) (k := 6) (d := 0x7f0034003000800035906af0d681ad035406b00dc01b0038007000c0020004259) (by decide) ⟨4951,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9915) (k := 6) (d := 0x29002c00b00080002e585cf0b7c17802f005d00b80170034006000c00200040ef) (by decide) ⟨4957,rfl⟩ (by decide +kernel))
    (batchSound (a := 9927) (k := 6) (d := 0x14b0014003000800027144e009c413a026c04f009c0130028005000c002000410f0000000000000000000000000000012401100080020008000321c6440c8418f031806500d001b003000700100020004167) (by decide) ⟨4963,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 9939) (k := 6) (d := 0x33d000c002000800033b46750cec19e033c06700cc01b002c008001000200040970000000000000000000000000000011c0070014002000800038387000e201c3038807100e001a0040008001000200040e3) (by decide) ⟨4969,rfl⟩ (by decide +kernel))
    (batchSound (a := 9951) (k := 6) (d := 0x0) (by decide) ⟨4975,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 9963) (k := 6) (d := 0x454003000c00200080002a4054b0aa415502a405600a001500300050010002000406700000000000000000000000000000000097002c003000800031f863c0c78195032806400cc0180038007000c002000411b) (by decide) ⟨4981,rfl⟩ (by decide +kernel))
    (batchSound (a := 9975) (k := 6) (d := 0x0) (by decide) ⟨4987,rfl⟩ (by decide +kernel))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 9987) (k := 6) (d := 0x0) (by decide) ⟨4993,rfl⟩ (by decide +kernel))
    (batchSound (a := 9999) (k := 6) (d := 0x8b000c003000800200080002d285a60b4816702c805c00b00190034006000c002000417500000000000000000000000000000000000000138b00080002ff85fe0c0018002ec05c00d40190038007000c0020004133) (by decide) ⟨4999,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10011) (k := 6) (d := 0x0) (by decide) ⟨5005,rfl⟩ (by decide +kernel))
    (batchSound (a := 10023) (k := 6) (d := 0x0) (by decide) ⟨5011,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 10035) (k := 6) (d := 0xef001c003000800037586e80dd81b5038407000e001c00380080010002000417f000000000000000000000000000000000c10034002000800036e46d40dc41ba037406a00e001d003c007001000200040c7) (by decide) ⟨5017,rfl⟩ (by decide +kernel))
    (batchSound (a := 10047) (k := 6) (d := 0x0) (by decide) ⟨5023,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10059) (k := 6) (d := 0x347000c00200080002be457b0af016102c005700a40170030007000c0020004071000000000000000000000000000000000000b3c00700092ff26044c30980130026404c009c0130020005000c00200040d3000000000000000000000000000000001f70014002000939d27284e709d813a027804e0098013003000500100020004347) (by decide) ⟨5029,rfl⟩ (by decide +kernel))
    (batchSound (a := 10071) (k := 6) (d := 0x13af000800038187030e081c1038807200e001b003c00800100020004191) (by decide) ⟨5035,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 10083) (k := 6) (d := 0x7401d000c002000800032a06540ca4194032806500d001a00300060010002000417f000000000000000000000000000000000000fc4005000800039287260e4c1cb039407300dc01e00380080010002000438b) (by decide) ⟨5041,rfl⟩ (by decide +kernel))
    (batchSound (a := 10095) (k := 6) (d := 0x13bb000800029ec53b0a8014f02a005300a80140028006001000200040e90000000000000000000000000011002c003000c003000800031446290c54187031406300c801a0030006001000200048e1) (by decide) ⟨5047,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10107) (k := 6) (d := 0x151001400300080002cf45a40b5416802d005a00bc015002c008001000200043c7) (by decide) ⟨5053,rfl⟩ (by decide +kernel))
    (batchSound (a := 10119) (k := 6) (d := 0x0) (by decide) ⟨5059,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 10131) (k := 6) (d := 0xd0034005000c00200080002c4c58d0b1416202cc05900b0013003400700100020004161000000000000000000000000000000000000224025000920e24204840904121023c04a009400e0028006000c002000425700000000000000000000000000000000095004400200080002a805500a9015602a005700b00160028006000c002000418d) (by decide) ⟨5065,rfl⟩ (by decide +kernel))
    (batchSound (a := 10143) (k := 6) (d := 0x74007001400500092c625904b2096012d025804a00980120024005000c00200041eb) (by decide) ⟨5071,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10155) (k := 6) (d := 0x13d900091ec23e447a08fc11f02400470084011002c005001000200040c7000000000000000000000000000000000001a740030008000303c6070c14181030805f00b401a003800600100020004239) (by decide) ⟨5077,rfl⟩ (by decide +kernel))
    (batchSound (a := 10167) (k := 6) (d := 0x35000c0020008002000800200080002fac5f60be417c030005f00c4019003000500100020004097000000000000000000000000000000a401f000800200080002e185c40b8417202d405d00b40190034005001000200041a5) (by decide) ⟨5083,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 10179) (k := 6) (d := 0x1fd001400200080002f205e60bb017b030005e00c40150038007000c00200043fb) (by decide) ⟨5089,rfl⟩ (by decide +kernel))
    (batchSound (a := 10191) (k := 6) (d := 0x34007001c002000800200093b6275c4ec09e013e027405100a0012002c005000c002000428d) (by decide) ⟨5095,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10203) (k := 6) (d := 0xff4005000800028e851c0a3c147028805200a40150024006000c0020004101) (by decide) ⟨5101,rfl⟩ (by decide +kernel))
    (batchSound (a := 10215) (k := 6) (d := 0x43401300080002c6058d0b1416202c805900b00120034008001000200040c5) (by decide) ⟨5107,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 10227) (k := 6) (d := 0x0) (by decide) ⟨5113,rfl⟩ (by decide +kernel))
    (batchSound (a := 10239) (k := 6) (d := 0x1b402f00080002e245c40b9017102e405d00ac0170034007000c002000432b00000000000000000000000000000000239000c00300080002dd45b90b7816e02e005d00b8015003400500100020004175) (by decide) ⟨5119,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10251) (k := 6) (d := 0x37c0170008000318c62f0c6418d031406400c401a003000600100020004191000000000000000000000000000000000e9002c002000800032846500ca0191031c06800c401c0030008001000200040fb) (by decide) ⟨5125,rfl⟩ (by decide +kernel))
    (batchSound (a := 10263) (k := 6) (d := 0x1ac0030008002000800200080003a8c74e0ea81d503a407600f001e003c007001000200042a50000000000000000000000000000000004f0034005000800028345090a1013f028805200a400f0034006000c00200040c70000000000000000000000000000000003b007400300080002f945fa0bf417e02fc06000c0017002c006001000200041cf) (by decide) ⟨5131,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 10275) (k := 6) (d := 0x0) (by decide) ⟨5137,rfl⟩ (by decide +kernel))
    (batchSound (a := 10287) (k := 6) (d := 0xa0c0020008002000800032ec65d0cb8195032c06800c801b0034007000c00200040c5) (by decide) ⟨5143,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10299) (k := 6) (d := 0x650044003000800037286e90dd01b9037407000e001c0038007000c00200041190000000000000000000000000000019c005001400200080002cb45990b3016602d005900b40160028006001000200041f3) (by decide) ⟨5149,rfl⟩ (by decide +kernel))
    (batchSound (a := 10311) (k := 6) (d := 0xac005000c0020008002000906620cc417083810602040430060016002400500100020004071000000000000000000000000000000005090008002000939a27384e709cc13a026c04f00980140028005000c00200040e5) (by decide) ⟨5155,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 10323) (k := 6) (d := 0x29001c003000c00200080002b6456e0adc15b02b805700ac0160024006000c00200043370000000000000000000000000000000000010240050008000316c62d0c5418c031c06100c401a0034006001000200041b7) (by decide) ⟨5161,rfl⟩ (by decide +kernel))
    (batchSound (a := 10335) (k := 6) (d := 0x143300080002dd45be0b7c16e02d005d00bc0180030005001000200040ef000000000000000000000004c01100080020008002000800034d469d0d3c1a8035006a00d401b003400600100020004577) (by decide) ⟨5167,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10347) (k := 6) (d := 0x35f000c002000800034a46940d2c1a3034c06a00cc01a003c00700100020004185) (by decide) ⟨5173,rfl⟩ (by decide +kernel))
    (batchSound (a := 10359) (k := 6) (d := 0xc003000c003000800200080020008002000800032146430c8c191032406400c80170038007000c0020004295) (by decide) ⟨5179,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 10371) (k := 6) (d := 0x0) (by decide) ⟨5185,rfl⟩ (by decide +kernel))
    (batchSound (a := 10383) (k := 6) (d := 0x103c005000800031d06380c7c190032005f00d001b0034007000c00200040d3) (by decide) ⟨5191,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10395) (k := 6) (d := 0x1b14003000800028bc5150a34147028804f00a4015002800600100020004239) (by decide) ⟨5197,rfl⟩ (by decide +kernel))
    (batchSound (a := 10407) (k := 6) (d := 0x0) (by decide) ⟨5203,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 10419) (k := 6) (d := 0x13c00b000c00200080002df45bc0b8417002d405e00a401b0034007000c002000411b00000000000000000000000000000000000064400d000800036446ca0d801b1037006d00e001c0038007000c00200042b3) (by decide) ⟨5209,rfl⟩ (by decide +kernel))
    (batchSound (a := 10431) (k := 6) (d := 0x28c00200080020008002000800032f46610cc8198033406500d001a0034006000c00200040d3) (by decide) ⟨5215,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10443) (k := 6) (d := 0x10c00d000c00200080002b5056a0acc15c02b005700b00150028007000c00200041b7) (by decide) ⟨5221,rfl⟩ (by decide +kernel))
    (batchSound (a := 10455) (k := 6) (d := 0x146f000800032d065a0cb4196032c06600c80190034006001000200040c10000000000000000000000000000014c007000c00300080002e7c5cd0ba017502ec05d00a401a0034007000c002000415b0000000000000000000000000000000051b0008002000940727fc4ff0a04144027805100ac0150024005001000200040d3) (by decide) ⟨5227,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 10467) (k := 6) (d := 0x61000c003000c002000800033a86760ce8196033c06800e001b003400800100020004185) (by decide) ⟨5233,rfl⟩ (by decide +kernel))
    (batchSound (a := 10479) (k := 6) (d := 0x6b001c007000800033506680cd4199033806800d001a002c00700100020004257) (by decide) ⟨5239,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10491) (k := 6) (d := 0x1c0050014005000c00200092b725744ad095412d025004d0094011002c005000c00200042650000000000000000000000000000000000002d401d00080002c145820b0016302b405700bc01400340070010002000422d) (by decide) ⟨5245,rfl⟩ (by decide +kernel))
    (batchSound (a := 10503) (k := 6) (d := 0x124003000c00200080020008000337866e0ce019c032006a00c801c003800600100020004509) (by decide) ⟨5251,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 10515) (k := 6) (d := 0x0) (by decide) ⟨5257,rfl⟩ (by decide +kernel))
    (batchSound (a := 10527) (k := 6) (d := 0x34005000c003000c00300080002e805d00ba017202ec05d00b8016002c0080010002000406700000000000000000000000bc00700080020008002000800038b07190e301c7039006e00e801c00400080010002000410f) (by decide) ⟨5263,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10539) (k := 6) (d := 0x0) (by decide) ⟨5269,rfl⟩ (by decide +kernel))
    (batchSound (a := 10551) (k := 6) (d := 0x149f00080002c0c5830b0015e02c805800a40190030006000c00200041e7) (by decide) ⟨5275,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 10563) (k := 6) (d := 0x24b000c0030008000337466d0ce019c032c06800d001800380070010002000420b) (by decide) ⟨5281,rfl⟩ (by decide +kernel))
    (batchSound (a := 10575) (k := 6) (d := 0x0) (by decide) ⟨5287,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10587) (k := 6) (d := 0x373000c0020008000332066a0cd4199033806700c801800380070010002000413300000000000000000000000000000000000295c002000949c29345280a50147029805200a80150028005000c00200042b3) (by decide) ⟨5293,rfl⟩ (by decide +kernel))
    (batchSound (a := 10599) (k := 6) (d := 0x14b7000947128f451c0a40148029005100a401300280060010002000415100000000000000000000000000350014005000800200080002a4c5490a94151029005800b00140028006001000200041fd) (by decide) ⟨5299,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 10611) (k := 6) (d := 0x17b001c002000800032c465b0cb8194033006600d001a003400500100020004425) (by decide) ⟨5305,rfl⟩ (by decide +kernel))
    (batchSound (a := 10623) (k := 6) (d := 0x109c005000800029cc53b0a7814e029805600980140038007000c00200040e90000000000000000000000000000005c00b001c00300080002af85610abc15602b8056009c0180030007000c0020004355) (by decide) ⟨5311,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10635) (k := 6) (d := 0x314003000c00300080002a5c54d0a9c15202a805300b0011003800600100020004097) (by decide) ⟨5317,rfl⟩ (by decide +kernel))
    (batchSound (a := 10647) (k := 6) (d := 0x25000c00300080020008002000800033706740cec19d033c06800d00190038007000c00200043b30000000000000000000000000000011c005001400300080002e4c5cc0b9817202e405f00b0018003400600100020004277) (by decide) ⟨5323,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 10659) (k := 6) (d := 0x14d500080002bc45760af415a02c805800a00180030006001000200040b3000000000000000000000000000000000001bc400300080003d007a20f4c1ea03d407900f401f00400080010002000407f) (by decide) ⟨5329,rfl⟩ (by decide +kernel))
    (batchSound (a := 10671) (k := 6) (d := 0x0) (by decide) ⟨5335,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10683) (k := 6) (d := 0x10b400500080002f6c5ec0be817c02fc05f00c0015003400700100020004c77000000000000000000000000000000000890034003000800032e465f0cb4198033006600d0018003800600100020004265) (by decide) ⟨5341,rfl⟩ (by decide +kernel))
    (batchSound (a := 10695) (k := 6) (d := 0x0) (by decide) ⟨5347,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 10707) (k := 6) (d := 0x11001c005000c0030008000315c62b0c5018b031806300c001a0034006000c002000432b0000000000000000000000000000000000029d400200080002f805f10bdc17c02fc05f00c00150030007001000200040f1) (by decide) ⟨5353,rfl⟩ (by decide +kernel))
    (batchSound (a := 10719) (k := 6) (d := 0x95000c0030008002000800038047000dfc1c1038006f00e401b00380080010002000409d000000000000000000000000000000000001bec0030008000347468c0d281a3034406a00c801d003800800100020004265) (by decide) ⟨5359,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10731) (k := 6) (d := 0x3b003400700080002df45c10b7017202c406100c40170034006000c00200040fb0000000000000000000000000000000000029ec002000800039187230e401c9039407300dc01d003c00800100020004199) (by decide) ⟨5365,rfl⟩ (by decide +kernel))
    (batchSound (a := 10743) (k := 6) (d := 0x1c0030008002000800200080020008002000926c24d849b0938127024c04a00900120020005000c00200041af) (by decide) ⟨5371,rfl⟩ (by decide +kernel)))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 10755) (k := 6) (d := 0x0) (by decide) ⟨5377,rfl⟩ (by decide +kernel))
    (batchSound (a := 10767) (k := 6) (d := 0x167001400300080002b6856e0adc15c02b405700b001600280060010002000407f) (by decide) ⟨5383,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10779) (k := 6) (d := 0x7c01d000c00200080002d085a10b4016802cc05800bc0150034007000c002000406d000000000000000000000000000b001c007001400200080002bcc5770af815b02c405700a401900300050010002000415b) (by decide) ⟨5389,rfl⟩ (by decide +kernel))
    (batchSound (a := 10791) (k := 6) (d := 0x1517000800032106470c98193032006500c001a003800600100020004277) (by decide) ⟨5395,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 10803) (k := 6) (d := 0x0) (by decide) ⟨5401,rfl⟩ (by decide +kernel))
    (batchSound (a := 10815) (k := 6) (d := 0x0) (by decide) ⟨5407,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10827) (k := 6) (d := 0x2b001c003000c0020008000326464f0c84196032806700c8017003c0070010002000415d0000000000000000000000000000004c0130014003000936126e04dd09b0134026c04e00a40130028006001000200041cf) (by decide) ⟨5413,rfl⟩ (by decide +kernel))
    (batchSound (a := 10839) (k := 6) (d := 0x1d004400b0008000329864f0ca4193033006800d00180030008001000200042c5) (by decide) ⟨5419,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 10851) (k := 6) (d := 0x2d4005000c002000800035286a50d501a9035806a00d001c00340070010002000409d00000000000000000000000000000000000016403d00080002f105e00bc417802f405e00bc0150030008001000200041bb000000000000000000000000000000000002a6400200091c2238047108dc11d023804000940120028007000c00200040b5) (by decide) ⟨5425,rfl⟩ (by decide +kernel))
    (batchSound (a := 10863) (k := 6) (d := 0x1c4c003000800031286280c5418a031406300c40180034005001000200041cf) (by decide) ⟨5431,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10875) (k := 6) (d := 0x1541000923f2480490091c121024c04500980150024005000c00200040c5) (by decide) ⟨5437,rfl⟩ (by decide +kernel))
    (batchSound (a := 10887) (k := 6) (d := 0xb002c005000c00300080002dd45ba0b6c17002dc05500c80180030006001000200045030000000000000000000000000000000055100080020008ff21ff03fe07fc10001f003e008c00f0020005000c00200040fb) (by decide) ⟨5443,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 10899) (k := 6) (d := 0x65000c003000c002000800033d067a0cf419d033806500dc01a00380080010002000407f0000000000000000000000000000000004f005c00300080002e845d20ba417302ec05e00b8012004000800100020004089) (by decide) ⟨5449,rfl⟩ (by decide +kernel))
    (batchSound (a := 10911) (k := 6) (d := 0x0) (by decide) ⟨5455,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10923) (k := 6) (d := 0x0) (by decide) ⟨5461,rfl⟩ (by decide +kernel))
    (batchSound (a := 10935) (k := 6) (d := 0x1c7c003000916222c845908ac117022804600780130028005000c00200040a7000000000000000000000000000000005570008002000800037386ec0dd81ba037407000e001b003800700100020004107) (by decide) ⟨5467,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 10947) (k := 6) (d := 0x14c00b000c002000905220a4415082810701ec04400880130020005000c002000408b0000000000000000000000000000005c011001c002000800030bc6160c30186030806100c8019003400500100020004329) (by decide) ⟨5473,rfl⟩ (by decide +kernel))
    (batchSound (a := 10959) (k := 6) (d := 0x0) (by decide) ⟨5479,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 10971) (k := 6) (d := 0x7cc00b0008000334066b0cdc199032c06900c801a003c007001000200041b1000000000000000000000000000000000d3003400200080002b1055f0ac415a02b405600ac0150028006000c00200041b7) (by decide) ⟨5485,rfl⟩ (by decide +kernel))
    (batchSound (a := 10983) (k := 6) (d := 0xe5000c002000800200080002ea05d00bb017502e805d00b8019003000500100020004251000000000000000000000000000000000001c9c0030008000317c6340c6818b031406500c8018002c00800100020004083) (by decide) ⟨5491,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 10995) (k := 6) (d := 0x157d000800031146240c48189031006200b801a0034006001000200040df) (by decide) ⟨5497,rfl⟩ (by decide +kernel))
    (batchSound (a := 11007) (k := 6) (d := 0x0) (by decide) ⟨5503,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11019) (k := 6) (d := 0x25402500080002b805710ae415d02b005800b001600280050010002000410d) (by decide) ⟨5509,rfl⟩ (by decide +kernel))
    (batchSound (a := 11031) (k := 6) (d := 0x0) (by decide) ⟨5515,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 11043) (k := 6) (d := 0x107001c003000800036d06db0db41b7036806e00dc01c003000800100020004607) (by decide) ⟨5521,rfl⟩ (by decide +kernel))
    (batchSound (a := 11055) (k := 6) (d := 0x61004c003000926a24d049609401280248049008c011002c0060010002000408300000000000000000000000000000acc002000800200092d425a44b6096012f025c04a009c0100028006000c00200040d3) (by decide) ⟨5527,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11067) (k := 6) (d := 0x290014003000c00300080002c6458a0b1c16202c405a00ac0180028007000c0020004443000000000000000000000000000000000002b3c002000800037cc6f70df01bd037806f00e801d003c00800100020004161) (by decide) ⟨5533,rfl⟩ (by decide +kernel))
    (batchSound (a := 11079) (k := 6) (d := 0x3c401700080003c887910f141e603c807a00f001e004000800100020004359000000000000000000000000000000000001cdc00300080002e845d10ba417002f405e00bc0170030005001000200042ef) (by decide) ⟨5539,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 11091) (k := 6) (d := 0x3b00bc002000915522c045908b0115022c04400800130028005000c002000410f) (by decide) ⟨5545,rfl⟩ (by decide +kernel))
    (batchSound (a := 11103) (k := 6) (d := 0x73c0030008002000800033d067c0cf819e033806900cc01900340080010002000435b) (by decide) ⟨5551,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11115) (k := 6) (d := 0x6d00440030008000304c60e0c1c182030006200c40180030007000c00200040a70000000000000000000000000000000018d001c00200080002e885cf0ba817202e805c00c40170034006000c0020004233) (by decide) ⟨5557,rfl⟩ (by decide +kernel))
    (batchSound (a := 11127) (k := 6) (d := 0xd4007001400300080002cec59e0b3816802c805900b801500340050010002000407f) (by decide) ⟨5563,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 11139) (k := 6) (d := 0x3a1000c002000800036c86d70db41b6035807100d401e003c00700100020004277) (by decide) ⟨5569,rfl⟩ (by decide +kernel))
    (batchSound (a := 11151) (k := 6) (d := 0x7c005000c0030008002000800030c06180c24183030806200d0016003c00700100020004137000000000000000000000000000000000000c7400700080002bc45780af815e02b405900a8018002c00500100020004269) (by decide) ⟨5575,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11163) (k := 6) (d := 0x13001c007000c00200092cf25a04b4094412f026404d00980140020005000c00200047730000000000000000000000000000000000011740050009406281c5040a081410280050009c0140024006000c002000415b) (by decide) ⟨5581,rfl⟩ (by decide +kernel))
    (batchSound (a := 11175) (k := 6) (d := 0x1fc00b0008002000800036a06d50dac1b0037406e00e001a0038008001000200042a1) (by decide) ⟨5587,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 11187) (k := 6) (d := 0x4dc003000c002000800032346430c94191032406500c80190034007000c00200041bb) (by decide) ⟨5593,rfl⟩ (by decide +kernel))
    (batchSound (a := 11199) (k := 6) (d := 0x0) (by decide) ⟨5599,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11211) (k := 6) (d := 0x2bcc0020008000326c64f0c98194031806700d001a0030007000c00200040c1) (by decide) ⟨5605,rfl⟩ (by decide +kernel))
    (batchSound (a := 11223) (k := 6) (d := 0x0) (by decide) ⟨5611,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 11235) (k := 6) (d := 0x49002c007000946328cc50f0a481480288054009c0160024006001000200040ef000000000000000000000000000000000001d4400300080002d545ab0b5016b02d805900b4018002c006000c0020004089) (by decide) ⟨5617,rfl⟩ (by decide +kernel))
    (batchSound (a := 11247) (k := 6) (d := 0x43001c003000800200080002ea45d90bb017502e405e00b401a0034006000c002000490500000000000000000000000140050014005000c003000800033ac6710cf419e034006800d001a003400500100020004133) (by decide) ⟨5623,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11259) (k := 6) (d := 0x233001400200080002cf059b0b3c16402d405c00b80150034006000c00200040bf) (by decide) ⟨5629,rfl⟩ (by decide +kernel))
    (batchSound (a := 11271) (k := 6) (d := 0x1607000800038807100e1c1c3038807000e801c003c0080010002000420b00000000000000000000000000000000581000800200080002fac5f70be817d030005f00c0017002c00700100020004107) (by decide) ⟨5635,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 11283) (k := 6) (d := 0x13002c003000c003000800037d46fa0df41be038007000e001c003400700100020004397) (by decide) ⟨5641,rfl⟩ (by decide +kernel))
    (batchSound (a := 11295) (k := 6) (d := 0x10d001c003000952b2a5854c0a94153029c05300ac0170028006001000200044e1) (by decide) ⟨5647,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11307) (k := 6) (d := 0xa4017000c00200091ab234c46808dc11c022804700980100024006000c00200042830000000000000000000000000000007400d00140030008000339c6770cec19b034006800bc01a004000800100020004097) (by decide) ⟨5653,rfl⟩ (by decide +kernel))
    (batchSound (a := 11319) (k := 6) (d := 0x3b000c0020008002000800200095a62b505650adc15c02b805500980170038007000c002000421d0000000000000000000000000000046c0050008002000800033306640cdc19b033406700cc0190038006001000200041b7) (by decide) ⟨5659,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 11331) (k := 6) (d := 0x0) (by decide) ⟨5665,rfl⟩ (by decide +kernel))
    (batchSound (a := 11343) (k := 6) (d := 0x2b002c0030008002000800033146630cc8199033406500c801a0038006001000200040f1000000000000000000000000000000000e300140050008000346468c0d141a4034806900cc01b003400600100020004115) (by decide) ⟨5671,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11355) (k := 6) (d := 0x0) (by decide) ⟨5677,rfl⟩ (by decide +kernel))
    (batchSound (a := 11367) (k := 6) (d := 0x1d001c0070008002000800037ac6f40de41bf037c06f00e001a003c008001000200040df) (by decide) ⟨5683,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 11379) (k := 6) (d := 0x10f001c003000800036106c30d801af034c07000e001c0038007001000200040ef) (by decide) ⟨5689,rfl⟩ (by decide +kernel))
    (batchSound (a := 11391) (k := 6) (d := 0x22c02900080002cb45950b3016602cc05800ac017002c007000c00200041bb0000000000000000000590008002000800200080020008000387c7150e201c7038c07200e401c0038007001000200040bf) (by decide) ⟨5695,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11403) (k := 6) (d := 0xa3001c00500080002d245a10b3c16c02bc05e00c00180028007000c00200042e3) (by decide) ⟨5701,rfl⟩ (by decide +kernel))
    (batchSound (a := 11415) (k := 6) (d := 0x164f000926624cc4a00938129024c04b00940100028005000c0020004209) (by decide) ⟨5707,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 11427) (k := 6) (d := 0x3b9000c002000948d29205240a44149029005000ac014002800500100020004167) (by decide) ⟨5713,rfl⟩ (by decide +kernel))
    (batchSound (a := 11439) (k := 6) (d := 0x18403b00095d42ba05770af015d02b805500b4016002c00600100020004161000000000000000000000000000000000001dcc00300080002cfc59b0b4416902d405a00b80130034006001000200041cd) (by decide) ⟨5719,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11451) (k := 6) (d := 0x0) (by decide) ⟨5725,rfl⟩ (by decide +kernel))
    (batchSound (a := 11463) (k := 6) (d := 0x25007c00500080003dcc7b60f7c1ec03dc07e00fc01f0040008001000200044eb000000000000000000000000000d001c007000c00300091a9235446408d411e023c045007801100300070010002000438f) (by decide) ⟨5731,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 11475) (k := 6) (d := 0x166d000800032b06560cac194032c06600cc0190034006000c00200040df) (by decide) ⟨5737,rfl⟩ (by decide +kernel))
    (batchSound (a := 11487) (k := 6) (d := 0x77c003000800200080003b307660eb81d703ac07b00ec02000400080010002000420b0000000000000000000000000000000017f0014003000950d2a0c5430a8c15202a005500a0012002c0080010002000431d000000000000000000000000016700080020008002000800030e461c0c30185031806300c40190030006000c002000417f) (by decide) ⟨5743,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11499) (k := 6) (d := 0x47000c003000c003000800036686cb0d901b4036806f00dc01b00380070010002000410f) (by decide) ⟨5749,rfl⟩ (by decide +kernel))
    (batchSound (a := 11511) (k := 6) (d := 0x6ec00d000800032e46610cb8199033006800d001800380060010002000417b) (by decide) ⟨5755,rfl⟩ (by decide +kernel))))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 11523) (k := 6) (d := 0x71004400300080002de45bc0b7816f02d005d00b80150038007000c002000433b) (by decide) ⟨5761,rfl⟩ (by decide +kernel))
    (batchSound (a := 11535) (k := 6) (d := 0x0) (by decide) ⟨5767,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11547) (k := 6) (d := 0xb001c0050014003000800037a06f00de41bc038006b00f001d003c00800100020004101000000000000000000000000000000000002d1c002000959a2b345630acc15a02b405600b40170024007000c0020004175) (by decide) ⟨5773,rfl⟩ (by decide +kernel))
    (batchSound (a := 11559) (k := 6) (d := 0x0) (by decide) ⟨5779,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 11571) (k := 6) (d := 0xcec007000946c28e051e0a3c145029405200a0015002c005000c002000424b) (by decide) ⟨5785,rfl⟩ (by decide +kernel))
    (batchSound (a := 11583) (k := 6) (d := 0x5c007000c003000800200095312a6c54d0a9415402a805500a8013002c007000c0020004557000000000000000000000000000000000001e2c00300096622cb85990b3016602cc05a00b80150030005001000200043e5) (by decide) ⟨5791,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11595) (k := 6) (d := 0xdf003400200095232a5054a0a9815302a405500ac0150020007000c00200041c9) (by decide) ⟨5797,rfl⟩ (by decide +kernel))
    (batchSound (a := 11607) (k := 6) (d := 0xb002c00300080020008002000924a249448f0928122025404a008c0120024006000c00200040fb) (by decide) ⟨5803,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 11619) (k := 6) (d := 0x14c0070014002000800035ec6c10d801b0036006b00dc01b0038007000c0020004347) (by decide) ⟨5809,rfl⟩ (by decide +kernel))
    (batchSound (a := 11631) (k := 6) (d := 0xb5c0020008002000949729305270a4814202a405400ac0130028007000c00200040c1) (by decide) ⟨5815,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11643) (k := 6) (d := 0x0) (by decide) ⟨5821,rfl⟩ (by decide +kernel))
    (batchSound (a := 11655) (k := 6) (d := 0xbc01f0008002000800038087060e001c2038c06700f801f003c008001000200043f5) (by decide) ⟨5827,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 11667) (k := 6) (d := 0x22c007000c00200080002ea05d40ba817402e405700c801a003000600100020004101) (by decide) ⟨5833,rfl⟩ (by decide +kernel))
    (batchSound (a := 11679) (k := 6) (d := 0x79c003000800200096662cc859a0b2c16602c005b00b8017002c007000c002000426500000000000000000000001240050008002000800200080002fc05f80bf417d02e406300c80180030007000c00200041cf) (by decide) ⟨5839,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11691) (k := 6) (d := 0x340050014003000c002000800030f061c0c1418e031006500c80160038007001000200042a10000000000000000000000000000000000000016d9000800037cc6fd0dfc1bf037c07100dc01d003c007001000200040e3) (by decide) ⟨5845,rfl⟩ (by decide +kernel))
    (batchSound (a := 11703) (k := 6) (d := 0x0) (by decide) ⟨5851,rfl⟩ (by decide +kernel))))))
    (joinBand
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 11715) (k := 6) (d := 0x1f001c003000c003000948f29245230a4c148029005300900160034006000c002000407f00000000000000000000000000000000065007400200080002f4c5e80bd817b02f405f00b40140038008001000200041cf) (by decide) ⟨5857,rfl⟩ (by decide +kernel))
    (batchSound (a := 11727) (k := 6) (d := 0x5c0110014003000920e241c484090811d022c04b0094013002c005000c002000440f) (by decide) ⟨5863,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11739) (k := 6) (d := 0x67004c00300080003d107a40f441eb03d407a00f801f003c0080010002000409d) (by decide) ⟨5869,rfl⟩ (by decide +kernel))
    (batchSound (a := 11751) (k := 6) (d := 0x0) (by decide) ⟨5875,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 11763) (k := 6) (d := 0x0) (by decide) ⟨5881,rfl⟩ (by decide +kernel))
    (batchSound (a := 11775) (k := 6) (d := 0x22402b00095f42bdc57e0af816002bc057009801a0038006001000200040f100000000000000000000000000000000097003400300080002f045e30bc017902f405e00bc01600340060010002000410f00000000000017000800200080020008002000800200080002fa85f50bec17d02f405e00b801a003400600100020004337) (by decide) ⟨5887,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11787) (k := 6) (d := 0x1a5001c00200080003bf87820f041e003c407400f402000400080010002000416f) (by decide) ⟨5893,rfl⟩ (by decide +kernel))
    (batchSound (a := 11799) (k := 6) (d := 0x170f0008000324c6480c9c192032006500d00190034007000c00200040c5000000000000000000000000003b0014005000800200080003b147610ec01d803b807700ec01e003c0070010002000411b) (by decide) ⟨5899,rfl⟩ (by decide +kernel)))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 11811) (k := 6) (d := 0x314005000c00200080003d787ae0f5c1ed03d807b00f801e004000800100020004581000000000000000000000000000000000002e24002000800038fc71f0e401c7038807300e801d003c00700100020004115) (by decide) ⟨5905,rfl⟩ (by decide +kernel))
    (batchSound (a := 11823) (k := 6) (d := 0x1d0044003000800200090fe220843d088c10f0228040009400f0024005001000200040ad0000000000000000000000000000003400d001c00500080002f885f00be417c02e406000c80190030006000c00200040c70000000000000000000000000049000c003000c00300080002f905f20be017c02f805b00b001c0038007001000200040b3) (by decide) ⟨5911,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11835) (k := 6) (d := 0x1ed4003000800031606290c5818e031806400c8012004000800100020004089) (by decide) ⟨5917,rfl⟩ (by decide +kernel))
    (batchSound (a := 11847) (k := 6) (d := 0x0) (by decide) ⟨5923,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 11859) (k := 6) (d := 0x57401100094fd29f453f0a7c14f02a405500a40160020007000c00200040c700000000000000000000000000000000293000c0030009409281850309fc1420284050009c0150024005000c00200040ad) (by decide) ⟨5929,rfl⟩ (by decide +kernel))
    (batchSound (a := 11871) (k := 6) (d := 0x0) (by decide) ⟨5935,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11883) (k := 6) (d := 0x11b001c003000800033fc6850d0c1a1034406900d40190038007000c0020004115) (by decide) ⟨5941,rfl⟩ (by decide +kernel))
    (batchSound (a := 11895) (k := 6) (d := 0x87400b000800037606e90de81b7037807000e001e003c008001000200041cd000000000000000000000000000000005cf0008002000934e26984d50998138027004c0090015002c006000c00200041bb) (by decide) ⟨5947,rfl⟩ (by decide +kernel)))))))
    (joinBand
    (joinBand
    (joinBand
    (batchSound (a := 11907) (k := 6) (d := 0xe5003400200095662acc55b0ab815502b405400ac017002c005000c002000415d) (by decide) ⟨5953,rfl⟩ (by decide +kernel))
    (batchSound (a := 11919) (k := 6) (d := 0x16404300080003c507890f181e303bc07800f401f004000800100020004107000000000000000000000000000000000001f0c00300080003be87780f001e103c407800ec01f003c008001000200041e7) (by decide) ⟨5959,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11931) (k := 6) (d := 0x31c005000c002000973c2e7c5cd0b9c17602ec05300d001a00340050010002000408b0000000000000000000000000000000000001fc02f000800035fc6c00d641b2036406e00d801c0038006001000200041d30000000000000000000000000000000009d004c002000800037dc6fa0df81be037c07100e401c003c007001000200040c5) (by decide) ⟨5965,rfl⟩ (by decide +kernel))
    (batchSound (a := 11943) (k := 6) (d := 0x14c003000c0020008002000948229085200a3c1470290054009c0160024007000c0020004377) (by decide) ⟨5971,rfl⟩ (by decide +kernel))))
    (joinBand
    (joinBand
    (batchSound (a := 11955) (k := 6) (d := 0x1f24003000969a2d385a70b4c16a02c805b00b4018002400700100020004133) (by decide) ⟨5977,rfl⟩ (by decide +kernel))
    (batchSound (a := 11967) (k := 6) (d := 0x13001c005000c003000800035f86c00d781b1035c06d00c801b0040008001000200040a7000000000000000000011002c00200080020008002000800037946f20de41bc037c06f00dc01c003800800100020004151) (by decide) ⟨5983,rfl⟩ (by decide +kernel)))
    (joinBand
    (batchSound (a := 11979) (k := 6) (d := 0x73400d000800031886320c6c18d031c06300bc0180038007001000200040e5000000000000000000000000000000002570014002000800030906140c14184031806200c40190030007000c00200040e5) (by decide) ⟨5989,rfl⟩ (by decide +kernel))
    (batchSound (a := 11991) (k := 5) (d := 0x0) (by decide) ⟨5995,rfl⟩ (by decide +kernel))))))))))

private theorem l0 : lower 0 120 30 :=
  chain_sound (d := 0x10430430431411430431450450c11431470c10c10c7) (by decide) (by decide +kernel)

private theorem l120 : lower 120 240 22 :=
  chain_sound (d := 0xc504904514314504904304b2c3043141) (by decide) (by decide +kernel)

private theorem l240 : lower 240 360 20 :=
  chain_sound (d := 0x2451450450c124d0c10cd149043141) (by decide) (by decide +kernel)

private theorem l360 : lower 360 480 20 :=
  chain_sound (d := 0x1450c51c31c90490450c51c30432c1) (by decide) (by decide +kernel)

private theorem l480 : lower 480 600 17 :=
  chain_sound (d := 0x31c314b051149145045245141) (by decide) (by decide +kernel)

private theorem l600 : lower 600 720 19 :=
  chain_sound (d := 0x514304b2410c51412c3147247241) (by decide) (by decide +kernel)

private theorem l720 : lower 720 840 18 :=
  chain_sound (d := 0x1450c71431c33492c12410c1241) (by decide) (by decide +kernel)

private theorem l840 : lower 840 960 16 :=
  chain_sound (d := 0xc10cd0c10d30c72470c5147) (by decide) (by decide +kernel)

private theorem l960 : lower 960 1080 18 :=
  chain_sound (d := 0xc514714b0c504904524124114b) (by decide) (by decide +kernel)

private theorem l1080 : lower 1080 1200 16 :=
  chain_sound (d := 0xc10c5147145541247245147) (by decide) (by decide +kernel)

private theorem l1200 : lower 1200 1320 19 :=
  chain_sound (d := 0xb0c514114b2510431411430432c1) (by decide) (by decide +kernel)

private theorem l1320 : lower 1320 1440 13 :=
  chain_sound (d := 0x5845147449343043141) (by decide) (by decide +kernel)

private theorem l1440 : lower 1440 1560 18 :=
  chain_sound (d := 0xc114b2410c10c52cb1cb143141) (by decide) (by decide +kernel)

private theorem l1560 : lower 1560 1680 17 :=
  chain_sound (d := 0x31c33431410c504525314304b) (by decide) (by decide +kernel)

private theorem l1680 : lower 1680 1800 15 :=
  chain_sound (d := 0x30492c124714515114304b) (by decide) (by decide +kernel)

private theorem l1800 : lower 1800 1920 15 :=
  chain_sound (d := 0x92c73cd1430430492c5147) (by decide) (by decide +kernel)

private theorem l1920 : lower 1920 2040 16 :=
  chain_sound (d := 0x4f0551471430431c5241241) (by decide) (by decide +kernel)

private theorem l2040 : lower 2040 2160 16 :=
  chain_sound (d := 0x2452c10c124b04f0450c1247) (by decide) (by decide +kernel)

private theorem l2160 : lower 2160 2280 13 :=
  chain_sound (d := 0x115c31473c10c73c10c7) (by decide) (by decide +kernel)

private theorem l2280 : lower 2280 2400 19 :=
  chain_sound (d := 0x51432c15450450c53450c1143141) (by decide) (by decide +kernel)

private theorem l2400 : lower 2400 2520 11 :=
  chain_sound (d := 0x514d0c52c7143651) (by decide) (by decide +kernel)

private theorem l2520 : lower 2520 2640 14 :=
  chain_sound (d := 0x2470c504554b04f1c32c7) (by decide) (by decide +kernel)

private theorem l2640 : lower 2640 2760 20 :=
  chain_sound (d := 0x2410c71450c10c51c30452412470c7) (by decide) (by decide +kernel)

private theorem l2760 : lower 2760 2880 15 :=
  chain_sound (d := 0x92c114304f343147143441) (by decide) (by decide +kernel)

private theorem l2880 : lower 2880 3000 13 :=
  chain_sound (d := 0x91451c92cd0c51416c1) (by decide) (by decide +kernel)

private theorem l3000 : lower 3000 3120 14 :=
  chain_sound (d := 0x2470cd0c72c52c3153241) (by decide) (by decide +kernel)

private theorem l3120 : lower 3120 3240 13 :=
  chain_sound (d := 0xf64304b1432c51c31cb) (by decide) (by decide +kernel)

private theorem l3240 : lower 3240 3360 16 :=
  chain_sound (d := 0x4304b6c11451431412c32c1) (by decide) (by decide +kernel)

private theorem l3360 : lower 3360 3480 14 :=
  chain_sound (d := 0x2413c13c54cf1c304304b) (by decide) (by decide +kernel)

private theorem l3480 : lower 3480 3600 16 :=
  chain_sound (d := 0x1cb14904314114904b241247) (by decide) (by decide +kernel)

private theorem l3600 : lower 3600 3720 16 :=
  chain_sound (d := 0x1431471453cb0433450c7241) (by decide) (by decide +kernel)

private theorem l3720 : lower 3720 3840 13 :=
  chain_sound (d := 0x515514124d0c5441247) (by decide) (by decide +kernel)

private theorem l3840 : lower 3840 3960 16 :=
  chain_sound (d := 0xc124d0c74431410c504b0cd) (by decide) (by decide +kernel)

private theorem l3960 : lower 3960 4080 14 :=
  chain_sound (d := 0x54b04314504554114f141) (by decide) (by decide +kernel)

private theorem l4080 : lower 4080 4200 12 :=
  chain_sound (d := 0x452cf04314d0c1457) (by decide) (by decide +kernel)

private theorem l4200 : lower 4200 4320 16 :=
  chain_sound (d := 0x2450490490491412412451d7) (by decide) (by decide +kernel)

private theorem l4320 : lower 4320 4440 12 :=
  chain_sound (d := 0x2412471494452cb051) (by decide) (by decide +kernel)

private theorem l4440 : lower 4440 4560 15 :=
  chain_sound (d := 0x50c51510493450c10d704b) (by decide) (by decide +kernel)

private theorem l4560 : lower 4560 4680 16 :=
  chain_sound (d := 0x14f1c51513c10c5045149141) (by decide) (by decide +kernel)

private theorem l4680 : lower 4680 4800 13 :=
  chain_sound (d := 0xb4411434475c3043141) (by decide) (by decide +kernel)

private theorem l4800 : lower 4800 4920 11 :=
  chain_sound (d := 0xb0cd74914b345241) (by decide) (by decide +kernel)

private theorem l4920 : lower 4920 5040 18 :=
  chain_sound (d := 0x431471490433451431412413c1) (by decide) (by decide +kernel)

private theorem l5040 : lower 5040 5160 12 :=
  chain_sound (d := 0x1d10c52c114515b147) (by decide) (by decide +kernel)

private theorem l5160 : lower 5160 5280 13 :=
  chain_sound (d := 0x31c91cb4430435cb141) (by decide) (by decide +kernel)

private theorem l5280 : lower 5280 5400 12 :=
  chain_sound (d := 0x3c514d24d0dd145141) (by decide) (by decide +kernel)

private theorem l5400 : lower 5400 5520 17 :=
  chain_sound (d := 0x50c12c50c11551410d10432c1) (by decide) (by decide +kernel)

private theorem l5520 : lower 5520 5640 11 :=
  chain_sound (d := 0x50d91450c725f3c1) (by decide) (by decide +kernel)

private theorem l5640 : lower 5640 5760 17 :=
  chain_sound (d := 0x50c10c124d1431c91530c114b) (by decide) (by decide +kernel)

private theorem l5760 : lower 5760 5880 17 :=
  chain_sound (d := 0x31c91451c52c3141143141241) (by decide) (by decide +kernel)

private theorem l5880 : lower 5880 6000 9 :=
  chain_sound (d := 0xf1530cb35b14d) (by decide) (by decide +kernel)

private theorem l6000 : lower 6000 6120 14 :=
  chain_sound (d := 0xd11c50c53451490492c7) (by decide) (by decide +kernel)

private theorem l6120 : lower 6120 6240 14 :=
  chain_sound (d := 0x2412472c95c10c71431cb) (by decide) (by decide +kernel)

private theorem l6240 : lower 6240 6360 17 :=
  chain_sound (d := 0x914504524b049145147149141) (by decide) (by decide +kernel)

private theorem l6360 : lower 6360 6480 12 :=
  chain_sound (d := 0x1451491d71550510c7) (by decide) (by decide +kernel)

private theorem l6480 : lower 6480 6600 13 :=
  chain_sound (d := 0x9747443049141143441) (by decide) (by decide +kernel)

private theorem l6600 : lower 6600 6720 14 :=
  chain_sound (d := 0x2d13c504b149049045241) (by decide) (by decide +kernel)

private theorem l6720 : lower 6720 6840 13 :=
  chain_sound (d := 0x35c13c12412530c10c7) (by decide) (by decide +kernel)

private theorem l6840 : lower 6840 6960 13 :=
  chain_sound (d := 0xf14504b3c70c5741241) (by decide) (by decide +kernel)

private theorem l6960 : lower 6960 7080 16 :=
  chain_sound (d := 0x1431451c50cb1472c334b241) (by decide) (by decide +kernel)

private theorem l7080 : lower 7080 7200 10 :=
  chain_sound (d := 0x14b141547449147) (by decide) (by decide +kernel)

private theorem l7200 : lower 7200 7320 13 :=
  chain_sound (d := 0x304524714315d34904b) (by decide) (by decide +kernel)

private theorem l7320 : lower 7320 7440 10 :=
  chain_sound (d := 0x2413c14574453c7) (by decide) (by decide +kernel)

private theorem l7440 : lower 7440 7560 17 :=
  chain_sound (d := 0x50510c50491c91451c3141241) (by decide) (by decide +kernel)

private theorem l7560 : lower 7560 7680 14 :=
  chain_sound (d := 0x2c314504b0cd4431530c7) (by decide) (by decide +kernel)

private theorem l7680 : lower 7680 7800 14 :=
  chain_sound (d := 0x1431c33450cd2c305d0c7) (by decide) (by decide +kernel)

private theorem l7800 : lower 7800 7920 13 :=
  chain_sound (d := 0x514b2cd1430434452c1) (by decide) (by decide +kernel)

private theorem l7920 : lower 7920 8040 11 :=
  chain_sound (d := 0x50cb04b74f045541) (by decide) (by decide +kernel)

private theorem l8040 : lower 8040 8160 12 :=
  chain_sound (d := 0x1492c50431c91455cd) (by decide) (by decide +kernel)

private theorem l8160 : lower 8160 8280 15 :=
  chain_sound (d := 0x50c72d12412410c54c50c7) (by decide) (by decide +kernel)

private theorem l8280 : lower 8280 8400 13 :=
  chain_sound (d := 0x30433452d72451c904b) (by decide) (by decide +kernel)

private theorem l8400 : lower 8400 8520 10 :=
  chain_sound (d := 0xc504b0cd1612c7) (by decide) (by decide +kernel)

private theorem l8520 : lower 8520 8640 14 :=
  chain_sound (d := 0x1490434c91cf04934304b) (by decide) (by decide +kernel)

private theorem l8640 : lower 8640 8760 17 :=
  chain_sound (d := 0x53c51c31c31471452c50c5147) (by decide) (by decide +kernel)

private theorem l8760 : lower 8760 8880 14 :=
  chain_sound (d := 0x4434c32c12450492c10cd) (by decide) (by decide +kernel)

private theorem l8880 : lower 8880 9000 11 :=
  chain_sound (d := 0x57450c724b1416c1) (by decide) (by decide +kernel)

private theorem l9000 : lower 9000 9120 13 :=
  chain_sound (d := 0x50c13cb0452475cb14b) (by decide) (by decide +kernel)

private theorem l9120 : lower 9120 9240 15 :=
  chain_sound (d := 0x50cd1432c714b0c52c52c1) (by decide) (by decide +kernel)

private theorem l9240 : lower 9240 9360 13 :=
  chain_sound (d := 0xf4c30494470cd0c114b) (by decide) (by decide +kernel)

private theorem l9360 : lower 9360 9480 17 :=
  chain_sound (d := 0x53451491412410c15410c5141) (by decide) (by decide +kernel)

private theorem l9480 : lower 9480 9600 9 :=
  chain_sound (d := 0x53492c51c38cd) (by decide) (by decide +kernel)

private theorem l9600 : lower 9600 9720 14 :=
  chain_sound (d := 0x2c50c504b14b3c1247541) (by decide) (by decide +kernel)

private theorem l9720 : lower 9720 9840 16 :=
  chain_sound (d := 0x2c50c54412c50cb1c52c3141) (by decide) (by decide +kernel)

private theorem l9840 : lower 9840 9960 13 :=
  chain_sound (d := 0x504b2c33453c50491cb) (by decide) (by decide +kernel)

private theorem l9960 : lower 9960 10080 10 :=
  chain_sound (d := 0x16105b055141241) (by decide) (by decide +kernel)

private theorem l10080 : lower 10080 10200 15 :=
  chain_sound (d := 0x11431d51412470c51c32c7) (by decide) (by decide +kernel)

private theorem l10200 : lower 10200 10320 13 :=
  chain_sound (d := 0xb4c31451c304f2c1247) (by decide) (by decide +kernel)

private theorem l10320 : lower 10320 10440 12 :=
  chain_sound (d := 0x2410c534b5476c10c7) (by decide) (by decide +kernel)

private theorem l10440 : lower 10440 10560 12 :=
  chain_sound (d := 0xc10cd24b04b3c16c1) (by decide) (by decide +kernel)

private theorem l10560 : lower 10560 10680 13 :=
  chain_sound (d := 0x151c31453431cb1450cd) (by decide) (by decide +kernel)

private theorem l10680 : lower 10680 10800 13 :=
  chain_sound (d := 0x34412c50c5351247241) (by decide) (by decide +kernel)

private theorem l10800 : lower 10800 10920 12 :=
  chain_sound (d := 0x1491450453c504b14b) (by decide) (by decide +kernel)

private theorem l10920 : lower 10920 11040 10 :=
  chain_sound (d := 0x491cf1471495cd) (by decide) (by decide +kernel)

private theorem l11040 : lower 11040 11160 14 :=
  chain_sound (d := 0x2412412c31530c12d1241) (by decide) (by decide +kernel)

private theorem l11160 : lower 11160 11280 13 :=
  chain_sound (d := 0x90434cf6431c50cb141) (by decide) (by decide +kernel)

private theorem l11280 : lower 11280 11400 12 :=
  chain_sound (d := 0x2cb1431d504f349141) (by decide) (by decide +kernel)

private theorem l11400 : lower 11400 11520 13 :=
  chain_sound (d := 0xb3450d30cb1411453c1) (by decide) (by decide +kernel)

private theorem l11520 : lower 11520 11640 10 :=
  chain_sound (d := 0x5416c71434c32c7) (by decide) (by decide +kernel)

private theorem l11640 : lower 11640 11760 10 :=
  chain_sound (d := 0x4c31c904f04b2d1) (by decide) (by decide +kernel)

private theorem l11760 : lower 11760 11880 14 :=
  chain_sound (d := 0x4314b1451c50c11570cd) (by decide) (by decide +kernel)

private theorem l11880 : lower 11880 12000 15 :=
  chain_sound (d := 0x914534314504b14904914d) (by decide) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem pp12000 : lower 0 12000 1438 :=
  (joinLower (joinLower (joinLower (joinLower (joinLower (joinLower (joinLower l0 l120) (joinLower l240 l360)) (joinLower (joinLower l480 l600) (joinLower l720 l840))) (joinLower (joinLower (joinLower l960 l1080) (joinLower l1200 l1320)) (joinLower (joinLower l1440 l1560) (joinLower l1680 l1800)))) (joinLower (joinLower (joinLower (joinLower l1920 l2040) (joinLower l2160 l2280)) (joinLower (joinLower l2400 l2520) (joinLower l2640 l2760))) (joinLower (joinLower (joinLower l2880 l3000) (joinLower l3120 l3240)) (joinLower (joinLower l3360 l3480) (joinLower l3600 l3720))))) (joinLower (joinLower (joinLower (joinLower (joinLower l3840 l3960) (joinLower l4080 l4200)) (joinLower (joinLower l4320 l4440) (joinLower l4560 l4680))) (joinLower (joinLower (joinLower l4800 l4920) (joinLower l5040 l5160)) (joinLower (joinLower l5280 l5400) (joinLower l5520 l5640)))) (joinLower (joinLower (joinLower (joinLower l5760 l5880) (joinLower l6000 l6120)) (joinLower (joinLower l6240 l6360) (joinLower l6480 l6600))) (joinLower (joinLower (joinLower l6720 l6840) (joinLower l6960 l7080)) (joinLower (joinLower l7200 l7320) (joinLower l7440 l7560)))))) (joinLower (joinLower (joinLower (joinLower (joinLower (joinLower l7680 l7800) (joinLower l7920 l8040)) (joinLower (joinLower l8160 l8280) (joinLower l8400 l8520))) (joinLower (joinLower (joinLower l8640 l8760) (joinLower l8880 l9000)) (joinLower (joinLower l9120 l9240) (joinLower l9360 l9480)))) (joinLower (joinLower (joinLower (joinLower l9600 l9720) (joinLower l9840 l9960)) (joinLower (joinLower l10080 l10200) (joinLower l10320 l10440))) (joinLower (joinLower (joinLower l10560 l10680) (joinLower l10800 l10920)) (joinLower (joinLower l11040 l11160) (joinLower l11280 l11400))))) (joinLower (joinLower l11520 l11640) (joinLower l11760 l11880))))

private theorem l12000 : lower 12000 12120 14 :=
  chain_sound (d := 0xd90c11550570c5043141) (by decide) (by decide +kernel)

private theorem l12120 : lower 12120 12236 9 :=
  chain_sound (d := 0x51c30611473c9) (by decide) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem pp12236 : lower 0 12236 1461 :=
  (joinLower (joinLower pp12000 l12000) l12120)

private theorem l12236 : lower 12236 12356 14 :=
  chain_sound (d := 0x490491470c72d514d0c9) (by decide) (by decide +kernel)

private theorem l12356 : lower 12356 12476 13 :=
  chain_sound (d := 0x304b2470c72c33453c3) (by decide) (by decide +kernel)

private theorem l12476 : lower 12476 12596 16 :=
  chain_sound (d := 0x1c31451c524b04514f1c5147) (by decide) (by decide +kernel)

private theorem l12596 : lower 12596 12631 4 :=
  chain_sound (d := 0x24114c) (by decide) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem pp12631 : lower 0 12631 1508 :=
  (joinLower (joinLower (joinLower pp12236 l12236) (joinLower l12356 l12476)) l12596)

private theorem l12631 : lower 12631 12751 13 :=
  chain_sound (d := 0x314514b4471491d10c8) (by decide) (by decide +kernel)

private theorem l12751 : lower 12751 12871 11 :=
  chain_sound (d := 0x54491c92c114b2d2) (by decide) (by decide +kernel)

private theorem l12871 : lower 12871 12991 15 :=
  chain_sound (d := 0x31470c504344b1471450c8) (by decide) (by decide +kernel)

private theorem l12991 : lower 12991 13111 13 :=
  chain_sound (d := 0x10c15c314535d143142) (by decide) (by decide +kernel)

private theorem l13111 : lower 13111 13231 13 :=
  chain_sound (d := 0x54c31c31c5143741242) (by decide) (by decide +kernel)

private theorem l13231 : lower 13231 13351 12 :=
  chain_sound (d := 0x1c91d714b0cd0c504c) (by decide) (by decide +kernel)

private theorem l13351 : lower 13351 13456 9 :=
  chain_sound (d := 0xd3c12c50d3245) (by decide) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem pp13456 : lower 0 13456 1594 :=
  (joinLower (joinLower (joinLower pp12631 l12631) (joinLower l12751 l12871)) (joinLower (joinLower l12991 l13111) (joinLower l13231 l13351)))

private theorem l13456 : lower 13456 13576 11 :=
  chain_sound (d := 0x514724b34934f349) (by decide) (by decide +kernel)

private theorem l13576 : lower 13576 13696 14 :=
  chain_sound (d := 0x3453c51c53d3241143043) (by decide) (by decide +kernel)

private theorem l13696 : lower 13696 13816 14 :=
  chain_sound (d := 0x2c12411551410d11c91c9) (by decide) (by decide +kernel)

private theorem l13816 : lower 13816 13936 15 :=
  chain_sound (d := 0x12513430434410c51c9043) (by decide) (by decide +kernel)

private theorem l13936 : lower 13936 14056 9 :=
  chain_sound (d := 0x3741241443445) (by decide) (by decide +kernel)

private theorem l14056 : lower 14056 14176 11 :=
  chain_sound (d := 0xd2410d38c50c5343) (by decide) (by decide +kernel)

private theorem l14176 : lower 14176 14296 9 :=
  chain_sound (d := 0x1324d54505d2c3) (by decide) (by decide +kernel)

private theorem l14296 : lower 14296 14416 12 :=
  chain_sound (d := 0x4410cd1554412c50c5) (by decide) (by decide +kernel)

private theorem l14416 : lower 14416 14536 12 :=
  chain_sound (d := 0xc714904b44934f343) (by decide) (by decide +kernel)

private theorem l14536 : lower 14536 14656 15 :=
  chain_sound (d := 0x514114305b05b1410c5343) (by decide) (by decide +kernel)

private theorem l14656 : lower 14656 14776 15 :=
  chain_sound (d := 0xb34f3431471431451470c5) (by decide) (by decide +kernel)

private theorem l14776 : lower 14776 14896 14 :=
  chain_sound (d := 0xcd3c71432c73c12470c5) (by decide) (by decide +kernel)

private theorem l14896 : lower 14896 15016 10 :=
  chain_sound (d := 0x6452470c52cd743) (by decide) (by decide +kernel)

private theorem l15016 : lower 15016 15035 2 :=
  chain_sound (d := 0x344) (by decide) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem pp15035 : lower 0 15035 1757 :=
  (joinLower (joinLower (joinLower (joinLower pp13456 l13456) (joinLower l13576 l13696)) (joinLower (joinLower l13816 l13936) (joinLower l14056 l14176))) (joinLower (joinLower (joinLower l14296 l14416) (joinLower l14536 l14656)) (joinLower (joinLower l14776 l14896) l15016)))

private theorem l15035 : lower 15035 15155 13 :=
  chain_sound (d := 0x72c3147245349141246) (by decide) (by decide +kernel)

private theorem l15155 : lower 15155 15275 13 :=
  chain_sound (d := 0xb3451512451d10c5044) (by decide) (by decide +kernel)

private theorem l15275 : lower 15275 15395 16 :=
  chain_sound (d := 0x24124714524144904b0c51c4) (by decide) (by decide +kernel)

private theorem l15395 : lower 15395 15515 12 :=
  chain_sound (d := 0x2cd2c31c91454c3344) (by decide) (by decide +kernel)

private theorem l15515 : lower 15515 15635 11 :=
  chain_sound (d := 0xd24724b05114b246) (by decide) (by decide +kernel)

private theorem l15635 : lower 15635 15755 15 :=
  chain_sound (d := 0x10c12c50c70eb0c10c1246) (by decide) (by decide +kernel)

private theorem l15755 : lower 15755 15875 11 :=
  chain_sound (d := 0x514d0c51451c58d0) (by decide) (by decide +kernel)

private theorem l15875 : lower 15875 15995 14 :=
  chain_sound (d := 0xc504b1451433552c1444) (by decide) (by decide +kernel)

private theorem l15995 : lower 15995 16115 14 :=
  chain_sound (d := 0x1595c30430433431451c4) (by decide) (by decide +kernel)

private theorem l16115 : lower 16115 16235 11 :=
  chain_sound (d := 0xb0690c10d7145044) (by decide) (by decide +kernel)

private theorem l16235 : lower 16235 16355 9 :=
  chain_sound (d := 0x33456d1345246) (by decide) (by decide +kernel)

private theorem l16355 : lower 16355 16475 12 :=
  chain_sound (d := 0x452dd143145343056) (by decide) (by decide +kernel)

private theorem l16475 : lower 16475 16595 11 :=
  chain_sound (d := 0x31456494451c5156) (by decide) (by decide +kernel)

private theorem l16595 : lower 16595 16715 14 :=
  chain_sound (d := 0xcb2c13c11432d10450cc) (by decide) (by decide +kernel)

private theorem l16715 : lower 16715 16835 10 :=
  chain_sound (d := 0x2c52c35d72c5044) (by decide) (by decide +kernel)

private theorem l16835 : lower 16835 16955 12 :=
  chain_sound (d := 0x6c70c52c14450c514c) (by decide) (by decide +kernel)

private theorem l16955 : lower 16955 17075 13 :=
  chain_sound (d := 0xf0451512450431c5156) (by decide) (by decide +kernel)

private theorem l17075 : lower 17075 17195 12 :=
  chain_sound (d := 0x3c51c914d5473c5044) (by decide) (by decide +kernel)

private theorem l17195 : lower 17195 17315 9 :=
  chain_sound (d := 0x30551d1841150) (by decide) (by decide +kernel)

private theorem l17315 : lower 17315 17435 16 :=
  chain_sound (d := 0xc51472474450c10c73c12c4) (by decide) (by decide +kernel)

private theorem l17435 : lower 17435 17555 13 :=
  chain_sound (d := 0x544314514114b2532c4) (by decide) (by decide +kernel)

private theorem l17555 : lower 17555 17675 12 :=
  chain_sound (d := 0xc504f049343741246) (by decide) (by decide +kernel)

private theorem l17675 : lower 17675 17795 12 :=
  chain_sound (d := 0x5714f1c904b545044) (by decide) (by decide +kernel)

private theorem l17795 : lower 17795 17915 11 :=
  chain_sound (d := 0x132412cb4492c5044) (by decide) (by decide +kernel)

private theorem l17915 : lower 17915 18035 12 :=
  chain_sound (d := 0x4525104b1431415d6) (by decide) (by decide +kernel)

private theorem l18035 : lower 18035 18155 16 :=
  chain_sound (d := 0x4304904f2c7541143049146) (by decide) (by decide +kernel)

private theorem l18155 : lower 18155 18267 12 :=
  chain_sound (d := 0x2c91cb1451434410ca) (by decide) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem pp18267 : lower 0 18267 2093 :=
  (joinLower (joinLower (joinLower (joinLower (joinLower pp15035 l15035) (joinLower l15155 l15275)) (joinLower (joinLower l15395 l15515) (joinLower l15635 l15755))) (joinLower (joinLower (joinLower l15875 l15995) (joinLower l16115 l16235)) (joinLower (joinLower l16355 l16475) (joinLower l16595 l16715)))) (joinLower (joinLower (joinLower (joinLower l16835 l16955) (joinLower l17075 l17195)) (joinLower (joinLower l17315 l17435) (joinLower l17555 l17675))) (joinLower (joinLower l17795 l17915) (joinLower l18035 l18155))))

private theorem l18267 : lower 18267 18387 13 :=
  chain_sound (d := 0x1104b14304f2cb3431c8) (by decide) (by decide +kernel)

private theorem l18387 : lower 18387 18507 13 :=
  chain_sound (d := 0x32cd1450c71434cb244) (by decide) (by decide +kernel)

private theorem l18507 : lower 18507 18627 10 :=
  chain_sound (d := 0xc13c12dd0c55ca) (by decide) (by decide +kernel)

private theorem l18627 : lower 18627 18747 10 :=
  chain_sound (d := 0x5c91cb24b14b2c4) (by decide) (by decide +kernel)

private theorem l18747 : lower 18747 18867 9 :=
  chain_sound (d := 0x73cd1431634c8) (by decide) (by decide +kernel)

private theorem l18867 : lower 18867 18987 10 :=
  chain_sound (d := 0x74b04305b2cd148) (by decide) (by decide +kernel)

private theorem l18987 : lower 18987 19107 11 :=
  chain_sound (d := 0x70d114d443141154) (by decide) (by decide +kernel)

private theorem l19107 : lower 19107 19227 11 :=
  chain_sound (d := 0x1104f1510570c1148) (by decide) (by decide +kernel)

private theorem l19227 : lower 19227 19347 11 :=
  chain_sound (d := 0x52c91c53cb1c934e) (by decide) (by decide +kernel)

private theorem l19347 : lower 19347 19467 16 :=
  chain_sound (d := 0x1411432cd0c10c10c7149144) (by decide) (by decide +kernel)

private theorem l19467 : lower 19467 19587 15 :=
  chain_sound (d := 0x114514b1572412452c5144) (by decide) (by decide +kernel)

private theorem l19587 : lower 19587 19707 8 :=
  chain_sound (d := 0x145cd3149048) (by decide) (by decide +kernel)

private theorem l19707 : lower 19707 19827 13 :=
  chain_sound (d := 0x724b2c114334f1cb148) (by decide) (by decide +kernel)

private theorem l19827 : lower 19827 19947 11 :=
  chain_sound (d := 0x124715505514724a) (by decide) (by decide +kernel)

private theorem l19947 : lower 19947 20067 15 :=
  chain_sound (d := 0xb04914b0433490454432c4) (by decide) (by decide +kernel)

private theorem l20067 : lower 20067 20187 15 :=
  chain_sound (d := 0x112c514314534304b2c3144) (by decide) (by decide +kernel)

private theorem l20187 : lower 20187 20307 9 :=
  chain_sound (d := 0x112c13cb1d124a) (by decide) (by decide +kernel)

private theorem l20307 : lower 20307 20427 14 :=
  chain_sound (d := 0xc51c51430494c31470d0) (by decide) (by decide +kernel)

private theorem l20427 : lower 20427 20547 11 :=
  chain_sound (d := 0x90610435c12cb244) (by decide) (by decide +kernel)

private theorem l20547 : lower 20547 20667 10 :=
  chain_sound (d := 0x4b7452cf2c1544) (by decide) (by decide +kernel)

private theorem l20667 : lower 20667 20787 13 :=
  chain_sound (d := 0xb34904b2c304314b04e) (by decide) (by decide +kernel)

private theorem l20787 : lower 20787 20907 11 :=
  chain_sound (d := 0x110671cf1472410c4) (by decide) (by decide +kernel)

private theorem l20907 : lower 20907 21027 14 :=
  chain_sound (d := 0x1c91cb0d10512410c10c4) (by decide) (by decide +kernel)

private theorem l21027 : lower 21027 21147 10 :=
  chain_sound (d := 0x6c11552c53510c4) (by decide) (by decide +kernel)

private theorem l21147 : lower 21147 21267 12 :=
  chain_sound (d := 0x1c51491c30512454d4) (by decide) (by decide +kernel)

private theorem l21267 : lower 21267 21387 12 :=
  chain_sound (d := 0x1c57430434457410c4) (by decide) (by decide +kernel)

private theorem l21387 : lower 21387 21507 13 :=
  chain_sound (d := 0x50c52cd84d1430450c4) (by decide) (by decide +kernel)

private theorem l21507 : lower 21507 21627 16 :=
  chain_sound (d := 0xc115b0431472412412410ca) (by decide) (by decide +kernel)

private theorem l21627 : lower 21627 21747 10 :=
  chain_sound (d := 0x4b2c944b349048) (by decide) (by decide +kernel)

private theorem l21747 : lower 21747 21867 14 :=
  chain_sound (d := 0x14914d2c33434412470c4) (by decide) (by decide +kernel)

private theorem l21867 : lower 21867 21987 9 :=
  chain_sound (d := 0x92d14471513ca) (by decide) (by decide +kernel)

private theorem l21987 : lower 21987 22107 15 :=
  chain_sound (d := 0x51493431412cb0c514b04e) (by decide) (by decide +kernel)

private theorem l22107 : lower 22107 22227 12 :=
  chain_sound (d := 0x4b1433450c12d10e2) (by decide) (by decide +kernel)

private theorem l22227 : lower 22227 22347 12 :=
  chain_sound (d := 0x44b2c10c10c72c38c4) (by decide) (by decide +kernel)

private theorem l22347 : lower 22347 22467 11 :=
  chain_sound (d := 0x1104b2452d71c514e) (by decide) (by decide +kernel)

private theorem l22467 : lower 22467 22587 12 :=
  chain_sound (d := 0x2c14494c904544304e) (by decide) (by decide +kernel)

private theorem l22587 : lower 22587 22707 12 :=
  chain_sound (d := 0x1413c10c74492c5048) (by decide) (by decide +kernel)

private theorem l22707 : lower 22707 22827 14 :=
  chain_sound (d := 0x1c314b0494471434c314a) (by decide) (by decide +kernel)

private theorem l22827 : lower 22827 22947 10 :=
  chain_sound (d := 0x1412455c534f144) (by decide) (by decide +kernel)

private theorem l22947 : lower 22947 23067 16 :=
  chain_sound (d := 0x494c91c50c504904b0c10c4) (by decide) (by decide +kernel)

private theorem l23067 : lower 23067 23187 10 :=
  chain_sound (d := 0x2452d134b3c714e) (by decide) (by decide +kernel)

private theorem l23187 : lower 23187 23307 12 :=
  chain_sound (d := 0x1c30454574492c10ca) (by decide) (by decide +kernel)

private theorem l23307 : lower 23307 23427 10 :=
  chain_sound (d := 0x24514544b05b44a) (by decide) (by decide +kernel)

private theorem l23427 : lower 23427 23547 9 :=
  chain_sound (d := 0xf2cd5cb545048) (by decide) (by decide +kernel)

private theorem l23547 : lower 23547 23667 15 :=
  chain_sound (d := 0x70c10cd2c50c5343043744) (by decide) (by decide +kernel)

private theorem l23667 : lower 23667 23787 13 :=
  chain_sound (d := 0x114905d5410c51c514e) (by decide) (by decide +kernel)

private theorem l23787 : lower 23787 23907 14 :=
  chain_sound (d := 0x2cb1470c15cb0c51c5148) (by decide) (by decide +kernel)

private theorem l23907 : lower 23907 24027 13 :=
  chain_sound (d := 0x114b6cd1432c714b0c4) (by decide) (by decide +kernel)

private theorem l24027 : lower 24027 24147 16 :=
  chain_sound (d := 0x3452c91451c51430431cb0ca) (by decide) (by decide +kernel)

private theorem l24147 : lower 24147 24267 11 :=
  chain_sound (d := 0x112413c54c52470d0) (by decide) (by decide +kernel)

private theorem l24267 : lower 24267 24387 8 :=
  chain_sound (d := 0x8cb1d52c1148) (by decide) (by decide +kernel)

private theorem l24387 : lower 24387 24507 11 :=
  chain_sound (d := 0xf1450510d90c7448) (by decide) (by decide +kernel)

private theorem l24507 : lower 24507 24627 10 :=
  chain_sound (d := 0x1c914d0d35512c4) (by decide) (by decide +kernel)

private theorem l24627 : lower 24627 24747 9 :=
  chain_sound (d := 0x1b2c514714b5ce) (by decide) (by decide +kernel)

private theorem l24747 : lower 24747 24867 12 :=
  chain_sound (d := 0x34334b1492d31431c8) (by decide) (by decide +kernel)

private theorem l24867 : lower 24867 24987 12 :=
  chain_sound (d := 0x2d12410d324d0c5048) (by decide) (by decide +kernel)

private theorem l24987 : lower 24987 25107 9 :=
  chain_sound (d := 0x174410d33cd24a) (by decide) (by decide +kernel)

private theorem l25107 : lower 25107 25227 12 :=
  chain_sound (d := 0x1431531491412c5748) (by decide) (by decide +kernel)

private theorem l25227 : lower 25227 25347 13 :=
  chain_sound (d := 0x71431479c10c12d10c4) (by decide) (by decide +kernel)

private theorem l25347 : lower 25347 25467 13 :=
  chain_sound (d := 0x724545104b3c7143144) (by decide) (by decide +kernel)

private theorem l25467 : lower 25467 25587 9 :=
  chain_sound (d := 0x1ccd0d33c10c4) (by decide) (by decide +kernel)

private theorem l25587 : lower 25587 25707 14 :=
  chain_sound (d := 0x2c114b2c50cd24514d244) (by decide) (by decide +kernel)

private theorem l25707 : lower 25707 25827 11 :=
  chain_sound (d := 0xf1c52c31d5141448) (by decide) (by decide +kernel)

private theorem l25827 : lower 25827 25921 9 :=
  chain_sound (d := 0x505114f349142) (by decide) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem pp25921 : lower 0 25921 2851 :=
  (joinLower (joinLower (joinLower (joinLower (joinLower (joinLower (joinLower pp18267 l18267) (joinLower l18387 l18507)) (joinLower (joinLower l18627 l18747) (joinLower l18867 l18987))) (joinLower (joinLower (joinLower l19107 l19227) (joinLower l19347 l19467)) (joinLower (joinLower l19587 l19707) (joinLower l19827 l19947)))) (joinLower (joinLower (joinLower (joinLower l20067 l20187) (joinLower l20307 l20427)) (joinLower (joinLower l20547 l20667) (joinLower l20787 l20907))) (joinLower (joinLower (joinLower l21027 l21147) (joinLower l21267 l21387)) (joinLower (joinLower l21507 l21627) (joinLower l21747 l21867))))) (joinLower (joinLower (joinLower (joinLower (joinLower l21987 l22107) (joinLower l22227 l22347)) (joinLower (joinLower l22467 l22587) (joinLower l22707 l22827))) (joinLower (joinLower (joinLower l22947 l23067) (joinLower l23187 l23307)) (joinLower (joinLower l23427 l23547) (joinLower l23667 l23787)))) (joinLower (joinLower (joinLower (joinLower l23907 l24027) (joinLower l24147 l24267)) (joinLower (joinLower l24387 l24507) (joinLower l24627 l24747))) (joinLower (joinLower (joinLower l24867 l24987) (joinLower l25107 l25227)) (joinLower (joinLower l25347 l25467) (joinLower l25587 l25707)))))) l25827)

private theorem l25921 : lower 25921 26041 14 :=
  chain_sound (d := 0x450c744b3c10cd0c72c0) (by decide) (by decide +kernel)

private theorem l26041 : lower 26041 26161 10 :=
  chain_sound (d := 0x74f1c304554b1c0) (by decide) (by decide +kernel)

private theorem l26161 : lower 26161 26281 13 :=
  chain_sound (d := 0x51453454492c12410ce) (by decide) (by decide +kernel)

private theorem l26281 : lower 26281 26401 12 :=
  chain_sound (d := 0xcb1c344724d3c5142) (by decide) (by decide +kernel)

private theorem l26401 : lower 26401 26521 12 :=
  chain_sound (d := 0x2451c52c94c91c32c8) (by decide) (by decide +kernel)

private theorem l26521 : lower 26521 26641 9 :=
  chain_sound (d := 0x110cb4457451c0) (by decide) (by decide +kernel)

private theorem l26641 : lower 26641 26761 16 :=
  chain_sound (d := 0x54b043145049043145045542) (by decide) (by decide +kernel)

private theorem l26761 : lower 26761 26881 12 :=
  chain_sound (d := 0x1512c72c524b04f040) (by decide) (by decide +kernel)

private theorem l26881 : lower 26881 27001 12 :=
  chain_sound (d := 0x494454c3045545148) (by decide) (by decide +kernel)

private theorem l27001 : lower 27001 27121 13 :=
  chain_sound (d := 0x534b3c11450cd2c304c) (by decide) (by decide +kernel)

private theorem l27121 : lower 27121 27241 8 :=
  chain_sound (d := 0x3e32c535b040) (by decide) (by decide +kernel)

private theorem l27241 : lower 27241 27361 10 :=
  chain_sound (d := 0x14b14304f7475c0) (by decide) (by decide +kernel)

private theorem l27361 : lower 27361 27481 11 :=
  chain_sound (d := 0x1d24144314b1d5040) (by decide) (by decide +kernel)

private theorem l27481 : lower 27481 27601 9 :=
  chain_sound (d := 0x1544124125d052) (by decide) (by decide +kernel)

private theorem l27601 : lower 27601 27721 10 :=
  chain_sound (d := 0x14d3c54cf0450d4) (by decide) (by decide +kernel)

private theorem l27721 : lower 27721 27841 18 :=
  chain_sound (d := 0xc10c504b0c514b0450c51c50ce) (by decide) (by decide +kernel)

private theorem l27841 : lower 27841 27961 12 :=
  chain_sound (d := 0xdf2473c15410c51c0) (by decide) (by decide +kernel)

private theorem l27961 : lower 27961 28081 11 :=
  chain_sound (d := 0xf3434470d314b2c0) (by decide) (by decide +kernel)

private theorem l28081 : lower 28081 28201 11 :=
  chain_sound (d := 0x904904b6cb441440) (by decide) (by decide +kernel)

private theorem l28201 : lower 28201 28321 11 :=
  chain_sound (d := 0x726f043147241242) (by decide) (by decide +kernel)

private theorem l28321 : lower 28321 28441 10 :=
  chain_sound (d := 0x63149141443142) (by decide) (by decide +kernel)

private theorem l28441 : lower 28441 28561 12 :=
  chain_sound (d := 0x3cd3c53434c3141242) (by decide) (by decide +kernel)

private theorem l28561 : lower 28561 28681 17 :=
  chain_sound (d := 0x114b1450cb0450cb1470c114c) (by decide) (by decide +kernel)

private theorem l28681 : lower 28681 28801 12 :=
  chain_sound (d := 0x2451cb1550452d10c8) (by decide) (by decide +kernel)

private theorem l28801 : lower 28801 28921 12 :=
  chain_sound (d := 0x1434c53c70c75472c0) (by decide) (by decide +kernel)

private theorem l28921 : lower 28921 29041 11 :=
  chain_sound (d := 0x53cb45d1c3043148) (by decide) (by decide +kernel)

private theorem l29041 : lower 29041 29161 10 :=
  chain_sound (d := 0xcd5d5141149148) (by decide) (by decide +kernel)

private theorem l29161 : lower 29161 29281 12 :=
  chain_sound (d := 0x1452c91412c92c744c) (by decide) (by decide +kernel)

private theorem l29281 : lower 29281 29401 14 :=
  chain_sound (d := 0x2451cf1451cf4c3049040) (by decide) (by decide +kernel)

private theorem l29401 : lower 29401 29521 9 :=
  chain_sound (d := 0xb1471494c9454) (by decide) (by decide +kernel)

private theorem l29521 : lower 29521 29641 13 :=
  chain_sound (d := 0x315d0431c52cb4431c0) (by decide) (by decide +kernel)

private theorem l29641 : lower 29641 29761 10 :=
  chain_sound (d := 0x1412e11512c5040) (by decide) (by decide +kernel)

private theorem l29761 : lower 29761 29881 11 :=
  chain_sound (d := 0xd3cd0cd2c3145040) (by decide) (by decide +kernel)

private theorem l29881 : lower 29881 30001 7 :=
  chain_sound (d := 0x31532d714c) (by decide) (by decide +kernel)

private theorem l30001 : lower 30001 30121 13 :=
  chain_sound (d := 0x13d12cb441145143142) (by decide) (by decide +kernel)

private theorem l30121 : lower 30121 30241 12 :=
  chain_sound (d := 0xc15472c52451cb440) (by decide) (by decide +kernel)

private theorem l30241 : lower 30241 30361 11 :=
  chain_sound (d := 0x524154d1450d114e) (by decide) (by decide +kernel)

private theorem l30361 : lower 30361 30481 9 :=
  chain_sound (d := 0x1504b5c345104c) (by decide) (by decide +kernel)

private theorem l30481 : lower 30481 30601 12 :=
  chain_sound (d := 0x432c72c93430513c8) (by decide) (by decide +kernel)

private theorem l30601 : lower 30601 30721 12 :=
  chain_sound (d := 0x14514b2452c7143148) (by decide) (by decide +kernel)

private theorem l30721 : lower 30721 30841 11 :=
  chain_sound (d := 0x1d1491d51472c9040) (by decide) (by decide +kernel)

private theorem l30841 : lower 30841 30961 12 :=
  chain_sound (d := 0x4524124b4531431cc) (by decide) (by decide +kernel)

private theorem l30961 : lower 30961 31081 12 :=
  chain_sound (d := 0x1457453452cb149040) (by decide) (by decide +kernel)

private theorem l31081 : lower 31081 31201 13 :=
  chain_sound (d := 0x1d04f1c30454430450c8) (by decide) (by decide +kernel)

private theorem l31201 : lower 31201 31321 14 :=
  chain_sound (d := 0xc71490431470c574b040) (by decide) (by decide +kernel)

private theorem l31321 : lower 31321 31441 9 :=
  chain_sound (d := 0x50d35470c10ec) (by decide) (by decide +kernel)

private theorem l31441 : lower 31441 31500 4 :=
  chain_sound (d := 0x1c31cb) (by decide) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem pp31500 : lower 0 31500 3389 :=
  (joinLower (joinLower (joinLower (joinLower (joinLower (joinLower pp25921 l25921) (joinLower l26041 l26161)) (joinLower (joinLower l26281 l26401) (joinLower l26521 l26641))) (joinLower (joinLower (joinLower l26761 l26881) (joinLower l27001 l27121)) (joinLower (joinLower l27241 l27361) (joinLower l27481 l27601)))) (joinLower (joinLower (joinLower (joinLower l27721 l27841) (joinLower l27961 l28081)) (joinLower (joinLower l28201 l28321) (joinLower l28441 l28561))) (joinLower (joinLower (joinLower l28681 l28801) (joinLower l28921 l29041)) (joinLower (joinLower l29161 l29281) (joinLower l29401 l29521))))) (joinLower (joinLower (joinLower (joinLower l29641 l29761) (joinLower l29881 l30001)) (joinLower (joinLower l30121 l30241) (joinLower l30361 l30481))) (joinLower (joinLower (joinLower l30601 l30721) (joinLower l30841 l30961)) (joinLower (joinLower l31081 l31201) (joinLower l31321 l31441)))))

private lemma atLeast {n b c : ℕ} (h : lower 0 b c) (le : b ≤ n) : c ≤ n.primeCounting :=
  (Nat.le_add_left _ _).trans (le_trans h (Nat.monotone_primeCounting le))

private lemma medium (n : ℕ) (hn : 12000 ≤ n) (hu : n < 65536) :
    169*n < n.primeCounting*n.primeCounting := by
  by_cases e12000 : n < 12236
  · have h := atLeast pp12000 (show 12000 ≤ n by omega)
    nlinarith
  by_cases e12236 : n < 12631
  · have h := atLeast pp12236 (show 12236 ≤ n by omega)
    nlinarith
  by_cases e12631 : n < 13456
  · have h := atLeast pp12631 (show 12631 ≤ n by omega)
    nlinarith
  by_cases e13456 : n < 15035
  · have h := atLeast pp13456 (show 13456 ≤ n by omega)
    nlinarith
  by_cases e15035 : n < 18267
  · have h := atLeast pp15035 (show 15035 ≤ n by omega)
    nlinarith
  by_cases e18267 : n < 25921
  · have h := atLeast pp18267 (show 18267 ≤ n by omega)
    nlinarith
  by_cases e25921 : n < 48096
  · have h := atLeast pp25921 (show 25921 ≤ n by omega)
    nlinarith
  by_cases e31500 : n < 67961
  · have h := atLeast pp31500 (show 31500 ≤ n by omega)
    nlinarith
  omega

end Certificates

section Bounds

private lemma prime_lower (n k : ℕ) (hn : 12000 ≤ n) (hk : n < 2^k) :
    n ≤ (n.primeCounting+1)*k := by
  have h0 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h1 : (n:ℝ) + 1 ≤ 2^k := by exact_mod_cast hk
  have h2 := Real.log_le_log (show (0:ℝ) < n+1 by linarith) h1
  have h3 := Real.log_le_log (show (0:ℝ) < n by linarith)
    (show (n:ℝ) ≤ 2^k by linarith)
  rw [Real.log_pow] at h2 h3
  have h4 := (div_le_iff₀ (Real.log_pos h0)).mp (Chebyshev.pi_ge n)
  have h5 : (n:ℝ) ≤ (n.primeCounting+1:ℝ)*k := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (show (1:ℝ)<2 by norm_num))
    linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n.primeCounting)]
  exact_mod_cast h5

private lemma cube (k : ℕ) (hk : 15 ≤ k) : 4*k^3 ≤ 2^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1-1=k-1+1 by omega,pow_succ 2]
    nlinarith [Nat.mul_le_mul (show 15 ≤ k from hk) (show 15 ≤ k from hk),
      Nat.mul_le_mul_right (k*k) hk]

private lemma square (k : ℕ) (hk : 17 ≤ k) : (14*k)^2 ≤ 2^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1-1=k-1+1 by omega,pow_succ 2]
    nlinarith

private lemma far (n k : ℕ) (hn : 65536 ≤ n) (lo : 2^(k-1) ≤ n) (hi : n < 2^k)
    (h : n ≤ (n.primeCounting+1)*k) : 169*n < n.primeCounting*n.primeCounting := by
  have hk : 17 ≤ k := by
    by_contra! hh
    have hle := Nat.pow_le_pow_right (n := 2) (by decide) (show k ≤ 16 by omega)
    omega
  have le := (square k hk).trans lo
  have hc : 196*k ≤ n.primeCounting+1 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
    nlinarith
  nlinarith [Nat.mul_le_mul_right n.primeCounting hc, Nat.mul_le_mul_right k hc]

private lemma outside (n k h s : ℕ) (hn : 12000 ≤ n) (hk : 14 ≤ k)
    (hc : 4*k^3 ≤ n) (hs : n.sqrt ≤ h) (h1 : (s+2)*h ≤ n)
    (h2 : n ≤ (h+s+1)*k) (hl : 2^(k-1) ≤ n) : 2^s ≤ n := by
  have le : 4*k ≤ h := by
    apply le_trans _ hs
    rw [Nat.le_sqrt]
    nlinarith [Nat.mul_le_mul_right (k*k) hk]
  have le1 : 4*((s+1)*k) ≤ n := by
    nlinarith [Nat.mul_le_mul_left (s+2) le]
  have le2 : n ≤ 2*k*h := by nlinarith
  have le3 := Nat.le_of_mul_le_mul_right (h1.trans le2) (show 0 < h by omega)
  have lt : (s+1)*(s+2)*k < n := by
    have a : (s+1)*(s+2) < (2*k)*(2*k) :=
      Nat.mul_lt_mul_of_lt_of_le (by omega) le3 (by omega)
    nlinarith [Nat.mul_lt_mul_of_pos_right a (show 0 < k by omega)]
  have lt2 : (s+2)*n < (k+1)*n := by
    nlinarith only [Nat.mul_le_mul_left (s+2) h2,Nat.mul_le_mul_right k h1,lt]
  have e := Nat.lt_of_mul_lt_mul_right lt2
  exact (Nat.pow_le_pow_right (by decide) (show s ≤ k-1 by omega)).trans hl

end Bounds

private lemma enough (n : ℕ) (hn : 12000 ≤ n)
    (hmed : n < 65536 → 169*n < n.primeCounting*n.primeCounting) :
    n.sqrt + (144*n).sqrt ≤ n.primeCounting ∧
    ∀ h s : ℕ, n.sqrt ≤ h → (s+2)*h ≤ n → n.primeCounting ≤ h+s → 2^s ≤ n := by
  let k := Nat.log 2 n + 1
  have hi : n < 2^k := Nat.lt_pow_succ_log_self (by decide) n
  have lo : 2^(k-1) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hk : 14 ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show k ≤ 13 by omega)
    omega
  have lower' := prime_lower n k hn hi
  constructor
  · have hp : 169*n < n.primeCounting*n.primeCounting := by
      rcases lt_or_ge n 65536 with h | h
      · exact hmed h
      · exact far n k h lo hi lower'
    have a := Nat.sqrt_le n
    have b := Nat.sqrt_le (144*n)
    have c : n.sqrt*(144*n).sqrt ≤ 12*n := by
      nlinarith [sq_nonneg ((12 : ℤ)*n.sqrt-(144*n).sqrt)]
    nlinarith
  · intro h s hs h1 h2
    have hc : 4*k^3 ≤ n := by
      rcases eq_or_lt_of_le hk with e | e
      · rw [← e]; omega
      · exact (cube k e).trans lo
    exact outside n k h s hn hk hc hs h1
      (lower'.trans (Nat.mul_le_mul_right k (Nat.add_le_add_right h2 1))) lo

open Classical in
private lemma rough_mem {p n : ℕ} {K : Subgroup (ZMod p)ˣ}
    (f : ℕ → (ZMod p)ˣ) (hf : ∀ a ∈ Icc 1 n, (f a : ZMod p) = a)
    (a : ℕ) (ha : a ∈ rough (n.primesLE.filter (fun q => f q ∉ K)) n) : f a ∈ K := by
  have step (b : ℕ) (hb : b ∈ Icc 1 n) (hc : ∀ q ∈ n.primesLE, q ∣ b → f q ∈ K) :
      f b ∈ K := by
    induction b using Nat.recOnMul with
    | zero => simp at hb
    | one =>
      have e : f 1 = 1 := Units.ext (by rw [hf 1 hb,Nat.cast_one,Units.val_one])
      rw [e]
      exact K.one_mem
    | prime q hq => exact hc q (Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hb).2,hq⟩) dvd_rfl
    | mul u v iu iv =>
      obtain ⟨hpos,hle⟩ := mem_Icc.mp hb
      have hu : u ∈ Icc 1 n := mem_Icc.mpr
        ⟨Nat.pos_of_mul_pos_right hpos,(Nat.le_of_dvd hpos (dvd_mul_right u v)).trans hle⟩
      have hv : v ∈ Icc 1 n := mem_Icc.mpr
        ⟨Nat.pos_of_mul_pos_left hpos,(Nat.le_of_dvd hpos (dvd_mul_left v u)).trans hle⟩
      have e : f (u*v) = f u * f v := by
        apply Units.ext
        rw [hf _ hb,Nat.cast_mul,Units.val_mul,hf _ hu,hf _ hv]
      rw [e]
      exact K.mul_mem (iu hu fun q hq h => hc q hq (dvd_mul_of_dvd_left h v))
        (iv hv fun q hq h => hc q hq (dvd_mul_of_dvd_right h u))
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  apply step _ ha
  intro q hq h
  by_contra hout
  exact he q (mem_filter.mpr ⟨hq,hout⟩) h

set_option maxHeartbeats 1200000 in
private lemma large {p : ℕ} [hp : Fact p.Prime] (hn : 12000 ≤ p-1)
    (hmed : p-1 < 65536 → 169*(p-1) < (p-1).primeCounting*(p-1).primeCounting)
    (x : ZMod p) (hx : x ≠ 0) : represents p x := by
  classical
  let n := p-1
  have size : Nat.card (ZMod p)ˣ = n := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp.out]
  let f : ℕ → (ZMod p)ˣ := fun a => if h : (a:ZMod p) ≠ 0 then Units.mk0 _ h else 1
  have hf (a : ℕ) (ha : a ∈ Icc 1 n) : (f a : ZMod p) = a := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp ha
    have h0 : (a:ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun h => (by unfold n at *; omega : a < p).not_ge (Nat.le_of_dvd h1 h)
    simp [f,h0]
  have hinj : Set.InjOn f (Icc 1 n : Finset ℕ) := by
    intro a ha b hb he
    have h := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p).val) he
    have la := (mem_Icc.mp ha).2
    have lb := (mem_Icc.mp hb).2
    simp only [hf a ha,hf b hb,ZMod.val_natCast,
      Nat.mod_eq_of_lt (show a < p by unfold n at *; omega),
      Nat.mod_eq_of_lt (show b < p by unfold n at *; omega)] at h
    exact h
  have sub : n.primesLE ⊆ Icc 1 n := fun q hq =>
    mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hq).2.pos,(Nat.mem_primesLE.mp hq).1⟩
  let A := n.primesLE.image f
  have ca : #A = n.primeCounting := by
    rw [show A = n.primesLE.image f from rfl,
      card_image_of_injOn (hinj.mono sub), Nat.primesLE_card_eq_primeCounting]
  obtain ⟨many,few⟩ := enough n hn hmed
  have full : (univ : Finset (ZMod p)ˣ) ⊆ products A := by
    by_contra hm
    obtain ⟨K,hK,hc⟩ := full_or_sparse A n.sqrt (Nat.le_sqrt.mpr (by unfold n; omega))
      (by rw [size,ca]; exact many) hm
    rw [size] at hc
    let E := n.primesLE.filter (fun q => f q ∉ K)
    have e : E.image f = A \ elts K := by
      ext a
      simp only [E,A,mem_image,mem_filter,mem_sdiff,mem_elts]
      constructor
      · rintro ⟨q,⟨hq,h⟩,rfl⟩
        exact ⟨⟨q,hq,rfl⟩,h⟩
      · rintro ⟨⟨q,hq,rfl⟩,h⟩
        exact ⟨q,⟨hq,h⟩,rfl⟩
    have ce : #(A \ elts K) = #E := by
      rw [← e,card_image_of_injOn (hinj.mono ((filter_subset _ _).trans sub))]
    have bound := card_le_card (inter_subset_right (s₁ := A) (s₂ := elts K))
    have part := card_sdiff_add_card_inter A (elts K)
    rw [card_elts] at bound
    rw [ce,ca] at part
    rw [ce] at hc
    have powle := few _ _ hK hc (by omega)
    have lt := sieve E (fun q hq => (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2) n hn powle
    have le : #(rough E n) ≤ #(elts K) :=
      card_le_card_of_injOn f (fun a ha => mem_elts.mpr (rough_mem f hf a ha))
        (hinj.mono (filter_subset _ _))
    rw [card_elts] at le
    exact lt.not_ge ((Nat.mul_le_mul_left _ le).trans hc)
  obtain ⟨T,hT,he⟩ := prod_mem.mp (full (mem_univ (Units.mk0 x hx)))
  let U := n.primesLE.filter fun a => f a ∈ T
  have e : U.image f = T := by
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hb).2
    · intro ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp (hT ha)
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,ha⟩,rfl⟩
  refine ⟨U,?_,?_⟩
  · intro q hq
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq).1
    exact ⟨pr,by unfold n at *; omega⟩
  rw [← e,prod_image (hinj.mono ((filter_subset _ _).trans sub))] at he
  have h := congrArg (Units.coeHom (ZMod p)) he
  rw [map_prod] at h
  congr 1
  refine Eq.trans (prod_congr rfl ?_) h
  exact fun a ha => (hf a (sub (mem_filter.mp ha).1)).symm

-- Sequence argument adapted from @muhuuh's OeisA167604.conjecture.R1.H1.R1
-- reduction and the corresponding H2 proof in open-math-agents.
open OeisA167604

/-- Residue theorem, weak form: every nonzero residue modulo a prime `p` is, up to sign, a product
of distinct primes below `p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ x : ZMod p, x ≠ 0 →
    ∃ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ q < p) ∧ (∏ q ∈ T, (q : ZMod p)) ^ 2 = x ^ 2

/-- Structure of Chua's sequence: `product m` is squarefree and its prime divisors are exactly
the terms `a 1, …, a m`. -/
def H2 : Prop :=
  ∀ m : ℕ, Squarefree (product m) ∧
    ∀ q : ℕ, q.Prime → (q ∣ product m ↔ ∃ i, 1 ≤ i ∧ i ≤ m ∧ a i = q)

/-- A prime dividing a squarefree `N` divides no `e + N / e` with `e ∣ N`. -/
theorem not_dvd_shift {N r e : ℕ} (hN : Squarefree N) (hr : r.Prime) (hrN : r ∣ N) (he : e ∣ N) :
    ¬ r ∣ e + N / e := by
  intro hre
  have hmul : e * (N / e) = N := Nat.mul_div_cancel' he
  have hboth : r ∣ e ∧ r ∣ N / e := by
    rcases (Nat.Prime.dvd_mul hr).1 (hmul ▸ hrN) with h | h
    · exact ⟨h, (Nat.dvd_add_right h).1 hre⟩
    · exact ⟨(Nat.dvd_add_left h).1 hre, h⟩
  have hrr : r * r ∣ N := hmul ▸ Nat.mul_dvd_mul hboth.1 hboth.2
  exact hr.one_lt.ne' (Nat.isUnit_iff.mp (hN r hrr))

private theorem structure_result : H2 := by
  intro m
  induction m with
  | zero =>
    refine ⟨by simp [product], fun q hq => ?_⟩
    simp only [product, Nat.dvd_one]
    constructor
    · intro h
      exact absurd h hq.one_lt.ne'
    · rintro ⟨i, hi1, hi0, -⟩
      omega
  | succ m ih =>
    obtain ⟨hsqf, hdiv⟩ := ih
    have hN0 : product m ≠ 0 := hsqf.ne_zero
    have hprod : product (m + 1) =
        product m * Nat.minFac (∏ e ∈ (product m).divisors, (e + product m / e)) := rfl
    have ha : a (m + 1) = Nat.minFac (∏ e ∈ (product m).divisors, (e + product m / e)) := rfl
    have h1P : 1 + product m ∣ ∏ e ∈ (product m).divisors, (e + product m / e) := by
      have := Finset.dvd_prod_of_mem (fun e => e + product m / e)
        (Nat.mem_divisors.2 ⟨one_dvd (product m), hN0⟩)
      simpa using this
    have hP1 : (∏ e ∈ (product m).divisors, (e + product m / e)) ≠ 1 := by
      intro h
      rw [h] at h1P
      have := Nat.le_of_dvd one_pos h1P
      have : 1 ≤ product m := Nat.one_le_iff_ne_zero.mpr hN0
      omega
    have hr := Nat.minFac_prime hP1
    have hrN : ¬ Nat.minFac (∏ e ∈ (product m).divisors, (e + product m / e)) ∣ product m := by
      intro hrN
      obtain ⟨e, he, hre⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 (Nat.minFac_dvd _)
      exact not_dvd_shift hsqf hr hrN
        (Nat.mem_divisors.1 he).1 hre
    rw [hprod]
    refine ⟨?_, fun q hq => ?_⟩
    · rw [Nat.squarefree_mul (((Nat.Prime.coprime_iff_not_dvd hr).2 hrN).symm)]
      exact ⟨hsqf, hr.prime.squarefree⟩
    · rw [Nat.Prime.dvd_mul hq, hdiv q hq, Nat.prime_dvd_prime_iff_eq hq hr]
      constructor
      · rintro (⟨i, hi1, him, hai⟩ | hqr)
        · exact ⟨i, hi1, by omega, hai⟩
        · exact ⟨m + 1, by omega, le_refl _, by rw [ha, hqr]⟩
      · rintro ⟨i, hi1, him, hai⟩
        rcases Nat.lt_or_ge i (m + 1) with h | h
        · exact Or.inl ⟨i, hi1, by omega, hai⟩
        · have hi : i = m + 1 := by omega
          subst hi
          exact Or.inr (by rw [← hai, ha])

private theorem capture : H1 → H2 → OMA.R_OeisA167604_conjecture_R1.H1 := by
  intro hres hstr p m hp _h7 hcov hsq
  obtain ⟨x, hx⟩ := hsq
  obtain ⟨hsqf, hdiv⟩ := hstr m
  have hN0 : product m ≠ 0 := hsqf.ne_zero
  by_cases hpN : p ∣ product m
  · exact Or.inl ((hdiv p hp).1 hpN)
  right
  have : Fact p.Prime := ⟨hp⟩
  -- `x ^ 2 + N ≡ 0 (mod p)`
  have hxN : ((x : ZMod p)) ^ 2 + (product m : ZMod p) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (x ^ 2 + product m) p).2 hx
    push_cast at h
    exact h
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_add] at hxN
    exact hpN ((ZMod.natCast_eq_zero_iff _ p).1 hxN)
  obtain ⟨T, hT, hTsq⟩ := hres p hp (x : ZMod p) hx0
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ∏ q ∈ T, q := ⟨_, rfl⟩
  -- `d ∣ N`
  have hdN : d ∣ product m := by
    rw [hd]
    apply Finset.prod_primes_dvd
    · intro q hq
      exact (hT q hq).1.prime
    · intro q hq
      exact (hdiv q (hT q hq).1).2 (hcov q (hT q hq).2 (hT q hq).1)
  -- `p ∤ d`
  have hpd : ¬ p ∣ d := by
    intro h
    rw [hd] at h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
    have hqp := (hT q hq).2
    have := (Nat.prime_dvd_prime_iff_eq hp (hT q hq).1).1 hpq
    omega
  -- `p ∣ d + N / d`
  have hmul : d * (d + product m / d) = d ^ 2 + product m := by
    rw [mul_add, Nat.mul_div_cancel' hdN, sq]
  have hpsum : p ∣ d + product m / d := by
    have h2 : p ∣ d ^ 2 + product m := by
      apply (ZMod.natCast_eq_zero_iff _ p).1
      have hdcast : ((d : ℕ) : ZMod p) = ∏ q ∈ T, (q : ZMod p) := by
        rw [hd, Nat.cast_prod]
      rw [Nat.cast_add, Nat.cast_pow, hdcast, hTsq]
      exact hxN
    rw [← hmul] at h2
    exact ((Nat.Prime.dvd_mul hp).1 h2).resolve_left hpd
  -- the product defining `next N`
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ∏ e ∈ (product m).divisors, (e + product m / e) := ⟨_, rfl⟩
  have hpP : p ∣ P := by
    rw [hP]
    exact hpsum.trans (Finset.dvd_prod_of_mem (fun e => e + product m / e)
      (Nat.mem_divisors.2 ⟨hdN, hN0⟩))
  have hnext : a (m + 1) = Nat.minFac P := by
    rw [hP]
    rfl
  rw [hnext]
  have hP1 : P ≠ 1 := by
    intro h
    rw [h] at hpP
    exact hp.one_lt.ne' (Nat.dvd_one.1 hpP)
  have hle : Nat.minFac P ≤ p := Nat.minFac_le_of_dvd hp.two_le hpP
  have hr : (Nat.minFac P).Prime := Nat.minFac_prime hP1
  have hge : p ≤ Nat.minFac P := by
    by_contra! hlt
    have hdvd : Nat.minFac P ∣ ∏ e ∈ (product m).divisors, (e + product m / e) :=
      hP ▸ Nat.minFac_dvd P
    obtain ⟨e, he, hre⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 hdvd
    have hrN : Nat.minFac P ∣ product m := (hdiv _ hr).2 (hcov _ hlt hr)
    exact not_dvd_shift hsqf hr hrN (Nat.mem_divisors.1 he).1 hre
  omega


private theorem residue : H1 := by
  intro p hp x hx
  letI : Fact p.Prime := ⟨hp⟩
  change represents p x
  by_cases h : 12000 ≤ p-1
  · exact large h (medium (p-1) h) x hx
  rcases hp.eq_two_or_odd with rfl | odd
  · refine ⟨∅,by simp,?_⟩
    have e := ZMod.pow_card_sub_one_eq_one hx
    norm_num at e
    simp [e]
  have h2 := hp.two_le
  have hp3 : 3 ≤ p := by omega
  obtain ⟨c,hc⟩ := small_band p hp (Nat.odd_iff.mpr odd) hp3 (by omega)
  exact row_sound hp3 (by omega) c hc x hx

end ChuaCapture

theorem OMA.solution : OMA.R_OeisA167604_conjecture_R1.H1 :=
  ChuaCapture.capture ChuaCapture.residue ChuaCapture.structure_result
