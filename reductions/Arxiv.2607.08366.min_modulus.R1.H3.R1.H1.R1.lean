import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H3_R1

-- Reduction Arxiv.2607.08366.min_modulus.R1.H3.R1.H1.R1 of step Arxiv.2607.08366.min_modulus.R1.H3.R1.H1
-- Credit: @Eloitor

/-!
# Two successive parity extensions in the unique multiset-sum problem

The two initial six-point cases, modulo 48 and 56, are proved here by
finite certificates. A unit difference exists by the anchored subset
bound applied to the two prime divisors. Normalize this pair to 0 and 1
and sort. Each certificate packs five small multiplicities per witness.
Prefix witnesses have final multiplicities one and work for every
completion. The kernel checks the size, modular sum and nontriviality
of every witness, with the remaining multiplicity placed at zero.

Write the modulus as 2^(j+1) times M, with M = 2^s - 1. When doubling is
injective, the projection to half the modulus labels the points uniquely.
Any nontrivial rival for the projected sum must therefore change the
original sum by exactly half the modulus. The first two hypotheses ask for
obstructions to these changes when each parity occurs at least twice.
The even case uses the column parity certificate of @Johnzz4-bot (project
note 538108), expressed directly in the smaller group.

Otherwise remove the unique point of minority parity and divide the rest
by two after translation. Both validity and injectivity under doubling
descend. If this happens twice at the last two levels, each positive k
gives a missing sum of length s - 2k by trying the exceptional point
2k+1 times. The third hypothesis asks for doubling closure up to
translation at the odd endpoint under these missing-sum conditions.

The obstruction to two consecutive extensions of such a closed set is
unconditional. Splitting a coin into two equal halves proves injectivity
of nonempty subset sums. Counting then fills the entire Mersenne group.
This forces the first exceptional point to have order two after centering
and rules out the next extension by a repeated-point representation.

Background: Fonollosa, arXiv:2607.08366, and Hsieh, doi:10.5281/zenodo.24926640.
The anchored subset injection below is due to @kyka776, note 56429.
-/
namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1

open Finset Arxiv.«2607.08366»
open OMA.R_Arxiv_2607_08366_min_modulus_R1 (isValidMod_subset)

-- Passing between a group of even order and its subgroup of doubles.
lemma embedding (M : ℕ) :
    ∃ e : ZMod M →+ ZMod (2*M), Function.Injective e ∧
      ∀ a : ZMod (2*M), e (ZMod.castHom (dvd_mul_left M 2) (ZMod M) a) = 2*a := by
  let f : ℤ →+ ZMod (2*M) := (2 : ℕ) • Int.castAddHom _
  have hf (a : ℤ) : f a = 2*(a : ZMod (2*M)) := by simp [f, two_smul, two_mul]
  have hz : f M = 0 := by
    rw [hf, Int.cast_natCast]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (2*M)
  refine ⟨ZMod.lift M ⟨f,hz⟩, ?_, ?_⟩
  · rw [ZMod.lift_injective]
    intro a ha
    change f a = 0 at ha
    rw [hf, ← Int.cast_ofNat (n := 2), ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at ha
    exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp ha
  · intro a
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    rw [map_intCast, ZMod.lift_coe]
    exact hf z

lemma pull_valid {M N : ℕ} (e : ZMod M →+ ZMod N) (hi : Function.Injective e)
    (c : ZMod N) (B : Finset (ZMod M)) (A : Finset (ZMod N))
    (sub : B.image (fun b => e b + c) ⊆ A) (hv : IsValidMod A) :
    IsValidMod B := by
  classical
  let g := fun b => e b + c
  have ig : Function.Injective g := fun _ _ h => hi (add_right_cancel h)
  intro m hm he x hx
  let k := Function.extend g m (fun _ => 0)
  have hk (b) : k (g b) = m b := ig.extend_apply ..
  have H : IsValidMod (B.image g) := isValidMod_subset sub hv
  have size : ∑ a ∈ B.image g, k a = #(B.image g) := by
    rw [sum_image ig.injOn, card_image_of_injective _ ig]
    simp only [hk,hm]
  have total : ∑ a ∈ B.image g, (k a : ZMod N)*a = ∑ a ∈ B.image g, a := by
    rw [sum_image ig.injOn, sum_image ig.injOn]
    simp only [hk, g, mul_add, sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hm, sum_const,
      nsmul_eq_mul]
    have h := congrArg e he
    simp only [map_sum, ← nsmul_eq_mul, map_nsmul] at h
    simpa only [nsmul_eq_mul,h]
      using congrArg (fun z => z + (#B : ZMod N)*c) h
  exact (hk x).symm.trans (H k size total _ (mem_image_of_mem g hx))


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Arxiv.2607.08366.min_modulus.R1.H3.R1.lean#L21-L83 (via LTS Wiki)
private lemma anchored_subset_sums {N : ℕ} {A : Finset (ZMod N)} {z : ZMod N}
    (hz : z ∈ A) (hA : IsValidMod A) :
    Set.InjOn (fun B : Finset (ZMod N) => ∑ a ∈ B, (a - z))
      (↑(A.erase z).powerset : Set (Finset (ZMod N))) := by
  classical
  intro B hB C hC heq
  wlog hcard : #B ≤ #C generalizing B C
  · exact (this hC hB heq.symm (by omega)).symm
  have hB : B ⊆ A.erase z := mem_powerset.mp hB
  have hC : C ⊆ A.erase z := mem_powerset.mp hC
  change ∑ a ∈ B, (a - z) = ∑ a ∈ C, (a - z) at heq
  let q (T : Finset (ZMod N)) (a : ZMod N) : ℕ := if a ∈ T then 1 else 0
  let e (a : ZMod N) : ℕ := if a = z then #C - #B else 0
  let m (a : ZMod N) : ℕ := (1 - q C a) + q B a + e a
  have hp (a) : m a + q C a = 1 + q B a + e a := by
    by_cases ha : a ∈ C <;> simp [m, q, ha, add_left_comm, add_comm]
  have hq (T : Finset (ZMod N)) (hTA : T ⊆ A) : ∑ a ∈ A, q T a = #T := by
    calc
      _ = ∑ a ∈ T, q T a := (sum_subset hTA (fun a _ h => by simp [q, h])).symm
      _ = #T := by simp [q]
  have he : ∑ a ∈ A, e a = #C - #B := by
    rw [sum_eq_single_of_mem z hz (fun a _ h => by simp [e, h])]
    simp [e]
  have hn : ∑ a ∈ A, m a = #A := by
    have h := sum_congr (s₁ := A) rfl (fun a _ => hp a)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h
    rw [hq C (hC.trans (erase_subset _ _)), hq B (hB.trans (erase_subset _ _)), he] at h
    omega
  have hweight (T : Finset (ZMod N)) (hTA : T ⊆ A) :
      ∑ a ∈ A, (q T a : ZMod N) * (a - z) = ∑ a ∈ T, (a - z) := by
    calc
      _ = ∑ a ∈ T, (q T a : ZMod N) * (a - z) :=
        (sum_subset hTA (fun a _ h => by simp [q, h])).symm
      _ = _ := sum_congr rfl (fun a h => by simp [q, h])
  have hew : ∑ a ∈ A, (e a : ZMod N) * (a - z) = 0 := by
    apply sum_eq_zero
    intro a _
    by_cases h : a = z <;> simp [e, h]
  have hshift : ∑ a ∈ A, (m a : ZMod N) * (a - z) = ∑ a ∈ A, (a - z) := by
    have h := sum_congr (s₁ := A) rfl
      (fun a _ => congrArg (fun k : ℕ => (k : ZMod N) * (a - z)) (hp a))
    push_cast at h
    simp only [add_mul, sum_add_distrib, one_mul] at h
    rw [hweight C (hC.trans (erase_subset _ _)), hweight B (hB.trans (erase_subset _ _)),
      hew, add_zero, heq] at h
    exact add_right_cancel h
  have hw : ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, hn, sum_const,
      nsmul_eq_mul] at hshift
    exact sub_left_inj.mp hshift
  have hall := hA m hn hw
  ext a
  by_cases hb : a ∈ B <;> by_cases hc : a ∈ C
  · simp [hb, hc]
  · have hA' := mem_of_mem_erase (hB hb)
    have hne := ne_of_mem_erase (hB hb)
    have hh := hall a hA'
    simp [m, q, e, hb, hc, hne] at hh
  · have hA' := mem_of_mem_erase (hC hc)
    have hne := ne_of_mem_erase (hC hc)
    have hh := hall a hA'
    simp [m, q, e, hb, hc, hne] at hh
  · simp [hb, hc]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.lean#L30-L49 (via LTS Wiki)
theorem word_counts {N : ℕ} (A : Finset (ZMod N)) (w : List (ZMod N))
    (hs : ∀ x∈w, x∈A) :
    (∑ x∈A,w.count x)=w.length ∧ (∑ x∈A,(w.count x : ZMod N)*x)=w.sum := by
  induction w with
  | nil => simp
  | cons z w ih =>
    have hz : z∈A := hs z (by simp)
    obtain ⟨h₁,h₂⟩ := ih fun x hx => hs x (by simp [hx])
    constructor
    · simp only [List.count_cons,List.length_cons,beq_iff_eq,Finset.sum_add_distrib,h₁]
      simp [hz]
    · simp only [List.count_cons,List.sum_cons,beq_iff_eq,Nat.cast_add,add_mul,
        Finset.sum_add_distrib,h₂]
      simp [apply_ite,ite_mul,hz,add_comm]

private theorem sum_elements {N : ℕ} (S : Finset (ZMod N)) :
    S.toList.sum = ∑ x ∈ S, x := by
  calc S.toList.sum = (S.toList.map id).sum := by simp
       _ = ∑ x ∈ S.toList.toFinset, id x := (List.sum_toFinset id S.nodup_toList).symm
       _ = _ := by simp

lemma valid_word {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (w : List (ZMod N)) (hw : ∀ a ∈ w, a ∈ A)
    (hl : w.length = #A) (hs : w.sum = ∑ a ∈ A, a) : w.Nodup := by
  obtain ⟨len, tot⟩ := word_counts A w hw
  rw [List.nodup_iff_count_le_one]
  intro a
  by_cases ha : a ∈ A
  · exact le_of_eq (hv _ (len.trans hl) (tot.trans hs) a ha)
  · rw [List.count_eq_zero_of_not_mem (fun h => ha (hw a h))]
    decide

lemma parity_peel {M : ℕ} (hm : 0 < M) (A : Finset (ZMod (2*M)))
    (hv : IsValidMod A) (hi : Set.InjOn (fun a => 2*a) (A : Set (ZMod (2*M))))
    (big : M < 2^(#A-1)) (p : ZMod 2)
    (small : #(A.filter fun a => ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) a ≠ p) ≤ 1) :
    ∃ B : Finset (ZMod M), #B + 1 = #A ∧ IsValidMod B ∧
      Set.InjOn (fun a => 2*a) (B : Set (ZMod M)) ∧
      ∃ (e : ZMod M →+ ZMod (2*M)) (c x : ZMod (2*M)),
        Function.Injective e ∧ (∀ a, e (ZMod.castHom (dvd_mul_left M 2) (ZMod M) a) = 2*a) ∧
        ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) x ≠ 0 ∧
        A = insert (x+c) (B.image fun a => e a + c) := by
  classical
  let : NeZero M := ⟨hm.ne'⟩
  let : NeZero (2*M) := ⟨by omega⟩
  let bit := ZMod.castHom (dvd_mul_right 2 M) (ZMod 2)
  let π := ZMod.castHom (dvd_mul_left M 2) (ZMod M)
  obtain ⟨e, ie, he⟩ := embedding M
  obtain ⟨c,hc⟩ := ZMod.castHom_surjective (dvd_mul_right 2 M) p
  let g := fun a => e a + c
  have ig : Function.Injective g := fun _ _ h => ie (add_right_cancel h)
  let B := (univ : Finset (ZMod M)).filter fun a => g a ∈ A
  have img : B.image g = A.filter fun a => bit a = p := by
    ext a
    constructor
    · rintro ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      refine mem_filter.mpr ⟨(mem_filter.mp hb).2, ?_⟩
      obtain ⟨u,rfl⟩ := ZMod.castHom_surjective (dvd_mul_left M 2) b
      dsimp only [g]
      rw [he,map_add,map_mul,map_ofNat,show (2 : ZMod 2) = 0 by decide,zero_mul,zero_add]
      exact hc
    · intro ha
      obtain ⟨ha,hp⟩ := mem_filter.mp ha
      have even : bit (a-c) = 0 := by rw [map_sub,hp,show bit c = p from hc,sub_self]
      have hval : 2 ∣ (a-c).val := by
        rw [← ZMod.natCast_eq_zero_iff, ← map_natCast bit, ZMod.natCast_zmod_val]
        exact even
      obtain ⟨k,hk⟩ := hval
      have hg : g (π (k : ZMod (2*M))) = a := by
        have h := ZMod.natCast_zmod_val (a-c)
        rw [hk,Nat.cast_mul,Nat.cast_ofNat] at h
        exact (show e (π (k : ZMod (2*M))) + c = a by rw [show e (π _) = _ from he _,h,sub_add_cancel])
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hg.symm ▸ ha⟩,hg⟩
  have sub : B.image g ⊆ A := img ▸ filter_subset _ _
  have vb := pull_valid e ie c B A sub hv
  have ib : Set.InjOn (fun a => 2*a) (B : Set (ZMod M)) := by
    intro a ha b hb eq
    apply ig
    apply hi (sub (mem_image_of_mem g ha)) (sub (mem_image_of_mem g hb))
    have h := congrArg e eq
    simp only [two_mul,map_add] at h
    dsimp [g]
    linear_combination h
  let D := A.filter fun a => bit a ≠ p
  have sizes : #B + #D = #A := by
    rw [← card_image_of_injective B ig,img]
    exact card_filter_add_card_filter_not ..
  have sd : #D ≤ 1 := small
  have one : #D = 1 := by
    by_contra hn
    have card : #B = #A := by omega
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #B by
      by_contra! h
      rw [← card,show #B = 0 by omega] at big
      simp at big
      omega)
    have bound := ((B.erase z).powerset.image (fun S => ∑ a ∈ S, (a-z))).card_le_univ
    rw [card_image_of_injOn (anchored_subset_sums hz vb), card_powerset,
      card_erase_of_mem hz, card, ZMod.card] at bound
    omega
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  have na := (mem_filter.mp (show a ∈ D by rw [ha]; simp)).2
  refine ⟨B,by omega,vb,ib,e,c,a-c,ie,he,?_,?_⟩
  · change bit (a-c) ≠ 0
    rwa [map_sub,show bit c = p from hc,sub_ne_zero]
  · change A = insert (a-c+c) (B.image g)
    rw [sub_add_cancel,img,← singleton_union,← ha,union_comm]
    exact (filter_union_filter_not_eq ..).symm

-- Any nonempty word on a doubling orbit may be lengthened by one.
-- The last split leaves a repeated entry, so the new word is never squarefree.
lemma split_word {N : ℕ} (B : Finset (ZMod N)) (closed : ∀ a ∈ B, ∃ b ∈ B, a = 2*b)
    (w : List (ZMod N)) (hw : ∀ a ∈ w, a ∈ B) (hn : w ≠ [])
    (k : ℕ) (hk : w.length < k) :
    ∃ u : List (ZMod N), (∀ a ∈ u, a ∈ B) ∧ u.length = k ∧ u.sum = w.sum ∧ ¬ u.Nodup := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨v,hv,len,total⟩ : ∃ v : List (ZMod N),
        (∀ a ∈ v, a ∈ B) ∧ v.length = k ∧ v.sum = w.sum := by
      by_cases h : w.length < k
      · obtain ⟨v,hv,l,t,_⟩ := ih h
        exact ⟨v,hv,l,t⟩
      exact ⟨w,hw,by omega,rfl⟩
    cases v with
    | nil =>
      simp only [List.length_nil] at len
      exact (hn (List.length_eq_zero_iff.mp (by omega))).elim
    | cons a v =>
      obtain ⟨b,hb,rfl⟩ := closed a (hv a (by simp))
      refine ⟨b::b::v,?_,by simp [← len],?_,by simp⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl|rfl|hx
        · exact hb
        · exact hb
        · exact hv x (by simp [hx])
      · simpa only [List.sum_cons,two_mul,add_assoc] using total

lemma orbit_inj {N : ℕ} (B : Finset (ZMod N)) (hv : IsValidMod B)
    (closed : ∀ a ∈ B, ∃ b ∈ B, a = 2*b)
    (S T : Finset (ZMod N)) (hs : S ⊆ B) (ht : T ⊆ B)
    (ns : S.Nonempty) (nt : T.Nonempty)
    (h : ∑ a ∈ S, a = ∑ a ∈ T, a) : S = T := by
  wlog le : #S ≤ #T generalizing S T
  · exact (this T S ht hs nt ns h.symm (by omega)).symm
  have sw : ∀ a ∈ S.toList, a ∈ B := fun a ha => hs (mem_toList.mp ha)
  have vn (w : List (ZMod N)) (hw : ∀ a ∈ w, a ∈ B) (l : w.length = #T)
      (e : w.sum = S.toList.sum) : (w ++ (B \ T).toList).Nodup := by
    apply valid_word hv
    · intro a ha
      rcases List.mem_append.mp ha with m|m
      · exact hw _ m
      · exact (mem_sdiff.mp (mem_toList.mp m)).1
    · rw [List.length_append,l,length_toList,add_comm,card_sdiff_add_card_eq_card ht]
    · rw [List.sum_append,e,sum_elements,sum_elements,h,add_comm,sum_sdiff ht]
  by_cases lt : #S < #T
  · obtain ⟨u,hu,l,t,n⟩ := split_word B closed S.toList sw
      (by simpa using ns.ne_empty) #T (by simpa)
    exact (n (List.nodup_append.mp (vn u hu l t)).1).elim
  have dis := (List.nodup_append.mp (vn S.toList sw (by rw [length_toList]; omega) rfl)).2.2
  apply eq_of_subset_of_card_le _ (by omega)
  intro x hx
  by_contra hn
  exact dis x (mem_toList.mpr hx) x (mem_toList.mpr (mem_sdiff.mpr ⟨hs hx,hn⟩)) rfl

lemma orbit_cover {M : ℕ} (hm : 0 < M) (B : Finset (ZMod M)) (hv : IsValidMod B)
    (closed : ∀ a ∈ B, ∃ b ∈ B, a = 2*b) (card : 2^#B = M+1) (z : ZMod M) :
    ∃ S : Finset (ZMod M), S ⊆ B ∧ S.Nonempty ∧ ∑ a ∈ S, a = z := by
  let : NeZero M := ⟨hm.ne'⟩
  let U := B.powerset.erase ∅
  let f := fun S : Finset (ZMod M) => ∑ a ∈ S, a
  have aux (S) (hs : S ∈ U) : S ⊆ B ∧ S.Nonempty :=
    ⟨mem_powerset.mp (mem_of_mem_erase hs),nonempty_iff_ne_empty.mpr (ne_of_mem_erase hs)⟩
  have inj : Set.InjOn f (U : Set (Finset (ZMod M))) := by
    intro S hs T ht eq
    exact orbit_inj B hv closed S T (aux S hs).1 (aux T ht).1 (aux S hs).2 (aux T ht).2 eq
  have all : U.image f = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn inj, ZMod.card]
    dsimp [U]
    rw [card_erase_of_mem (by simp),card_powerset,card,Nat.add_sub_cancel]
  obtain ⟨S,hS,e⟩ := mem_image.mp (show z ∈ U.image f by rw [all]; simp)
  exact ⟨S,(aux S hS).1,(aux S hS).2,e⟩

lemma bit_zero {M : ℕ} (e : ZMod M →+ ZMod (2*M))
    (he : ∀ a, e (ZMod.castHom (dvd_mul_left M 2) (ZMod M) a) = 2*a) (b : ZMod M) :
    ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) (e b) = 0 := by
  obtain ⟨a,rfl⟩ := ZMod.castHom_surjective (dvd_mul_left M 2) b
  rw [he,map_mul,map_ofNat,show (2 : ZMod 2) = 0 by decide,zero_mul]

-- Use 2k+1 copies of the exceptional point for each positive k.
-- Thus a lift forces a hole in a sumset of the projected class.
lemma lift_hole {M : ℕ} (B : Finset (ZMod M)) (_hb : 2 ≤ #B)
    (e : ZMod M →+ ZMod (2*M)) (ie : Function.Injective e)
    (he : ∀ a, e (ZMod.castHom (dvd_mul_left M 2) (ZMod M) a) = 2*a)
    (c x : ZMod (2*M)) (hx : ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) x ≠ 0)
    (A : Finset (ZMod (2*M))) (ha : A = insert (x+c) (B.image fun a => e a + c))
    (hv : IsValidMod A) (hi : Set.InjOn (fun a => 2*a) (A : Set (ZMod (2*M)))) :
    ∃ z : ZMod M, e z = 2*x ∧ (∀ b ∈ B, z ≠ 2*b) ∧
      ∀ k : ℕ, 0 < k → ∀ w : List (ZMod M), (∀ a ∈ w, a ∈ B) → w.length + 2*k = #B →
        w.sum ≠ (∑ a ∈ B, a) - k • z := by
  classical
  subst A
  let g := fun a => e a + c
  have ig : Function.Injective g := fun _ _ h => ie (add_right_cancel h)
  have nx (a) : x ≠ e a := fun h => hx (by rw [h,bit_zero e he])
  have ne : x+c ∉ B.image g := by
    intro h
    obtain ⟨a,_,eq⟩ := mem_image.mp h
    exact nx a (add_right_cancel eq.symm)
  refine ⟨_,he x,?_,?_⟩
  · intro b h eq
    have h2 := congrArg e eq
    rw [he, two_mul b, map_add] at h2
    apply nx b
    suffices x+c = e b+c from add_right_cancel this
    apply hi (mem_insert_self ..) (mem_insert_of_mem (mem_image_of_mem g h))
    dsimp [g]
    linear_combination h2
  · intro k hk w hw l t
    let u := List.replicate (2*k+1) (x+c) ++ w.map g
    have su : ∀ a ∈ u, a ∈ insert (x+c) (B.image g) := by
      intro a h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
        exact mem_insert_self ..
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact mem_insert_of_mem (mem_image_of_mem g (hw _ hb))
    have lu : u.length = #(insert (x+c) (B.image g)) := by
      rw [card_insert_of_notMem ne,card_image_of_injective _ ig]
      simp only [u,List.length_append,List.length_replicate,List.length_map]
      omega
    have translate (v : List (ZMod M)) : (v.map g).sum = e v.sum + v.length • c := by
      induction v with
      | nil => simp
      | cons a v ih =>
        rw [List.map_cons,List.sum_cons,ih,List.sum_cons,map_add,List.length_cons,succ_nsmul]
        dsimp only [g]
        abel
    have tu : u.sum = ∑ a ∈ insert (x+c) (B.image g), a := by
      rw [sum_insert ne,sum_image ig.injOn]
      have times : k • (2*x) = (2*k) • x := by rw [mul_comm 2 k,mul_smul,two_smul,two_mul x]
      dsimp only [u]
      rw [List.sum_append,List.sum_replicate,translate,t,map_sub,map_nsmul,he,times,
        smul_add,succ_nsmul x,succ_nsmul c,map_sum]
      simp only [g,sum_add_distrib,sum_const,← l,add_nsmul]
      abel
    have nd := valid_word hv u su lu tu
    have bad := (List.nodup_append.mp nd).1
    obtain ⟨j,hj⟩ : ∃ j, 2*k+1 = j+2 := ⟨2*k-1,by omega⟩
    rw [hj,List.replicate_succ,List.replicate_succ] at bad
    simp at bad

lemma orbit_word {M : ℕ} (hm : 0 < M) (C : Finset (ZMod M)) (hv : IsValidMod C)
    (closed : ∀ a ∈ C, ∃ b ∈ C, a = 2*b) (card : 2^#C = M+1)
    (z : ZMod M) (nz : z ≠ 0) (k : ℕ) (hk : #C ≤ k + 1 ∨
      (#C ≤ k + 2 ∧ ∀ a ∈ C, z ≠ a)) :
    ∃ w : List (ZMod M), (∀ a ∈ w, a ∈ C) ∧ w.length = k ∧ w.sum = (∑ a ∈ C, a) - z := by
  obtain ⟨S,hs,ns,e⟩ := orbit_cover hm C hv closed card ((∑ a ∈ C, a) - z)
  have diff : ∑ a ∈ C \ S, a = z := by
    have h := sum_sdiff hs (f := fun a => a)
    linear_combination h - e
  have bound : #S ≤ k := by
    have c := card_sdiff_add_card_eq_card hs
    have pos : 0 < #(C \ S) := by
      by_contra! h
      rw [card_eq_zero.mp (by omega : #(C \ S) = 0),sum_empty] at diff
      exact nz diff.symm
    rcases hk with h | ⟨h,no⟩
    · omega
    by_contra! gt
    obtain ⟨a,ha⟩ := card_eq_one.mp (show #(C \ S) = 1 by omega)
    rw [ha,sum_singleton] at diff
    exact no a (mem_sdiff.mp (show a ∈ C \ S by rw [ha]; simp)).1 diff.symm
  have sw : ∀ a ∈ S.toList, a ∈ C := fun a ha => hs (mem_toList.mp ha)
  rcases bound.eq_or_lt with l|l
  · exact ⟨S.toList,sw,by simpa,by rwa [sum_elements]⟩
  obtain ⟨u,hu,lu,tu,_⟩ := split_word C closed S.toList sw
    (by simpa using ns.ne_empty) k (by simpa)
  exact ⟨u,hu,lu,by rwa [tu,sum_elements]⟩

lemma even_preimage {M : ℕ} [NeZero (2*M)] (e : ZMod M →+ ZMod (2*M))
    (he : ∀ a, e (ZMod.castHom (dvd_mul_left M 2) (ZMod M) a) = 2*a)
    (y : ZMod (2*M)) (hy : ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) y = 0) :
    ∃ z, e z = y := by
  have hval : 2 ∣ y.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom (dvd_mul_right 2 M) (ZMod 2)),
      ZMod.natCast_zmod_val]
    exact hy
  obtain ⟨k,hk⟩ := hval
  have h := ZMod.natCast_zmod_val y
  rw [hk,Nat.cast_mul,Nat.cast_ofNat] at h
  exact ⟨_,(he k).trans h⟩

-- A first extension of a doubling orbit forces the extra point to have
-- order two after centering. A second extension then has no available hole.
lemma two_levels {M : ℕ} (hm : 0 < M) (C : Finset (ZMod M)) (hc : 2 ≤ #C)
    (vc : IsValidMod C) (closed : ∀ a ∈ C, ∃ b ∈ C, a = 2*b)
    (card : 2^#C = M+1)
    (e : ZMod M →+ ZMod (2*M)) (ie : Function.Injective e)
    (he : ∀ a, e (ZMod.castHom (dvd_mul_left M 2) (ZMod M) a) = 2*a)
    (c x : ZMod (2*M)) (hx : ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) x ≠ 0)
    (B : Finset (ZMod (2*M))) (hb : B = insert (x+c) (C.image fun a => e a + c))
    (vb : IsValidMod B) (ib : Set.InjOn (fun a => 2*a) (B : Set (ZMod (2*M))))
    (z : ZMod (2*M)) (hz : ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) z ≠ 0)
    (hole : ∀ w : List (ZMod (2*M)), (∀ a ∈ w, a ∈ B) → w.length + 2 = #B →
      w.sum ≠ (∑ a ∈ B, a) - z) : False := by
  let : NeZero (2*M) := ⟨by omega⟩
  let g := fun a => e a + c
  have ig : Function.Injective g := fun _ _ h => ie (add_right_cancel h)
  have nx (a) : x ≠ e a := fun h => hx (by rw [h,bit_zero e he])
  have ne : x+c ∉ C.image g := by
    intro h
    obtain ⟨a,_,eq⟩ := mem_image.mp h
    exact nx a (add_right_cancel eq.symm)
  have xb : x+c ∈ B := hb.symm ▸ mem_insert_self ..
  have nb : #B = #C+1 := by rw [hb,card_insert_of_notMem ne,card_image_of_injective _ ig]
  have sumB : ∑ b ∈ B, b = x + e (∑ a ∈ C, a) + (#C+1 : ℕ) • c := by
    rw [hb,sum_insert ne,sum_image ig.injOn,map_sum,succ_nsmul]
    simp only [g,sum_add_distrib,sum_const]
    abel
  have dx : 2*x = 0 := by
    obtain ⟨y,ey,avoid,miss⟩ := lift_hole C hc e ie he c x hx B hb vb ib
    by_cases h : y = 0
    · rw [← ey,h,map_zero]
    obtain ⟨w,hw,l,t⟩ := orbit_word hm C vc closed card y h (#C-2)
      (Or.inr ⟨by omega,by
        intro a ha
        obtain ⟨b,hb',rfl⟩ := closed a ha
        exact avoid b hb'⟩)
    exact (miss 1 (by decide) w hw (by omega) (by simpa using t)).elim
  have zz : z = x + 2*c := by
    by_contra hn
    let bit := ZMod.castHom (dvd_mul_right 2 M) (ZMod 2)
    have even : bit (z-x-2*c) = 0 := by
      have eq : bit z = bit x := (show ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u = v by decide) _ _ hz hx
      rw [map_sub,map_sub,map_mul,map_ofNat,eq,show (2 : ZMod 2) = 0 by decide]
      simp
    obtain ⟨y,ey⟩ := even_preimage e he _ even
    have ny : y ≠ 0 := by
      intro h
      rw [h,map_zero] at ey
      apply hn
      linear_combination -ey
    obtain ⟨w,hw,l,t⟩ := orbit_word hm C vc closed card y ny (#C-1) (Or.inl (by omega))
    apply hole (w.map g)
    · intro a ha
      obtain ⟨b,hb',rfl⟩ := List.mem_map.mp ha
      rw [hb]
      exact mem_insert_of_mem (mem_image_of_mem g (hw _ hb'))
    · rw [List.length_map]; omega
    · have tr (v : List (ZMod M)) : (v.map g).sum = e v.sum + v.length • c := by
        induction v with
        | nil => simp
        | cons a v ih =>
          rw [List.map_cons,List.sum_cons,ih,List.sum_cons,map_add,List.length_cons,succ_nsmul]
          dsimp only [g]
          abel
      rw [tr,t,map_sub,ey,sumB,show #C+1 = w.length + 2 by omega,add_nsmul,two_smul,two_mul c]
      abel
  have sc : ∑ a ∈ C, a = 0 := by
    have eq : C.image (fun a => 2*a) = C := by
      apply (eq_of_subset_of_card_le _ card_image_le).symm
      intro a ha
      obtain ⟨b,hb',e'⟩ := closed a ha
      exact mem_image.mpr ⟨b,hb',e'.symm⟩
    have inj : Set.InjOn (fun a => 2*a) (C : Set (ZMod M)) :=
      card_image_iff.mp (by rw [eq])
    have h := sum_image (f := fun a : ZMod M => a) inj
    rw [eq,← mul_sum] at h
    linear_combination -h
  rw [sc,map_zero,add_zero] at sumB
  have kill (k : ℕ) : (2*k) • x = 0 := by
    rw [mul_comm 2 k,mul_smul,two_smul,← two_mul,dx,smul_zero]
  have support (k : ℕ) : ∀ a ∈ List.replicate k (x+c), a ∈ B := by
    intro a ha
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp ha
    exact xb
  rcases Nat.even_or_odd #C with ⟨k,hk⟩|⟨k,hk⟩
  · have eq : #C = 2*k := by omega
    have nd := valid_word vb (List.replicate (#C+1) (x+c)) (support _) (by simp [nb]) (by
      rw [List.sum_replicate,sumB,smul_add,succ_nsmul x #C,eq,kill,zero_add])
    obtain ⟨j,hj⟩ : ∃ j, #C+1 = j+2 := ⟨#C-1,by omega⟩
    rw [hj,List.replicate_succ,List.replicate_succ] at nd
    simp at nd
  · apply hole (List.replicate (2*k) (x+c)) (support _) (by rw [List.length_replicate]; omega)
    rw [List.sum_replicate,smul_add,kill,sumB,zz,hk,show 2*k+1+1 = 2*k+2 by omega,
      add_nsmul,two_smul,two_mul c]
    abel

lemma shadow {M : ℕ} (A : Finset (ZMod (2*M)))
    (hi : Set.InjOn (fun a => 2*a) (A : Set (ZMod (2*M)))) :
    ∃ (B : Finset (ZMod M)) (u : ZMod M → ZMod (2*M)), A = B.image u ∧
      Function.Injective u ∧ ∀ a, ZMod.castHom (dvd_mul_left M 2) (ZMod M) (u a) = a := by
  let π := ZMod.castHom (dvd_mul_left M 2) (ZMod M)
  obtain ⟨e,_,he⟩ := embedding M
  have inj : Set.InjOn π (A : Set (ZMod (2*M))) := by
    intro a ha b hb eq
    apply hi ha hb
    exact (he a).symm.trans ((congrArg e eq).trans (he b))
  let B := A.image π
  have lift (b : ZMod M) : ∃ a, π a = b ∧ (b ∈ B → a ∈ A) := by
    by_cases h : b ∈ B
    · obtain ⟨a,ha,eq⟩ := mem_image.mp h
      exact ⟨a,eq,fun _ => ha⟩
    obtain ⟨a,eq⟩ := ZMod.castHom_surjective (dvd_mul_left M 2) b
    exact ⟨a,eq,fun hb => (h hb).elim⟩
  choose u hu using lift
  refine ⟨B,u,?_,Function.LeftInverse.injective (g := π) (fun b => (hu b).1),fun b => (hu b).1⟩
  ext a
  constructor
  · intro ha
    have mem : π a ∈ B := mem_image_of_mem π ha
    exact mem_image.mpr ⟨_,mem,inj ((hu _).2 mem) ha (hu _).1⟩
  · intro ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact (hu b).2 hb

lemma collision_half {M : ℕ} (hm : 0 < M) (B : Finset (ZMod M))
    (u : ZMod M → ZMod (2*M)) (iu : Function.Injective u)
    (hu : ∀ a, ZMod.castHom (dvd_mul_left M 2) (ZMod M) (u a) = a)
    (hv : IsValidMod (B.image u)) (m : ZMod M → ℕ)
    (sz : ∑ a ∈ B, m a = #B) (non : ∃ a ∈ B, m a ≠ 1)
    (eq : ∑ a ∈ B, ((m a : ℤ)-1) • a = 0) :
    ∑ a ∈ B, ((m a : ℤ)-1) • u a = (M : ZMod (2*M)) := by
  let : NeZero (2*M) := ⟨by omega⟩
  let π := ZMod.castHom (dvd_mul_left M 2) (ZMod M)
  let y := ∑ a ∈ B, ((m a : ℤ)-1) • u a
  have py : π y = 0 := by
    unfold y
    rw [map_sum]
    simp only [map_zsmul, show ∀ a, π (u a) = a from hu,eq]
  have ny : y ≠ 0 := by
    intro h
    let k := Function.extend u m (fun _ => 0)
    have hk (a) : k (u a) = m a := iu.extend_apply ..
    have l : ∑ a ∈ B.image u, k a = #(B.image u) := by
      rw [sum_image iu.injOn,card_image_of_injective _ iu]
      simp only [hk,sz]
    have t : ∑ a ∈ B.image u, (k a : ZMod (2*M))*a = ∑ a ∈ B.image u, a := by
      rw [sum_image iu.injOn,sum_image iu.injOn]
      simpa only [y,hk,sub_smul,one_smul,zsmul_eq_mul,Int.cast_natCast,sum_sub_distrib,
        sub_eq_zero] using h
    obtain ⟨a,ha,hn⟩ := non
    exact hn ((hk a).symm.trans (hv k l t _ (mem_image_of_mem u ha)))
  have dv : M ∣ y.val := by
    rw [← ZMod.natCast_eq_zero_iff,← map_natCast π,ZMod.natCast_zmod_val,py]
  have pos : 0 < y.val := Nat.pos_of_ne_zero (fun h => ny ((ZMod.val_eq_zero y).mp h))
  have lt := ZMod.val_lt y
  have val : y.val = M := by
    obtain ⟨k,hk⟩ := dv
    have one : k = 1 := by
      by_contra hn
      rcases (show k = 0 ∨ 2 ≤ k by omega) with rfl|ge
      · rw [mul_zero] at hk; omega
      nlinarith
    rwa [one,mul_one] at hk
  exact (ZMod.natCast_zmod_val y).symm.trans (congrArg Nat.cast val)

/-- For an even half modulus, find a parity contradiction using only
projected collisions. Each row has entries m a - 1. Its half-turn carry is
forced for any valid lift, while the column totals are twice w. -/
def H1 : Prop :=
  ∀ s j M : ℕ, 2 ≤ s → 1 ≤ j → 6 ≤ s+j+1 → (s+j+1 = 6 → s = 4) → M = 2^j * (2^s - 1) →
    ∀ B : Finset (ZMod M), #B = s+j+1 →
    (∀ p : ZMod 2, 2 ≤ #(B.filter fun a => (a.val : ZMod 2) ≠ p)) →
    ∃ (K : Finset (ZMod M → ℕ)) (w : ZMod M → ℤ),
      (∀ m ∈ K, (∑ a ∈ B, m a) = #B ∧ (∃ a ∈ B, m a ≠ 1) ∧
        ∑ a ∈ B, ((m a : ℤ)-1) • a = 0) ∧
      (∀ a ∈ B, ∑ m ∈ K, ((m a : ℤ)-1) = 2*w a) ∧
      ∑ a ∈ B, w a • a ≠ #K • (↑(M/2 : ℕ) : ZMod M)

/-- At the last even modulus the projection is odd. For each balanced
binary labeling, some competing multiset preserves its label sum. -/
def H2 : Prop :=
  ∀ s M : ℕ, 4 ≤ s → M = 2^s - 1 →
    ∀ B : Finset (ZMod M), #B = s+1 →
    ∀ b : ZMod M → ZMod 2, (∀ p, 2 ≤ #(B.filter fun a => b a ≠ p)) →
    ∃ m : ZMod M → ℕ, (∑ a ∈ B, m a) = #B ∧ (∃ a ∈ B, m a ≠ 1) ∧
      (∑ a ∈ B, ((m a : ℤ)-1) • a = 0) ∧
      ∑ a ∈ B, ((m a : ℤ)-1) • b a = 0

/-- Rigidity at a Mersenne modulus, restricted to sets with a missing
short sum outside the mandatory exclusions. Only doubling closure up to
translation is needed, with no specified unit or ordering of the points. -/
def H3 : Prop :=
  ∀ M : ℕ, 0 < M → ∀ C : Finset (ZMod M), 4 ≤ #C → 2^#C = M+1 →
    IsValidMod C → ∀ z : ZMod M, (∀ a ∈ C, z ≠ 2*a) →
    (∀ k : ℕ, 0 < k → ∀ w : List (ZMod M), (∀ a ∈ w, a ∈ C) → w.length + 2*k = #C →
      w.sum ≠ (∑ a ∈ C, a) - k • z) →
    ∃ (D : Finset (ZMod M)) (d : ZMod M), C = D.image (fun a => a+d) ∧
      ∀ a ∈ D, ∃ b ∈ D, a = 2*b

lemma bit_factor {M : ℕ} (_hm : 0 < M) (even : 2 ∣ M)
    (x : ZMod (2*M)) :
    ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) x =
      ZMod.castHom even (ZMod 2) (ZMod.castHom (dvd_mul_left M 2) (ZMod M) x) := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast,map_intCast,map_intCast]

lemma unbalanced_even (h1 : H1) {s j M : ℕ} (hs : 2 ≤ s) (hj : 1 ≤ j)
    (size : 6 ≤ s+j+1) (first : s+j+1 = 6 → s = 4)
    (eq : M = 2^j * (2^s - 1)) (hm : 0 < M) (A : Finset (ZMod (2*M)))
    (ha : #A = s+j+1) (hv : IsValidMod A)
    (hi : Set.InjOn (fun a => 2*a) (A : Set (ZMod (2*M)))) :
    ∃ p : ZMod 2, #(A.filter fun a => ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) a ≠ p) ≤ 1 := by
  classical
  by_contra! bal
  have even : 2 ∣ M := by rw [eq]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  let : NeZero M := ⟨hm.ne'⟩
  let : NeZero (2*M) := ⟨by omega⟩
  obtain ⟨B,u,rfl,iu,hu⟩ := shadow A hi
  rw [card_image_of_injective _ iu] at ha
  have low (p : ZMod 2) : 2 ≤ #(B.filter fun a => (a.val : ZMod 2) ≠ p) := by
    have h := bal p
    have bits (a : ZMod M) :
        ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) (u a) = (a.val : ZMod 2) := by
      rw [bit_factor hm even,hu,← map_natCast (ZMod.castHom even (ZMod 2)),ZMod.natCast_zmod_val]
    rw [filter_image,card_image_of_injective _ iu] at h
    simp only [bits] at h; exact h
  obtain ⟨K,w,rows,cols,bad⟩ := h1 s j M hs hj size first eq B ha low
  obtain ⟨e,ie,he⟩ := embedding M
  have half : e (↑(M/2 : ℕ)) = M := by
    have h := he (↑(M/2 : ℕ))
    rw [map_natCast] at h
    rw [h]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ZMod (2*M))) (Nat.mul_div_cancel' even)
  apply bad
  apply ie
  rw [map_sum,map_nsmul,half]
  calc
    _ = ∑ a ∈ B, ∑ m ∈ K, ((m a : ℤ)-1) • u a := by
      apply sum_congr rfl
      intro a ha'
      rw [← sum_smul,cols a ha',map_zsmul,← hu a]
      rw [he,hu,mul_comm (2 : ℤ),mul_smul,two_smul,two_mul (u a)]
    _ = _ := by
      rw [sum_comm]
      have h (m) (hm' : m ∈ K) :=
        collision_half hm B u iu hu hv m (rows m hm').1 (rows m hm').2.1 (rows m hm').2.2
      rw [sum_congr rfl h,sum_const]

lemma unbalanced_odd (h2 : H2) {s M : ℕ} (hs : 4 ≤ s)
    (eq : M = 2^s - 1) (hm : 0 < M) (A : Finset (ZMod (2*M)))
    (ha : #A = s+1) (hv : IsValidMod A)
    (hi : Set.InjOn (fun a => 2*a) (A : Set (ZMod (2*M)))) :
    ∃ p : ZMod 2, #(A.filter fun a => ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) a ≠ p) ≤ 1 := by
  classical
  by_contra! bal
  obtain ⟨B,u,rfl,iu,hu⟩ := shadow A hi
  rw [card_image_of_injective _ iu] at ha
  let bit := ZMod.castHom (dvd_mul_right 2 M) (ZMod 2)
  have low (p : ZMod 2) : 2 ≤ #(B.filter fun a => bit (u a) ≠ p) := by
    have h := bal p
    rw [filter_image,card_image_of_injective _ iu] at h
    exact h
  obtain ⟨m,l,n,t,q⟩ := h2 s M hs eq B ha (fun a => bit (u a)) low
  have h := congrArg bit (collision_half hm B u iu hu hv m l n t)
  simp only [map_sum,map_zsmul,map_natCast,q] at h
  have dv := (ZMod.natCast_eq_zero_iff M 2).mp h.symm
  have ev : 2 ∣ 2^s := dvd_pow_self _ (by omega)
  omega

lemma terminal (h2 : H2) (h3 : H3) {s M : ℕ} (hs : 4 ≤ s)
    (eq : M = 2^s - 1) (hm : 0 < M) (B : Finset (ZMod (2*M)))
    (hb : #B = s+1) (vb : IsValidMod B)
    (ib : Set.InjOn (fun a => 2*a) (B : Set (ZMod (2*M))))
    (z : ZMod (2*M)) (hz : ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) z ≠ 0)
    (hole : ∀ w : List (ZMod (2*M)), (∀ a ∈ w, a ∈ B) → w.length + 2 = #B →
      w.sum ≠ (∑ a ∈ B, a) - z) : False := by
  obtain ⟨p,hp⟩ := unbalanced_odd h2 hs eq hm B hb vb ib
  have big : M < 2^(#B-1) := by rw [hb,Nat.add_sub_cancel]; omega
  obtain ⟨C,hC,vC,_,e,c,x,ie,he,hx,form⟩ := parity_peel hm B vb ib big p hp
  have sz : #C = s := by omega
  have card : 2^#C = M+1 := by rw [sz]; omega
  obtain ⟨y,_,avoid,miss⟩ := lift_hole C (by omega) e ie he c x hx B form vb ib
  obtain ⟨D,d,hd,closed⟩ := h3 M hm C (by omega) card vC y avoid miss
  have nd : #D = #C := by rw [hd,card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
  have vd : IsValidMod D :=
    pull_valid (AddMonoidHom.id _) (fun _ _ h => h) d D C (by rw [hd]; exact Subset.rfl) vC
  have newform : B = insert (x-e d+(e d+c)) (D.image fun a => e a + (e d+c)) := by
    rw [form,hd,image_image,show x-e d+(e d+c) = x+c by abel]
    simp only [Function.comp_def,map_add,add_assoc]
  have odd : ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) (x-e d) ≠ 0 := by
    rwa [map_sub,bit_zero e he,sub_zero]
  exact two_levels hm D (by omega) vd closed (by rwa [nd]) e ie he (e d+c) (x-e d)
    odd B newform vb ib z hz hole

-- A packed word records the multiplicities of 1,a,b,c,d, with three
-- bits each. Unused places go to zero. A final digit 1 allows a prefix
-- witness to cover every d. Two final digits 1 cover every c and d.
lemma six_cert (N a : ℕ) (Q : List ℕ)
    (test :
      let bad := fun (b c d w : ℕ) =>
        let t := (w >>> 12) % 8
        let u := (w >>> 9) % 8
        let v := (w >>> 6) % 8
        let p := (w >>> 3) % 8
        let q := w % 8
        decide (t+u+v+p+q ≤ 6) && !(t == 1 && u == 1 && v == 1 && p == 1 && q == 1) &&
          ((t+u*a+v*b+p*c+q*d)%N == (1+a+b+c+d)%N)
      (List.range (N-3-a)).all (fun i =>
        let b := a+1+i
        let T := Q[i]?.getD 0
        if T % 64 == 9 then bad b 0 0 T else
        (List.range (N-2-b)).all (fun j =>
          let c := b+1+j
          let w := (T >>> (15*(j+1))) % 32768
          if w % 8 == 1 then bad b c 0 w else
          (List.range (N-1-c)).all (fun k =>
            bad b c (c+1+k) (T >>> (15*(w/8+k)))))) = true) :
    ∀ b c d : ℕ, a < b → b < c → c < d → d < N →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*a+v*b+p*c+q*d)%N = (1+a+b+c+d)%N := by
  intro b c d hab hbc hcd hd
  let bad := fun (x y w : ℕ) =>
    let t := (w >>> 12) % 8
    let u := (w >>> 9) % 8
    let v := (w >>> 6) % 8
    let p := (w >>> 3) % 8
    let q := w % 8
    decide (t+u+v+p+q ≤ 6) && !(t == 1 && u == 1 && v == 1 && p == 1 && q == 1) &&
      ((t+u*a+v*b+p*x+q*y)%N == (1+a+b+x+y)%N)
  suffices ∃ x y w, bad x y w = true ∧ (x = c ∨ (w >>> 3) % 8 = 1) ∧ (y = d ∨ w % 8 = 1) by
    obtain ⟨x,y,w,hw,hx,hy⟩ := this
    simp only [bad,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,Ne,
      beq_iff_eq,and_assoc] at hw
    refine ⟨(w >>> 12)%8,(w >>> 9)%8,(w >>> 6)%8,(w >>> 3)%8,w%8,hw.1,hw.2.1,?_⟩
    have eq := Nat.ModEq.add hw.2.2 (Nat.ModEq.refl (c+d) : c+d ≡ c+d [MOD N])
    have e1 : (w >>> 3)%8*x+c = (w >>> 3)%8*c+x := by
      rcases hx with rfl|h <;> simp [*,add_comm]
    have e2 : w%8*y+d = w%8*d+y := by
      rcases hy with rfl|h <;> simp [*,add_comm]
    apply Nat.ModEq.add_right_cancel' (x+y)
    convert! eq using 1 <;> omega
  have hb := List.all_eq_true.mp test (b-a-1) (List.mem_range.mpr (by omega))
  dsimp only at hb
  rw [show a+1+(b-a-1) = b by omega] at hb
  split at hb
  · rename_i h
    have eq := beq_iff_eq.mp h
    refine ⟨0,0,_,hb,Or.inr ?_,Or.inr ?_⟩
    · rw [Nat.shiftRight_eq_div_pow]; omega
    · omega
  have hc := List.all_eq_true.mp hb (c-b-1) (List.mem_range.mpr (by omega))
  rw [show b+1+(c-b-1) = c by omega] at hc
  split at hc
  · rename_i h
    exact ⟨c,0,_,hc,Or.inl rfl,Or.inr (beq_iff_eq.mp h)⟩
  have hd' := List.all_eq_true.mp hc (d-c-1) (List.mem_range.mpr (by omega))
  rw [show c+1+(d-c-1) = d by omega] at hd'
  exact ⟨c,d,_,hd',Or.inl rfl,Or.inl rfl⟩

lemma ordered_six {N : ℕ} (big : 1 < N)
    (cert : ∀ a b c d : ℕ, 2 ≤ a → a < b → b < c → c < d → d < N →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*a+v*b+p*c+q*d)%N = (1+a+b+c+d)%N)
    (A : Finset (ZMod N)) (ha : #A = 6) (zero : 0 ∈ A) (one : 1 ∈ A) (hv : IsValidMod A) :
    False := by
  let : NeZero N := ⟨by omega⟩
  let S := A.image ZMod.val
  have size : #S = 6 := (card_image_of_injective _ (ZMod.val_injective N)).trans ha
  let f := S.orderEmbOfFin size
  have mem (i : Fin 6) : f i ∈ S := S.orderEmbOfFin_mem size i
  have lt (i) : f i < N := by
    obtain ⟨a,_,h⟩ := mem_image.mp (mem i)
    rw [← h]
    exact ZMod.val_lt a
  have eq0 : f 0 = 0 := by
    obtain ⟨i,hi⟩ := (show (0 : ℕ) ∈ Set.range f by
      rw [show Set.range f = S from S.range_orderEmbOfFin size]
      exact mem_image.mpr ⟨0,zero,by simp⟩)
    exact Nat.eq_zero_of_le_zero (hi ▸ f.monotone (Fin.zero_le i))
  have eq1 : f 1 = 1 := by
    obtain ⟨i,hi⟩ := (show (1 : ℕ) ∈ Set.range f by
      rw [show Set.range f = S from S.range_orderEmbOfFin size]
      exact mem_image.mpr ⟨1,one,(ZMod.val_one_eq_one_mod N).trans (Nat.mod_eq_of_lt big)⟩)
    have h : i ≠ 0 := by rintro rfl; omega
    have low := f.strictMono (show (0 : Fin 6) < 1 by decide)
    have upper := f.monotone (show (1 : Fin 6) ≤ i by omega)
    omega
  have h12 := f.strictMono (show (1 : Fin 6) < 2 by decide)
  obtain ⟨t,u,v,p,q,le,ne,eq⟩ := cert (f 2) (f 3) (f 4) (f 5) (by omega)
    (f.strictMono (by decide)) (f.strictMono (by decide)) (f.strictMono (by decide)) (lt 5)
  let g := fun i : Fin 6 => (f i : ZMod N)
  have ig : Function.Injective g := by
    intro i j h
    apply f.injective
    have e := (ZMod.natCast_eq_natCast_iff' ..).mp h
    rwa [Nat.mod_eq_of_lt (lt i),Nat.mod_eq_of_lt (lt j)] at e
  have form : univ.image g = A := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      obtain ⟨a,ha',eq⟩ := mem_image.mp (mem i)
      change (f i : ZMod N) ∈ A; rw [← eq,ZMod.natCast_zmod_val]; exact ha'
    · intro h
      obtain ⟨i,hi⟩ := (show x.val ∈ Set.range f by
        rw [show Set.range f = S from S.range_orderEmbOfFin size]
        exact mem_image_of_mem ZMod.val h)
      exact mem_image.mpr ⟨i,mem_univ _,by simp [g,hi]⟩
  let w : Fin 6 → ℕ := ![6-(t+u+v+p+q),t,u,v,p,q]
  let m := Function.extend g w (fun _ => 0)
  have hw (i) : m (g i) = w i := ig.extend_apply ..
  have cnt : ∑ a ∈ A, m a = #A := by
    rw [ha,← form,sum_image ig.injOn]
    simp only [hw]
    simp [Fin.sum_univ_succ,w]
    omega
  have tot : ∑ a ∈ A, (m a : ZMod N)*a = ∑ a ∈ A, a := by
    rw [← form,sum_image ig.injOn,sum_image ig.injOn]
    simp only [hw]
    have h := (ZMod.natCast_eq_natCast_iff' ..).mpr eq
    push_cast at h
    simp [Fin.sum_univ_succ,w,g,eq0,eq1]
    linear_combination h
  have H (i : Fin 6) := (hw i).symm.trans (hv m cnt tot _ (form ▸ mem_image_of_mem g (mem_univ i)))
  exact ne ⟨H 1,H 2,H 3,H 4,H 5⟩

lemma six_anchor {N q : ℕ} (big : 1 < N) (lim : N ≤ 62) (size : N ≤ q*31)
    (even : 2 ∣ N) (dv : q ∣ N)
    (cp : ∀ i : Fin N, i.val % 2 ≠ 0 → i.val % q ≠ 0 → i.val.Coprime N)
    (A : Finset (ZMod N)) (ha : #A = 6) (zero : 0 ∈ A)
    (hv : IsValidMod A) :
    ∃ B : Finset (ZMod N), #B = 6 ∧ 0 ∈ B ∧ 1 ∈ B ∧ IsValidMod B := by
  let : NeZero N := ⟨by omega⟩
  let bit := ZMod.castHom even (ZMod 2)
  let red := ZMod.castHom dv (ZMod q)
  have parity (a) : bit a = 0 ↔ a.val % 2 = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero,← ZMod.natCast_eq_zero_iff,← map_natCast bit,ZMod.natCast_zmod_val]
  have proj (a) : red a = 0 ↔ a.val % q = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero,← ZMod.natCast_eq_zero_iff,← map_natCast red,ZMod.natCast_zmod_val]
  have good (x) (hx : bit x ≠ 0) (hy : red x ≠ 0) : IsUnit x := by
    have h := cp ⟨x.val,ZMod.val_lt x⟩ (mt (parity x).mpr hx) (mt (proj x).mpr hy)
    simpa using (ZMod.isUnit_iff_coprime x.val N).mpr h
  have outside (q : ℕ) (dv : q ∣ N) (size : N ≤ q*31) :
      ∃ y ∈ A, ZMod.castHom dv (ZMod q) y ≠ 0 := by
    let red := ZMod.castHom dv (ZMod q)
    have proj (a) : red a = 0 ↔ a.val % q = 0 := by
      rw [← Nat.dvd_iff_mod_eq_zero,← ZMod.natCast_eq_zero_iff,← map_natCast red,ZMod.natCast_zmod_val]
    by_contra! h
    let P := (A.erase 0).powerset
    let f := fun T : Finset (ZMod N) => ∑ a ∈ T, (a-0)
    have inj : Set.InjOn f (P : Set (Finset (ZMod N))) := anchored_subset_sums zero hv
    have sub : P.image f ⊆ (range 31).image (fun i : ℕ => (↑(q*i) : ZMod N)) := by
      intro z hz
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hz
      have rt : red (f T) = 0 := by
        dsimp only [f]
        rw [map_sum]
        apply sum_eq_zero
        intro a ha'
        rw [sub_zero,h a (mem_of_mem_erase (mem_powerset.mp hT ha'))]
      obtain ⟨i,hi⟩ := Nat.dvd_iff_mod_eq_zero.mpr ((proj _).mp rt)
      have ilt : i < 31 := by
        apply lt_of_mul_lt_mul_left _ (Nat.zero_le q)
        rw [← hi]
        exact (ZMod.val_lt _).trans_le size
      exact mem_image.mpr ⟨i,mem_range.mpr ilt,by rw [← hi,ZMod.natCast_zmod_val]⟩
    have count := (card_le_card sub).trans card_image_le
    rw [card_image_of_injOn inj,card_range] at count
    simp [P,card_erase_of_mem zero,ha] at count
  obtain ⟨y,hy,ry⟩ := outside q dv size
  obtain ⟨x,hx,bx⟩ := outside 2 even lim
  change bit x ≠ 0 at bx
  change red y ≠ 0 at ry
  obtain ⟨a,ma,b,mb,u,hu⟩ : ∃ a ∈ A, ∃ b ∈ A, IsUnit (b-a) := by
    by_cases rx : red x = 0
    · by_cases by' : bit y = 0
      · exact ⟨y,hy,x,hx,good _ (by rwa [map_sub,by',sub_zero]) (by rwa [map_sub,rx,zero_sub,neg_ne_zero])⟩
      exact ⟨0,zero,y,hy,by rw [sub_zero]; exact good y by' ry⟩
    exact ⟨0,zero,x,hx,by rw [sub_zero]; exact good x bx rx⟩
  let g := fun t => (↑(u⁻¹) : ZMod N)*(t-a)
  have back (t) : (u : ZMod N)*g t+a = t := by simp [g,← mul_assoc]
  have ig : Function.Injective g := fun i j h => by rw [← back i,h,back]
  let e : ZMod N →+ ZMod N := ⟨⟨fun z => (u : ZMod N)*z,mul_zero _⟩,mul_add _⟩
  have ie : Function.Injective e := by
    intro i j h
    change (u : ZMod N)*i = (u : ZMod N)*j at h
    simpa [← mul_assoc] using congrArg (fun z => (↑(u⁻¹) : ZMod N)*z) h
  refine ⟨A.image g,(card_image_of_injective _ ig).trans ha,
    mem_image.mpr ⟨a,ma,by simp [g]⟩,mem_image.mpr ⟨b,mb,by simp [g,← hu]⟩,
    pull_valid e ie a _ A ?_ hv⟩
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  obtain ⟨v,hv',rfl⟩ := mem_image.mp hz
  change (u : ZMod N)*g v+a ∈ A
  rwa [back]


lemma six_unit {N q : ℕ} (big : 1 < N) (lim : N ≤ 62) (size : N ≤ q*31)
    (even : 2 ∣ N) (dv : q ∣ N)
    (cp : ∀ i : Fin N, i.val % 2 ≠ 0 → i.val % q ≠ 0 → i.val.Coprime N)
    (A : Finset (ZMod N)) (ha : #A = 6) (hv : IsValidMod A) :
    ∃ B : Finset (ZMod N), #B = 6 ∧ 0 ∈ B ∧ 1 ∈ B ∧ IsValidMod B := by
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < #A by omega)
  let D := A.image (fun z => z-a)
  have sizeD : #D = 6 := (card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)).trans ha
  have zero : 0 ∈ D := mem_image.mpr ⟨a,ma,sub_self a⟩
  apply six_anchor big lim size even dv cp D sizeD zero
  apply pull_valid (AddMonoidHom.id _) (fun _ _ h => h) a D A _ hv
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  obtain ⟨v,hv',rfl⟩ := mem_image.mp hz
  change v-a+a ∈ A
  rwa [sub_add_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_2 :
    ∀ b c d : ℕ, 2 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*2+v*b+p*c+q*d)%48 = (1+2+b+c+d)%48 := by
  exact six_cert 48 2 [0x3049,
    0x1609,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x10c9,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_3 :
    ∀ b c d : ℕ, 3 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*3+v*b+p*c+q*d)%48 = (1+3+b+c+d)%48 := by
  exact six_cert 48 3 [0x89,
    0x609,
    0x1609,
    0x92102410480090480892192080410410880402420490812082400482086480890402080084402000402420490812082400486410882090402084010402082104500484092102410480090c821104120804108020804000820840c00121024840904120024320844104820921920220104c00021104208a00908124204820900120901a20824100820101100800101940021104208a00908124204820900121904220824100820921900824040a40910004220844b0012102484090412002432084410482010410432010002116012c024040a4013000422084402c12102484090412002412184410482010420082010090c16010022180080890102122500402c82110800484092092c10480090416110412080410480c804104304864048c20100225005900901100b2880c900821124004800921024104824b0096110412080410802080412180430490c80c12802c80190010112020416890092002404080410012420482090012190412582410082082c10080010410c12192802c80190080114402016480892002400084410002002420490812082400482580882090402084010496012c12802086090c84014402430890092002400404410002032000084480010002420490812082400486410882090402082c80402000414402406890092002404080496012c020b20b04800100014824304808148030800844108084024240824104020b20144024804100a001200200044c00920117021203e807500d90406410c862800b215e00a084b807e00c80180824022020404260814025820b0434090c1202212041088000,
    0x809,
    0x4908120824004804044808121a20824100820021100800100908124204820900120801140820864808904020840104020960104208a00908124204820900120101940864108820904124324044020130109020c00108821100b04840921024104800900228a04320844104820104020220100020065101204c00108821020b04840921024104800900228a04120344104820104024320100020901021225000a00805820b2084014812102484090412092c025828104161104120804108020804124305009900b2012022016510192022402480090088410400490812082400480114496012c22082410082100410080486032890c021804044808105a24024800900021104000800908124204820900120045140864108820904125804b04020821824300a45101920224024800901020104000804420021104244004801020904100820244a00b20144024804100a0012002000406886100282164080c821909f0116002c83a8220204041700210204204c096082c1418243040608011202212041088000,
    0x490812082400482404410ca04320844104820104104220100908124204820900120960020328104861104120804100808804000825006100005908024164108884024204908120824004805800228a04320844104820104124320104808c2008402100590090580422084012c121024824b04120024105800b0502190422082410082012190083080480884016400c80482ca2032402084490012020412082010430080912802c805100920104028004800800106a0034400ca019243210648808059054007a009404c101324b04160a0c1218203043408011202212041088000,
    0x92102410480090582096002c02810480892192080410098080410600610410810582420490812082400482406411080114082086480890402084010402000412802016410884002420490812082400482c10480c04514082430882090402084010402000403082016082cb20104200a4090812412582090012082c00582406502190422082410082090c100800100c20805820b00a45101920104224800900124204820900120b04128005005021904220824100821004125804868900920024004044100020004b2120132090c12c80590480086402424082410402096010c020244a00b20144024804100a00120020004180901904320404210038000b20b40260821025820b0411090c1018204803408011202212041088000,
    0x124204820900121101921804300808901024344104820104200820100980021120b2408090812420482090012010196080c104008a04104324044820104028020106100420120b2c80410802902420490812082400484c10582094002802810496110412080410090c80414402404482c92002404080410002012c805904108864024204908120824004804244a00140008a2810c821104120804108020921b2404480490012020402080012c10d12c80590010882100c80484810482080414c02580430080912802c80510092010402800480080014032486420c80290720016417012c10582830486080c1040004603408011202212041088000,
    0x12420482090012090102902c10182092194086410882090402082084402012102484090412002402022404582082182432810c821104120804100108804020b0484092102410480090400882212182404410ca0432084410482010402802010082c82100600484092102410480090202092c025825004160a0432084410482010416402010082ca2012184480490096402c820804320121024840904120024120420064a0092c02582810416110412082486480880414406480890092002402590410002010420190090812420482090012010212802c10480c840125804b08820904020804044020105a2402480090102012c805900860864104208a0090902090410082200530096010c020244a00b20144024804100a00120020864264043809820e6096082c14182430406082c803e004403408011202212041088000,
    0x12420482090012090102440610410c12182602810c821104120804104108905824204904960824004820b0016018416082500080890102434410482010412182416002080c12c805904108920024004908120824004830104a00901925804b00030a0432084410482010420082416c90112012400480012c820004020844c00121204120820104c0088010602580488080212802c80510092010402800490c800105404b041608059218203040f000210442042004c8011202212041088000,
    0x92082110480090092102410480090400888402022404582094002432810486110412080410802096402c820844320121024840904120024004522104110101120220180228921b20844104820104200825900b2002110420096090812412582090012082c110820044a00b0412022086502190422082410082090c12c805905100864104224800900124204820900120109125804b0411082c100c04044808121a2082410082100412c80590890092002400084410002002424082410402083f822020405300960120420244a00b20144024804100a00125820b0506090c100b20d2014801d0204204003408011202212041088000,
    0x24840904120024120220886020404104304864a001401408641088209040208208440201210248409041200240a080404480810912802086090c840140824308820904020840104020821005204840921024104800904008045904424040a00b04108024865021904220824100820b20100800104108025824204904960824004820b0400894002442404582082182432810c821104120804104860804144064804108920024004908120824125804b04a0082c005804044808021808a2486c821104120804108020804121844804900120204020808104820804114020264c0088014c02580430080912802c805100920104028004800800107d0016419c0280038003e03408011202212041088000,
    0x24820844120024024840904120024045004840921024104800900808901021225000a0082182430c100228964020b44104820104164020100020121024840904120024004504044808c04000c04185820921808a2590082d104120804108020804104200960909020904100820a2050082583002008411096010c020244960821944024804100a0012002000402c81a801e000841108011202212041088000,
    0x124104220900120124204820900120121024840904120921904208a00908124204820900120901021225000a00806104304864b20164008a2416486110412080410410880402420490812082400480404480882232022018010c161124305900228905b2084410482010400422010012c12120412082010415802880132094081088014c024b0416080912432c8051009201040280048008059034003a08108011202212041088000,
    0x920821104800900921024104800900908124204820900120228024204908120824004800844108a00024240824104020817802a0048026080e025820b05060901904320244a00b20144024804100a001200200040a08011202212041088000,
    0x248208441200240248409041200240450048481048208041021000a406c12c10582830486080194032486430080912802c8051009201040201648008001202212041088000,
    0x4904108824004804908120824004804864b2016410422190480102090410082048096082c12042430406080d02032086530096010c020244a00b201440248041008011200200041088000,
    0x124204820904b20921804220840320121204120824b04160a0c12182030404c80c80032050490c88014c02580430080912802c8051009201040280048008000,
    0x2482590412002410c820840030121024825904120024124300844108106024204904b2082400482086090ca00020c0084480080582422582410402090c10182008411081680240406410c80c03002200530096010c020244a00b201202248041008000,
    0x490812082400480484092102410482486410822802420490812082400480084410880602420490812082400480086810c921b20044004800821120b0484810482080410052066081081600240006500c9219083202e0c008801005258043008011202201641088000,
    0x24820844120024024840904120024024204908120824004808a0090812420482090490c82104500484092102410480090010882104500484092102410480090084c92196000084410880582420490812082400482086090c80913000084410810592000490812082400482024410c121928005004800105904220000909020904100820aa014002500430076080c82190300048050080b0300220043409601202202441088000,
    0xc9,
    0x24820844120024024840904120024045004840921024104824864108806024204908120824004804864030021104220160908124204820900121021924305a00108821020b0484092102410480090410c12182122500402c82110800484092102410480090010c80612430500402c105904244004800124204820900120109128004868860805820b0084480010002424082410402082e820420ae01401019043208c00ec0178022002801808011202204041088000,
    0x920821104800900921024104800900908124204820900120980024204908120824004800864a0092192182100482c821320004848104820804102b004c008000194032486420c8099060202608808011202212041088000,
    0x12420482090012000602420490812082400480486083002110420416090902090410082008411080e0203208641808090220204043408011202212041088000,
    0x92102410480090090812420482090012012182122500410890582420490812082400482018490c18400422416481012120412082010481081300602034490c810101c0022004c8011202212041088000,
    0x12410422090012012420482090012002110422016090812420482090012012192802016410884002424082410402081102202406410c80d001a202003408011202212041088000,
    0x4908120824004824864a00821120b0484810482080410442006500c9219083201e03408011202212041088000,
    0x248208441200240248409041209219042201609081242048209001200211042041609090209041008203a080c8219016001c03408011202212041088000,
    0x20412082010400ca019243210643408011202212041088000,
    0x1242048209001208058242408241040209019043201800a08011202212041088000,
    0x810482080414032486420c8011202212041088000,
    0x10209041008208643408011202212041088000,
    0x20412082010490c8011202212041088000,
    0x408241040208011202212041088000,
    0x81048209219202212041088000,
    0x10209041008212041088000,
    0x2041208201041088000,
    0x202241040208000,
    0x9,
    0x1009] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_4 :
    ∀ b c d : ℕ, 4 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*4+v*b+p*c+q*d)%48 = (1+4+b+c+d)%48 := by
  exact six_cert 48 4 [0x89,
    0x24828108120824004824100820821200820100908124140840904120024120804100108821100800100908124140840904120024120824864808021100800104240121024828108120824004824100820101120220104108228109004840920a04204820900120904020824860808804000820841140980024204905021024104800904820104024324404020901004220840c00848024204905021024104800904820104100224864020004120200844108228102004840920a04204820900120904020820868020921800821a00980901004220840b0091002420490502102410480090482010402034010402012182d025800b0080902022404010882102802416412c12414084090412002412080410c02090190080010490c16010024c805900101120220164108905904b0484092092c20482090012090402082430802080412c00486404816816400c804a0010112028480482c825924004800920a04204820900120904020820b0802080410432024490cb20064025000a00a20100b2404482c92002402800090812414084090412002412080410c020960100800104860121864025000a00a20424020168900920104b20848100820024204905021024104800904820104125804b04020901904300b0490c14014408480c90112012402416412c02110400488480012102482810812082400482410082090220082010002092c02582880490c82c224024800900801120b2096010090002002084114080002420490502102410480090482010416404010402000414402406410d12012400480500080590402416412c10010d004044808021104208a0424012114014082410402092010402c005000900100022c405580a4813b02580470085820321f0090c90590e2019602cc04d008000ca00a0824006020520260910102024b041609011090259041088000,
    0x609,
    0x1609,
    0x12430484090412002412020486882090402082084802080402420490c12102410480090410c901124324100820021104220104b0012102486090812082400488410c821104120824864809004100800100108821000b04240908124105840904120024420824068820904020804868020804120204244a00b20004220844200a20104b0490c121024104800904b0190422082410082080112432010002090116400016802c10590422408412c12102482580812082400488410c82092c120804104a00821900824864008a20121864804808920024020960108820024402100908124304840904120024420864108820904125804b08020804024328810901920224024800901820104b20800100821320044004801820a04120820106100b20144024804100b00140024004000856009d0006500c821908a0106482c83a005d0440408084c1042004c096082c10d0283048609011090221041088000,
    0x2482c108120824004824050820921a2082410082082120082010090812416084090412002414082086480892192080410c020021100800104880121024824308120824004828110820821a20824100820860026020100020821100b2500482c12416084090412002414082580c82110412080410c02100410083080098082102802416090812416084090412002414082406c82110412080410490c10110080010590080590802416410a120104b04840920960204820900120a04420820b0882090402082500490c80400082404402ca20120b6480890092002402c000908124160840904120024140884104a0110412080410496012c100824864161120124024164809020104b00805000021104244004b2012116014082410402094018402c80510092010402c00500090010002154080c84c8243210c01c8105902020b60260821000424b0416081280d02430400890110902c0441088000,
    0x809,
    0x12430484090412002410130404480a104124344104820104300800844020004120b0484092082c20482090012002210022811082090c120224100820140200820105900905904200a4510082582486090812082400482024480ca0442082500882090412432404802080400082417090192022402480090096402420490c121024104800904a0014014082406590110412080410510092190084480490012030404080412c02012c80590410822810c80484c10502090410082d00404894018402c80510092010402c00500090010002486406883780982416416412c10582080106090c10182046000890110902c0441088000,
    0x4904b0102410480090080890110432810490d90422082410082094010422010002012102486090812082400480c104008045140820864808921920804104200b2010080010010882142402096090812430484090412002412803080480ca04125804b08820904020828804808804224024800901820104b2080010082110c801900909820a04120820104300b40101225004180b2014402480410080194002400400084190550034482c82c103e0830486080c10132044000890110902c0441088000,
    0x490c121024104800904a00901925804b0502010610434410482010414402416402112012400480412c02110400488403012130414082410402096010602d00404894010442c80510092010402c00490c900100024b04160905901a2430406090210442042000890110902c0441088000,
    0x2486090812082400484c105820101120220865020921b20844104820104064025904020821424020960908124304840904120024125804b04008c20105828104808121a20824100820a2012c820108900920104b20844c0082002426082810482080414c025804300b40101225006100b20144024804100b00125824004000a0c120b203040e800d10d0204000089011090200a41088000,
    0x124104224864120024024820b08120824004804044808b0412800500090ca04184020168820904020800844108804144020960921824204820900120a01820224040a00821808a24870820805a2082410082180400422011090082582420490c121024104800904a0014010580404480882194082486402d10412080410510212010084480490012010180484c105020904100820ca130096010c02d00404894018402406510092010402c00500090010002416413c01c0004203e000890110902c0441088000,
    0x12430482084412002402420490416102410480090480810912802c100830121908028104b20105a2082410082082120082010412d820a0412082010440081a04c02580411084c10122500496082194402480410080c14002400482c80f00d0240841109011090203441088000,
    0x920821a04820900120c0402420490c12102410480090480814010c20990410c30412430590502090590c84410482010410428480412c12130414082410402098011002068026096010c024b0416094012432430510092010402c0050009059000203a000890110902c0441088000,
    0x490c121024104800905000c0402426082810482080410052600401080e025820b0400ca01904325006100b20144024804100b00120b2400400090110902c0441088000,
    0x92082112432090012012430482084412002402420490c12102410482486410822812c80484c10502090410082054009012c10582036106090190182486404894018402c80510092010402416400890010442c0441088000,
    0x1820a0412082010496082c101326004860801940320864300841901225006100b2014402480482c9011400240041088000,
    0x2482084490c82400480490c12102410480090490c02110424400480012130414082410402081200042430406098012032032090c96010c02d00404894018402c80510092010402c0041088000,
    0x4904b2102410480090090c806020c20844800c0402422582810482080412182408411080990032600410c80c008325804300802901225006100901120b248041008000,
    0x490410892190480090092182410422090012012102482086812082400482026090812430484090412002400422084114091002420490c121024104800905000921901800844800100120b0484c1050209041008207600d40170140240640901219100202e130096010c02d0040089011840241641088000,
    0x4904320821104800900908124104340904120024000c04840920864204820900120921804220844c00109024204904321024104800904c00121928005004800821108030100908860a0412082010401081b002f0006404c82190240600440080b00d02580400890110122500482c8000,
    0x10c9,
    0x92082112432090012012430482084412002402420490c12102410480090090c10912802084082c10202426082810482080410260040000ca0190432026420c80a00d0260041809011090258041088000,
    0x4904108921904800900921824104220900120121024860908120824004808a04880121024824308120824004800844108805928024160921824204820900120921804220840a0090582420490c121024104800904a00921900b0084482c10210180484c1050209041008208600f41019035048640ac01000602026000890110202c0441088000,
    0x1820a041208201041108019403208641808419013244040089011090260041088000,
    0x4904108921904800900920821a0482090012091002420490c12102410480090490c80590422416442012130414082410402081182032038090c91010202022000890110902c0441088000,
    0x12430484090412002412802084082c80c02426082810482080410032440410c80d1083202000089011090200a41088000,
    0x12430482084412002402420490c121024104824864108140120b0484c10502090410082406406012190d0201e000890110902c0441088000,
    0x1820a0412082010500c82190d0210640089011090203441088000,
    0x2482084490c82400480490410d024104800904a00905b0414082410402080a0243201a000890110902c0441088000,
    0x12430482084412002402426082810482080410432018000890110902c0441088000,
    0xc10502090410082486400890110902c0441088000,
    0x1820a0412082010400890110902c0441088000,
    0x30414082410490c90110902c0441088000,
    0x6082810482080410902c0441088000,
    0x406502090410082c0441088000,
    0x18209011208201041088000,
    0x1011243241040208000,
    0x9,
    0x1009,
    0x2009] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_5 :
    ∀ b c d : ℕ, 5 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*5+v*b+p*c+q*d)%48 = (1+5+b+c+d)%48 := by
  exact six_cert 48 5 [0x89,
    0x2482810c121024104800904820104004220848020804000804840920a04304840904120024120824864808021104220100020026024204905021824204820900120904020804044808021100800100130810024204905021824204820900120904020804860980101100800104108960122004400908124140824308120824004824100822004100224864020004004c24045900821100b2500082c12102482810416102410480090482010410433080090c804000800985900901004220840a00a20004b04840920a04304840904120024120804106100960200824860020b2006400404480880590420416012d92002420490496012c20482090012090402082406410d00410082c80013010912800404480802110420096890092002400490502182420482090496090402082024480c821900804864a0014014400880402d920120224800900a00304040804100124140860908120824004824100820b20125804b04020004144020b1090090c224024800900025920200844100020120004000908124140825808120824004824100820109128005004020821925804868900920024020b0082c025904000804800100104208a00c2080002422802c105020904100824804100c00160028004800800100c220e03e0074020321ac010c80590c10156025003e002820c40180823000c20500880810125820b0480884812c8219041088000,
    0x124106028108120824004824044820104104260108020804024204910120a04204820900121104120804100108821200820100130121024880905021024104800908820904020804c04809004100820840180809122004840922024140840904120024220824100820c2002434010402002612020c804a0082100522416012c12102488090502102410480090882090402081080400892190082c800808901028000844108905804b64800908124404828104960824004844104820104004321804860921928005000148a2012028480482c821124004810100121024880905021024104824b0882090402082180410d004100824300860a20044084804808905924004800110a00030820810104a00a04120820105100920104030005800a001200201842a004c80032806421c121900b205041c402d00602082009c04c10442018434092c1058221048088481218259041088000,
    0x609,
    0x1609,
    0x2488090c12102410480090410c90102434410482010400422084802080400080484092202410584090412002404088410410d10412080410084894016402010002082110802880012c12102482580c12102410480090102210432084410482092192022c808020804000804164108884004b64800908124125804b08120824004820b0091190422082410082090c120240104020004144000844108025a24024800900124122060908120824004808104a00901925824100820801144020b0402192012022480090002592040084410002012c80590090812412802c808120824004808105101904220824100820920024020864020121904000804420025925804b0480010012c80590083080010422190402890c02428082c105020904100821006100b20144024804100c00100c280048008001043214e08808059098212201e8031025820b04110823000c243048088481108204801088000,
    0x490486182420482090012090104080486c821104120804104108005a0082010482c12412c060908120824004828104862104120224864820104128005005900804120b04c0014812102482c104161024104800905020204104324304808904020800985901004100824160148a20004b04845805820a04120820104a0084018402c80510092010402018400ca00120024864138041900b2072008c12c10582008404ca0c1218201848088481602221041088000,
    0x24880905821024104800900228a0418400610480892192080410402c840020b20104108220004b25900908124125804b08120824004820b0502020412806410480890402082016086010590080010410802592c82480090012412802c108120824004821005020204144064108820904020824800900105925804b0410002592c805904c00022100c21904800100100a2430090a020960140824104020809128021004180b20144024804100901960020864800800101a2016496082c105a0084081090c1018200448088481602204401088000,
    0x809,
    0x2482084090d024104800900922024304824b04120024128022104160a0412022c80490d10412080410510096402c82010410892002400190090812412806090812082400482c80480c00614080810510082192582410082092012c80590402002590402190032002110420014402890c02428082c105020904100820ae0880802128021006100b20144024804100c00125820b04800805941824304060802103e00044808848100c204001088000,
    0x24880904108921904800900908124404860908120824004804044808806008a2810490e104164044104820104004220841100804324004850105820a0412082010430081b020420244a0084018402c805100920104030005800a0012002000434080f8204200448088481013201841088000,
    0x2482086c12082110480090582090002482210c121024104800904808140184004180228921900b2590082d104120804104108220004b2010090812412806090812082400482c104110b20125804b0480880592c804168820904020824800900025900800104100020100a24300908880b0414082410402096010c020a2011080912802406496082194402480410090c101820164800800103a00044808848101a203c01088000,
    0x109,
    0x4904108121a04820900120124128060908120824125804b04808b0412c80590402c12194082190510190422082410082092002400014402090c10408082c1050209041008206c0810960125820b0480c809128024306100b201440248041008059600200448008001028203801088000,
    0x10105820a0412082010404c92c10582580400ca01921824864a0084018402c805100920104020044808a001200200041088000,
    0x2488090410892190482590090812410436090410882412c80590090a020b0414082410496082c102200341060901901820864030809128021006100b201440248041008021600280048008000,
    0x404160824b0482080412042200486080194032580490c806108320244a0084018402c8048089201040300041088000,
    0x4904b20164204820900120864020c0440090812412c80590812082400480486480010010420500082cb04024225820b050209041008243041108801203204c010c960100c203003408091280200448088059440248041008000,
    0x2482084090d024104800900922024104224864120024024204904110821a0482090012022814002440090812440486090812082400484400490cc0400422084482c800160804850105820a041208201040dc01803002200409812194c02580430080b868020044808840100b2c8041088000,
    0x124104204868120824004804910120821124320900120121024880904321024104824864108a00100b3010090812440482190812082400480084410880592800416480202090c14082410402081a002d04064c008219022002c003096010c0200448088091280201641088000,
    0x40416082810482080410442006500c80992432200420c80614c0258048088481060202441088000,
    0xc9,
    0x10105820a0412082010400ca0191402486404c8419060201848088481220258041088000,
    0x12440482084490c824004804840920822104340904120024100b2500082c12102488090c121024104824864108140020b0610090812412806090812082400482016090c105830800844800100100a2430090a020b041408241040209019037008641808168022000448088101602202401088000,
    0x24880904108921904800900908124121860908120824004806104a00905c0416082810482080410602034090c8088220200448088061300220041088000,
    0x2482084090d02410480090092202412184090412002412800416090812412806090812082400480486082c02110420014402890c02428082c1050209041008204e010c810101e00044808848100c202001088000,
    0x920821b04820844120024128024170105820a04120820104340921900f000448088481013201841088000,
    0x24822104108921904800900908124128060908120824004804164108005100a24300908880b04140824104020821901a00044808848101a201c01088000,
    0x109,
    0x12412802086812082400480014402890c02428082c1050209041008200448088481028201801088000,
    0x4904a0182420482090482c805121804850105820a041208248648088481602201601088000,
    0x1241280201641088240048243009088109019408241040208481602201401088000,
    0x4904a008211243209001201214041608281048208041083201201088000,
    0x12410420486402882400482032c1048089041008201001088000,
    0x101048089219208201041088000,
    0x8088219408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_6 :
    ∀ b c d : ℕ, 6 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*6+v*b+p*c+q*d)%48 = (1+6+b+c+d)%48 := by
  exact six_cert 48 6 [0x89,
    0x24828110120901a04820900120904020820840031804020c2010090812414088090c121024104800904820921920200844108106100800104048121024828110121824204820900120904020804c04808021104220104180030100b04840920a0440482430812082400482410082096012436010083080400082084402c94002602416412c12414088090c12102410480090482010410020018490c10610080010480880590420880482c825b24004840920a04404824b0812082400482410082082180582430490c80400082880402c90142402416412c920024028000908124140880904b01024104800904820104120320864a00106124300104860805b2404480490082590420088c100122104004845006020b04140824104020920104034004010b0010442400400085502032132021c121920b20e400a082d80602084001081380442440442092c10582404424096410c8243041088000,
    0x2480114502182420482090012110412080410403082102c040104020004024204900228a04105840904120024220824100820121c0082c804808804128020840148a20044020960908124008a2810c12102410480090882090402082018490c320020220100020021104204160034825b24004840920045140824b08120824004844104820104100c0424490c140100828804808148020b2084412c9200240a080090812402c02810c121024104800908820904125804b00148a2002432010416192022402480090082583082084810082000402018480004894016082810482080414402480410090218002c005000900100028064220021900524164180839005b002641081021020204c096082c100224044240a0c12c8219041088000,
    0x490400a024140840904120024120224864820104104200c0c02100410080484092090c404828108120824004825808820904020820240980821200820100020940120b04904162024140840904120024104344104820921920205205900021100800104010905944020960920960404824b0812082400482406882090402082500490c90c020220100020840120b2084412c920024022100908124101280905021024104800904a0110412080410496012c100224864021120124024164808825921800844100020320044004b2012134018082500502090410082c805100920104034006000b00140024004000841824320e0082c82d80982440408082100d024b0416081281082404424090c1018259041088000,
    0x609,
    0x1609,
    0x124004220844801024104800900908124125804b0c12102410480090416002192802c804808904020824304200a2000422010481082592c824800900124060880904961024104800901020940104364108820904020822105100105a00820104108825924004801a2012102480c104a00b2020482090012020410802880c821104120804108900920024004044020004104b25900b2034413002084c80086412000400090812412802c80c121024104800901020a2012036410882090402082480090010592582010480882592c805904160822004220844800805048824300908300c04160828104820804108021240180b2014402480410091010202086500090010002416496082c10d020f401840099218240442408841042004401088000,
    0x24820860910900124320900120a0402420490416202412034090412002412020810486092192804410482010410422416420013012c820960920b0440486090812082400482810410c901020c2486882090402082100482c82104402590412d920024204904a0202416404090412002414082406510010632084410482010412402416480900412c820964100020140000844108106100a4400480012116018082c10502090410082500420083600442c80510092010403400490cb00140024b0482c82b80d02080001090c104424044240b011108204201088000,
    0x920021960824004108824004805805020121024804244a0182420482090012082214080810014892c025844104820104224024800901004104b00100108820100c0014402810c02424c025805820a041208201040489401080207a2100b20144024804100d00125820b05000905900020344860902100224044240b011020021041088000,
    0x92012410442086480102410480090580804514080484092080140482406812082400482404410ca0404082486402d90422082410082082104406010412c80402420490084894016084090412002406402100496012c02022404090d10412080410890092002402096402082120402080402810c024204904a02024160840904120024104401145020204125804b04808921920804104900120300820964020004104000804028244121804840f42020960140824104020b4010122500420083782032c805100920104034006000b00120b2400400082c000224044240b01103c003e01088000,
    0x809,
    0x4900920021104204868120824004804840921900404824008120824124320841140800008a2590090812402122500c121024104800904030901004301144b2012180522416c821104120804108900920024020884020004024204904a02024304840904120024125804b0480882192c80590490c905b2084410482010412402096410800510080488410012103388082c10502090410082408417c340101224b0416082902432c80510092010403400482cb00100224004000b011038003a01088000,
    0x4900108821024340904120024024210030105820a0412082010430080e025820b04048940104328304860b201440248041009059002240450009001000205041088000,
    0x92082182442084490c82400482590090812418088090480102410480090490c164104220164a00140120b04846006020b0414082410402092c10582054080cb4010122486420080d88402c805100920120b24044010b001044240041088000,
    0x92006818016082810482080414c02580400ca019218208640489401080200a6100b2014402480410090218002c0041088000,
    0x2480490410a02412434090412002402482088410c964204820900121900220024000908124320080904b21024104800904a00921900b0084410890590800114502012101e080824b050209041008206a106090190182054090cb4010122500420080c88402404482c9201040340041088000,
    0x4904b2016430484090412002410c844004800b04024225820b05820a0412082010486080194032580410c80c00d0210640489401002240461009059440248041008000,
    0x92012410428090490d02410480090092082182442084490c82400482800090812410138090410d02410482486410880592000400482c1210248008a4111824204820900120021120004004010905920404840842020b0414082410402081d82032064130092190c0204a005c340100224044200b01120b2c8041088000,
    0x2482086091082112432090012000582420490404882210c84090412002412802084480010591002c100908500c0412182810482080410032026409002190d02580430080b0002240440489401080241641088000,
    0x24820860910821124320900120805824204904320821b04840904120024100b04244a0090590c18082c1050209041008240644008100243202a1300960100224044240b0110602500482c8000,
    0x10c9,
    0x124024820850120921a04820900120124104420864861024104800904a00140120b048404a2020b0414082410402080f00d02486440080980602404424096010c0244041088000,
    0x92004840416082810482080410d0208641809801002240442409101020258041088000,
    0x92012410428090490d02410480090092082182442084490c82400482500482c12402122500c12102410480090010890584502408402810c024204904a02024304840904120024124324164108005100a4400480012101f08082c1050209041008206e090c817000224044080b011020002201088000,
    0x92012412802088c12102410480090082c821000a2014122090c024201e10105820a0412082010410c9101002240442409801100202001088000,
    0x4900920022128060908120824004824160028805021804840362020b04140824104020921900224044240b01100f060041088000,
    0x24820884a01824204820900120005100a0430090801490216082810482080410022404424080d100e002641088000,
    0x24804904a00821900b40904120905900a0910486012100c080824065020904124324044240b011140201a01088000,
    0x24820864a0082112432090012010c024200430105820a04120820104240841900c005041088000,
    0x4904030821024340904120024024204904a0080590422486412002412180484408480cb04140824104020b011014001601088000,
    0x12412802084090c80510480090090800cc041608240448208041083201401088000,
    0x490410810612432416412002410190442404490c9041008201201088000,
    0x22404410ca041208201041088000,
    0x40460209219408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_7 :
    ∀ b c d : ℕ, 7 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*7+v*b+p*c+q*d)%48 = (1+7+b+c+d)%48 := by
  exact six_cert 48 7 [0x89,
    0x24824040108821024340904120024120804100920a0412048090c121024104800904820104104225804181804122020100908124140824304811824204820900120904020804044808b2010424010402000412800416090812414080810610082c20482090012090402080486190010112020084402000414400416012c02202420490496012c40482580812082400482410082090c024304244a00101100800104108105804b6480890092002400490502096040486090496082400482410082080112800486510090c100800104808105904224800900a0004c821200908a0084018082c1050209041008248041008498a0030005800a00120020004208021900b20dc018082c00982080034081301082040496082c120221204b208641300243041088000,
    0x4900160a0412186090812082400484410482010402902c804108005826020100020905824204900228a04184020b08120824004844104820104020224040848940104220105100905804b2c000908124008a28104b0182420482090012110412080410490c10112020500010880400082416012e12032400484092016014088090c12092c10480090882090402080500090ca20044024304022120120b20844900120101828004420121009128030105820a04120820105100920104020346800c001003280048008001243201641b00419056007e0880802102504b0416080112022120580896410c8203041088000,
    0x490480882194086090410882400486410882090402080490016080114082406812082400486410480890402082c80410880592800500402000402420490496012c140860908120824004820868820904020824304808805944000844020004004b6480890092002400c220244a00b04140824104020b20144024804100828001a24064180a0012002000402c81e022020404340812025820b0411080112022120450090c12c8219041088000,
    0x12412c020b10120a04204820900122104120224864820104128020841141804120b2010012c12102482024d022024140824b04120024128020868820904020828804808840300824164020821124004801a2096402c804840265a00c0412802810482080418402c80510092010402006500cc001600248648008059083207a034092c10582026408c08412022120486080c1140259041088000,
    0x609,
    0x1609,
    0x24804840920901004404c0410d02410480090010882100608410402d10412080410092030410102500590102410480090102092c02582880402c90112080410416096412400480010880400086080432082000400484092030412802c80c121024104800904880884144024b0096110412080410890092002400096481080410424080410080512181090090812412802c800c2182420482090012020414400880410c80592582410082092012c80590012c82c100800104100864100a0910212090c02420c0210e0180b0414082410402084012202040610090194402480410083b825820b0402ca0012002000506090c12022120442082d803e004001088000,
    0x24820860108821120040904120024140804840920b0412808090590102410480090502092c025828804808121a20824100821120124004800108821100800104028820004004845804300c041608281048208041280210040ec00198402c8051009201040200a420c805960028004800800120221205808884101f000a41088000,
    0x12410442086480182410422090012004514082000090812412022c10411182420482090012012194080084410814012c804168820904020804904880b04128024064960824004804044808204100b04864b20105a2082410082192010422480090090c10080010090812412802c104420b20204820900120840125804b0480822012c80416882090402082480090086410420014402000410402430090930096012202c105020904100820244a00840120320cc096082194402480410082a000b2430406080112002000411081d0108203c01088000,
    0x490c801100120060908120824004820240228a0412c80484092080112802c10c12092c10480090480882194082590090ca20120b64108820904020820844900120100a2430402012101014c025805820a04120820105a00809128024b0416081b82432c805100920104020166800801120228004800800101d021041088000,
    0x2480490090812410422800090cb04204820900120124021844004800b0420482090012022812c805905020204024203400642020960140824104020815025820b04a0084010432038210090c144024804100801120220085800a001200200041088000,
    0x809,
    0x4900920121024820841140121b0482590412002402482086010882102432590412002422002400092084810448090480096410482486410880592802000082ca0402420490c801100120020864b2082400480084410880020c804165020204024204904808808128020b04b2082400482120402c121864004165020021104200a4510090c100a2410082018c03088082c104960904100820b2080c827841820864a00840104000602100b2012022480410080d0a00300041088000,
    0x12402420490202190012c824008120824004825004108864100024160228a04024204904808c2012c805908120824004821005900864124324160228a04004220840028805004b44104820104080104004b04160a0412082010400ca0192182030490c8091280210040c00011202201651009201040203201088000,
    0x12412c805904108121a04820900120805824204904b20164024460904108824004820164800100024225820b06020b0414082410402090190182048010c80c068020244a0080112022120402cb201440248041008000,
    0x24804904860821824460904108824004820305820900120b04900110c04121860908120824004844004800100120b04840600c00c041608281048208041403258043009219024002e020c80112022100580880598402c8041088000,
    0x124024804840920821045004864321024104800900920822104304884320821104800900848940020b24000920022004330104321024104800904a001401200040009080e401b8300243050209041008205e034082190c020460058001120220244a00840100b200841088000,
    0x124004220850120921a0482090012012120c121830105820a0412082010404c80a8243258043008011202212058088091280201641088000,
    0x4900908124104208a0090d824204820900120124104300844108121a04820900120a0002420490032080812802086812082400480084480010002d0243040282440242018206c2020b0414082410402081700432048130096012022120418080a0680202441088000,
    0xc9,
    0x490090806880902042c1050209041008208641808011202212053009601220204041088000,
    0x124008814030105820a0412082010490c80112022120488081014c0258041088000,
    0x490092082210432500402c82110480090486080510800484092002212800610402d02410480090002880512180430090812412800500410c805a04820900120005100a0210610090c024203700084180901940824104020801120220405808815801e002001088000,
    0x92082212800488c12082110482416402890c1808048400a4810c04160828104820921920221204c00880100f000a41088000,
    0x12402420490410c02110420486812082400480910090834080c02032c1050209041008212040688070300220041088000,
    0x92082192802084090d024104800900860121002100330105820a04120820105808841900d003441088000,
    0x920821100b2500486080510480090092080610420418490c805104800900908124128020164108121900a2090012090c024220424064110b0412022410402080f8016001801088000,
    0x4904a0082140482486482c82400480484006500cc041202248648208041083201601088000,
    0x124104200144028105a0482090012080c8011202208650209041008201401088000,
    0x112023010490ca041208201041088000,
    0x2022120410cb041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_8 :
    ∀ b c d : ℕ, 8 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*8+v*b+p*c+q*d)%48 = (1+8+b+c+d)%48 := by
  exact six_cert 48 8 [0x89,
    0x92092182420490480802110428090490d02410480090482010402482810102082c40482406812082400482410490c901004c2084402c94002802010482c82582420490502020412c08090c121024104800904820104124300984808805904208804020905904b8480c900121140108020b82020b04140824104020920104020a20030d0012032c00500090012432416426081e00d0204a0420902102024b041609011090259043209801100243041088000,
    0x4904160a0404082406c12102410480090480890402082084002c10912800500082c804104b01225004200c04160828104820804144024804100806100328064180b0010432400482c812008324404080884125820b041109011090200a4b208641218260041088000,
    0x4904b0016014082406c121024104800904808921920804104108140101800a4482c130104b0484092016010022810411082c20482090012090c120224100820805904200a45100905a0082096411012102482008400c92c02582c80812082400482500882090412432404110090c004224170900825a24024800900964024204904a0014014088090510102410480090c82110412080410490012010982486482d004104b04b0410002012c805904800122100a0098424080196480484d00404894018082c10502090410082c805100920104024064068d00180024865000905900020e6017412c105820880008901100c2c04506096410c8204601088000,
    0x4900808901104328104b01024104800900c21904220824100820121024801164008045140860908120824004806104808921920804100108821020b0210420082590082590090804cb40101225005820a04120820104180b2014402480410084c103900864080b00120b2400496082c10220210400890110902018486080c12c8219041088000,
    0x4900920121024820840910900124328108120824004804904808148104304885021024104800904048106320844104820104024820040810860120328108120824004824040830921a20824100820821120b2100081082582c82010090812416400c804a0202414084090412002414402086496110412082486480890592400480412c164100800104c00424104004184320121037806d0d00602094014082410402083200442c805100920104020aa090cd001800241641609001000207c04209011044243040308108140259041088000,
    0x609,
    0x1609,
    0x124024204904880102128024064961024104800904808005908028804b20105a20824100820821104b2480090080520082010090830081c001324405820a04120820104110801940320184960821944024804100841920b2830486090114002400411080f0013201841088000,
    0x490490c12102482c10410c90040482084490c82400482810402c964024204904a0014016402406c12102410480090480880592c80590490c90590584410482010412400480402800630080488402012116010c0208a2020b04140824104020940120324b0416081c02432c80510092010402416400890110042c0044209001000203a01088000,
    0x109,
    0x124024804044808b04128020b0812082400482016090ca04004c2416410886414402430882090402080484062130096018082c105020904100824064048940100c2486506090c18402c80510092010402c04406c50010442c0041088000,
    0x2480490090812442006400410c90012c840904120024021225000a00a0410c804840920901021225005820964204820900120980024321005020864104200a45102104100a2096482010402480404480814016082590812082400480600420092194082190010882112048410402882592080410090816002b04c025804960a0412082010500cb4010122500486080c104701066100901120b24804100818801a021041088000,
    0x92012402420490410812212c824865821024104800900920809420025900b2090020482090012094002802190482ca0402420490480814012c80590582102410480090420034412432416502002110420014402a104104b44104820104025004804b0416096014082410402081f80d02430490c9401080206000089011840241651009201040203201088000,
    0x809,
    0x12402480484092092182420490410812210182486c121024104800900920021104208a0090d824204820900120121024884004041100120060908120824004804c041089059640243000288051060048408200fc01e08082c1050209041008206600a4121900c2d00400890110802c04405c10598402c8041088000,
    0x4900908124124304840920821804220844030921a04820900120304024204904c0010912802018480102410480090098082110802c80481080502182810090840081b003304084860a0412082010430082190280018400890110122500420080b020b240841088000,
    0x490410c02110428090490d024104800904a00905980110024306020b041408241040209601243202a003090110902c0440489401060241641088000,
    0x21826004010c041608281048208041043258040089011090200a4180b4010122500482c8000,
    0x10c9,
    0x124024804840920022004325004181824104220900120184100a21005820900024804244a008218244609081208240048061040291001200040009080c401780d026005820a041208201041809011090258043008108012044041088000,
    0x4900920921824204904a0014010432016c12102410482416402810232000098480012101180042040080cb0414082410490c90110902c04403096010c0202201088000,
    0x524084180c041608281048208041090244040808061005258041088000,
    0x4900920121024800844108805928024308120824004804840920821804220840830921a04820900120801824204904a00821900b041841089219048009048108019218048406600c410190442c10502090410082c04409c00e000c201e01088000,
    0x108019403244058209011208201044008419013201841088000,
    0x920921824204904a0080590428090490c9059048009048601211021203203020209011243241040209801100201a01088000,
    0x109,
    0x4904108122100a2486482d0241048009040640089011808248650209041008201601088000,
    0x8901109020865820a041208201041088000,
    0x10110442c04490cb041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_9 :
    ∀ b c d : ℕ, 9 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*9+v*b+p*c+q*d)%48 = (1+9+b+c+d)%48 := by
  exact six_cert 48 9 [0x89,
    0x920921824204905020204104004904808021104208a0090d824204820900120904020804905020821920220004108121a04820900120904020820240908124140825804810809120320868120824004824100820021104205005100220020b0096402000402422802100416002a08082c105020904100824804100824020320740180c00104320164800800110820480880802125820b0480884812c821904c008801418243041088000,
    0x92082212020810010882102434090412002422082410082012102482004502020402038090410d024104800904808904020820840148a2004402416012d004100804840244a0084010c230105820a041208201051009201040203440e404c1a002486402ca0012002210408c12c105820044808848160225904320a0c1218203041088000,
    0x920901104328100108821024340904120024320844104820104024820040228a0410442c80c121024104800904808921920804104108220020b2210012c840104425900908124064020205020204128060908120824125804b08820904020804044808105a2402480090100412c805900860005100a4080410012412800500502020414406090812082400486410882090402082480090010592580096480900412c805904100020100a20b0480010016480c900909a00809128021006020b04140824104020b2014402480410083a801a2086488080596002800496082c105e00044808848160220840b208641018204401088000,
    0x4904a00140008a28104810a2020482090012010632084410482010412402416480802592c80590212080400082080010010632002190592012100990c220244a00c0416082810482080410442c80510092010402040490c802900b24b0416088412002000480884810442830486096410c8204201088000,
    0x4900908124104244004800121940825808120824004804904808148104301145021824104220900120848100b2c808820904020804901900109128005005020901a0482090496012c100b64104808904020864804b20920024008a0212000510082430086086410400c220ac018080912802c10502090410082098080cb2014402480410081e025820164068c0011082004480080014182430406081002c8219041088000,
    0x920124124304840920901104424300862024140840904120024000b2c810820940220824100820124164020044a0014012032810496082400482880480a1041243441048201043240208449001200848201448608040008048409c004c825868030104a00a0412082010400ca0198402c80510092010402074002c8419a0022104808a0012002000404c80f8140259041088000,
    0x609,
    0x1609,
    0x2480484092092182420490090d02010400490410c021104244004801824204820904b20164024204904110821920004004108121a04820904b2016402982000090812412030404480880012802086812082412c804860b0802110422100510090c22082410082024402420c020a6014002608082c105020904125820b04340820004320642100b20144024804100848110820382800c001600280048008000,
    0x24824860908124104300844109900024324004b20824004828100908124121820868800900104204864b20824004828101020940120b0490582090110102501012082192c820900120a0404082600482c029144021904860805120804100908124120304044808822164060904b2082400482810490c840120b2084110086432082014482010432400484580430083100133010582092c120820104a0084010560486412020c12182c8048089201040221040c800d8044300041088000,
    0x920121960820800920901160825000a0096402c84090412002402432810082c82110c828800028805004b44104820104024804044808140104425900b21024104800900228921820b0084410822012042014012d104120804100908124125804b04808b2012c805908120824004820b05020105944021904108005100a0096882090402082480090130096010c020be096082c14082410402080912802086506090c1018200448088059440248041008248032003401088000,
    0x920124104420864b20164104224008120824004825000a0090582420490480814012c805905901824204820900120840124324160108821000a20141220025b2084410482010401f04c024b04160c0416082810482080416802024490c840103000044808848100b2c8051009201040203201088000,
    0x25820b0530096018082c10502090410082430410c809128020044808848160220166100b201440248041008000,
    0x92012402420490490c121024820841140a0002432c10c121024104800900920022904400864030900304840904120024100424160860902100a0810090812400584400480080616086090812082412432084482c130000a2014486010c005204840940120022820425805820a041208201040ec12196802004480884016022054002c80b82042c8041088000,
    0x92012402420490490c121024804868100820024800844108a0002132486402d02410480090090812410902088404094040482400812082400480416590090c100a20c05020121024800b04a0014012008090402d024104824864108840026020140228a04121804300908124128020b04800100104320168120824004804164108800100a01145020204144000960908188030005d00b22020901940824104020821904e000448088091280210040f4005902a002c01088000,
    0x809,
    0x12402432190410012410442086403002110420486812082400480014480010002424182430481081102032c1050209041008200448088481602202801808091280201641088000,
    0x920921824204904110821901025004108121a0482090482c80522002400090812400c828004a0012240482084490c824120b20144800184164004840304340818000330105820a041208248648088481060210640880098680202441088000,
    0xc9,
    0x292042006500cc0416082810482080414c0258043008029220204041088000,
    0x920124024204904108808100b04864a01824100a2090012012412802086402c02110420486402882400482100442090c024202a0050080c88018082c1048089041008203c088096010c0202001088000,
    0x8400ca0190443010480892192082010404c84194c0258041088000,
    0x124124304840920821100b2500090c805020b40904120024024820184108140000a2486082d024104800900908124128020164108005100a04168120824004824300908810901902f00044808821940824104020812801a001c01088000,
    0x1922020044808c041243281048208041083202641088000,
    0x124104200144028121820b6090812082400482032004480884810432c1050209041008201801088000,
    0x44808848160224865820a041208201041088000,
    0x808848160220866020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x43280048008000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_10 :
    ∀ b c d : ℕ, 10 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*10+v*b+p*c+q*d)%48 = (1+10+b+c+d)%48 := by
  exact six_cert 48 10 [0x89,
    0x124124304840920a04040804840920a0412432080090812412020084410803012202486c12102410480090482010402482810410c901024420850120921a04820900120904020820080908124140808104a0014014408090c121024104800904820104324044804900120120b20964808021100800104b20164104000805920324180804845004200833806300bc2020b04140824104020920104020a2026082100d02486482cb0014002400400092c10582404424096410c8260044008118418243041088000,
    0x124024328100908048940108020440014c0416082810482080414402480410080d10d02086401490590202c004960900100024044240b0112c8219040149801218203041088000,
    0x921820124320800908124120304044808204100004c0410892190480090402d104120804104a00905b4010122500420081900602c10502090410082406510092010402440490c810820b24b04160b00100224004000b0110442590432090c1018260041088000,
    0x124120200860980a0400422084090d024104800910821904220824100820124105800b00c2090104082430590102410480091082094022082410082080c12c820960920109128006105020204404828808120824004824b00961104120804108900920104b2084481082c100a4010402000412182c900908124128005000c20a0404082880480d02410480090488190412582410082092012c820964c00821000a2014416080402442080592032402420132d004180940108030105820a04120820106100b2014402480410083702582416416c041900224045000900100028304b20864103e004001088000,
    0x4900920821220024000800921c04860908120824004804904808148104304305020130104224864120024109084104a0110412080410092082c02022404410ca04404824308120824004825000981904220824100820a20104b04904a00140106000c05020901944040904120024125804b0480892192080410490082590420014402802c140040104020004164804840d60308b40101225006020b0414082410402083008402c8051009201040209e082c81e000224044010b0014002400400096410c8203e01088000,
    0x24824860908124004220844800c2002432810c121024104800900908308809902a000a404894016082810482080410d0203c096082194402480410090590022404424090212182030411090012c8219041088000,
    0x920124104300844800100101224865021024104800904b20121015009824404080b40180825005020904100824b0416080e82432c805100920120b2404424090c101834006000b001400259041088000,
    0x609,
    0x1609,
    0x490090812410430084410990012c82486c121024104800901020121024804044808b20064025900b21824204820900120921820b20841100864100a8410412d104120804100908124125804b0480882212c80590c12102410480090090ca2000422084432080542082096882090402082480090030082b00052026496082c16082810482080410802086412420c1218240461009059440248041008141032003401088000,
    0x2482c10490c96402420490480814012c805904c00821900b40904120024124324164108005100a0910420c825b2084410482010416010c024b0416081808082406502090410082500490c90c100224044240b01120b2c8051009201040203201088000,
    0x24825900b20821920004004a00821124320900120105940800144028830024225820b04300902101330105820a0412082010410c940100224044240841901804166100b201440248041008000,
    0x2480490c10092190400484092002210102c101820021120004868120824004824164180805040804840920a01c20020868800900100b2084490c824004824160028805040820c0090812410584400480082190102016590102410480090482c130100a0810486010c144020960a0130096010c02096080cb04140824104020921900224044200b01103b0054082c80b88402c8041088000,
    0x4900920022004304c05820940104224008120824004800144028030140804840920109930020864a0014012002084490c82400480014402810c140820c00908124128005004800b04000b2c804321024104800900028805100028100980a2004402096090812c00290042580400cc041218281048208041002240440489401080207600a81059004202c01088000,
    0x920124109004244a00140100b0418480092190482416402810212180430502012101300282408506090190442c105020904124324044240b0110122500420080a820b240841088000,
    0x24820860108821000b0424490d82420482090012110012000d028304860801940325805820a04120820104240b011014010641809401080241641088000,
    0x12412430484092086412432080090812410430084410880592802486486102410480090400c12102482190610002110420500090cb042048209001211001200048443040608198203205c2020960140824104020b0110602042004c34010122500482c8000,
    0x10c9,
    0x92012402420490090d82002420490c10092190400484092082104502016084892183082014482c824004804900108821100b2500090c184100a2416412002402420490410c021104205004040921900a2416412002410d00484092002192802016410822802432014482c824004824305900121027004c0406412002180602404490c9041008207000b000f8011044041088000,
    0x124024300160908124128030800c20821000a2014082d02410480090420090c02420042006418080f00022404410ca041208201043009101020202001088000,
    0x920921824204904a00805904204184028921920b4090412002412180484408480c80e00442404602092194082410402096010c0201e01088000,
    0xc9801002240442408219608281048208041083258041088000,
    0x4904108005100a0210490c905b04840904120024101900224044080b0112432c1050209041008201a01088000,
    0x224044110980104330105820a041208201041088000,
    0x920805122004844044240b01100b04866020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x3001243240041088000,
    0x432c0041088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_11 :
    ∀ b c d : ℕ, 11 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*11+v*b+p*c+q*d)%48 = (1+11+b+c+d)%48 := by
  exact six_cert 48 11 [0x89,
    0x920921824204905020204024204905020921a04020800920a0402432080010090002482404010882104502030090c806304840904120024120804100920a0412032086400090116402084090d02410480090482010402122500082c12102482810102010912800500510080630484090412092c12080410490d920120224800900884010825900b2080412182c901920026104004905020204128005005100220100c24068120824004824104960121a24024800900021104202104b20164100820b05920324104000804800a00840108c0110020c03e82042c10502090410082480410083781082086402c82e82202040496082c120020004b20864100c220041000110418243041088000,
    0x124024328100908124008a24861020820009128021004098010806030105820a0412082010510092010402210490c805914024b0416080112022800480096410c820184c008801218203041088000,
    0x490480882194080084410800602432c808120824004864108820904020868020244a0084010c220086020b04140824104020b20144024804100810025820b04500801120220085800a0012c82190403090c1300220041088000,
    0x12402022404410ca0412182c804108121a04820900120940320844104820104024204904a00140008a28101020a20404860908120824125804b04808921920804104900120000a2014011082c005860105920804121820800265a00809128021004810c0416082810482080418402c8051009201040201640f0001120221204810c001600259048008061005203e01088000,
    0x920124024204904109100120004005020204110860908120824004804904810901904420004808204128020b08120824004800a44b20105a20824100820005100a09100908108020009820244a0084012202c10502090410082068096082194402480410080112022120406880f041824304b208641200200041088000,
    0x24824860908124004220844800830000c24870121824204820904b2012104c101320540880802128030105820a04120824b0416080e82432c80510092010402120580880212182030680096410c8201848008000,
    0x92092182420490090ca00024204904108030024444004800100140820164b2082400480490410c021120004004030121940820164b2082400480424090812412032c80480880812802000502080592c82090012002914400880212090c100a2410082086402420490496012c128020004808821940820164b20824004820b041088400848641040289040208219089009200240220204041a0032020420244a0090192582410402082c004320940420b2012022480410090c12042068050080e02c8219041088000,
    0x109,
    0x609,
    0x1609,
    0x92096402c80484092096412434080410012412c805900980021120020164a0090c204820900120864100a00c0090812412c805904800100128020164108121a04820900120864100a20002120840024225820b0434081f803a04064110b0414082410402090c120221204420815000b20302100b201440248041008000,
    0x2480486182012102482c101820821920004885900821024340904120905900a2430086042400520484580430080210290006500cc0416082810482092192022100401488410832016405c00218402c8041088000,
    0x12402432c100908124024404864100020024204904110821826000844108140120021908120824004801145020204024204904c00b04128005004800b2010420486812082400480114502090c08482000090812412802c104800821900b21210120864104220900120840140820005100220004b24300908340960120420a4080c826080824305020904100820244a0084011082078002c8150204202c01088000,
    0x24804904110821960825004108864024324008120824004824084180a04024204904a0082c16084400480086440482084490c824004804c04810a0408482880012c12101c04c02580400ca01921830105820a041208201058088091280221040a00059060202a01088000,
    0x92012402440486410080582420490410880802442016090c109128060904028824004802600085060901901820402020b0412022410402080a068020244a00840100b200841088000,
    0xa4860801940325804300c041202248648208041060200a420c8841280201641088000,
    0x920121024804864048121024820840180805901025004860805020b4090412002402480084410880592800418490c805020b4090412002402420490410c021104205000830121900a0416812082400484400480006081e8203207201109601202208650209041008205a00800090108202441088000,
    0xc9,
    0x4904108805928000144028808020b2430812082400482042406418080112022120410c9601408241040208080220204041088000,
    0x809,
    0x12410420014402824402430416442182420482090012080c80112022120406882192202c1050209041008201c01088000,
    0x1120221204880810124330105820a041208201041088000,
    0x124100a20200908124100a04864100020024220220404110809004320182020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x1108219200200041088000,
    0x4001243280048008000,
    0x43300041088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_12 :
    ∀ b c d : ℕ, 12 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*12+v*b+p*c+q*d)%48 = (1+12+b+c+d)%48 := by
  exact six_cert 48 12 [0x89,
    0x920921824204905020921b04004840920a0404082486010090002420490480802110420488404818412438090c12102410480090482010402482810102086000442500480c92c025860908120824004824100820821120b20968900920024020140860b24064820100908124140820c00180940028028801102024125840904120024120804110900905904b24804b20164100a00b05920324100804180908124140808104a0014014400610480c821b04840904120024120824864808905924004804b20164100a0018592032410080418c1001211401080212000a0845806021082020b04140824104020920104020ea090c905902024b04160901100425904320900104420b400f80108418243041088000,
    0x2480114490c184024201225004180802902004084308c04160828104820804144024804100802920b20b04008901109024084b208641400240040008029218203041088000,
    0x124109024865020121024860808100921804064000908124064020205020800020224040848940100b20844120024121844104820104104b00144028840024204904a00140140808105100901901a2086402d024104800904808921920804104900120100a0910411002d16480c90c02100410080484d004048940108020b2030882908082406502090410082c80510092010402416400890110902c0440f016410c82c0050009001000203e01088000,
    0x124024404868100820024204904810901901028104808109128022104160821104800904b20105a2082410412c80510802006090804c84c10122500420081a00d024405820a0412082010496082194402480482c90110902034401080f02c82190486080c1400240041088000,
    0x4900920121024860808100921804028100908124104244004800100140824864240805964040904120024024804044808021808a28101020021104204868120824004800a4482d90422082410082012102380450d0040489401080207c080cb0414082410402081882432c80510092010402c044074102101a25904320d0018002c0041088000,
    0x4900920021104224000800045140808105900964204820900120121024804084a0092c02580404480820440482590812082412432084420082c100a20964820104224024800900b24024204304404080b40101225004200c041258281048208041043206a2100901120b24804100a0c121820304b20864101c002641088000,
    0x92012412430484092090106402830410c940024425900b20821124320900120905800a20150820825a20824100820124020224040848940028020204b20164105820844120024120b00144028902104b44104820104024204904a00901925804b0480882192c80590510102410482486482c005100a8410412d104120804104900120164804840c4030882f80042d00404892c10582c1050209041008248640089011840241651009201040209400d016410c8203601088000,
    0x124024204904808109128020184b2016410102810416082110480090002880510800886412c90c22082410082030881800132408496082c101225005820a0412082010400890110902830482cb2014402480410080d02c8219041088000,
    0x920124101a24864b2012100f00d024b0416080c82032d00602094014082410490c90110902430406090598402c8051009201040259041088000,
    0x609,
    0x1609,
    0x12402420490490c12102480488090d020104004840920304204024860100045824204900108821101000164c0012192802c80480080510480090090812410430084410812202122500490c90010c82014412002404080484092082c00432500590090010422020090c864100a2090012090212182100510082582480c104a00821920004000108821404824864028824004808104200a2012182096090812412802c804800100105800b00108821024320144120024040828800980205904b2430090830083e00790006404c839806c1010486090112082010420082f004f0106482c81e802a002c01088000,
    0x920921824204905820921b0400484092082180422084402c940020c24870120900120b20900120a04024204905820304026020840a00b20024324004028905904800905020830024204904a0014010432016480010610428090490c90590480090502020414400880412c12116010c02098080c8238044243060209011243241040209401080207000a01059060202a01088000,
    0x490010cb04128020844320b20024320144801024104800900860a0402420052580400ca0192182030400890110432810482080410122500418080a020b240841088000,
    0x24804904048921900b0484030106090190182026000890118082486502090410082d0040489401080241641088000,
    0x920821140004244a0010612430910082cb20204820900120860801940325804110901109020865820a0412082010404804190122500482c8000,
    0x10c9,
    0x32806418090110902580410cc041608281048208041083244041088000,
    0x4904108005100a04184180921920b8090590102410480090406400890110442c04530092198082c1050209041008201e01088000,
    0x92000512436080090800890110902034403802194c025805820a041208201041088000,
    0x4904028808024204904029020124300804a0090590110902c0440501101243201a20209601408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x4904a00921920b0484c0050009219000200e01088000,
    0x1108219400240041088000,
    0x50012432c0041088000,
    0x43340041088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_13 :
    ∀ b c d : ℕ, 13 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*13+v*b+p*c+q*d)%48 = (1+13+b+c+d)%48 := by
  exact six_cert 48 13 [0x89,
    0x124140808100908124140804860c2102010400490502020410400080480010002422802100418081700982050034081002032c105020904100824804100805925820b0480884812c821904c008801600280048008001418243041088000,
    0x24804865020121024801145020921904000800908124008a2810480c800000c0404480814008482084490c824004844104820104000a20141222120164804840244a00840103d0008434081b000322105820a0412082010510092010402004480884816022590432080f830022005800a001200200041088000,
    0x920122024328101020820024824060808901040820184160821100b2500486102410482590082d10412080410122012102480408080ca04040820184808140100b0418410892190482590082d10412080410122084013002c900908124125804b0502080012800404480880594406090410882412c80416882090402082430411192016482480090026080912802100481083080c224064110b04140824104960821944024804100848101a209a0b208641036003c011090c1018280048008000,
    0x4904808808008a28100108821000b0424490d82412c820900120905b20820144820104009968020244a0084012202006500c884160824b0482080412432c8048089201040203a020c96410c82830486080c1300220041088000,
    0x124024804840920160204020800100a0404080484092092c02582500080890110002016404096402c82084412002410582014012d104120804104860b24124004800920102128024b00960a0412022016510096402c840904120024000a2014012d10412080410890092002400190090812412800500480c800125804b0480822012c805908120824004800144028025a2082410082092016480c90032090c024207100de088080212802100480c833825820b0502090410082004480880594402480410080212c8219040608278036003801088000,
    0x24824860908124120304044808806008a28104b2016408482084490c824120b20141220025b2084410482010416480484040404c819020420244a0092c105822105820a04120824864808848100b2c80510092010402590432080d8044203441088000,
    0x920121024804865000121024804044808140004325900b20a04130010904108921904800901220840004b8410432110412082c900908124125804b0480814812c805905020800144060904108824004820b00160025c2082190882090416482480090034082680c22092096082c128021004420b0414082410402084816022016610090c144024804b208641032003401088000,
    0x2480490480814012c805904c00180008a2810212082112432090012084020c800960322104320844104820104018000524b04160801940320244a0088416082810482080410052830402c80c18402c8051009201040203201088000,
    0x4904b20164024204904b20121900c4080410012412c805904800100104205000830121940860904028824004821905100025824225820b0481081802032054011080912802c104808904100824304060805902820300810b2012c8248041008000,
    0x4900920121024824860908124024404865001020104004902100a00124320800100121024820841140808000b2430090d100120010904028905904800900920021104208a00910b20220024860800424100a24164120024024204904110821a20024004108228101004860980805120b2090012010c14400096090812416404400480082c00422084114080812432014482c824004828804860025804404840d601a403300032806418002c86802210480892192082010412c01e000b210640a800b8840259041088000,
    0x609,
    0x1609,
    0x2480484092012190120484092002192802016410822810c82014490c105b0484090412002412180610090812412802086402c021104221904800121820b6090812082400480810510002582420c02076080c81b84182430480884810432c1050209041008210041808059026002801088000,
    0x580400ca01921820044808848160224865820a04120820104a00840100b200841088000,
    0x810901901820044808848160220864180b041408241040208091280201641088000,
    0x194032580480884810602026490c8841608281048208041083202441088000,
    0xc9,
    0x44808848104425804300921901322105820a041208201041088000,
    0x124100a20200908124100a24304100020128004160908808848101a202c130082190c0201c0420b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x809,
    0x12412800486402090c1040600280048008001098201001088000,
    0x20058009219200200041088000,
    0x1108219600280048008000,
    0x1240028243220041088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_14 :
    ∀ b c d : ℕ, 14 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*14+v*b+p*c+q*d)%48 = (1+14+b+c+d)%48 := by
  exact six_cert 48 14 [0x89,
    0x2482486090812414080810490d020104004840920a0402442080490c90008482024090812414080810480c821900c1090480880590420098490d024104800904820825900a0088592032432400484092092c02580406400080612800488480802110420486812082400482410412c80512042c90192112012400480500420082f00d02408442082b8203209c0030b04140824104020920120b2404424096410c82408440081b801f14004030b001400240041088000,
    0x92012194080484092004512430810090804894010802046007808410032806411080616082810482080414402480410080d12c82190420c9801100202641108061218203041088000,
    0x12410202486502012102482580091082012436400212090002420490480c10112020810404012210420500416092192c840904120905900a20964820104164804840920101904428104808109128020164108029144025908120824120b2014412c90402082c901920121340101225004200828810824064080824000c24b0502090412432404482c920104025904320819801d0600440090c100c340041088000,
    0x24805804060121904000802120121024804044808821940808104a0082104502590490ca20204820900122104104b44104820b2402420132d004048940108022104308818825820b05820a04120820106100905944024804b20864101c003448609801100201841088000,
    0x92088402442080490ca04100b25900908124120304044808821940820164b2016410420098490d024104800905800825b2084410482010410c804844404080b4010122500480c92c105820640030b04140824104020b01120b2c80510092010402430406080d8044260041088000,
    0x109,
    0x92012402420490c10012212c82486402c424140804840920821045025900b20900084824861020940004c2014482c82400480490480814012c80590402c424140800844108026124324164120024108020964322104164844104820104025004804b0416090191082500420081f800c2404490c90410082060082c90c1840259051009201040203201088000,
    0x24825900b20821120004004a00106124300144028105a04820900120a20104b25820b0404c80194032210411094010022404410ca04120820104860905901800504b208641440248041008000,
    0x4900920921824204904060921940004840920821000c2c80402c808084824860800805004c2416812082400480490410c021104220164800130101024864028026120b409041200241440209607e001081e0203206e0420b40100224044030921940824104020814020b202e001096410c82c8041088000,
    0x124000d2486002c121024820844030b20024404244a0092192000400502086420482090012001490210032026409408410022404404894012182810482080410160416420c90212c8219041088000,
    0x2480490090812402432024090812410122486402c121024820840c00805824425000830921a2002400482ca0420482090012012410430084410814032000418480092190c824165021024104800905100825820003e040640e801a80442404424090c1243250050209041008204c082c80a8060259041088000,
    0x609,
    0x1609,
    0x24800164040921900a2080090800ca019218240441108841012008641808061608281048208041080241641088000,
    0x24820160028921a04020800908124100b04884100921901006104a00905901900224044240b0110602034090c808800c2c10502090410082500482c8000,
    0x10c9,
    0x2482014490cb0402420490402810c024320800100940120b04904028122104024864a00424120b048440442409601044204004209219018001e0030b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x109,
    0x2482430490c804120b04904a0010612432416410012130010442400490c8080108201201088000,
    0x8002c00410c9001000221041088000,
    0x140060009219400240041088000,
    0x809,
    0x1240028243340041088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_15 :
    ∀ b c d : ℕ, 15 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*15+v*b+p*c+q*d)%48 = (1+15+b+c+d)%48 := by
  exact six_cert 48 15 [0x89,
    0x124140804862120006024204905020204024325804100020120004905020960104004864800b20100b2008090812414080810212090100422084402c940020c2486442090c12c82090012090416480c90602012102482810480c82182022404010882110002880090c88410582590412002412082c901920c04000c04840920a0410441090430010112022016410810616002486c120964104800904820b24064830104c0192002420490496012c120320864a00800120200844108228024360904b2082400482410592032413006480890092002400490502020412802406496012c100b04044808021104204864b2082400482410592032422402480090090c184010800908a0084011082008450085202032138011084902202c104960904100824804b208641300200841f403380500070011080f0418243041088000,
    0x92004512431090090812402032810410c901021225004108884144004864b20164204820900121104120804100c00806024204904810a0408482018480814000422084110016112430590812082400484410482010400ca2018c90012100912802210481082500032806488081010c224b04160a041208201051009201040203448108801034003a004ca0c1218203041088000,
    0x12402c001145020204104020160908124120220865020021104220164a0082c12c80590510090c100a20900121904164824100820124128005005020204125804b0480814812c805904108121900a20900121904164824100820920024010106100864024268020244a00840122024064500825025820b06020b04120224104020b2012c82480410081b03002200506090c1018203801088000,
    0x124122004882120921804020304b2012102486080442082014080810590096412000484026488088412802100500c92c1058204a006c40412022486482080418402590510092010402830486080c1044202641088000,
    0x920124024204900b08809024340804b20164024204904109100120004004b20164024304244a00005100a04168120824004804904808109128005004b20164104200a45100121900a0416812082400482120592032422082410082012802401082024496082c10c220800500801120220865020904100820600b2086414402480410080d0300220041088000,
    0x12402480441010096402c82080502012102482084c80096412000400502012192800014402a024120b40904120024018801324b041608091280210040a400112023010490ca0412082010406416410c82c8051009201040205041088000,
    0x25820b0442090190c220244a0080112022120410cb0414082410402090c12c821906100b201440248041008000,
    0x92000692431090090812410422018098190022002400090c80512180430482d824204820900120124004320184800821045020b0002880512432020482ca2020482090012010c1648048400a481088410c220741a00801120221005808921960828104820804102a0590432080b88402c8041088000,
    0x2480490090812402432024090812410122486402c12102482084114080582122500002890002002810082e02410c840904120024024800864a00805920004004160805008a2486082e02414404090412002412182c90090812412802086480010010420014402882c14080416510086420482090012084016480c90090816002b020320a40134001120220244a008219808243050209041008207a0b20864102a002c01088000,
    0x4904108005826025000028805024324000800905921860908120824004804904a0014008482084480080500582008490c905c0482880812082400482100592012100210032210404c801120221205808809124330105820a041208201040a016410c8202a01088000,
    0x490410880592800014402824402432190480010014082430812082400482042406442080112022120506090c104320244a00b0414082410402080a02c8219041088000,
    0x92000593000486402882010c80484006500c88412022120486080c101304865a00c041280281048208041083259041088000,
    0x609,
    0x1609,
    0x124100a20200908124100a24860c2012102482014090c18410100484092080504880486810082000400484092080512180610490c020128004160908124100a4080410012192802c80082c80802422022120418081b00310056010c811801a00202020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x124128005004020105904024300909800a0012002086530096010c0201401088000,
    0x40010442210490c80014c0258041088000,
    0xa003000410ca001200200041088000,
    0x13068009219600280048008000,
    0x1108219108300041088000,
    0x1240028243221041088000,
    0x1240242043200801088000,
    0x809,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_16 :
    ∀ b c d : ℕ, 16 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*16+v*b+p*c+q*d)%48 = (1+16+b+c+d)%48 := by
  exact six_cert 48 16 [0x89,
    0x124124304840920a04040804840920a0412432040090812414080810490c160304004840920a0412c00486c101020104004840920901004220841140808100b20b00160921828025900b20805120b2090012090402080490502090100422084114080582122500090ca2012c80590402890590480090482010402420490502082192020084410880592800500510092192c805904028905904800904820104130004840920a04040804044808021104205005100884024325900b20805120b2090012090402080600424012102482810480c82182022404402c82104402210042092182c82014482c824004824100820a60424064800908124125804b0010c940020224040910821110820204b20164100a2416412002412080410486192022402480090012414080810496012c144020164808021104202104b20921900a241641200241208041041611201240048050001211401080219e032c0630203217e02dc110102024b0416090112432410402092010402148024003d8065009c00d800e8418243041088000,
    0x2480486502012102480580502012190184080410012102482406502090102122500410802914402590090c800100a0416812082400484410482010400ca0484092010194082086480814011082084110096402c824864028105a04820900121104120804110901920024201225004200828800324404080824825820b0400890110432810482080414402480410080d1083206600700099218203041088000,
    0x4900910121940808100908124122004885020921904000804b2012102482404410ca0400422084091096402c82880490c805404824168120824004864108820904020804904a00901925804b0480822012c805904108005100a2486482d02410480090c82110412080410490012010c80484d00404894010802406414812c10582092000890118082486502090410082c80510092010402068006890c1044203601088000,
    0x4900420809124328104b20121024802101160121940825904100121024804044808821940825900b20821130000144028921820b6090812082400488410c821104120804100908080b4010122500496082c103900620008901109020865820a04120820106100b2014402480410080c101a003441088000,
    0x2480490404800612430590502012102482084880096402c828100980940124320140860980120b2880812082400480490480814012c80590502002110420014402824412432416c12102410480090420210410c844104820104024000424b0416094010802082000890110902c04490cb041408241040208180840243051009201040203201088000,
    0x25820b0400ca0190122500411090110902c04410cc04160828104820804121824086100b201440248041008000,
    0x124024804840920121940004840920030101020164100020000a20144880121024820841140805a20024000980805124320208860905c04828808120824004804900108821100b24004160005100a04860980808120b28804861024104800900908124104300844800100140300144028204124300a4482c130304840904120024101304840ba016c10190570d00400890110802c04413412198082c1050209041008207800a800b88402c8041088000,
    0x490090c00582420490086102010400080490c805008a28101020121024820864a0082112000400402882c14082486082ca20026021908120824004804300908124128005004800821000a20140228a0402432880110202410c840904120024108024300908010801901320900008901101225004200821903d10104860a04120820104010841902a002c01088000,
    0x920921824204904a00805904200144800106105800b0490c905944004c0c12102410480090486012110212032050000890110442c044048940124324306020b041408241040209021060202a01088000,
    0x24800164880921900a60800908124128020840028805105844004800121820b28101020a2030484090412002402420032806400890110902c04409820c104325004200c041608281048208041083202801088000,
    0x4904108005100a00b0424013010c82486482c10014080610510102410480090406400890110902c04506090c10182486404894010602c1050209041008202601088000,
    0x2480014402892192202190090800890110902830486080c101200864180b40101225005820a041208201041088000,
    0x490402892190c80484092080504882486032091002420490402812210c82486410018412802416092080514002190410002012800500482c12110110902430406081580602048090c80d80110d0060209401408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x920801a00824860020905824204904a0012210082486482c02012180484c00500090010002486406880a0098201601088000,
    0x24802104a00921900800100908080b0014002400400084c100a003441088000,
    0x4904a0010612432416402012150010442c00490c9001000201201088000,
    0x2480080130410cb001400240041088000,
    0x12402480484012001c12198002c0041088000,
    0x248248609081108219006140041088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_17 :
    ∀ b c d : ℕ, 17 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*17+v*b+p*c+q*d)%48 = (1+17+b+c+d)%48 := by
  exact six_cert 48 17 [0x89,
    0x4905020204024204905020121900c20240908124120200844108228100b04244a0014012c80590402890c164800968120824004824100820124140824044030821100b25004420a2012c82486402882c16480096812082400482410082012102482810410c901004220840a00a2004402590090c80510002c90012d024104800904820104109004840920a0404082018480880590422210580096402c824861220b24004b4090412002412080410610192002420490496012c128004044808021104202104b20164100a20205920025a04820900120904020824308900920024028021004810848020321140880810125820b0480884812c82016502090410082480410083b0061009600d000e000c243041088000,
    0x92012214080810442012102482088480820412802084014896402c80098402880813002416012d024104800908820904020804840244a008401220204040c412c10582018480884810c22486402ca0412082010510092010402034406c20c1218201841088000,
    0x24822100030921900b25900908124125804b0480880592c805904108005100a0910090c105964800968120824004820b0882090402082480090088080212802406496082c10320004480884810c220864b20805940824104020b2014402480410090c1018203401088000,
    0x109,
    0x12412c80590402c121904000804028110024204904b20164104000805020005100a44004800100024225820b0480c809128020044808848100c2048010c80c02c820165020904100824304c00b201440248041008000,
    0x92083016402020090c820100a0810488012102482430810082000400486402883032000098480090582482084002d10012000488402820402430098014890584402c90012d02410480090008400ca0191402004480884010c2201840d412190290590402ca0412082010405c04193002c8041088000,
    0x24824860908124164020168100820124301145020980004c04840920806100b20800100805101028101020940020b24000920821100b2500002890010582810090c026020b28801100b24004b40904120024024820184108140120020140228a0410582486510022002602c90012d024104800900908124128020164800100100a01145020204144004160160848164800968120824004824300908810901906600044808809128021004030821905b009e0b2080594082410402081e802a002c01088000,
    0x4904a00821000a20144800106008a2810490c905844021905920025a04820900120121001940320044808848104420244a00806124328304860964100b281048208041060202a01088000,
    0x490402c121900a09100908124100b0014410090c024304244a00140140821900908124104200144028244024420b0480012194082190510022016480096812082400482032004480884810282064050080912802430406081302c8201650209041008202801088000,
    0x124000a2486122012102480488402880813000484004480884810132032004c20c121824864a0084010602590402ca041208201041088000,
    0x124100a2020090880884810c22024011090c101820864030809128021004b208059408241040208000,
    0x9,
    0x1009,
    0x2009,
    0xc9,
    0x1609,
    0x490091012190080010090812412802c80402012190400080442090c02420c0280048008001043202c0880810100c201801088000,
    0x2482430090d004100824165804300a0012002486402c04c1013201841088000,
    0x12412802c10090c10590082430410088096010c020864800800101a201401088000,
    0x109,
    0x12402420982010010c96010c0280048008000,
    0x2480484050401c12194c0258041088000,
    0x24824860908124128004160908110821900a000c01088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_18 :
    ∀ b c d : ℕ, 18 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*18+v*b+p*c+q*d)%48 = (1+18+b+c+d)%48 := by
  exact six_cert 48 18 [0x89,
    0x490490c121024824040108821100b2500091096402c82014490cb2406482416412c90c204820900120904020804905020901004220844420a2012c80590402812196480c90482c825905840904120024120804100908124140820864808805904208804b20164100a0910490c324120b2096c12102410480090482010432400484500420082e82032440408092c10582404424096410c82486482cb041408241040209201040209000c800d8044243041088000,
    0x4894010802806496082c100224044240b0112c82086401490596082810482080414402480410080d1218203041088000,
    0x490404892192c80484092032010602590090d02010402014c80012102482430810096402c82020490c90002002120400cb24120b0490480882192c805904108005100a0910580032112432416420c825b04840904120024320844104820104340101224b04160823800224044240b01103d0590490c818020b2c10502090410082c8051009201040203201088000,
    0x4904b20164008a2486002880510400484092096402c82020502000510400418400c121024825900b2082014080014490c106120004004a00b24024225820b04048940100224044110b01102f004a0b20864101804165820a04120820104860b201440248041008000,
    0x4904030805824300144028204024204905900805901024864028204104004840920806100b20800100805124320208800900020024160908124104220164800100100a0810584002912430880482c32410102096486102410480090408480cb40100224044200b011040006e030892190c82054082cb0414082410402080b88402c8041088000,
    0x920005964004864028045140804840920005a0402080402810c124308104a0014012002c900908124128020844800805008a28101020a2002430416592032410902096432102410480090090800c8099002240440489401080206e030882192c8219040a81059218281048208041100202c01088000,
    0x124100b04884028921901004184100121101900224044240b0110442500420080a82432590432090c120b2c1050209041008260041088000,
    0x124000a2486122012102480014402882000400424490c140140804164040b24120000224044240b01102100504048940104328304b20864101404165820a041208201041088000,
    0x2482014490c808024204904029020104000804a0092192180430482c204164804844044240b01114020400308b4010122486420096410c82026082cb041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x10c9,
    0x12410022486402012102482430802092180082500482c12430082c8040209400280241609081241640048840209219218241641001213001400240040008128243203c00580068098259041088000,
    0x609,
    0x1609,
    0x3009101020208650009001000202641088000,
    0x16010443400490cb001400240041088000,
    0x4c02580410cd0018002c0041088000,
    0x49000e00a092190c0340041088000,
    0x11082194c0258041088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_19 :
    ∀ b c d : ℕ, 19 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*19+v*b+p*c+q*d)%48 = (1+19+b+c+d)%48 := by
  exact six_cert 48 19 [0x89,
    0x12414082430410002012c80486402824416480c904a00105824204904808021104205004b20164100a0910592012198080416012c808184020b08120824004824100820a0084012032040496082c120221204b2086413002086402c81808082c10502090410082480410080d0418243041088000,
    0x4900030a0412c80590490c820004044005920121002128024b0416080112022120580896410c82032090c80590c230105820a041208201051009201040203041088000,
    0x4904b20164140800144028244024204904b20164140800144100020020c44005920324024225820b04a0080112022120411081202c82190410c80c000b22006020b0414082410402090c1440248041008000,
    0x12416402020490c80504080484092000592200486402820410030484006500c80112022100580880f801705904320921900520164c00c0416082810482080418402c8041088000,
    0x920805800a24860228a0402420490402c005100a2020502020402420490402c90c100a4080410002013002020592010592000490402c005104000805020121928005005920105845800a4090812410420014480010014080810510022016480416182882c004b2120098086420482090012080c801120220244a00840104c00880b2082190c22070002c8150300243050209041008202c01088000,
    0x2480014402812192202020502012102480014402890c13002080502020412802c90482c121001120221205808809128021004084164124320504054005921830105820a041208201041088000,
    0x124100a20200908124100a4080410002012800486502090c16480c904800864024220221205808811068020244a0084012c82190506090c100b20280180b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x2482c80802092180082800090812400c824304020004128004160908060a001200200045008219016001c0b208641098202441088000,
    0xc9,
    0x4901900801128024304020004024201a30004110a0012002000426080602c8219041088000,
    0x4900162800c001600248648008001140259041088000,
    0x609,
    0x1609,
    0x12402420490090c10902420c02018010c8040a00300041088000,
    0x490090c940120b04904a00921920b04845804300921900c000e01088000,
    0x12412800416090811082190c0200c01088000,
    0x1240028243258041088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_20 :
    ∀ b c d : ℕ, 20 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*20+v*b+p*c+q*d)%48 = (1+20+b+c+d)%48 := by
  exact six_cert 48 20 [0x89,
    0x2482810402c96402c824868100b24064824000908124140820164b20820100a24005920324180825000a00905904b0490502080592c80590480010012430c904a0014014402416412c121140120324b041609011090259043209801100206c090c905902800322020b041408241040209201040243041088000,
    0x109,
    0x92080582432014102012102482016091080512432440400cb2402420490402c005100a04860180808164820800908124100b0014410012232004400490c324100300a4482c220104b0484406400890110802c0440e416410c82060009812191002416430880b88082c10502090410082c8041088000,
    0x24804884028808140804840920830100a0114490c20412202c900908124000a20140228a0412434080592032402120484092082c100a4080410098002432c901920900020b20205100825824800144028820140808104a0092192000400082ca2012042096090800890110122500420082382c8219040f802190330600482c812801604084860a041208201041088000,
    0x24820140910802124328100830b2402420490402810c10c00114490c10616480c904a0090590110902c0440489401044259043208100243202a00a0905910024306020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x490590092190080484c0050009001044201e030892190c82d0040489401080241641088000,
    0x92086402444010490c004020b2c90090886080c14002400400082192c82190403804c10122500482c8000,
    0x10c9,
    0x24800c14004110b00104324004b208641005244041088000,
    0x24804904a0012210982486482d004164804840280068d0018002486500096410c8201601088000,
    0x2482486090830884c100a00864080b0012c8240041088000,
    0x490490c12111010442012090cd001800259041088000,
    0x609,
    0x1609,
    0x24824860908124128004160908110821900a000c01088000,
    0x490490c9059601243200a01088000,
    0x43258041088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_21 :
    ∀ b c d : ℕ, 21 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*21+v*b+p*c+q*d)%48 = (1+21+b+c+d)%48 := by
  exact six_cert 48 21 [0x89,
    0x24825900b2080512432c901920106024204904b20164100a04865920324020c4080410012412c80590402982016482486083090002002500082c121024825900b2080512182c90090c900020025000a00a20004b0484092096402c820144100b24120024864a0014014400416012c022024225820b0480884812c821904110880104c0084010c8059035004e006000218082c1050209041008248041008000,
    0x124000a2014490c808164804840920005100a0810090cb2406482020488082002480014402890c02182c90490c020180824000800905824204900028805040840805920121a20024000800029120b00960908124000a2014102082016480c90490cc0400522880482c025960004840044808840160225904320825830022004104121900b2068009800b820430105820a041208201041088000,
    0x920805008a24861020b2402420490402804514080810592032402420490402804514080810490c324204020806020121024820140228a0412182c90490c02012803010480010002420490402882c140808105920121928005004800105944000960908124100a4080410002016480c904800100144004160860025960020200908808809128021004b20864105400980c008219041001640d001300c2202c202090c1408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x24860108020804128024861920105904028100908124128020b0402000416480486082c04514080810510002582426002800480080012c82190410c8091280210040780059098202001088000,
    0x10005800a0012002590432092190c220244a00840100b200841088000,
    0x12406422190090d00416480416090906090c101828004b2082190c2201c02608091280201641088000,
    0x2482004886012192802c90482c12100c1a00300058009641243200040340029680202441088000,
    0xc9,
    0x2480484034402c04c10c224864320a001200200041088000,
    0x4900908260805001a20864b208641600280048008000,
    0x12400480442040490c96410c8300041088000,
    0x12402420490090c10902420c22018010c80402c8219041088000,
    0x12402480484012001c1219140259041088000,
    0x609,
    0x1609,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_22 :
    ∀ b c d : ℕ, 22 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*22+v*b+p*c+q*d)%48 = (1+22+b+c+d)%48 := by
  exact six_cert 48 22 [0x89,
    0x490402820412430c906020121024820144880b24064830104040121024820140910b24124324400880808024204904028204164804866020830006024400908124100a0810592032418082486410002012000400482c825824820141020b24064824304100020120004005100905904b0484092080504082c901920820004024860800a2004402416412c82202420490402820416482080602090002432880486010c120b2096011080802420490402820416480c90480013014402486416002c120b2096481022c10100484404420096410c82600440083e807500d80188121920b20aa011c01c0028002e2020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x24820b08020b2406486080490c820120b21900320a20104b04904a0014016480c904100184124324165100220180820964800121300140025904320b4010602500490c90c10182600482c8100098202201088000,
    0x4904010801964820104a00830020b2810090812412800500592080400082080082ca0404082880110082582428002c004b2090010002830410c9401080203c03089059004202001088000,
    0x12410042006592032412430010482d02010400485400600096410c824004000921901225004200807820b240841088000,
    0x92003820c12c8219050009001000213040489401080241641088000,
    0x10c101825904320b00124324004000b4010122500482c8000,
    0x10c9,
    0x490016026096410c824866000b001400240041088000,
    0x92002800d12c82086430891010202c0041088000,
    0x2480490486092196482416092012212802c90482c12100a00442590490c8078009140041088000,
    0x92012102480210490cb240242020201a0b208641008003441088000,
    0x24804904a00921920b0484018030892190c8200e01088000,
    0x11082192c8219041088000,
    0x1240028243259041088000,
    0x609,
    0x1609,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_23 :
    ∀ b c d : ℕ, 23 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*23+v*b+p*c+q*d)%48 = (1+23+b+c+d)%48 := by
  exact six_cert 48 23 [0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x12416480c904020121940808104a00105824204905920324100820b0502012190400416510090c004b2190480012416480c904020004104000805100105830844004800864104424300908b20864120020004a00840100c20864180818000b243040608110098202401088000,
    0x490592032402442010090ca04121824164100864024204905920324200820100020820124324161100864004b4400480012116410c82800480080012802018490c88012182016408000210c2202201088000,
    0x12416480c904a0014010080010502086410400080090812416480c900c2082c10080486410086414400880012c90c02422c821904180a00120020004a0090c13002200402c80f0204202001088000,
    0x4905920324005804188020921920b20804810a20004b04845904320c00104428004800921928021004c0080590c2201e01088000,
    0xb20864141824304060821920020004a00840100b200841088000,
    0x16410c82030404cc001243201848008001280201641088000,
    0x490592032402422c821904110806004330004030a001200200041088000,
    0xc9,
    0x490490c12102482c90490c109024204905920121928004160908b20864101500864040005000c204041088000,
    0x16410c82034490c8101013201841088000,
    0x12416480c90090812416480486082c90c02422c82190410c807001a201001088000,
    0x109,
    0x124164804160908b208219028200c01088000,
    0x490490c9059641243200a01088000,
    0x2c8219041088000,
    0x48641088000,
    0x609] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_24 :
    ∀ b c d : ℕ, 24 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*24+v*b+p*c+q*d)%48 = (1+24+b+c+d)%48 := by
  exact six_cert 48 24 [0x89,
    0x3009,
    0x4009,
    0x2482004490c80402420490091012190082600090812410034010490c00410830484092090c20082010090c029900204244a0090582482180802080400082500490c90c204024160100825824204904a0014010080010410013032002486482c100104b061041101a010c80484c00500090010002090010801d8028248640c410590602048106090c1018202601088000,
    0x4900910121a0082010090812403002004490c804020c0484092080212184010402010602122500082c121024804244a00140100804188100921820b06104008825920021900908124128005000980804020c2080090c10590584400412c10010c82430090a000b00140024004110821003b00864180818820b2830486080c1022002401088000,
    0x12410028010490d00410080484092090c02442004490c80403082500482c124021225000a0100410080486810090580402408412c822024204904a00140300804884020184124324164008102104b4400480012150018002c0050009001060206e090c8170418241640609021020002201088000,
    0x490092082c005825000a00121900804164860864104020960920109128020b00161004124304168100820121820960908124128005000c2180410582010082c82010c80190412c90c024203700264180b0014002400410ca0c12182030482c815801e002001088000,
    0x12402480484092080102442430490c94002802416090812402132004084894012184010482c830024204904a00140105804184008921920b00104100020104b048406200bc50010442c0050009219000204c00701059004201e01088000,
    0x920124024204904008109128004864320105a0082010090806800c001328304860821940024004000807020b240841088000,
    0x124006841824304060d0012432c0050009001000241641088000,
    0x21820304110809904334006000b0014002400482c8000,
    0x10c9,
    0x2480490090812412430484092012202432500082c121024804244a00921820b0430090807000d00170086404c808800a044041088000,
    0x4900920921824204904a0010612432416486012100980442020090c9101020201201088000,
    0x12402480424490c105824200d0440410c80d1008002641088000,
    0x92012402420490090c940120b04904a00921920b04840240040121900c000e01088000,
    0x248248609081108219006005041088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_25 :
    ∀ b c d : ℕ, 25 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*25+v*b+p*c+q*d)%48 = (1+25+b+c+d)%48 := by
  exact six_cert 48 25 [0x89,
    0x920a04124320100908124140804864020004024204905020910124300104240121024828101020804000824400880121024828104860804000824864300801128004160908124140820b0402090c024304244a0014014400096410012414080810402000412800486510090c104000964800100024204905020204100800105100220104000804800025805824300860848024228021004800800105e00b001440248043201640f801900282048018080a0098243041088000,
    0x2480488502020410080484092003014082486402000402420490400ca04024320100020910024204900160a0412182010490c80112803080482c12102482180502020410083080090ca2004402416012d100120004840244a008401200200040ec01a002c0486402c81080602008404c04c1218203041088000,
    0x490602004512432440402012102483010400ca04121824864a00140020b06100908124180820b05020204100824306100105944000964100124128005005020204100800104100105830800964800100100c21900908c00809128021004800800103900864180805902e0044081090c1018202401088000,
    0x124021225000a00a04184020105100905904000964860864024204904a00c04008a28101020804124324160100025960021904800121009930020244a0084012002000490c802900b2130486080c1020002201088000,
    0x124024804840920109128006104160a04124320105100220104000800908124128005000c2004514080486402000410400096032090c024202d00560180809128021004800800109820164060802101e002001088000,
    0x92012412430484092002c100225000830921940824164020004024204904a00140005320b00160921920b2010481082012180484054004c813804420244a0092192002000402c80e0204201e01088000,
    0x92012402420490490c121024804865000121024820044a0014000532486082ca04121820100908124128020b009108480243041650202041008009641000b80160029004a0c00821928021004800805901a001c01088000,
    0x4900920121007800d0026486080c124320244a008401200200041088000,
    0x124024321900908124024404860830800024209824304110809004320180c008091280201648008000,
    0x2480484092092182420490486012194002500482c12400c82800490c800120b0484030406c00c0013248640480058300202441088000,
    0xc9,
    0x490490c12100d10442012090c8099220204041088000,
    0x12402480484092010912430416090812412800486082c90c02420150026010c810100e001001088000,
    0x2480484092012192802416040402c1219007003441088000,
    0x24824860908124128004160908110821900a000c01088000,
    0x490490c9058141243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_26 :
    ∀ b c d : ℕ, 26 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*26+v*b+p*c+q*d)%48 = (1+26+b+c+d)%48 := by
  exact six_cert 48 26 [0x89,
    0x4905020204124340104020121024828104c0012190602010013012102482810102090c20082486013094002802416412c124140808104a0012210080098490d020120b20964800184100c04845004200b0014002400403081a802d0486482c81100602408426080980d0243041088000,
    0x809,
    0x490486012214082486c02002610082416092082c005828101020921804c2010482ca20104b04904a00140140804885100026124324164100825b20044004800121340101225004200b00100c2400490c815820b2040001090c1018202201088000,
    0x124128030800c20a0404082880082c80400082096432090c02421002d00418094010802018410c90010002416486090210d0202001088000,
    0x92082c005825000830921804c24168020804104b04904a00140184004185020921920b08804020825904004846004400b4010442500403092194002400482c80e00d0201e01088000,
    0x920124128030104160c20024328104320a200440209609080681801100213040489401218203050009059000201c01088000,
    0x12400680982600440090c124325004200b00120b240041088000,
    0x24800c083048609801043201840489401080241641088000,
    0x124124304840920121922004844304060807800b04864030b4010122500482c8000,
    0x10c9,
    0x124024824860908124121824864a009058088044201c090c804800c244041088000,
    0x2480080034410c9101020201841088000,
    0x4904a00921920b04844404080921901a200e01088000,
    0x109,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_27 :
    ∀ b c d : ℕ, 27 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*27+v*b+p*c+q*d)%48 = (1+27+b+c+d)%48 := by
  exact six_cert 48 27 [0x89,
    0x124140824306100121820c4010402010582420490502020412800500510012190080416012c90c104000804800a008401a0030004110a0012002086402c8100098200843408090108243041088000,
    0x124100228104860121821225000a00905824204900228a0404080424490c18420082416012c121009128021006800c0010602800490c805901c00220810a0c1218221041088000,
    0x12412800500502020414400486082c82c100800104100864024268020244a008401a003000410ca0012002000434090c1018202001088000,
    0x809,
    0x24804900908040007009820244a0082194182430402ca001200200041088000,
    0x490490c1210801013201a1a008091243210043408059600280048008000,
    0x3002200411090c104320244a00840100b200841088000,
    0x92012190c80484830486080c100b048643408091280201641088000,
    0x1240242049009101219280041609080608080300208643408050680202441088000,
    0xc9,
    0x12402420490090c109024201a2018010c8040220204041088000,
    0x49009201219280241601608809219007002641088000,
    0x24824860908124128004160908110821900a000c01088000,
    0x1240028243205041088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_28 :
    ∀ b c d : ℕ, 28 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*28+v*b+p*c+q*d)%48 = (1+28+b+c+d)%48 := by
  exact six_cert 48 28 [0x89,
    0x490490c12102482810102082c005824860c20a20120b20960908124140808104a00140144024864160905904b0010c1001211401080205200a0d0010602c00490c9059000203c04208088140243041088000,
    0x2480486502012102480114490c18402420122500418080a80100130410cb00120b240040008841218203041088000,
    0x920910124328100908124024404865020106024204904a00140140804185100921920b00b0412d00410080484d0040489401044204400701219800241650009001108201e01088000,
    0x4c84c10122500420082190d02830482c80c1400240041088000,
    0x4900920121007800d0d00404894012432430406090590042c0041088000,
    0x809,
    0x490016106090c1018248640489401080241641088000,
    0x92086412430424090886080c10132086402834010122500482c8000,
    0x10c9,
    0x2480424490c10582420d02600410c8099008044041088000,
    0x24804904a00921920b048401800689219020200e01088000,
    0x248248609081108219006060041088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_29 :
    ∀ b c d : ℕ, 29 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*29+v*b+p*c+q*d)%48 = (1+29+b+c+d)%48 := by
  exact six_cert 48 29 [0x89,
    0x124140808100908124140804860c2080002422802100418080b000c2020010c8059108280048008001418243041088000,
    0x244a00840104420184340921900b22105800a001200200041088000,
    0x24804304300921906000980908260809128021004030821900e0016442090c1018280048008000,
    0x9968020244a008061243200a402c8841204300041088000,
    0x24804900908124128020b008301219408219051000258242018002c01108091280243040608059108201801088000,
    0x490016004ca0c121824864a00840100b221041088000,
    0x34090c1018208640308091280201641088000,
    0x809,
    0xc9,
    0x2480484200401c1219220201841088000,
    0x124128004160908110821901a200c01088000,
    0x109,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_30 :
    ∀ b c d : ℕ, 30 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*30+v*b+p*c+q*d)%48 = (1+30+b+c+d)%48 := by
  exact six_cert 48 30 [0x89,
    0x92092182420490502092190900484500420080a0044201e0420921920b34004010b001400240041088000,
    0x9201219408048409200451243081009080489401080202600380219005241645009021218203041088000,
    0x2482120490ca0402420490486010c124308104a00905b4010122500420080a0243201a082c90c1018340041088000,
    0x124128005004160a04020b2880432082582420132d0041109401043221048609059004201801088000,
    0x2480490090812410900424490c140120b04840280048340101224864420805820b240841088000,
    0x9200280099218208640489401080241641088000,
    0x490490c12110c10442012090cb4011082500482c8000,
    0x10c9,
    0x1240248048409201219280241601a002c1219007044041088000,
    0x809,
    0x2480490490c9058040243200a01088000,
    0x43205041088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_31 :
    ∀ b c d : ℕ, 31 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*31+v*b+p*c+q*d)%48 = (1+31+b+c+d)%48 := by
  exact six_cert 48 31 [0x89,
    0x2482810102012102482810486012182122500082c121024828104160424124320005100025824204905020204128004865100105804b00880908a00840110820520500821900b204200600070418243041088000,
    0x124024328100908124006024862120121024800b0502012192800500482c12100912802210406800a8243201640340021218203041088000,
    0x490091012194080810090812412800500502012194402000012c864024268020244a008401043202c002c90c1204201801088000,
    0x4904a0082c08482486482ca20004b04840265a008841280248648608059140201601088000,
    0x24804900908030005010820864a00840100b200841088000,
    0x20c12182210490c8091280201641088000,
    0x12402420490090ca0002420182018010c8040680202441088000,
    0xc9,
    0x1108219108204041088000,
    0x101243221041088000,
    0x1240242043200801088000,
    0x809,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_32 :
    ∀ b c d : ℕ, 32 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*32+v*b+p*c+q*d)%48 = (1+32+b+c+d)%48 := by
  exact six_cert 48 32 [0x89,
    0x2482486090812414082486488012102482810102012192800500482c82594010802034003080a8243241640341021418243041088000,
    0x12250041108061043200a482ca0c1218203041088000,
    0x4904a0012214082486482c220104b0484d004048940100c248650609059018201601088000,
    0x4cb4010122500486080c120b240841088000,
    0x12400480442430490c9401080241641088000,
    0x2182030410c80610122500482c8000,
    0x10c9,
    0x1108219013201841088000,
    0x490490c9059101243200a01088000,
    0x109,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_33 :
    ∀ b c d : ℕ, 33 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*33+v*b+p*c+q*d)%48 = (1+33+b+c+d)%48 := by
  exact six_cert 48 33 [0x89,
    0x920a04040804840920a04121824864a001058242280210041108098043201640300021418243041088000,
    0x920121940804840244a00840100b0486402ca0c1218203041088000,
    0x124128020b050201059440009609085008091280208650608059018201401088000,
    0x990442024490c840100b200841088000,
    0x4182430410c8091280201641088000,
    0x30404c9219140202441088000,
    0xc9,
    0xd1243204041088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_34 :
    ∀ b c d : ℕ, 34 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*34+v*b+p*c+q*d)%48 = (1+34+b+c+d)%48 := by
  exact six_cert 48 34 [0x89,
    0x2482486090812414082440090812414080810490c140120b2096500420080b00120486482c8058418243041088000,
    0x489401080208640149059218203041088000,
    0x34010442500490c90c120b240841088000,
    0x132830410c9401080241641088000,
    0x430406092190122500482c8000,
    0x10c9,
    0x1240028243244041088000,
    0x43203441088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_35 :
    ∀ b c d : ℕ, 35 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*35+v*b+p*c+q*d)%48 = (1+35+b+c+d)%48 := by
  exact six_cert 48 35 [0x89,
    0x4905020121928004160908a00840100c2086402c8050204243041088000,
    0x912802018490c8059218203041088000,
    0x68020244a0090c100b200841088000,
    0x2648609219280201641088000,
    0x110821900c202441088000,
    0xc9,
    0x43204041088000,
    0x109,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_36 :
    ∀ b c d : ℕ, 36 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*36+v*b+p*c+q*d)%48 = (1+36+b+c+d)%48 := by
  exact six_cert 48 36 [0x89,
    0x490490c12114010442012090c9059004243041088000,
    0x122500410c802920b240841088000,
    0xd0040489219080241641088000,
    0x86082190122500482c8000,
    0x10c9,
    0x43244041088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_37 :
    ∀ b c d : ℕ, 37 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*37+v*b+p*c+q*d)%48 = (1+37+b+c+d)%48 := by
  exact six_cert 48 37 [0x89,
    0x2802100410c8059418243041088000,
    0x244a00921900b203041088000,
    0x1108219280201641088000,
    0xc1243202441088000,
    0xc9,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_38 :
    ∀ b c d : ℕ, 38 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*38+v*b+p*c+q*d)%48 = (1+38+b+c+d)%48 := by
  exact six_cert 48 38 [0x89,
    0x5004030921920b243041088000,
    0x1109401218241641088000,
    0x10c12432500482c8000,
    0x10c9,
    0x48641088000,
    0x109] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_39 :
    ∀ b c d : ℕ, 39 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*39+v*b+p*c+q*d)%48 = (1+39+b+c+d)%48 := by
  exact six_cert 48 39 [0x89,
    0xa00821900b243041088000,
    0x91243201641088000,
    0x43202441088000,
    0xc9,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_40 :
    ∀ b c d : ℕ, 40 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*40+v*b+p*c+q*d)%48 = (1+40+b+c+d)%48 := by
  exact six_cert 48 40 [0x89,
    0x1401243241641088000,
    0x432500482c8000,
    0x10c9,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_41 :
    ∀ b c d : ℕ, 41 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*41+v*b+p*c+q*d)%48 = (1+41+b+c+d)%48 := by
  exact six_cert 48 41 [0x89,
    0x280201641088000,
    0x48641088000,
    0xc9] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_42 :
    ∀ b c d : ℕ, 42 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*42+v*b+p*c+q*d)%48 = (1+42+b+c+d)%48 := by
  exact six_cert 48 42 [0x89,
    0x486482c8000,
    0x10c9] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_43 :
    ∀ b c d : ℕ, 43 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*43+v*b+p*c+q*d)%48 = (1+43+b+c+d)%48 := by
  exact six_cert 48 43 [0x89,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_48_44 :
    ∀ b c d : ℕ, 44 < b → b < c → c < d → d < 48 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*44+v*b+p*c+q*d)%48 = (1+44+b+c+d)%48 := by
  exact six_cert 48 44 [0x89] (by decide +kernel)

private theorem exclude_48 (A : Finset (ZMod 48)) (ha : #A = 6) (hv : IsValidMod A) : False := by
  obtain ⟨B,hb,z,o,v⟩ := six_unit (q := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) A ha hv
  apply ordered_six (by decide) _ B hb z o v
  intro a b c d lo ab bc cd hi
  have up : a ≤ 44 := by omega
  interval_cases a
  · exact test_48_2 b c d ab bc cd hi
  · exact test_48_3 b c d ab bc cd hi
  · exact test_48_4 b c d ab bc cd hi
  · exact test_48_5 b c d ab bc cd hi
  · exact test_48_6 b c d ab bc cd hi
  · exact test_48_7 b c d ab bc cd hi
  · exact test_48_8 b c d ab bc cd hi
  · exact test_48_9 b c d ab bc cd hi
  · exact test_48_10 b c d ab bc cd hi
  · exact test_48_11 b c d ab bc cd hi
  · exact test_48_12 b c d ab bc cd hi
  · exact test_48_13 b c d ab bc cd hi
  · exact test_48_14 b c d ab bc cd hi
  · exact test_48_15 b c d ab bc cd hi
  · exact test_48_16 b c d ab bc cd hi
  · exact test_48_17 b c d ab bc cd hi
  · exact test_48_18 b c d ab bc cd hi
  · exact test_48_19 b c d ab bc cd hi
  · exact test_48_20 b c d ab bc cd hi
  · exact test_48_21 b c d ab bc cd hi
  · exact test_48_22 b c d ab bc cd hi
  · exact test_48_23 b c d ab bc cd hi
  · exact test_48_24 b c d ab bc cd hi
  · exact test_48_25 b c d ab bc cd hi
  · exact test_48_26 b c d ab bc cd hi
  · exact test_48_27 b c d ab bc cd hi
  · exact test_48_28 b c d ab bc cd hi
  · exact test_48_29 b c d ab bc cd hi
  · exact test_48_30 b c d ab bc cd hi
  · exact test_48_31 b c d ab bc cd hi
  · exact test_48_32 b c d ab bc cd hi
  · exact test_48_33 b c d ab bc cd hi
  · exact test_48_34 b c d ab bc cd hi
  · exact test_48_35 b c d ab bc cd hi
  · exact test_48_36 b c d ab bc cd hi
  · exact test_48_37 b c d ab bc cd hi
  · exact test_48_38 b c d ab bc cd hi
  · exact test_48_39 b c d ab bc cd hi
  · exact test_48_40 b c d ab bc cd hi
  · exact test_48_41 b c d ab bc cd hi
  · exact test_48_42 b c d ab bc cd hi
  · exact test_48_43 b c d ab bc cd hi
  · exact test_48_44 b c d ab bc cd hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_2 :
    ∀ b c d : ℕ, 2 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*2+v*b+p*c+q*d)%56 = (1+2+b+c+d)%56 := by
  exact six_cert 56 2 [0x3049,
    0x1609,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x10c9,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049,
    0x3049] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_3 :
    ∀ b c d : ℕ, 3 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*3+v*b+p*c+q*d)%56 = (1+3+b+c+d)%56 := by
  exact six_cert 56 3 [0x89,
    0x609,
    0x1609,
    0x248409041200241202248648201041042201009081242048209001208219202241008200211008001009081242048209001219042208241008210041008208411401210248409041200241203441048201040202201000201a000422084003012102484090412002432084410482010412432010480814806500084410810602420490812082400486410882090402080486402000412020520016802110420600090812420482090012190422082410082100412432440080890102902600083082104500484092102410480090c82110412080410410c804000840040808901000c0418010882104500484092102410480090c82110412080410802080412432004418010112020418488002110422580090812420482090012190422082410082090190082086090c88010d02004083096012020520098002110422016090812420482090012090c22082410082100410080010410c12182d02580083080110c00404480810912802016410884002420490812082400486410882090402080488402000400434086490c160020c21804008c20020224045900805820b2084012c121024824b0412002410584410482010412182010480c80c10430486003010610123080400894016402404402ca2032402084490012002484090412092c02584410482010410442010486096000432030490c106184004244a00b20064004044808105a24024800901020104004908120824004864104960904020820b0402096012032430410c121820c04244a00b20064020045100805920224800900021104000800908124204820900121904220824100820960125804b0430082c184020864a0090c02182100510192022402480090010110400080c800021120004000908124204820900121904220824100821004100800106100109125804b0410c121944064808900920024020164100020004b0404480010002442000410822802420490812082400482580882090402084010402000412802c801900901944020864960920024020b04100805820b2430480010010182000480814801480084410822802420490812082400486410882090402082c804020004144064808900920024024064100821824344004800805820b2000496012c02d020b04810801024424304808148004c00844108084024240824104020b20144024804100a001200200047a80ef01d1000841108e081b0033c062c0bb81620406410c8a5000b2260045407c80dc017c00a084f020420f8003082c022020404260818025820b0434090c1202212041088000,
    0x809,
    0x124204820900120101120204868820904020800844020004024204908120824004804885020901124324100821004100820840c0012102484090412002410022810410c90112080410802080400082084114012102484090412002410442810c821104120804104c00804000800844108228024204908120824004824065021904220824100821004100800100168021104208a0090812420482090012013014086410882090412432404402091002200ca0010882112c004840921024104800900228a04320844104820104020220100020065109024404b00821045004840921024104800900228a04320844104820104104320104b00160020224040a41901101204c00108821020b04840921024104800900228a0412184410482010412c02010090c860100200240808901021225000a00805820b20840148121024840904120024008a2810c82110412080410802080400082486110c8010a400404480814026402016082c02110420096090812412582090012082c140864108820904020824304020821824320242900801128004044808b20100b04165101920104224800900124204820900120045125804b08820904020824064020004104304864a0014010182c80190010112020416890092002400084410002002420490812082400480114502190422082410082100410082406496012c104304865101920224024800900105904000804808a00320044004800100104220000908124204820900120045140864108820904020805004020b20120300a4510082192582480090082c104004160520801004b24304800100030820004420021104208a00909020904100820244a00b20144024804100a001200200040688b20155028a04d0091010f01f6080c821902821c6002c86480ae0124018083a022020084110829000c205c096082c1418243040608011202212041088000,
    0x4908120824004824400808901024344104820104200820104108106024204908120824004820880228a04120224864820104200820100020821045004840921024104800901820122140820864808904020840104020004020c20844b0012102484090412002412042006502190422082410082012190080010480814802832024ca0013012802084482c12102484090412002406082408502096022082410082100410082486083006502022404610042010802c80482c021104200960908124204820900120160008a2810496110412080410802080412800418490c840121820040148a20120224164900120004b2080010082101080484092102410480090182004514086410882090402083080402092c02582086090ca20324044804900120120b2080480802583082800442012212002084403012120412082010430080912802c80510092010402800480080010442034431005980a10050400ca01924321064224005906020dc08808101013209e081084c102d04b04160a0c1218203043408011202212041088000,
    0x92102410480090582090110432810c82110412080410010880400080484092102410480090582012202022404090d10412080410802080412c020841140121024840904120024160820044180a04120224864820104200820104880021104208a00908124204820900120b0412030114502190422082410082100410080010418003000ca0084410880582420490812082400482430086090194082580882090402080404402000401482024032810912802016410884002420490812082400482c104b0016014086410882090402084010490c004020224040a00c2010802016082c32003082084012c121024824b04120024105824080228a04120344104820104104320100020940020224044201320100b04160148a2032402084490012002484090412092c02580c104160a0432084410482010420082010490c140184004044808b20100b0416510192022402480090102010400490812082400482c10496012c140820b08820904020840104020121984024300860b20120220165101920224024800900021104000800908124204820900120b0406080114502190412582410082082c10082086090cb20064020045100805920224800901020104000805800021104228000908124204820900120b04128005005021904220824100821004100864808900920024004864100805925804b00c2082c004b04044800100005a2000132090c12c80590410886402424082410402096010c020244a00b20144024804100a001200200040a089b801a224a0448101904321f80180872000b20404324056809000e40260829025820b0403090c1018205803408011202212041088000,
    0x2484090412002412022c10410c12194086410882090402082084402012102484090412002410442404010c04512436410882090402082580402000402420490812082400480088582090110432810c821104120804108020804104208a00908124204820900120801921825800910a04320844104820104200820100020102821225000980184120b22100908124204820900120960160804064110a04121844104820104020220100020940028005066100184120b2c80410802902420490812082400480580582030412032810c82110412080410490c80412020500c808c20000b0610482c88412042084012c121024824b0412002410582c101820101940864108820904020804864020004120230802100005964024164420a20324020844900120024840904120024101324b00960801940864108820904020820864020c2008402430480800583082416c901120124004800108820004004840921024104800909820b0412800500502190422082410082100410082880410c92c12400480416090591080404480802592042800c80090c120025900b2082110c80484810482080414c02580430080912802c80510092010402800480080010f901d0035800190602486488081010be00164290044806d0130413c12c105828304860806102b000a43408011202212041088000,
    0x24840904120024020224045820821824328104b0110412080410010880400080484092102410480090480c80c12c00580080890102434410482010420082010002018400422084082c12102484090412002412182580582080110c028104808921920804108020804026006104a0080590422100090812420482090012096012032430091080114082086480890402084010402000412800500402c105904200c0090812420482090012040410c02406411004514082430882090402084010402000403082100402c10580ca2c804108029024204904960824004820b00160b0412030114502190422082410082090c100800100c20420100b04161900029144064804108920024004908120824004810104880b04128005005020901a2082410496012c10080486510192022402480090102010400080012c90c021800884b2016410422190480012420482090012010912802c104810840140864108820904020840104020821925824800900105904000804808148004b21201320a0012c80590480086410422000090902090410082200530096010c020244a00b20144024804100a0012002000418087582032086406886a80be014c002c846009820e0096082c120424304060827000c205403408011202212041088000,
    0x490812082400482580400880c16082404410ca04320844104820104106020100020940104224160908124204820900120c0410c00088486010c02022404090d104120804108020804000800160980905904200c00908124204820900120c0402030426582030410022810410c901120804100a0080400080016610090590042c80410802902420490812082400483010202010912800500480ca04125844104820104164024860020a2012022416490012020402080012c10c12c80590010882100c80484092102410480090602010912802c101820840140864108820904020820864020a20324044804900120204020800100025821a25900b2012210c82084c800121204120820104c0088014c02580430080912802c80510092010402800480080010032806490c841909e00344218005906c04b04160a0c12182030404c8258029001843408011202212041088000,
    0x124104220900120124204820900120960120205200980821824300c05021904220824100820021100820160908124204820900120160180824040a40b0406082486502190422082410082100410082084082c12102484090412002412183010080890116082086090ca0432084410482010420082010402c82110800484092102410480090480cc0410020488486090110432810c821104120804100a00804100b0416010882100600484092102410480090401090202122500480c92c025828104161104120804105900804100b2880c90112012400480486096402c820304320821000c04840921024104800904880c04128005005820840024424b0096110412080410490c80412020416890092002404080410096402c804304320021104204180908124204820900120109128005004880b0412030114502190412582410082012190082016480892002404080410002012c805908320864024400844108a0002424082410402087103002200530096010c020244a00b20144024804100a0012002406410c86700b901460260845825820b0506090c101820084110835804a005000308011202212041088000,
    0x92092c10480090416002c180810100c20b04128004044808121a2082410082090c100824165900320120425900b20821124004800921024104824b00960045905800b00c20940110800185020901124324100821004100824160860029144025908900920024040804100124204820900120102008b3010496012c160820b00160a0432084410482010416402010482ca20324044804900120004b20800100821045004840921024104800902820109128005000c2092c02580018502190422082410082100410082416c901120124025900b2082010c801900108821100c04848104820804114020264c0088010602580488080212802c80510092010402800480092190832130401492c10582016486080c108300cc08108238027002643408061202212041088000,
    0x124104220900120124204820900120228024204908120824004824060c20801104404044808b0412800486502090c220824100820105900800104b2016410422190090812420482090012010183082806442012202022404403004512436410882090402080416402000412c805900108821004b0484092092c10480090416090190122210400894016082404410ca04320844104820104020b2010590096402c82880432082112400480092102410480090404892c025825004160122160820180808901024344104820104020b2010002096402c844804900120004220800100121024840904120024120406104a0092c025821004160806008a2810480892192080410082c80414402590890092002400096410002010420600090812420482090012010212800500480c840125804b0403082c14082086480890402080416402192012c824800900864104024304c00021104208a00909020904100821b4018086a022020405300960120420244a00b2014402480410082192002000496082c14182430402c85d009f010600688328046004c03408011202212041088000,
    0x24840904120921904202100908124204820900120884020224040910c0408082086090c94002802810c821104120824164b2080410422190090812420482090012088410020116411090102122500410c121908028104861104120824164b2080400082190410802902420490812082400482406042080100440488480814016082100490ca0432084410482090592c82010590086400422084012c121024824b04120024105800b0022c801128004044808b0410430486502190422082410482c964100800104320a203240208449001202041208201048808101013211c0c0088014c02580430080912802c805100920124324b048008001218203041d8005905c008200940021044203443408011202201841088000,
    0x24820844120024024840904120024024204908120824004808a0090812420482090012002110422800090812420482090012090102902088424000918082430490c94002800114502080592c824100820821100804840921024104800900808901004404884048c0410432500486010c10802810402c96412080410432080400080484092102410480090400886102022404084894002802086090c304008a2810402c964120804104320804164020840148121024840904120024220320044308101120230100030106160824860228a04100b2590482010410c82010002002110420096090812412582090012082c005820044a0010112022100083082182430114502080592c824100820864100800105101920104224800900124204820900120109125804b0282082c024404044808b0410430486502080592c82410082086410086480890092002400084410002002424082410402086a80d00194050086103002008411096010c020244a0090192582480410090c1200200042ac049800b20f201780210204204803408011202212041088000,
    0x109,
    0x920821104800900921024104800900908124204820900120228024204908120824124320844b0012102484090412002412c020841140121024840904120024024321800108821220024000921024104800900808901021225000a0050410802086090c96402c82016082ca04121844104820104164020100020121024840904120024140304044808140024421004308c04080824860b20805820b2810c821104120804108020804104200960909020904100820f601d8038006900c2050082b83002200496082c120320864a00b20144024804100a0012002000402c81e8022000841108011202212041088000,
    0x2482084412002402484090412002402420490812082400482580090812420482090490c82104500484092102410480090480810912802088022c840020c2590090c40410c82c10482c04514082430882090402082084402012120412082010413402400420076004c802104424b0416088012182580490c80912802c8051009201040280048008059021005048108011202212041088000,
    0x920821104800900921024104800900908124204820900120228024204908120824004800844108228024240824104020819802e00500260810025820b0450090c13002406410c96010c020244a00b20144024804100a001200200043408011202212041088000,
    0x920821104800908104820804101f0130401492c10582026486080c114020064c0092190832580430080912802c8051009201040201648008001202212041088000,
    0x92082110480090092102410480090090c96402c820844320121024840904120024122024860b2002110420418090812420482090012082192c8059048808641042440048010209041008207e096082c14182430411081a802a003c080c82193002200530096010c020244a00b201440248041008011200200041088000,
    0x124204820904b20921804220840320121204120824b04160a0c12182030481080e80132050400ca01924321064c0088014c02580430080912802c8051009201040280048008000,
    0x12412c820900120864024204904b20824004821904108228024204904b2082400482486010882104500484092096410480090090c06400422084114012102482590412002410c824864880021104208a0090812412c8209001208641043048601a0a00320000844800805824204904b2082400482190032082182434400480010012802016410884002422582410402090c101820c000a082c004f008a00e810190432058050080e03002200530096010c020244a00b201202248041008000,
    0x4904108824004804908120824004808a00908124204820900120921804220840030121024840904120024024304400108821020c04840921024104800900910021901824860831900220024004108905824204908120824004820880034a00121824864800100000b2000482c8210450048481048208041054000a41380021044208a00ec00194032486420c816014020360c0088014c0258043008011202201641088000,
    0x4904108824004804908120824004804840921024104800901140121024840904120024004220841140121024840904120024124300844108806024204908120824004804864880021104208a00908124204820900120021980024864030b0000422084402c12102484090412002418002086090c806101226000108821020b24000921024104800904860021960024864c00a00128020164800100024204908120824004808305800821824328004a00140120004164108800024204908120824004800880910a0012800486480090c100b04164060021104208a0090902090410082118021c040820420f201c0033020320864164025803c0058050080d0300220043409601202202441088000,
    0xc9,
    0x92082110480090092102410480090090812420482090012002110420018090812420482090012092180422084083012102484090412002410430486003010600422084402c12102484090412002413002030490c10602d00084410810582420490812082400482430410c121820c04244a0080590422100090812420482090012012200432430490c94002802016082c82122002400092102410480090404884c10432500486010c100b0416010890002000484092102410480090411010912800418490c840100b0416480010010422000090812420482090012002212800500410c121b2002016480090c02182000410822802424082410402084b80920008411084500810406410c83a806800b4012c01d802a003001808011202204041088000,
    0x24840904120024024204908120824124320841140121024840904120024004220844030121024840904120024000d2086090c109128005000108905920404840921024104800900910021900c24860a00005908024164109900024204908120824004820884a0080616002486002ca00120b44004800821045004848104820804100520a8081082680450006500c9219083202640dc0140060202e08808011202212041088000,
    0x4904108824004804908120824004808a0090812420482090490c82103000484092102410480090010882104500484092102410480090084c92184430084410880582420490812082400482086090c80906500084410810582420490812082400482024410c12192800500402c105904208a00909020904100820a0006882500430076080c82190300048018080b0220204043408011202212041088000,
    0x4904108824004804908120824004804884a0010612432100486090580422084042012120412082010409000210442034400ca019243210648808101013202a03408011202212041088000,
    0x4904108824004804908120824004808a00908124204820900121021924308860c20821020b0484092102410480090410c12182122500402c82110800484092102410480090010c80612430610402c105904208a00908124204820900120109128004860c20805820b008441082280242408241040208260204208c01809019043204040ec0178022002803408011202212041088000,
    0x2484090412002402420490812082400482086090c94002800084482c902024204908120824004806104a0092192182100482c82104500484810482080410602058088080194032486420c80d1020002603408011202212041088000,
    0x124204820900120006024204908120824004824860830821100b0484092102410480090090c10600422084082c121024840904120024121824864a0080590422100090812420482090012082192802430402c105904208a0090902090410082008411081e0203208640cc014801e002400688011202212041088000,
    0x92102410480090090812420482090012012182122500410890582420490812082400482018490c14000422416481012120412082010481081300032806490c841901c002203408011202212041088000,
    0x4904108824004804908120824004804840921024104800900108821100b0484092102410480090490c021104204160908124204820900120121928020164108840024240824104020818002b0406410c811801a002003408011202212041088000,
    0x4908120824004824864a00821120b0484810482080410442006500c9219083201e03408011202212041088000,
    0x1241042209001201242048209001200211042041609090209041008202c080c8219028201c03408011202212041088000,
    0x20412082010400ca019243210643408011202212041088000,
    0x1242048209001208058242408241040209019043201803408011202212041088000,
    0x810482080414032486420c8011202212041088000,
    0x10209041008208643408011202212041088000,
    0x20412082010490c8011202212041088000,
    0x408241040208011202212041088000,
    0x81048209219202212041088000,
    0x10209041008212041088000,
    0x2041208201041088000,
    0x202241040208000,
    0x9,
    0x1009] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_4 :
    ∀ b c d : ℕ, 4 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*4+v*b+p*c+q*d)%56 = (1+4+b+c+d)%56 := by
  exact six_cert 56 4 [0x89,
    0x490502102410480090482010410424010402012102482810812082400482410082002110422010002012102482810812082400482410490c901004220100020848024204905021024104800904820104124304044020004104208a0424012102482810812082400482410082080112432010002090100422084003084802420490502102410480090482010430080486402000402022404010882104500098090812414084090412002412080410410d004124300104340101120200844108026130004840920a04204820900120904020804c08020804106000c04880101120200844108180109004840920a0420482090012090402082406410c80412432004800883002022404013082104502040090812414084090412002412080410c02090190080010490c168130000184340026120200844108160122004840920a0420482090012090402082030802080413000600090c520000c05064b0016010120404480802110420500482c82582482810812082400482410082082202442010480c8218a4024860030960004c20049900b2002022404402c821120b2096090812412584090412002412080410486098010080010010c880024325800b0002602d02c801900940020224050900905904b2480090012414084090412002412080410416100410080010480c82192c02486404802616400c804a0014014402016480890592400480500012102482810812082400482410082180410442010002090c12c00580090c80c16400c804a0014014408480402d120124020964109020104004840920a04204820900120904020824b00960804000820b0480c82182182486013094002802881090192022402480482c82580422080091090002420490502102410480090482010430082408496012c02c004064160b20024325000a00a2042406480890092002402416412c82000402400080084802420490502102410480090482010412c04010402000416400c804a00901925804b0490d12012400480486080590402416412c10010d004044808021104208a04030121024828108120824004824100820910200820100020940028028810900901a2402480490c92c02582080402c900120b20960860800020420880910901004220840830848024204905021024104800904820104164004c0402000414400488c90112012400480410d02012430080480080592582416412c02d105800b0486010c10d004044808106104208a0424012114014082410402092010402c0050009001000241207f40f8000423c200308e801be0356065c0c1020322d6090c9059151026c046807e80df01800280102104420fa00a082c006020620260910102024b041609011090259041088000,
    0x609,
    0x1609,
    0x2486090812082400482404090d10412080410410900410080484092182420482090012082192022486482010400422084402000402420490c121024104800910820821a20824100820980200820104108228020504840921824204820900120122320844104820104300840104020004104208a0013012102486090812082400488410c821104120824864809004100800100108821004c2580090812430484090412002442086410882090402082004490c80412c024040a4002610c00084410800582120484092082c20482090012090212184410482010412c04010402000410c02024013090102122500590002110422100510082582486090812082400488410c821104120804100b00821900824864008c20004c04044808b20000b4016082c82112042096090812412584090412002410586410882090402082430802080402433080400802612802c804808005908028810900821104b24800900124304840904120024125804b08820904020824068020804000804864a00b20100220304200a20120204168900920104b2084810082002420490c121024104800904b0190412582410082010190582010410c94012432430086080114408480c90090112400480412c021104004880c2012102482580812082400488410c821104120804104a00b2010080010420092c02582486890092002406080082c820121820964809100120006100108821100c0418090812430484090412002442086410882090402082c800910804120328810901920125824800900005905820800102100104b24304800100030820304000821020c00a60909820a04120820106100b20144024804100b001400240040008af8150001844fc096811a0006500c82191030050482c87480ce0164018084a00750408411084c1052005c096082c10d0283048609011090221041088000,
    0x490582102410480090480a10412434410482010410424010402012102482c10812082400482810410c901124324100821804004220100830b0102420490582102410480090502098032082404482010430084010402082104502580090812416084090412002414088410410d10412080410c021004100804184108026102004840920b04204820900120a04024464108820904124324048020804020c2120013082104502440090812412184090412002414082406c82110412080410490c101100804184300026101200844108805928024160920b04204820900120a04104464108820904020804868020804120205200130328184004c04108140120b04840920b04204820900120a04420825808820904020820868020921820c3080013090102802c80402c840120b20850900825824204904961024104800905020960320844104820104121840104020106101825000808901064020160148905c2402084412c92002400490582102410480090502210412584410482010410584010402010612430098486010c14402016480890592400480412c18410400488442012102482580812082400482811082190422082410082092c02582010410c82c12432881090192022402480482c901204020960c20a0000422084880090002420490582102410480090502210432084410482010402802c80496012c00522880416192022402480090090592182080412c184101820880910900020000d00908124160840904120024140884104a0110412080410488100410080418c90112012402486496012c10402416416002c104b06104800100121804884000021104208a04b2012116014082410402094018402c80510092010402c005000900104422ca00308aa0142025e080c88d0243220603ac105906021a002d01101020212a026083a005204b0416081680d02430400890110902c0441088000,
    0x809,
    0x490c12102410480090480882194082486c82110412080410410900410080484092090c20482090012080c100228104b01904120224100820130200820100130021104220164a00905824820b0812082400480580080ca04420824308820904020804044808804128005004240805964024164108884144020960921824204820900120801808a2810091190422082410082092182022010013084180ca20160c20905804220850900825824204904b0102410480090481080194082406c821104120804104a00921900800984808320100b0610482e12032404480490012030400484092182420482090012092c02582810411082c22082410082014002432010590090c120220165100905b24044804900825904240804100121024860908120824004820080228a0442082500882090402082c80410c804124328810900805a2402480090090c20402096010080c00422084114096402420490c121024104800904a00140140884105901104120804105102120100844804900921925804b0482c02010580404412c10232004400480012212c80590410822810c80484c10502090410082d00404894018402c80510092010402c005000900100c21ee006890190602486438411010202416431c0560098211e01c412c105820a0106090c10182056000890110902c0441088000,
    0x490c121024104800904b00801008a2810410c901124324100821804200820100c2094010420416042012102486090812082400482406486012214088410c82090112080410c02100410082500610013010422100590012102482580812082400480c10080c82214088410c821104120824864808c20100806104200b20020b02100108821424020960908124125840904120024105800b0480ca0442086410882090402082430480880403082c801900105805228804810821104b24800900124304840904120024128030804810a0442082c808820904020828810900804125824800900105905820804808148104b0990500210012c80590480082110c801900909820a04120820104300b40101225006100b20144024804100b00140024004180801940320864080841909d010a082c84c106a009c096082c10132830486080c10d02054000890110902c0441088000,
    0x921824204820900120901060820860b00921c20864108820904020820840130804024204904861024104800904b00122120220865020921b2084410482010430080098402080592802416092182420482090012090c021821800808901420824868820904020860100130804100b2084482c90202420490416102410480090582030414182004502210412182404482010402800098402080582832416010882100522880412c12430484090412002416080c10416002c140884104a0110412082486480802610082016424090594408480c901120124004804b2012102486090812082400482c10182094002802810091092c22082410082082c12432010402c901120b2480090182020402096010096402c82084003086402420490c121024104800904a00140184020065020901964044104820104125804b0490d12012402416480902010400080412c30012c80590486002110424400480012130414082410402096010c02d00404894018402c80510092010402c004030900120321a0090c85d801a21480260905908a04b0416083680042430406082600d02052000890110902c0441088000,
    0x490c121024104800904808b0402602180090ca04030864108820904020820848020804024204904b0102410480090430090c02022404410ca04124364108820904020825000a0080410422100102c121024860908120824004804065820822024401145020821920224864820104004c4010402010586400816481082142402096090812430484090412002412802c104880c20120328100c20b20125824100820a20105820104808920024060808100820104b0590580090c10c82084083080c02426082810482080414c025804300802901225004180b2014402480410080614002400410c83e0083200a419400d120b20b0412820c12182408411080990d02050000890110902c0441088000,
    0x124104224864120024024825808120824004824040910b0410432120490ca04020c64108820904020820840a0090582420490c12102410480090486090116080610406012194080418c82110412080410402c821120b24080908124304840904120024101224064160184128005005020821920224864820104100b4010482c004144084804b21120124004804320121024860908120824004824b00960b04128020b04008a04020c6410480890402082016802090594402430c900964124020964108864104004840921824204820900120801821224b00960a01808a28100830821a20824100820805a0082417090192022402480090082580422080091080982420490c121024104800904a00140160824064110122125804b0590110412082486480a120120b4480490012012c80590412c02010c80084410818010180484c1050209041008219a130096010602d00404894010442c80510092010402406500092190002170028812c10582416406890c1018210a019c02400d0204e000890110902c0441088000,
    0x490c120821104800900908124304840904120024030824040a4090c10432024490ca0442082500882090402080416410880412c804840921824204820900120184100220885820101120220865020921b20844104820104020b2c80402096402c82085090082582420490c12102410480090496012c12802c10416002c108028104808121a20824100820105a00820104b2016422402480412c82120402080090812430484090412002412800500480cb04125804b04008a0410582c80480890402082881090080412c824800901820104b20804c00821000c20300909820a0412082010418084b04c025804300b40101225006100b2014402480410082194002400496082c107f0830482c80c10640034401082300d0204c000890110902c0441088000,
    0x490410d024104800904420121024820b0812082400482210042010112022c104a0014002432811082090c22082410482c96402c820104108864144020960921824204820900120884010820880910901028020860228921c20864108820904120b25900b20804000820850900825824204904961024104800904160801004425005820901004321005020c2032084410482090592c805904020a2010c82084412c92002400490c121024104800904a00901925804b0582030410580404480a10412434410482090592c80590402112012400480412c0211040048840301213041408241040209101020212a130096010c02d00404894018402c805100920124324b04160900100024304060905907b00c001101021044204a000890110902c0441088000,
    0x4904108921904800900921824204820900120a0018080484092182420482090012090110440488506002196082500486010c14088410c82096412080410410886410080484092082c20482090012080918082404084894016080418090c840140884104860964120804105900864100800105100825824860908120824004821846020822120205005820821908024865020c20320825904820104064021904020821424020960908124125840904120024105830104a0010112022c10083102182432811082190412c82410082090c10c820110900821104b24800900124304840904120024125804b0400882210582c104808c20008a28110820b2012c824100820a2010c820108900920104b2084810082002426082810482080410b30600440085584c025804110b40101225006100b20125824804100b00121824004000849820b20f2017802100d0204800089011090202641088000,
    0x2482084490c82400480490c120821104800900908124304840904120921904205806020121024820b08120824004804044808c0412800500010cb0402431480022896402c824168820904020800844108804144020960921824204820900120a0182022404091190102c220861820921808a25900b20905a2082410082180400422011090082582420490c121024104800904a0014010580404480814816082086610092192c80590482d10412080410510212010084480490012010180484c1050209041008210801f8180110020ea130096010c02d00404892c10582486510092010402c00500090010002416416c02000042046000890110902c0441088000,
    0x124304820844120024024204904161024104800904808109128030100030021908004864b20164008a2810432090c22082410082082120082010412d820a0412082010450081e00132600401084c14c02580496082c101225004860b20144024804100b0014002400482c81100d0240841109011090205041088000,
    0x4904108921904800900920821a04820900120b0002420490c12102410480090480814010440488403010612c80590490c80590c82416502210416404410482010410428480412c121304140824104020821814020780260902104424b0416096012032430490c94018402c80510092010402c00500090590002042000890110902c0441088000,
    0x2482084490c8240048608281048208041020000a4500809925820b04400a0c12182580410c806101225006100b20144024804100b00120b2400400090110902c0441088000,
    0x92082112432090012012430482084412002402420490c12102410482486410822812c80484c1050209041008205c00a012c1058203e106090c101824065300921900c2d00404894018402c80510092010402416400890010442c0441088000,
    0x490410d024104800904b20121024860908120824004824860b20821100c21900909820a0412082010496082c10290408486080c101e0600440082194c025804300b40101225006100b2014402480482c9011400240041088000,
    0x2482084490c82400480490c12102410482486410822810c804840921824204820900120921804220840320a0002420490486102410480090410e100124344004800100104220164a00905b0414082410402082004182430406081b81402058080c9801243203a003096010c02d00404894018402c80510092010402c0041088000,
    0x24825908120824124320840320006024225828104820804121820304010814101c0026400ca0190432600440080614c025804300b40101225006100901120b248041008000,
    0x490410892190480090092182410422090012012102486090812082412432084114080602420490c121024104800900108821100c0418090812412184090412002410180486403010600422084402c900120b0490c121024104800905000821921824864800100100b0084482c10218080484c105020904100820a601341021044208800e81019140248640b0180100c2036130096010c02d0040089011840241641088000,
    0x124104224864120024024821904108824004804840920821a04820900120114024204904321024104800901140809824204904321024104824864108228021304840920864204820900120821901224864c0010912802084480010002420490432102410480090091002192800486480090c108004164000821045000980908860a04120820104164029804c008800ec001901320864500841902c0018440080d00d02580400890110122500482c8000,
    0x10c9,
    0x92082112432090012012430484090412002404502018090812430484090412002402180486083080c12802084082c102024260828104820804102e0408411081300032806410c80990832030050080610d0260041809011090258041088000,
    0x124104224864120024024860904108824004804840920821a0482090012080982420490c12102410480090114098002420490c121024104800900108821045024400908124121840904120024024320240108821100b2500482c12430484090412002410122486406002110420500482c12102486090812082400482430090c109128020164108905920404840921824204820900120821821224860a0080580422416081190002420490c121024104800904a0082190982486402e100120b0084480010010180484c105020904100820fa01dc0380068040641781219052008a00dc014000c202e000890110202c0441088000,
    0x490c120821104800900908124104340904120024000c0484092182420482090012092180422084002c10902420490c121024104800900030121928005000108821108008160909820a0412082010401081b002f0006500c82190240106418080b00d0201840089011090260041088000,
    0x920821a0482090012080602420490c12102410482486410810612200484092090c204820900120921820c2084402c940120b0490c12102410480090090c106004220840a0090582420490c121024104800904a00106124320164860905904208a0442012130414082410402090210442088080c81d8243206000901101020202a003090110902c0441088000,
    0x92082112432090012012430482084412002402420490c12102410480090090c10912802084082c88402426082810482080410260040018080d10432440408080a00d02026400890110902c0441088000,
    0x124104224864120024024860904108824004804840921824204820900120921804220840a0090582420490c121024104800904a00921900b0084482c10210180484c1050209041008206200ac10190202486406881000d020260008901100c2c0441088000,
    0x92182420482090490c821000b04240909820a0412082010411080194032086404804190d0203440089011090201841088000,
    0x2482084490c82400480490410d02410480090488012102482430812082412432084402c940120b0490c12102410480090490c8059042241648101213041408241040208160203204a090c80e00d02022000890110902c0441088000,
    0x109,
    0x12430482084412002402420490c121024104824864108140120b0484c10502090410082406406012190d0201e000890110902c0441088000,
    0x1820a0412082010500c82190d02050400890110902c0441088000,
    0x2482084490c82400480490410d024104800904a00905b0414082410402080a0243201a000890110902c0441088000,
    0x12430482084412002402426082810482080410432018000890110902c0441088000,
    0xc10502090410082486400890110902c0441088000,
    0x1820a0412082010400890110902c0441088000,
    0x30414082410490c90110902c0441088000,
    0x6082810482080410902c0441088000,
    0x406502090410082c0441088000,
    0x18209011208201041088000,
    0x1011243241040208000,
    0x9,
    0x1009,
    0x2009] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_5 :
    ∀ b c d : ℕ, 5 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*5+v*b+p*c+q*d)%56 = (1+5+b+c+d)%56 := by
  exact six_cert 56 5 [0x89,
    0x920a04304840904120024120804104109804200820100908124140860908120824004824100820021104240104020004024204905021824204820900120904020804044808021100800100868848024204905021824204820900120904020824860808901100820841140109820c04840920a0430484090412002412080410090d804020220100020821045004180c0012102482810c121024104800904820104106024864880804120200844108106020521200908124140860908120824004824100820801024340104020004120200844108228161020400908124140860908120824004824100820821b0080486402000402600404480802110422580488011002420490502090c20482090012090402082600010d004100824864008c2012c00580080890116402084402c940020b04840920a04105840904120024120804100c0090190432010090cc2012c00418404832816402404010882102802880012c12102482810c121024104800904820104024404068020804184024860b0010602832c801900101120220164108105804b64800908124125804b0812082400482410082090c021824064020960024320240830b20064004244a00101120200844108025a2402480090012414086090496082400482410082082c005824304020004101224865900320100225000a00a20100b2404082c82112400480500012102482810c121024104824b0482010411000488416080410430430090c106021225000a00a2004402016c900901124004805001820204020800920a04304840904120024120824b00960960200820104160b20121824864a00140144008810900805a24024800900021104240804100020120004905021824204820900120904020804084110b2010080010496012c14400487090082c224024800900801020b00964100020120004004108228161020000908124140860908120824004824100820b2012044010402000414402406410d920125824800900a00100b20b0410002592000400194010112022000410800601482120090812414082580812082400482410082010912800500402000442406480890092002400486c101020125804b04800025821a20b0016090c104404044808021104208a00c2084802422802c105020904100824804100c0016002800480080011de03a001108e001af033a06280bb020322c0010c8059147025a044807b00d901760270002102820f4018082b009820600880810125820b0480884812c8219041088000,
    0x2488090502102410480090480890402082084c021004100804840922024140840904120024220824100820021104240104020004024204910120a04204820900121104120804100a40021104220100020980024204910120a04204820900121104120824864809804004220104c0018000530484092013014084090412002422082410082010112024010402082104502120584012102488090502102410480090882090402082486080890110080010410822810202c200908124404828108120824004844104820104100204868020804026024040a40960104200c04048910024204910120a04204820900121104120804104400821a00820106100420101205060808901064025004108029120b00960908124404828108120824004844104820104120300864b0080412432004110c86016400404480814000422084482c025b2400484092202414084090412092c22082410082012210584010402090c02430c804a0014010182880110212012022416490012000442800810082002488090502102410480090882090402081080c02090190082c801900921828000a4510022042406480890092002400084410902010400080090812440482810812082400484410482010440080488496080412800500014892184408480486112012400480482c025920220800100821120004005840121024880905021024104800908820904020820885901004100824b00960a20024384804161120124004800860905804b20804809100120020841140848030804850104a00a04120820105100920104030005800a0012002000453c0a00130023e043407d000328064390121900b21064328057801320504244039006020a200bc04c12202040434092c1058221048088481218259041088000,
    0x609,
    0x1609,
    0x92013030484090412002410432404090d10412080410010882112c02010002012102482600c121024104800901020821b2082404482010412c00580010880400082440088012102488090c121024104800901022104104344104820104000c04c0802080400082084018080582120484092202430484090412002412182580c82110412080410490c101120220100020109128020164108105826006100908124404820b0812082400482580480c90c22082410082012198400404402000412802c80402c02110422100510002582420491012096020482090496012c420864108820904020820864a0012190082430086010112020880082d920224024800900022110840804100124404860908120824004808106101904125824100820b20104320b0402000414400880402c90c12022480090002592040084410002004c884000908124404860908120824004808104a00b20220824100820901944008804021920125824800900801020b20b0410002592020408442090c12000400410822812c80590090812412802c80812082400480810510190422082410082092002404010402000410402086402c121820b44004800025834020044420800125804b0480814812c805904c0002110422190402890c02428082c105020904100821006100b201440248041008021600280048008001028222a080c880804321d6018080590d20170088081010982134081083d025820b0434082b0418243048088481108205801088000,
    0x2482430c121024104800905020204104364104808904020804c0c02100410082084002c109128024160920b0410584090412002414080811082090c220824100820c2012024010402000416400c800c2090580522880012c121024824b00961024104800905020822420864108820904020804864a0010110080010002c840030824160108821004b4480490012002482580c12092c10480090502020410586410882090402082500490c90c100824044200029144024170901920104224800900b00024204905821824204820900120a04040884104a0110412080410010c84020082486002212032404480490012012180096481082000402084114210012c804845805820a04120820104a0084018402c805100920104030005800a0012002000400ca0190602486427c041900b2040421404c10690098004c92c105820560340a0c1218200448088481602221041088000,
    0x24880905821024104800900b00a04040884104808921920804110021804026020104108140020b2c800908124404820b08120824004824065020204420820868820904020804244a00140100820161900105904200a45100025824204904b00b0420482090012010194080489082190422082410490c90102804010402080590800416442082104400096c900121024824b00961024104800904160a0404088410c82110412080410486090116402010402c80c020b28800108821004b4480490012002488090582102410480090400c92c025884104a01104120804101900921a00820104808220020b6480890092002400084410902010402590090812440482c108120824004801145020204125804b08820904020820b0090d004100820164808105a2402480090002596000084410002012c80590090812412802c108120824004821005020204144064108820904020824800901004100820164100105910820044880025925804b0480010012c805900910800068821904108005100a2430090a020960140824104020809128021006100b20144024804100c00160028004800901901a2086488081010e20016426086400ad0122096082c107200a4034090c1018200448088481602205401088000,
    0x809,
    0x124104204868120824004804910120960204820900120101120220865020121830864108820904020800844108140100800100908124404860908120824004844064008122140808100c20901124324100820084100b4010402000400422084110002592c80484092092c025840904120024105820884008a0404082500c820901120804104860805a00820100020a2000422084012c96412400480092091030484090412002402122500480c92c02580610590110412080410080890104402010c90112012400480012c96402c82080010080c10c80484092202430484090412002412800500080ca04024424b0096110412080410490c80592022010890092002402120012c96410400080410822810c80418090812412806090812082400482c804810045140808105101904220824100820920024004864020004125804b0480802592c805904c0018010442190480010010420014402890c02428082c105020904100821b81a00809128021004180b201440248041008101203280048008001098218c0068805925820b042ac047841824304110837804e000448088481602205001088000,
    0x12440482084490c82400480484092202430484090412002412020520410c045140808100831904220824100820821300824164020121024880904161024104800901820809030804044808204128024308820904020821005900905900820840148964004b04840922024304840904120024060824b00960045140808104160b20220824100820029144024164021920224024800900021104240804100020024204904a01824204820900120830164006100228a0404082880c821104120804104900921920b2010480882012c80096481018020c821900320122004220844800805121804850105820a0412082010430084d806020244a0084010442c80510092010403000580092192002000421412c100b203441ac20c1218203043408260013200448088481602204e01088000,
    0x12410436090410882400482c10480012418086090812082400482404182090c11080018490c20442082500882090402082084420083012c80484092092c025840904120024105820880848940020224041020121b20844104820104020b0430802096402c82084012d120124004800920c0430484090412092c025825000a0012210582810410c901024344104820104020b2880110096402c84480490012010c80190810082002483010c121024104800904a0092c025822100030a0410582c80480892192080410510022042402590890092002400084410902010402018090812412806090812082400482c101820b2012030018502020414406410882090412582480090100412c805904100025960021900320022100c00844108005100a24304800c00b0414082410402096010c021740880802128021006100b2014402480410082196002800496082c10a30016506090c1018210e0810834804a000448088481602204c01088000,
    0x922024304840904120024110824000908124404820b08120824004822105820901021225000a00a04184084104861104120824164b20164104220105100025824204910121824204820900120884160804884808806008a2810490e10432084410482090592c80590481080400080096c90012140416082810482080412202580430082d020420244a0084018402c805100920124324b04160a0012002000402c80c1040004a034080d1044200448088481602200a41088000,
    0x124104204868120824004804904110821a0482090012096012002c100908124404860908120824004824040a40b0400432500083092194082430402d90412c82410082082130082190402012102488090416102410480090080890116082500410c106024328101020805921825904820104004220844320804004b04840922024304824b04120024128005004160101120204180228a0412432016c82096412080410510022010c82010410892002402030090812412806090812082400482100480cb0410442c800830045125804b0480812192c824100820920024021904020025904000801a2002110420014402890c02428082c10502090410082140130096010c0212c011080912802100480cb20125824804100c00160024304800805907d00c603408021046000448088481602204801088000,
    0x24880904108921904800900908124404860908120824004804044808122160800861320c20124328104b20164120b44104820104004220844c00804324004850105820a0412082010404c81f04c02580430084c168020244a0092c105824865100920104020305800a001200200043408118204200448088481602203441088000,
    0x491012082112432090012012102482086c12082110480090500012102488090c12102410480090010890002002018582012102488090c121024104800904808140024420185820840184024860b20a04020b2c804321104120804104108220004b20100908124128060908120824004820044880022125804b04808b2012c805905020105944021908820904020824800900025900800104100020100a2430090a020b04140824104020880107100d2081096010c020ba096082c12802086610090c144024804100c001600201648008001042000448088481602204401088000,
    0x24820864b0082110480090602012102482580c121024104800906020404024204904a01824204820900120c04125804b0480810612c805905900320124324161020a20320844104820104124004800108804000820804860121404160828104820804130022004124020004424b0416080194032024490c84018402c80510092010403000402ca001200200048088481602204201088000,
    0x4904108121a04820900120124128060908120824125804b0480800612c805904c00821900b0486082c04514080810510190422082410082092002400014402090c10408082c1050209041008207c0c00802125820b0530096012032430410c809128021006100b201440248041008059600200448008001602204001088000,
    0x92082102434090412002402482088410d02410480090114096402c804850105820a041208201040a412c10582200407c20c121825804300921968020244a0084018402c805100920104020044808a001200200041088000,
    0x2488090410892190482590090812410436090410882412c80590090812440482430812082412c805904800100020c2190410880592800416090a020b0414082410496082c1036005c011090c10182406530082190c0203c00a0809128021006100b201440248041008021600280048008000,
    0x124404860904b2082400484400480092180c830104a00821045024165820121404160824b0482080411402008486080c13002006500c81412432580430080e868020244a0084018402c8048089201040300041088000,
    0x12412c80590410882400482190090812412c805908120824004821904030810024204904b20164204820900120121900c0084410910012000400090812412c80590812082400482086480012192800500402c800104221004810b04024225820b0502090410082430481082300282078080c8801043205c130096010c0203803408091280200448088059440248041008000,
    0x12410420486812082400480491012082112432090012012102482440c121024104800904080b00024204904861824204820900120121940004184108005a2002400482c124404860908120824004844004800106124300164860c04120b2084481080c160804850105820a0412082010413002280442078000ca019300248640b804194c02580430080d868020044808840100b2c8041088000,
    0x92202410422486412002402420490410c86410422090012000602420491012086420482090490c82104502440088012102488090432102410480090003092193000084410814012003010090812440482190812082400482430090c10912802016480010598082100090a02090c140824104020802104c00880500901903900864c00880102a0034034096010c0200448088091280201641088000,
    0x12440482084490c824004804840920821b04820844120024100c0484092090c30484090412002412432600410800594002500482c124404860908120824004820184a009219218440048009058450301020201214041608281048208041204207e00dc00191402026490c81503002200434080c8005258048088481060202441088000,
    0xc9,
    0x2482084090d024104800900922024104224864120024024204904110821a0482090012022810122440090812440486090812082400480424490c14000422084482c840320004850105820a041208201040dc01800032806409812190132106434080b8060200448088481220258041088000,
    0x4904108121a0482090012012440482084490c82400480484092202430484090412002412200440090812440486090812082412432084114080582120484092202412184090412002400422084402c940020b0484092202430484090412002402432500402c821020b2030420012102488090c121024104800904a00921900b0084410884012040610090812412806090812082400482100410c805824304164800100030800844108800100a2430090a020b041408241040208370067040641780219053008e018081c802a000448088101602202c01088000,
    0x2488090c12102410480090083091002420490486182420482090490c821000b04244a00905c0416082810482080410442006500c8100243202a020c8099220200448088481300220041088000,
    0x92082102434090412002402482086c12082110480090088012102482088410d02410480090114080582120484092202430484090412002412432016410810596002210090812412806090812082400482086402c121820b2800442002110420014480090c02428082c1050209041008208a080c81e8043206608808101026000448088481602202801088000,
    0x491012182420482090012094010422210482c902024204904a0182420482090012084016002486482c802004220840028805121804850105820a0412082010400ca019220248643408419024000448088481140202601088000,
    0x920184104224864120024024204900c20821a0482090012080592800416090812412806090812082400482016090c105960000844108005100a24300908180b04140824104020901902c00864340811001a200448088481602202401088000,
    0x24880904108921904800900908124121860908120824004820304a00905c0416082810482080414032034090c8088083200448088481602202641088000,
    0x2482084090d024104800900920821b0482084412002402120484092202412184090412002412800416090812412806090812082400480486082c02110420014402890c02428082c1050209041008205e010c813801e000448088481602202001088000,
    0x920821b04820844120024128024170105820a04120820104340921900f000448088481602205041088000,
    0x24880904108921904800900908124128060908120824004804164108005100a2430090a020b04140824104020821901a000448088481602201c01088000,
    0x4904a0182420482090490c905800a201448601214041608281048208041243200448088481602201a01088000,
    0x12412802086812082400480014402890c02428082c1050209041008200448088481602201801088000,
    0x4904a0182420482090482c805121804850105820a041208248648088481602201601088000,
    0x1241280201641088240048243009088109019408241040208481602201401088000,
    0x4904a008211243209001201214041608281048208041083201201088000,
    0x12410420486402882400482032c1048089041008201001088000,
    0x101048089219208201041088000,
    0x8088219408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_6 :
    ∀ b c d : ℕ, 6 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*6+v*b+p*c+q*d)%56 = (1+6+b+c+d)%56 := by
  exact six_cert 56 6 [0x89,
    0x24828110120901a0482090012090402082084114180420082010090812414082408c12102410480090482010400422084c02100410082600090812414088090c121024104800904820921920200844109004100800104240121024828110121824204820900120904020804044808021104220100020010109004840920a0440486090812082400482410082092182022404010880400082c201008c20024204905022024304840904120024120804104c00921b00804044020004104200c04b00160101204840920a04404860908120824004824100820180024360108020804120200844108160106000c0402c12102482811012090c204820900120904020820870020c20124320100020809020224040108821100b25000980905904b0490502202410584090412002412080410010cc2010180486402000404432c800808901004220840a00a20120b2096090812414088090c121024104800904820104120320864b0100412430010590032010c00404480880590420880482c825b2400484092092c02586090812082400482410082090c12c00580802080416400c80430010912800404480802110422416412d120124004800920a04404824b0812082400482410082082c12032086802080412432004084894002802880402c90142402416412c92002402800090812414088090c12102410480090482010410128010480c82190080010490c140144008805800805b2404480490082590420088c100122104004840920a04404860908120824004824100820b20024424b0096080400082880490c82c42402430890092002402416412c901004220800100900020021200908124140880904b01024104800904820104104420064a0014010082086496012c124344804900120105800b0482c825904000804800100104208a05840184100004845006020b04140824104020920104034006000b001400240040008c5017a02d2055c0a20203225e0464121920b2200039806580af012400a0839806020a4003081780d02440442092c10582404424096410c8243041088000,
    0x92080114082406812082400482404482010410422600c02100410080484092004514086090812082400484410482010413002084c02100410080010090812402602810c121024104800908820904020804400108821200820100020022824204900228a0430484090412002422082410082092182022404802080410420580c108910000b0484092004514086090812082400484410482010410438010400892190082c801900101120205000108821020b001a412d920024204900228a0430484090412002422082410082090190582c808020804128005000148a20044004044808105a2402480090082214006080090812402c02810c121024104800908820904020805000910a2012032011090192012582480090022190020416416082580402430480082203082084003080c020c0098090804894016082810482080414402480410080d18002c0050009001000218602c805000032806422c02190052416420c8141070002641808290004213041108061020205c096082c100224044240a0c12c8219041088000,
    0x92080140482810812082400482404490c904020820840031804020c2010090812402602408502102410480090c820901120804100108821300804184020960024204904062024140840904120024320844104820104029020c00108821100824400880809024204904012024140840904120024104344104820921920200184b00106100800104048048100b0484092090c404828108120824004864108820904020824860808901020c20100980821045020161900940120b0490416202414084090412002412034410482010418402486c020106100800105900021104205004010905944020960920a60404828108120824004825808820904020820040030921820c20100020901028020160108821120b2100412d92002420490496012c14084090412002410584410482010412182004090cb20100825000808901100b28800108905c24020968900920024004904402024125840904120024320844104820104104300184860921900800106000101120208804200905904220964900120161004840920960404828108120824004864108820904020824b00960821820c2010490c82c424020168900920120b2404412ca00030820800101900220024000908124101204c05021024104800904a0110412080410510022012030418402112012402486496012c100224164100825905806104800100121804884108084100000984b2012134018082500502090410082c805100920104034004010b0010442400400089901200406443007b824321c0082c863806021580240039809824084080829000c24b0416081681082404424090c1018259041088000,
    0x609,
    0x1609,
    0x2480430481182420482090012082192028410490d10412080410010882130080610402000402420490416202412c04090412002404082430410d90422082410082080c02122500590080410420416c10813014402096092030412c020b0812082400480810430210412184410482010402122500590018410080010410884014400880412c12102482581012182420482090012020402443080410d104120824864808b20064006104020004020b20844420084104b64800908124125804b0c121024104800904160c20420864108820904020824304809804030820100020a20004220844810825a2402480090012406088090c121024104800901020822125804b08820904020840b0090ca20030820104808105a2402480090082580422084810082012c80590090812406082440c12102410480090102094016406410496090402082004510092190582010c90090112400480042082582180084410002012c80591080012102480c104a00b2020482090012020402602880c821104120804108900920024006104020921820b2080442092c104b04044809100120025900b20344130020840130864100a0430090812412802c80c121024104800901020a2042086410882090402082480090083003082010090c820004022104880825925804b0480010012c80590416002c100020844320805048824300908300c041608281048208041080200a6100b20144024804100d0018002c00418090010002086449011010202416442c07880d60174096082c10d0213401e40061218240442408841052005401088000,
    0x490410c12212002486412002414080484092090c404824068120824004824041021901124364108820904020820840180805a0082010482c124160880904b0102410480090502082192028410490d10412080410424013010420500402090590600484092082c404860908120824004828101020821c2082404490c904020825000a0080580422010482c84002602880412c124160880904161024104800905020204004330804860901120804100a00b20100b4010402090580522880110082582420490582202412584090412002414080810416210412804410482092192020520402d00410082416401212010422096490012012c804840920b04404860908120824004824b0096094042082c80882090402082486080890104402010482c90c22402480412c821004425900b20820024204904a02024164040904120024140804c0510210432084410482010412400480402d00412432416410002012582096480810212c805904800100109000844108026100a0910486012116018082c10502090410082500420087588402c80510092010403400600090194002400490c86b0098217e082c853008c04b0416083780d020a0106090c100c24044240b011108205201088000,
    0x2480086582090010422090012004514080484092096016086090812082400480404480820410122486c821104120804104a00821300804164020830024204909820b04304840904120024008a2810610082183082404490c904020822100420840020b20104108902304220964b20121024824b0096182420482090012082c14080810010c94032082404482010412182100c02010590080010410a120104b25904900120024804244a0182420482090012083014080810080ca2032084410482010422402480490c92c100800104808820104b25900b2020013000018091082112000400402810c02424c025805820a04120820104048940108021360180b2014402480410091010202c00410c900100020344210105925820b041a402680042830486080c100224044240b011028021041088000,
    0x24804904110821920040904120024160206105020121024820b10120b0420482090012080903082404102090c12432500882090402082c800108905a00820100980964104b04900b0a024105840904120024141806105020901021225004861104120804101900840120b20844020a2012c82096090812410c08090582102410480090d02012214082086480810612434410482010410808010482c021100800104b20825b2400484092080940482c108120824004824b00960a0404082c80410c82c220824100820a2004402417090080422402480412c82100442c00091082002420490084894016084090412002406400610502020402442880c821104120804104960920120b2404402000412c820960100980030020884320821045000144028900024204904a0013016084090412002410600610502090194400418c821104120804104900921920b04b0402000412c82096416002c140000884320122104200144800026121804841d02020960140824104020b4010602500420086e80442c80510092010403400600092194002400400092c120b218802a804780d024304060838000224044030b01104c004e01088000,
    0x809,
    0x124024864000c2090020482090490c821010820000228a0402420490400c18430484090412002411080488480882194080810490e104100b4410482090592c805904108220100820964320121024820080c2092c204820900120940028020b0080890104082c80490c805a2082410482c96402c824310900804104b24800900980024204904a00184304840904120024164024064110045140808105100821925844104820905924004804161004100820964100020110000844108106100a0910486012104680602c105020904100824404080b40101225004200840084024065100920124324b04160b0014002400482c90c101820ca0010824004424044240b01100c204a01088000,
    0x24800844108121a0482090012012102482005012082c20482090012090102122500610010614080810002e104121825904820104104200a45100864104b04840920404120460908120824004804044808c2010430418502092190802c80c82096412080410010882104402190412d920024210030105820a0412082010430082c80042d004110940108020066100b2012582480410084198002c0048609059000207e0090102100224044240b011013201841088000,
    0x920884404824068120824004824040910806104368100228921900b25900b20905a2082410082082104402600412c804024204904a0202430484090412002416080c105900122125804b0480880592c82486482d104120804104900120300820964020004104000804028244121804844406020b0414082410402096010c024084260b4010122500480c92c105824865100920104024304060b00120b24004000822000224044240b01101a204601088000,
    0x109,
    0x4900920821404824868120824004804904a02024304840904120024125804b0480810612c80590402c02c12432416510210432084410482010412402096410800510080488410012102388082c105020904100820800010960104424b0416090190122500490c90c18402c80510092010403400482cb00100224004000b011028204201088000,
    0x92012412808090480d02410480090480880612c805904160b2006400486082ca04040828810821904220824100820920024020148020804024203e10105820a0412082010404c902125820b0430080194032830410c940108021066100b201440248041009059002240450009001000204001088000,
    0x490092082182442084490c824004825900908124320080904801024104800904b20164124300c04a0080590420190482c045140804840762020b0414082410402092c10582064130096012032430406092190122500420080f88402c805100920120b24044010b001044240041088000,
    0x2480431012182420482090012092192002084114086416080c100908124320080904801024104800900980109128024304320b04004220844c00c20008a28100908500c04160828104820804100420264110a0c12182580430082190320d0040489401080203c2100b2014402480410090218002c0041088000,
    0x12402482431012096420482090012092180422400080080582122500482c124006080904b2102410480090090c90010c82084402c940160824160908124320080904b21024104800904a0014010c82486402c180121824164108030110001145020121028880824b0502090410082408440090c1018240653009601243208400c834010122500420080e88402404482c9201040340041088000,
    0x4904b2016430484090412002410c830104880005824225820b05820a0412082010486098011002006500c80e00432580430084190d02d0040489401002240461009059440248041008000,
    0x2480490410a02412434090412002402482088410d824204820900120910020c3010090812400448090c12102410480090114010618082016090812410138090c121024104800904860921920020164108228120b04085820121024804c1012182420482090012110012002430402c021104224164000b04060804840b82020b0414082410402082a80442600480c825003e0486530096010c0205a006c340100224044200b01120b2c8041088000,
    0x2480490410a024124340904120024024800844108121a04820900120121024804310120821a0482090490c821140000164c0010902420490580090c10c840904120024004220844c00c04128004164800110404121828104820804103d006a000c9801100208640a000d0083258043008029002240440489401080241641088000,
    0x12410428090490d024104800900920864104204868120824004804840920864404860904108824004804404048121024821910120821a0482090490c821030020160848940120b0490432202430484090412002412430084410814018082416480012110c18082c1050209041008208e00fc10190350600490c81400d020321300960100224044240b0110602500482c8000,
    0x10c9,
    0x2480490410a02412434090412002402482086091082112432090012080902420490010e02430482084412002404432016090812410128090c12102410480090490c805904208a0482c102180804840802020b0414082410402081c82032060009812190d02600440080b80602404424096010c0244041088000,
    0x92005840416082810482080410032806450082190d0202641809801002240442409101020258041088000,
    0x490092002110420486812082400480484092082182442084490c82400482016090812412182086c12102410480090402c109128024160920022404824308120824004820164a00140120b04840920809404820868120824124320840a00802120b2408090812402602500c12102410480090402c12182052416010882122002400402810c024204904a02024304840904120024100b00b4490c905b20000844800100100a0210486012103788082c10502090410082406419c02f024320a6011c01d000224044080b011028002a01088000,
    0x2480490010882102434090412002402420490010e02430482084412002403080424090812412808090c121024104800900c20121820b00b40108821000a2014480090c024203810105820a041208201041808180043204c05009101002240442409801100202801088000,
    0x124024820850120921a04820900120124104420864861024104800904a00140120b048409200301280609081208240048048642009059042040800288050218048406a2020b04140824104020817001a24864080811800224044240b011013060041088000,
    0x124104304884108921904800900420121024806104a01824204820900120921820b20841140005100a04300908180c0416082810482080410202086408400d1002240442408099012000a41088000,
    0x2480490410a024124340904120024024820860910821124320900120940120b04904a02024304840904120024124324164108005100a0910486012101808082c10502090410082052090c810000224044240b011140202201088000,
    0x24800844108121a04820900120121024802104a00821a0482090490c82110800014402810c024202030105820a0412082010410c80e800224044240b011010003441088000,
    0x24804900110940304840904120024120b0014402810c024204904a02024104340904120921920b00144028244121804840502020b04140824104020921900224044240b01101c001e01088000,
    0x24820884a01824204820900120005100a0430090812412802018c121024104800900028805048824300908014902160828104820804100224044240814101a001c01088000,
    0x92012400432500402c821104824164028840024204904a00821900b40904120905900a09104860121011080824065020904124324044240b011018001a01088000,
    0x92082192802084490c82400480430090812412808090c12082110480090481090c024200430105820a041208201042408419016001801088000,
    0x4904030821024340904120024024204904a0080590422486412002412180484408480cb04140824104020b011014001601088000,
    0x12412802084090c80510480090090800cc041608240448208041083201401088000,
    0x490410810612432416412002410190442404490c9041008201201088000,
    0x22404410ca041208201041088000,
    0x40460209219408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_7 :
    ∀ b c d : ℕ, 7 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*7+v*b+p*c+q*d)%56 = (1+7+b+c+d)%56 := by
  exact six_cert 56 7 [0x89,
    0x92090100422084090d024104800904820104024828104812024304840904120024120804104108180000c6010802080402420490502020410442406812082400482410082002110420018c02100410080010090812414080810481182420482090012090402080404480802110424010402096002c02024090812414080811012182420482090012090402082486080890100422084402083000602440402c12102482810486098030484090412002412080410210012192c00580080880416402084114080582122500082c12102482810416202412184090412002412080410014c960124360108020804120200844108805928005005100025824204905020204404820b0812082400482410082096002c004864060b20100800104808021104205005100105804b00880908124125804b10121824204820900120904020820860860b2002434010402000412800404480802110420416012d92022402480090012414080810610182412582090012090402082406410c82c00580486402000414400880402c10112020416410892002402800052084802420490502020440482580812082400482410496012c120320864a00140100820b0016090c100b6480890092002400084410802230404080410002012000490502096040486090812082400482410082010912802406496012c100804870901920224024800900105804b04044808021104000804800100100c21200908a0084018082c1050209041008248041008a08a0020085800a001200200044c008f0203221403d4021900b21ba03100550028211c0180838020420a0011081701082040496082c120221204b208641300243041088000,
    0x490400ca04404860908120824004844104820104029020184108960004c20100020005824204900228a04120460908120824004844104820921920220184b00821004c2010002000596400484092002c14082430c121024104800908820904020804864030101120200984020821000b04c04a00140120b0484092004514088090c121024104800908820904020801944030921820c00984020901028000844108220120b00970901920024204900228a04184025804960824004844104820104104320b04008940121820105100220020224050900905904224800900184140080800908124008a28104b0182420482090496110412080410010c806128020b0490c80412180016580212012022416490012012040611010012220402080092016014088090c12102410480090882090402080500403092c025800984022120324044804900120120b00964809820030820800100122120004004420121009128030105820a04120820105100920104020344810c0010442018480080010032806435005f82432016429c04190602118004c84c106e009e0880810102d04b0416080112022120580896410c8203041088000,
    0x2482404410ca04304820844120024320844104820104024826004008a0412034090412002432082404482010412c02084018002620082010402c121024804300228a04304840904120024320844104820104029004c0010882120082010402c83000600484092002c008a2810486102410480090410d104120804100808901029000985900804100b25000a0010580520484092030510582810c12102410480090c82110412080410490c10112022c80802080410420500c108105944000960908124060a0114502082c20482090012090c22082410082012190c02c80480900410082016410802914400880012c84002420490496012c140825808120824004820b0882090402082430090c109128004044020805944000844108840004b6480890092002400490610004514086090812082400482c804960904020820860328801144020b04020805c24024304808920024000844108a0010184080410002002420c220244a00b04140824104020b2014402480410086e801a30004030a001200240640a086480432166002c84d808200d00260826022020084340816025820b0442080112022120450090c12c8219041088000,
    0x920901004380905021024104800910821904220824100820124125804b10120a0420482090012082c320844104820104024325000130901200820105100184120b08a0012d920224024800900124122004410120a04204820900120822128044104820104005228800130921a0082010c90112012400480012c10c120420848100820004020184b20121024820240a62024140840904120024128064108820904020824b00960026024384804021120124024164808025c04024304420820004004884030964120004840265a00c0412802810482080418402c805100920104021142800806160028004800800106024864014805908321304880810106e0026481092c1058209a00ac08412022120486080c1140259041088000,
    0x609,
    0x1609,
    0x4900908124004220850120921a04820900120121024800b0400a024120340904120024104324040030121b20844104820104100b20840420105a00820100020121024824b00962024304840904120024105800b0410c940164024044820104100b22104200a20004220100020025b2402590490012002480c104010c20304824b04120024040825005900821905844104820104100b2880110010592182010c900821124025900b2080c40400484092030410102500590102410480090102082212032880c82110412080410402c92c12400480080880400080096416096402c80d10010882103000418432090002000484092030412802c80c12102410480090418084014400610c821104120804108900920124324b0096080412020096410096402c800b0411080610420418480080512181090090812412802c81012182420482090012020414400880480d90422082410082092002400486082d004125804b0410002012c805904c0082c100c00844800864100a0910212090c02420c021e42020b0414082410402084010e900084180b2014402480410090192202040410ca0012002000402c868825820b0434085a8204212e011090c120221204420839804e005001088000,
    0x920b0422002400410892190480090502020402420490582082c404824068120824004828104808806121824864a01104120804100108821120b2100481080412c804840920b0406082408c121024104800905020204100c24040830921a20824100820264108024164108220100825900b2192002420490496012c40486090812082400482810102094002022404090d10412080410486010c120b0084410880412c80590890092002400490582094040482c80812082400482810411080614400418c821104120804104960920120b2404802080412c805904100980140000844108864000a20144860900024204904a00130164060908120824004828101020a2004400418c821104120804104900921920b04b0480880412c82080481082c005820880108821000a20144800100121804845804300c0416082810482080412802100481086000442c80510092010402130680092196002800480092c1058214e0340846007008304860801120221205808884104c004e01088000,
    0x12410c02c11012082c204820900120101120208104a00121c2082430882090402080416410802912c805904020004024204900b40b04128060908120824004824065020204110800a4496012c220824100820105a24024804b20164100800104c0002110402190091090c100a0910090812412802c110120b2020482090012084014080810510022042082086882090412582480090014812c80590402082c10400080506086410420014402824432002430480130096018082c105020904100820244a00840122020406100b201440248041008219a003000496082c1200200040688360418243040608011202212058088250108204c01088000,
    0x24804904110821960824004108824004822100030a04024204902100184128060908120824004820880030a04125804b00148a2012022486482090592c844804900120004b2010002082120402080486080504880484092010912802c10c12102410480090442080114080810014892c025864104808904120b2590490012013000096402000410c820804030122100a2430086012103a006025805820a041208201048808021280210041a004c18402c805100920124324b04160c0016002016480080012182030481080112022120404c8238025021041088000,
    0x12402480484092082114000486582102410480090092002200432580480102410480090580880610c02810090812412020521012090c204820900120809024301145020021104220164a0190412c824100820124100224090120b04204820900120901100c0114502020412432016013190412c82410082082104408010012c864100804840920c2010102500582102410480090590092c02582810410c901100b2880416096412080410c90112012400480432080400082c004860820004004840920109128080905821024104800904110806024424b0096010112020098490c964120804108900920024000964320804104240804100805121804300908124128005010120b04204820900120801100c01145020204125804b0480812192c82410082092002402120012c864100800104100020100a0910530090c02420cd01962020960140824104020861820420244a0084010b604064030b201258248041008510a003000402c90c12002000421c0011202212058088338046004801088000,
    0x809,
    0x92012402420490010882112c02486812082400480484092082192c02084090d024104800908800900024824040a42024304840904120024000c0ca0090c940028025900b20821020b8410590110412080410092091010022500480c92c10480090080890116402086416096402430098082ca20320844104820104324020844900120121820100020121024820064a0202430484090412092c02582c804808021808a25900b2092194408410c821104120804108900920024060104110804121804184100124128005004811824204820900120b20125804b0480882192c805905100105c208641088209040208248009000211042001440200041040243009082a805408082c10502090410082008427c04a86802024496082c100c20866100b2014402480410083f800b300058008011200200041108308042004401088000,
    0x124024204904b0082140482486812082400480484092080112803080c12092c104800904808122164025900b2002c14080098482ca2010c864108820904020820844900120100a24304020121080104810105820a0412082010481081f804424b0416080912802018490ca0c12182c8051009201040201668008011202280048008001021005041088000,
    0x2483010488202410422486412002416082590480012402604400480090c20482090012012192c805904108805928005005020864024230022006020b04140824104020960125820b040c8101968020244a0090c101820402100b20144024804100801120220085800a001200200041088000,
    0x1304c00c0416082810482092c10582580430080194032830486092192802100420c80298402c805100920104021204810c001044280048008000,
    0x920124024204904108228024360904b2082400480490c801100120060904b20824004804244a0090c100b21904108105804c21005020204024204904808808128020b04b2082400481080410cb04100b04860320105804c01145020021104200a4510090c100a2410082015802a03002c104960904100820980110960120324304060821900c20244a00840102820702100b2012022480410080f0a00300041088000,
    0x490092012102480088010c96402c84090412002410126400432090002420490404990012c82400812082400482500090c864121826004108905804c24080228a0402420490480814012c80590812082400480488010c86416080c10490c905804c20080228a04004220840028805004b4410482010402d805904b04160a0412082010404ca0c1218258043008260243201843408091280210040e00011202201651009201040203a01088000,
    0x12412c80590410d82420482090012086400c820164800b04024204904b2016440482086812082400482190480080592802c10082c102024225820b06020b0414082410402090c1018240640a096010432058003080e068020244a0080112022120402cb201440248041008000,
    0x124024804840920021901880904108921904800900830005824204900048a0040486090812082400482486480082104502008482c304004c048407200dc40416082810482080410442006500c81604c02486430080610832036001480112022100580880598402c8041088000,
    0x12402420490410c02110420486812082400481010090812400432c010120821124320900120910100b0484092083000448090410d02410480090010882102802400082c80c16080484092080916028090432102410480090490c80592000400082c88016080098090850082808082430502090410082200480c823003b00864340960100c20560068001120220244a00840100b200841088000,
    0x24800864322024104224864120024180824400908124121821910121824204820900120c04080804244a00905a0c121830105820a04120820104c008801013204c090c80c84c0258043008011202212058088091280201641088000,
    0x2480484092082210430488c12082110480090402cc0414000484092006412188090c12102410480090402cc0412800416090812400c82024410c90c20482090012080592800500082c102024204900320808128060908120824004820164800100020b00844108030004c24304028244024201820a62020b0414082410402090193002200410c823803a0058003096012022120418080c0680202441088000,
    0xc9,
    0x4900908124104208a0090d82420482090012006880f08082c1050209041008202c03408219300220041808011202212053009601220204041088000,
    0x490092012102480084410a02412434090412002402420490486010c40482084490c824004820304a00905815802910105820a041208201043408100243202a0c0080112022018488081014c0258041088000,
    0x92012402420490410822802436090812082400480490410c021104204868120824004804240908124004324310120821124320900120940020b0484092083010102500410d02410480090010882110800680486080501080484092010912808090c12102410480090490c105904208a04810805121800984800124128005004111824204820900120121820b00844108005100a4400480090c024206600c82020b0414082410402082e004320a4011c00112022040403081b8026002801088000,
    0x24804904a0014040486090812082400482486482c821000a20141220c04121804840480014c04160828104820804114024864880801120221204c008061005202601088000,
    0x124024204900c2080812806090812082400480416032890c100a0910090818081002042c105020904100820864068801120221205808809000c220041088000,
    0x24804900908124004420204a01824204820900120905921820141220121010001e10105820a0412082010490c8011202212058088088013201841088000,
    0x124104420864a0080590422090012090c100a2100090812412800500410c805a04820900120005100a091001a090c02422202008602090194082410402080112022120450080f001a202001088000,
    0x109,
    0x12402420490410c02110420486812082400480910090812412802086402d82410422090012084014c02430090834081202032c10502090410082120580880d0028201c01088000,
    0x124104325004108121a0482090012010c024204904a0014040482084490c824004821004860121002100330105820a041208201058088419018001a01088000,
    0x920821100b2500486080510480090092080610420418490c805104800900908124128020164108121900a2090012090c024220424064110b0412022410402080f8016001801088000,
    0x4904a0082140482486482c82400480484006500cc041202248648208041083201601088000,
    0x124104200144028105a0482090012080c8011202208650209041008201401088000,
    0x112023010490ca041208201041088000,
    0x2022120410cb041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_8 :
    ∀ b c d : ℕ, 8 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*8+v*b+p*c+q*d)%56 = (1+8+b+c+d)%56 := by
  exact six_cert 56 8 [0x89,
    0x92092182420490480802110428090490d024104800904820104024828104808122104204868120824004824100820121024828101020822120320868120824004824100820821006024400830960200820100908124140808104060980304840904120024120804100108821045025800b0091010082016090812414080810481202412034090412002412082486480802110420418c02100410082016488012102482810102082c40482430812082400482410082080912432c80083090100422010402c94002802880482c82582420490502020418408090c12102410480090482010416400c80490c10610c004044020805904208805800905904b8480c90012102482810102092c02582580812082400482410082082c00582430490c94002802010402c90100422084482c825a24024800900a0002420490502020412c08090c121024104800904820104104304244a0010612430880402080590d08480480890592400480481018450400488c100121140108021e02020b04140824104020920104021ca036450010442c0050009001203218c02c804e8243241640a0842006020d202608260004205a0420910102024b041609011090259043209801100243041088000,
    0x490411090104088090410892190480090882090402080484092082c140808104861824204820900121104120804100808901164000844109004100825000a00105944020960920045140830810120960204820900121104120804101900921980004044808140100820841100105960020970901920024201225004200c0416082810482080414402480410080d105f14006000b001400240040008141043200a482c8238083213040b000990d024084080884125820b0400890110902c044b208641218260041088000,
    0x124120220865022024104224864120024320844104820104024824304008a04104460908120824004864104808904020804c0410822816402016802080412802416092080210032811012096020482090012190422082410490c901064020300108821028020100c20905826020960908124141801145020960105840904120024121844104820104020224040848940100b20844020a20120b2120412c822024204904b00160125804b0c121024104800905901104120804104a0092192180404480822010080610482e120104b44804900120110804840920160008a2811012092c20482090012190422082410082082c024300a45100805920220100c20905904220964900120109022105000121024824400228a0440482c808120824004825008820904020828801100a0c124320170900804224024800900825804220840110884204020800100964024204904a0014014088090510102410480090c82110412080410490012050082086402d00410082486482c020104b44004800100125804b0480814812c805904108005100a00b0424080196480484d00404894018082c10502090410082c805100920104021f20068d0018002406500090010602486438c1059098219402c01101020212601d412c105820a8000890110902c04506096410c8205601088000,
    0x4904808021808a2810c12082110480091082190422082410082012402022404410ca0430484090412002442086410882090402080484092080212c00580502082c204820900122104121844104820104021225000a00184104240104020004020420964110121024824b00960801940860908120824004820b05901104120804104860901000b06105100021100800104060825b24044804900120024801164048045140860908120824004884104a0110412080410014892184400610480900410086480890092002400210424034402442590090804cb40101225005820a04120820106100b20144024804100847007f00064180b0014002400400084c120b2440408083280d02092096082c102a0210400890110902830486080c12c8219041088000,
    0x920124024204904108122120024865021024104800900920901029020860910a0420482090012084842082580882090402080490416096002c080905021024104800900808901024344104820104004220840a00848026024164020a20104b04904b00160105880905021024104800904862104120224864820104128020164108228300824164020130104b048409204201004040b012092c20482090012012212806410882090402080404480822010802430482c804104220964900120022825900b20121024820240b08860404828108120824004825010820821a20824100820921900b24040a41804120b20108900920024021201a2096402c820180908124164004c04a0202414084090412002414408410480d10412080410c90112012402486496090590080010412d020104000804b20164104204884800424100a0430432012106b00d40d00602094014082410402086588402c80510092010402178080cd0018002c00490c90010002416429004580d024b04160902106d009c04209011090243040608148140259041088000,
    0x609,
    0x1609,
    0x920121024800844109900024324008120824004804840920821804220844800921a04820900120960024204904b00901104404c0410d02410480090490c021104222110821904220824100820121024820044300809120320b08120824004824040848940024384104861104120804104108840144025900b2082590080484092030410023081012182420482090012082192022c804420921b20844104820104020b2084110096402c820964021920024204901820808021225005901024104800901020122125804b05101904220824100820105905844804900120104b2010410898030402430410080504880484092030402122500590182420482090012091002202100510092c025844104820104020b4480490096402c820964020980104240804100864100a0430212012102480c104a00b20404860908120824004808104008a2011082086c82092c120824864808920024025900b20825900800100108820100c2190402824412180430090812412802c80190202430484090412002412032880091088442086410882090412582480090014812c80590412c80410582080010082110c820141220424100324304800300886801330105820a0412082010420088180f804406100b2014402480410082190e51400496082c120b2400400086580b00408486090110902210423c036804a004c01088000,
    0x124124304840920821830820850120921a04820900120a04024204905820821920080904108921904800905020204100004840920b04030825010120b20204820900120a04024424b00960a20100b2404490c904120b25908900920024020960108804000821900028820020c28000908124160825000a00b20304840904120024140824400148a20125804b0c820901120824164b2092002402600412d004100820844320820100a04184860424024204904a0018416408090c12102410480090502020414400880410c805925844104820905924004804c00180104b4010402000410400080402810614c010904860121160106021462020b0414082410402094010802130026084582032c805100920124324b04160d0018002416500090010002430400890110442c0444208350048004a01088000,
    0x4904880b04024420844801024104800900228a0402420490084cb0406082500c121024104800900228a0410432404002c029124364104b2090402088480c90112012400480432080400082014c100121024804244a0014012042c80812082400480114502092c02582880480a104124325904820104224024800900825804220844020004100a2080486010c02424c025804300c04160828104820804101225004110832000328066100b2012582480410080290833400482cb0012182400400090110902c0441140841024000a41088000,
    0x92012402c00086582090030482084412002402200114502080002420490480814816088090c12102410480090610092194080084410814012c80590482d104120804100920801821225010120901a04820900120a01820224041020805805224860b20905a20824100821920224024800901804000a20100910801824204904a00140160880905901024104800904880122125804b0480822012c82486482d104120804104900120104b008441080051008001041000201218048410c130096018082c10502090410082d0040489401080240641e012c105824865100920104020c6106090590182c00400890010002c0440688220108204601088000,
    0x2480484092082102442580490d82420482090012012401086400410c900304840904120024304220240228a0412c80484092091002042500480c92c204820900120901004321005020964024300a45100980320844104820104104220964900120100a40104020121024802104a00140160860908120824004804044808821940825900b20921820b8410c82110412080410890092002400014402900410080418090808083b84c025805820a041208201041b834010122500496082c105f00866100b2014402480410080c120b340040089011400240041108208022021041088000,
    0x92012402420490490c121024820840910a0012432c10812082400480490424210010430488480102410480090404810612c80590502012102482430880090010432c10812082412432084083096402c828101020940120b04904a0014030022406582102410480090480810612c80590502020412432416424210410c844104820104124004804028006300804884020121037006c00d22020960140824104020830004424b04160940108020a2090c82008402430510092010402416400890110042c0050009001000204201088000,
    0x809,
    0x4900920121024824860908124104204884068921b04840904120024024800844108228024360908120824004804840920021940004884108121a0482090012110012000484092084800442430410c90020482090490c82104502016084894002802416090812402606400880090012184090412002400422084402c94002800114482c90202420490c801100120004c0410d02410480090490c02110420500c108045120b0810420c121024804044808109128020b08120824004800a6424080582430c80022890584080084410802914402430882090402080484126024404708082c1050209041008210a01ec101906f0d004048921908020bc013001c88402c80510092010402c04407c50010442c0041088000,
    0x92012102482486090812408086400411090012c84090412002412432500410880010c804160228a04040804840920901021225006100964204820900120106000b2100090c864020b01145020021104200a45102104100a20964820104024804044808c20404825908120824004820864200b2006402486082c045140808100108821044084104028825920804100908400834806610104960a04120820104110801940328304860821901225004200841905300506100901120b2480410081c801e140041088000,
    0x490411082192c805904108921904800905820805920004840920c04080825900b20900204820900120921900b20840320980120b68100228a0402420490480814012c80590c12102410480090410c80590c80190490c90590c20114502002110420014402a104104b44104820104180110024b04160b0414082410402096012032430406082582432d0040489401080207000089011840241651009201040203a01088000,
    0x24825900b20a0040486090410882400482190582090002000484092096402c820860911824204820900120864120004004a00105824225820b04400c0416082810482080412182580430081410432056007034010122500400890110902c04482cb201440248041008000,
    0x24804900908124121800866022024304820844120024100b64005820900120b0490404d10c10430488c12102410480090402d10012000400482c1210248008a4110c04404824308120824004820164800b04060824164810121024884004040c0412006090812082400482016090cb04100024164108228164024300028805106004840c0017818018082c10502090410082406530096010c02486414002080310d00400890110802c04406c10598402c8041088000,
    0x24804900908124124304840920021104208a0090c86420482090012012102480088486010c180821904108824004826004060940020b24000920009101220864860864204820900120109128005004800100024204904c0010912802088480102410480090210012190800416098082104502c80002880502182810090817002d005706004860a0412082010404c82680d02086430081f80300106400890110122500420080d020b240841088000,
    0x2480490410812210c82486c121024104800900920821804220850120921a0482090012091002420490404814c104304884861024104800904a0014032002416480012101e041824306020b0414082410402081980d02050090c96010c02032000890110902c0440489401060241641088000,
    0x490432006402442084090d024104800905000109024221820304014c0416082810482080410d02026410c80c04c02580400890110902c044180b4010122500482c8000,
    0x10c9,
    0x4900908124124304840920021921804884108121a04820900120940020b04840920130021225004031824204820900120021104221006100900100a04305820121024804244a0082202602086812082400482486082c821120006104028244121804300908500825004704085820a041208201044008219013207601809011090258043008148016044041088000,
    0x920124124304840920821804220850120921a04820900120940120b04904a00140104404c0410d02410480090490c90590420014480010010d02006486012101b001a20662020b0414082410402098012432050000890110902c04530096010c0202a01088000,
    0x248014000a4010c0416082810482080410432600400890110902440408080294c0258041088000,
    0x4900920121024800884040806128020164108824004824160028805108004840921940021225000910805a04820900120905800a20140860801824204900848940100c0610402d02410480090482c005100a02104860c20024204904a00140100c2086402d02410482486482c005100a02106100801921804840a6014410210602406502090410082486400890110202c04410c01a0024002601088000,
    0x24804840920184004325010121824104220900120005100a21006020121024806104a0082182446090812082400480014402824412180430090812412802088010e024304840904120024000a20144810c0410032430090818081f80d030105820a041208201040089011090260044008188022002401088000,
    0x490092092182420490010c80802442084090d024104824164028244024204904a0014010432016c12102410482416402810214c02006486012101780042058080cb0414082410490c90110902c0440801801100202201088000,
    0x24820884a0014040482084490c82400480408486010c02420052408400cc0416082810482080410902c04420c80d1010060041088000,
    0x4900920121024800844108805928024308120824004804840920821804220840830921a0482090012080182420490010c940100b2084090d024104800904860840024204904a00821900b041841089219048009048108019218048407e00f410190442c10502090410082c0440cc014001c001e01088000,
    0x24820864a00821404824864028824004804300908010801940330105820901120820104500841900e005041088000,
    0x490490c12102482084402c94012432014482c824004804904a0080590428090490c90590480090486012110212032042202090112432410402080c0140201a01088000,
    0x124128020840830805020b409041200240242003280641109011043281048208041083201801088000,
    0x4904108122100a2486482d0241048009040640089011808248650209041008201601088000,
    0x8901109020865820a041208201041088000,
    0x10110442c04490cb041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_9 :
    ∀ b c d : ℕ, 9 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*9+v*b+p*c+q*d)%56 = (1+9+b+c+d)%56 := by
  exact six_cert 56 9 [0x89,
    0x124124304840920a04040820800920901004220841140121b04840904120024120804100920a0412020084410a02412434090412002412080410090812414082086480880010420486812082400482410082084802420490502082c184024310120901a0482090012090402082c804808021104208a0402d0041008001051000258242049050202041a000408411082c20482090012090402080486434010112020084410814010080010082c025830821200908124125804b0506096012046090812082400482410082090c024304244a00101120200844020004020b00960c21920224024800900124140825800b00809125804b0812082400482410082010912800486510090c100b04044020004104200968900920024028001a2084802422802100430c05f88082c10502090410082480410085980a601302800c00120328004800800104320164180840009820cc0340825010820580880810125820b0480884812c821904c008801418243041088000,
    0x2482088480820413002084090d02410480090882090402080484092090194082404091202410422486412002422082410082042002420490400ca0418400088486096020482090012110412080410190002110420016084894002602010482c025824204900228a0412c00581012182420482090012110412080410490c10112020500010882104402010482c02592042088c900121024805805020204100324b0096102410480090882090402080500090ca2004402430480900410082416012d120124004804060a00110804840244a0084010c230105820a0412082010510092010402034422c03e000330005800a0012002486402c84c1064010643408248220221040ac12c105820184808848160225904320a0c1218203041088000,
    0x2482404410ca0400422084090d02410480090c821104120804100920801008a28104860960304840904120024120224864820104104208a0402c18412800500082c8040242049008a082c14082580480c90c204820900121904120224100820021104220164a00140026004164020025824204904b0016014082409012182420482090012190422082410490c901028020160c2082104400416402002590802088c900121024824b00960a0404088090c121024104800904161104120804104860901100b28800108821020b2010012c902324044804900120024820240228a0404082c80c12092c104800904a01104120804105100921900b06104808840020b20104108920024022100420a00024425900908124064020205020204128060908120824004864108820904020820050900805925824800900105900800964808148110820b0410002012c805904800100100a0910090812412800500502020414406090812082400486410882090402082480090080583082004090c105900800964100020125804b0480010012c805904108005100a20b0016080016480c900909a00809128021006020b04140824104020b2014402480410087d801a24064180c0016002086480080590e40198088081010b1012a096082c107600044808848160220a40b208641018205401088000,
    0x2482580610090214082406c121024104800904030901124324100820940104208a04060029120b0880402000402420490610042010022810411082c204820900120b2012182404482010402800084410802914402416802080400082c00090812410120c14400ca04125804b0812082400482500c821104120804105100901029044304860905904220108900920024004504b20164024204904a00140008a28110120a2020482090012080632084410482010412400480018084c12432416488080412582080480810212c805904800821000a20140130848000d2190592012100990c220244a00c0416082810482080412042c80510092010402006500c80d1a003000490ca0012002000420c844006e04b041608841050000448088061140200a486096410c8205201088000,
    0x2480484092082122002400090ca04304840904120024024824040a4082180602810c120821104800900880184320844104820104024824060808901104328104b01024104800900180184320844104820104022004840920801820520040228a04304840904120024064006104808921920804100814021104204160420840004b20104110964024204901900109128005005021824204820900120901824464108820904020864804960920024004044808025900800104b20164104000802120005100a2430480086402420c221261a0080912802c105020904100821120180b2014402480410083c809820ce010c810160020164800800125820b04130002110820044808848100c2430406081402c8219041088000,
    0x920921824204904109900220024010120a0420482090012012400422084480010012432810812082400480484092013012020520410c12214084090412002400602024083190422082410082012102483080210080902032088502102410480090480832012802430882090402082084014890584402100012c964100804840920420100224084300901940840904120024020224040830921a20824100820021104224164202004004b25904021920024204904180b20101025010120a04204820900120029144020864961104120804110900901120b2480090002592c82010410802214002018410080504882190090812416400c804a00830404828108120824004828804880106320844104820104124344804900120400800964b20804000820844c00820084820144860864004c0484050404c864068030104a00a041208201042f805980442c8051009201040204042841219a003000402c92c12002000421c0360204221048088481218201841280138140259041088000,
    0x609,
    0x1609,
    0x92012102482486090812402434080410012410430084410896012006090812082400480810090812410442086480010010420486812082400480810083080002420490480814810442430410d824204820900120021104208a0402c10912802c804b2090402080490080890100442181012090c204820900120921820c2084402c940164064104b2090402080484092030410022408084892c025840904120024104324040a4080582432880c820964120804100108821004b4480490012010c82010002012102480c10488080112802c80c12092c104800901020106120220165100921905825904820104424064804108920024060104320804024410900908124060804244a00b20122024068120824125804b0410c10112020880090d90412c82410082192022402480090022830082190402090c08484080410012412802c801900102404860908120824004808105100821925804b0480812192c82410082092002400096481002110422190402000410400080016890c02420c021da03a807308082c10502090410082100411086d020321982100b2012582480410085c00a300166800c001600243048008001108210a0198023000c204801088000,
    0x2482486090812416082086880090010420486812082400482810102000582420490582030410102500496012c20482090012090104080016420012192c80590482d104120804104108025a24024800900805200820100908124160820044a0088412036090496082400482810480884000522880490c164120b44104820104324020844900120000a20144860804084804845804300837022030105820a04120820104a0084010032806418012c10582486510092010402106402ca0c121820044808a001200221041080118013201841088000,
    0x24804865820820024822105821100120080904108921904800900228a04100b2590090812412802c104810b20120360908120824125804b0480880592c80590090c105c20820b08820904020824800900005100a0018c02100410082430410088096010c020a22020b0414082410402080912802406496082c104200866100b20144024804100805901820044808802160028004800800101a204401088000,
    0x109,
    0x490090812402182120410cb0412006090410882412c80590402c045140820000908124120304044808b04128020b0812082412c80590402c12194080810082c02110422190510090c22082410082024402420982094130096018082c105020904125820b0480c80912802100410c81d041824306100b20144024804100848160220402800c001108280048008000,
    0x4900920121024824860908124026064008800900121860904b2082400480016084894010002810482c86402420490610090110102500582082c12c820900120b20064004864200a04120b21904108029144084104860805120804100908124120304044808800160860904b20824004800164c0084012432810482c864004220844812104320820144820104324004840d601a403304c02580582092c12082010400ca01968020244a0092192182030415004198402c8048089201040200840e800f8044221041088000,
    0x12402480484092092182420490090d02010400490010882114002440490c164204820900120121024820860108821045025900b2102410480090402c90002482120411002192182590480102410480090402c10912800500082ca04024204900980022320020864b20164204820900120805928005000a6010594080810090812410126400880090012c805908120824124320840a00830100004165020902164004840920901021225000a0096402c840904120024100b0c80090c344020b28100108821005228800028805004b44104820104024804044808140320225900b2102410480090402c84010c22486082ca04040800844108220000a2014012d104120804100908124125804b0480880012c805908120824004820160160848024304165020204144000844108005100a0096882090402082480090031406180c00178096082c14082410402090190b1014a0340821928021004250041006f0004480880594402480410082a803a003c01088000,
    0x809,
    0x2482486090812412c80590410012412c805904108a0002436090812082400482190090812412c805900a60021104204868120824004821904800100024225820b040e801b08082c105020904100824304060815004320381a00809128020044808848160220166100b201440248041008000,
    0x4900908124124304840920121a04020800920021104208a04060921b0484090412002402420490410c021104208a0090d824204820900120910024204904860821940000844108121a0482090012030422002400482c12400442800486012240482084490c824004844004800c20120b04840920404101064008800900304840904120024124300844108905900024300860005100a0810090812400584400480082240486090812082400480c10490c800120b20841140130000a2014486010c00520484200420803f807b10105820a0412082010430083800640486415802386802004480884016022064002c80d82042c8041088000,
    0x92092182420490090d020104004906020404004220844030921a04820900120b0406080484092082210430430010882102434090412002416082500082c90002483010010ca00121820184108921904800904a00140120004000908124180826004040940100c2400812082400482486010882110800886590090c100a20c05020121024830104a00140120020184321024104800905820921820b2c804108228026020140228a04121804300908124128020b04800100100c2190812082400482c10090c105864000844108005100a01145020204144000960908c00880108c0110081090c14082410402096010c0208641ec036805e000448088091280210041240059032003401088000,
    0x4904860c04004220850120921a0482090012080c12802416092082210432430432082102434090412002412802c10482c121014130022004860c0416082810482080414c02580490c813801900044808848160220244a00840100b200841088000,
    0x490410886418080487012182420482090012012402602190602082192806090812082400484400480090c021800144028244024241824304c0080218082c10502090410082054010c96010c0200448088481602203001808091280201641088000,
    0x12402420490490c121024801904110021900c2500c121024104800906100905a20024004028244024204900980022101025000911824204820900121900120b2400486080504880610090812400c828004a0013040486090812082412432084482c830160820144860184164004840304140026820430105820a0412082010404c92194c0258048088481060207800a800b8680202441088000,
    0xc9,
    0x124004520884a0014040486090812082400482416002880512184400480012100d100520084340c0416082810482080412432004480884810832580430080a8220204041088000,
    0x92012402420490090d020104004904110821900c00844108121a04820900120005100a09100908124128005004030821900b6090812082400480014402810232004400480090c024203a0070081081a02032c1050209041008200448088481602204c088096010c0202801088000,
    0x4900920921824204904110821901025004108121a0482090482c805140022100908124160000864a0012240482084490c824120b20144860884010804840660340818006030105820a0412082486480884812202040408800984c0258041088000,
    0x92092182420490410c021104220164a0090c204820900120084024204900c20006004220840830921a0482090012090210030484092018410432500402c821024340904120024121804304200121024806104a00140100b0418410892190480090042084012180430090812412800500410c805820c60904108824004821004810420221824300908180802105804064110b041408241040208101602209800fc0188022002401088000,
    0x92082212800500010882102434090412002412042430086012100292042006500cc0416082810482080413002200420c8099011000a41088000,
    0x490092012102482084404080582432500c12080510480090092002192802016410a02412432014412002412183010090812412802086402c02110420486402882400482100602090c0242037006a080c81018082c104808904100820560c00880101e002001088000,
    0x2482084002c80812802430402890590480090008400ca0190443010480892192082010403c0419300220041088000,
    0x124124304840920821100b2500090c805020b40904120024024820184108140000a2486082d024104800900908124128020164108005100a04168120824004824300908810901902f00044808821940824104020812801a001c01088000,
    0x4904a00821000a2014490c905a04820900120121001940320044808c041243281048208041083201a01088000,
    0x124104200144028121820b6090812082400482032004480884810432c1050209041008201801088000,
    0x44808848160224865820a041208201041088000,
    0x808848160220866020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x43280048008000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_10 :
    ∀ b c d : ℕ, 10 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*10+v*b+p*c+q*d)%56 = (1+10+b+c+d)%56 := by
  exact six_cert 56 10 [0x89,
    0x2482486090812414080810090812414082486410012102482404010882104502600490d82420482090012090402080490502082192020488410a02412434090412002412080410408012102482810102090c02182406410c960204820900120904020820840130b08100b2180084894003082416412c12414080810400802210582406410d024104800904820921920200984108805928005005100184120b2096411012102482810102096002c020890120901a04820900120904020824860130901100b20841100b0003082416412c902424064800908124140808104a0014014408090c121024104800904820104120344804900120106000c0490c184120b2096496012c104010904800100104202104b20164100a00b0592032418080484500420086100be01722020b0414082410402092010402158003084e820334006000b0010602486482c84300d020da042082901402408408092c10582404424096410c8260044008158418243041088000,
    0x920121940804840920801140820b04b00901921860908120824004824044820104104200164060940028004c05100220104b04840920860140808104a00140404828808120824004844104820104004c64808900920124324b0082d004104b0010480982008482080010096412000400402810c13002c900908048940108020ce0308c04160828104820804144024804100806100328064180d001800208650009059000209e020c88410202026496082c100224044240b0112c8219040a81801218203041088000,
    0x92182012432080090812412030404480820410008090410892190480090c82110412080410402c121024825800b00a04040820b10120821a04820900120901124324100820821028060840148a20120b6010412c804024204904010801925804b0590202412034090412002412804410482092192020880486002110422416420082590084480490012012c80484092032010602810102010912806090812082400486410882090402082016090e120324044804900120104b20104108228084825900b2012210402014c80012134010122500420084908082c10502090410082c80510092010402406406884080983400490cb00120b24004000834010824b04160825800224044240b0110290590432090c1018260041088000,
    0x490080890110432810102202410422486412002403086410882090402080484092004590020114502082240482c808120824004806104808921920804100108821044004164420084104b40104020964024204905900808008a28101020940304840904120024125804b08820904020824860808901020b44804900825904220104b2016402182018002880510400484092010912800500502020440482880812082400480610c821104120804108900920124324b00960101104b4010402096402c82080403082c100a0418480010012182c900908124128005000228a0402602880c12102410480090480d90422082410082092002400486082c88412582096480880412c820804c00821000a2014480010010902006592032402420132d004048940108030105820a04120820104180b2014402480410084c10af0034410c910102024165000900125820b04250102100224044110b01107308304b20864104e005001088000,
    0x92012410424400480010012438090c121024104800900920801014824080228a0440482c808120824004824040830921a20824100820821044024160328840104b25900b20804024204904a0013010040114502202414404090412002410600418410d104120804104900921920b04b0480882592c805904020424104000804028122320044004800100164804840e400a0b40101225006020b0414082410402083380442c805100920104024404080921901a3400482c92c105824004420826000224044240b0111402430406096410c8204e01088000,
    0x490490c12102482084c80110012002486502182420482090012030880990310d004180940160828104820804102601306100b2014402480410082190d0200a496090598002c00500090010002404424080992182030450080292c8219041088000,
    0x124024824860908124024306100908124120306104808148104304885021024104824864108084100b00984a01104120824164b20121024824400c20b2006402500480c92c204820900120884020224040130921a2082410482c96402c82084412c92002402430212080402442190090812402132c801900940028080905021024104800904420a20100b2404090d104120824164b2016422402480090098030081090402000410c804180908124164006104a0014010028090502102410480090496012c100b00984808921920824164b2112012402096410818030081090402000410c8041841001210508060213c0268340180825005020904100824404080901900c2c805100920124324b04160842820b34006000b0011082400400090c104420cc01180128140259041088000,
    0x609,
    0x1609,
    0x300910102020264014c0416082810482080410802806496082c10d020866100b2014402480410090592182404424088418002c0041109001000202641088000,
    0x124124304840920121860804840920b04124320800908124104300844108228320024864801024104800904b2012102482c10410d900024424010120921a0482090012096402c824400908124121844004800100101280904108921904800904b20164100000984a0090596010c020ae014c02708082c105020904100824b04160820800c2064090c81088402c805100920120b24044240b01110834006000b001400240041088000,
    0x490090cb04024204900860b04060820c04800821024340904120024008a2810102002602420490430090c104324000802024104224864120024008a28101020940020b0484092010196080404480882240482c808120824004801145020921804c0416010882104402190c82110412080411090192002424c02580430082e001330105820a0412082010404894010802018410c826003b08304860b20144024804100b0110042210408050018002c0041088000,
    0x92012412c024864100121024864008800900104330810120964204820900120940028028100130905864021900908124120304044808140104480904b21024104800904c0004512430098482c021104208804812104100a20964820104324004840a4130096010c0209a202092c140824104020b4010122500403092194182430406081d08402404482c92010402408442080f8044340041088000,
    0x2480490090812410c22024410c90c12c824004108921904800900848940028028104320121024804044808140160825900b20b20204820900120344108024865020864004220841100005100a8410412d104120804100908124125804b04808b0412c80590c12102410480090416002c024328104320a200042208448108054208209688209040208248009001a003304c02580496082c16082810482080410d02d004048940121820304154002900224046100905944024804100884103a003c01088000,
    0x92012402420490410822812c80590490e02430484090412002402482024024096402c82431012090012432090012094002802190482ca0402420490480814012c80590582202416404090412002410804190490c905940800844108005100a0910420c825b2084410482010402b005404b0416096018082c10502090410082092106090c12432500420081c000224044240b01120b2c8051009201040203a01088000,
    0x490490c121024825900b20121024825900b20822120020864a0182420482090490c82100c80416486010c140800144028830024225820b040d4018800425805820a0412082010486080c104320184048940100224044240b01101c04166100b201440248041008000,
    0x490092012102482486090812402432c000908124104208a05808520124380905821024104800900920021104204885000121c0482c10812082400480484092032810108400610080612002c108120824004808a0401090596400c804180805040804840920a01c2002088880090002442c108120824124320841140905804c24300028805040820c00908124105844004800100100c2086582102410480090490c021120b00985808130100a0810486010c144020960f601e403b007204086020960140824104020833805b04864030b40100224044200b0110470064082c80d88402c8041088000,
    0x809,
    0x124024824860908124104208a0404800612438090402d02410480090092082180422084003086412432016812082400482500482c124109004244a001401043048848010241048248641089059640009840282441218043050201210248028208c001090c18082406502090410082076090c817000c24044240b0110122500420080c820b240841088000,
    0x24800844108864100c04870121824204820900120121024806004040821900c04244a0082112432090012010592000400402824402421002830486090210d030105820a0412082010410c81480022404424084190180d0041809401080241641088000,
    0x12412430484092086412432080090812410c80190410c10912802016410892190480090482c00512000098420012102482190411002192800488402d82410422090012090592002014013002296400484430406081f80d02074080cb04140824104020921900224044030b0110602052005c34010122500482c8000,
    0x10c9,
    0x4900920822104320180910821020c24868120824120b20141220b04024204900110021900c2500402c821024340904120905900a2408582002602420490440010912800500402c106104224864120905900a04084860026120004840920130128020185000805820c60904108824120b20144200b0412002430590012102b80d02408440090190442c105020904124324044240960100c209000e00138015044041088000,
    0x2482486090812412802088010cc0402443080c12082110480090420010232002c10480090c02420d020344098180110030105820a04120820104240b0114c0258043009101020202801088000,
    0x490092092182420490010882102442016090c940304840904120024024204904a00140104320166022024104224864120024108001004420026121804840660010818020326006020b04140824104020b0110240440403096010c0202601088000,
    0x18090210032806411098016082404482080410202026420c8061005258041088000,
    0x490092012102480486c10012102486080490c820024204904108228100b0424490e024100a24164120024024800844108805928004870120805120b2090012012102482086010882102802020490c805120b20900120c20024204904a00821900b0488410a024124324164120024108000b44860121027804d0406412402208082404490c9041008207200b4010000c202201088000,
    0x920821000b04244a00921900a0416812082400480042006500c91010022404410ca041208201040400419013201841088000,
    0x124124304840920821100b25000830921c04824168120824004804904a00805904204184028921920b4090412002412180484408480c81380442404602092194082410402080e001a201e01088000,
    0x109,
    0x101900224044240b0112432c1050209041008260041088000,
    0x224044110b01104330105820a041208201041088000,
    0x4044240b01114024866020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x3001243240041088000,
    0x432c0041088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_11 :
    ∀ b c d : ℕ, 11 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*11+v*b+p*c+q*d)%56 = (1+11+b+c+d)%56 := by
  exact six_cert 56 11 [0x89,
    0x2482486090812414080810090812414082486810082002482810090c820004024000920901004220841140b0802433080c12102410480090482010402482810410c901004220844000121b0484090412002412080410404812102482810480c821900024040108821024340904120024120804105900805900404840920a0412c005800110328120320864161024104800904820104004220840a00a2004402c00082c025a00820100020121024828100980109128005005102024304840904120024120804104880805a2402480490c92c020b0096802080412020084410888410402590480080512182c901920c04024204905020204128005005100220404860908120824004824100821920224024800900121821a0416496012c100800104808021104000804b20164100a20b05920324180810100908a0084010ce0194031405f88082c10502090410082480410085882032142018084780982086402ca0012002000450083a82202008496082c120221204b208641300220041400150418243041088000,
    0x124024328100908124008a24861020820024820884808204004220840180121b04840904120024220824100820121024804c05020821920204880108821024340904120024220824100820320009004840920902140808100980901029025804108921904800908820904020800c04010910024204900228a04040820204a00830404828808120824004844104820104125804b0490d120124024164808a0008482010481082c12c80590486082000404400592012100912802100421804080c230105820a041208201051009201040203441c404c105f0098090c805960022104800800114024b0416080112022120580896410c820520c008801218203041088000,
    0x4900910121904000800908124120220865020021104200c0090c960204820900121904220824100820124120304044808204024425804108121a0482090012190422082410082011002420490481090194082086480814802606090410882400482c808820904020820084180030024204904880808140808104810801128024064960824004864108820904020804044808840020b20b04108920024024304b201640a0800144028244024268020244a0084010c220fc2020b04140824104020b20144024804100837001a20b8010c824000b20404420a00125820b0450080112022120411081402c82190506090c1300220041088000,
    0x4904808021808a28104b0082140482486812082400480418c821104120804100920b20101001145020204104424b00961024104800905101904220824100820b00105824164108025a2402480090100410080010402824402420490190091010102810102094040486090496082400480418c821104120804104200884120b20b0410892012c80590486080400082014122098002420490084894002802810102090214406090812082400482086c821104120804104960920120b2404012ca0c12c805904108804000820144100020109020065920900024204904a00130008a28101020a2040486090812082400480418c821104120804104900921920b04b04808a0012c80590481080400082080010082c005844005920324121804840265a00809128021004014c0416082810482080410442c8051009201040215e088092190052016680092c10582800480080012022120580884800700590432080c104c004e01088000,
    0x2480490090812410424400480010014080811012096020482090012012412c02404010c130140808110120821124320900120860100b6410882090402080484092090192182404410ca04100004c0c120821104800905900805b20844104820104020b0484092086016400c80022892c02582500c121024104800900808901024344104820104020b2084114096402c844804900120000a20100020121024804244a00140008a2810418202414404090412002412202016c82092c120824864808920024025900b2042410422800416080400084080410002010c82c900908124128005000b40045140808105101824204820900120821900b6410882090412582480090014812c80590212002110420014402082c10400080290086416480c90480030005f00c220244a0084018082c10502090410082164080cb20144024804100821909f0116096082c110830005800801120020004500836841824304b20864104a004c01088000,
    0x12402482486090812400580610411090110432810486182420482090012088402602500c821104120824164b20164024204901900184100225000a00a0440486090496082400482210080890102434410482090592c805904108920024026004110805121820100020864024204904a00184005330004810a0440482880812082400482210488210412584410482090592400480012c180084820840028805200820100020820004022005920121040806020fc1a00809128030105820a0412082010488081018402c805100920124324b0416080590680210680080112022800480080012182030412016410c8204a01088000,
    0x12402420490490c12102480486500012102480084410896012000400490ca0430484090412002402420490410c960120004000868121940860908120824004820160908124120200888860821821801145021824104220900120805864004244a0190412c82410082012412030404480814810432000502090c20482090012080592800501082190412c824100820029024204901900801128005004880901940860904960824004820164808840024364104b20904020820b0410892002400014402800630082190402000402420c221200234044868020244a00b04140824104020901907c00dc2100b2012582480410082d000b2088042080112022008580090c12002000450081202c8219041088000,
    0x92012402420490090e020024204904b00821320044004800921c048281081208240048048406c00d00099030000a4880c0412802810482080414032046034092c10582486510092010402016420c88412022120486080c1600280048008001140259041088000,
    0x609,
    0x1609,
    0x2480484092092182420490090e02002420490182092192c020800920021104208a0c10880c12438090480096410480090090812410430084410822810c00486480182412c82090012020402420490411082190c000844800100024360904b2082400480810450010902420490182090c220024000800821404824864b20824004808104060940020b0484092013022002400486012200422084090c964104800901020940164004160810121024824044040328105800b0410c940164025904120024004220841140105921826004200a2010c82014482010402482406080890110102500590082190582590412002402430804010882110802880110090210c820144820104001304840920101914004044808b2006408090c12096410480090102092193000416410822004438410432080512080411090192002420490496012c12802c804808808404820864b20824004820b0090c84014400084410822842082190402890402082430890092002400c021c6038006e00d700086020b0412582410402084010ca0178010c856009b0112210090c120224804100838820420ae00f00100a00300041088000,
    0x490490c12102482086010882104502024090c96412004090412002414080484092090c104320240108821120025900b21024104800905020204128024160920901060800d04110940105825900b2102410480090490c980104224164200029144024304028025a2082410082012416082404084894002802c804b20164204820900120a0404080084482c029144021900028805004b44104820104024204904a00901925804b0480880612c805908120824004828101020921920b20080108821000a2014012d10412080410490012012180484580430084680052026481092c1058281048208041280210041fc121906f08304860801120220165100920104020ac00f00141044203e01088000,
    0x920121960804840920901160825000a0096402c82086416102410480090090ca04020b20844320a20000a20141220025921844104820104024804044808140264025900b22024304840904120024008a2486082c02110420880002880504880096c821104120804100908124125804b04808b2012c805904c00821a0482090012082c140804165100864104200144028244004b6410882090402082480090130096010c020de096082c18082c105020904100820244a0082194182430406080112022120402cb2014402480410082a803a003c01088000,
    0x2480490411082192c805904109900024324008120824004825000a0090582420490480814012c80590590032040486090812082400482100490c90580422084002880504883000012e10432084410482010402404c024b04160802101330105820a04120820105a008091243210040e000112022120580880598402c8051009201040203a01088000,
    0x4904b2012190402c10090812412c80590c800821920004004a00805904220900120864020b01145020800100a2100090812412c805904800b04128005004c00805a04820900120864020b2000502090c100a09100a60029024225820b053009601204208c202090194082410402090c104320244a00801120221205808819000b20380420b201440248041008000,
    0x92012402420490410822802444c10090c304404860908120824004804900114822004304c0582110012002084490c82400480430482c83012042014102012102483080011080810432c104800130304820844120024164024160860005100a20c0400c121024800b0c80082212002086182202430484090412002404502416d020800100a24300860801805204840cc019000294c025804300c04160828104820804105804865a0080112022100420c82280310016406c08418402c8041088000,
    0x12402480484092092182420490010882114000018084c921900b2190812082400480484092084810442020098010912802016480092190480090082cb20106020140228a04024204906100022130020864a00b0412002190410882400480416190090c100a21005020800024204904c00109128005004800b04100b21908120824004804160980005100a2000502090c021800a4090812412800500480082c00582086402c864204820900120105904220004028045140808105100220004b2430090820403f807c000843409601203243050209041008208641bc001120220244a00840105c0090002c8190108203401088000,
    0x4900920121024830800110109128005004320b04120020844120024120b0014402890c021820c05020121017802d00504810a0c121825805820a0412082010490c8011202212058088091280210040640059060221041088000,
    0x920124024204904110821829821904108805928024308120824004800144800100024202a0050034090c10182406411096014082410402080112022120580880c068020244a00840100b200841088000,
    0x809,
    0x12402420490090c810024204900910121904000800908124104300844108228100b04864a0182420482090012024402420490010c830100c2084402c940124324308120824004824080c2012102482088410c806004220840a00121b0484090412002402040610880090002480190010c80612802016410a024124340904120024121806104800b20024204900980a0012800500402c02110420486812082400484400480090c021801300908060838020420d8080c83308082c10502090410082120418082c0049007200a000b0680202441088000,
    0xc9,
    0x920921824204906020921a0402080092012202432080402c121024820860108821100b2500090c184121820144120024160804840920c0410600084410814018402486c120805104800905820304024204904110821928020164108808024360904028824004824300860840024230020084130101904700820180b0412022410402096010c02066009000a0220204041088000,
    0x92202012434080410012402440486410018402420490411094002800610410803002432014482c824004820064860884024204904a00806000b0610010882140482486482c8240048210058208841218048400a48108019060207400d040412022486482080414c0258048808101024002601088000,
    0x490090812412802086402c021104200144028105a0482090012084011402430090818081102032200411080112022086502090410082040530096010c0202401088000,
    0x2100328064c0080112023010490ca0412082010404c84194c0258041088000,
    0x124124304840920821100b2500002880510100416486102410480090092080610420500002880512430416c121024104800900908124128020164108005100a0486082d82420482090012090c0242204240640dc00112022040410cb04140824104020815801e002001088000,
    0x64880801120221204c009219608281048208041083202641088000,
    0x12410420014402824402430416602182420482090012080c80112022120580882193002c1050209041008201c01088000,
    0x124000a24864880820001120221205808806824330105820a041208201041088000,
    0x124100a20200908124100a04864100020024220221204110809004320182020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x1108219200200041088000,
    0x4001243280048008000,
    0x43300041088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_12 :
    ∀ b c d : ℕ, 12 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*12+v*b+p*c+q*d)%56 = (1+12+b+c+d)%56 := by
  exact six_cert 56 12 [0x89,
    0x2482486090812414080810090812414082486c10012102482810090d020104004840920a0404082486010090002420490480802110420488488011012438090c12102410480090482010402482810410c901004220841140800124325808120824004824100820802024204905020901904304c0480802110428090490d024104800904820104106000c04880121024828101020860100325000a00a2040486090812082400482410082092c025824868900920120b2096010882120082010002096402c820148100b24064824000908124140808100848940028028801102024304840904120024120804110901920125824800900905904b24040108821100820884b20164100a20805920900180810100908124140804c04a0014014400880481202430484090412002412080410c901120124024864960905904b04044808021100800104b20164104004885920324121804304240121140108021bc036806a80cf01902020b0414082410402092010402172026085400d0212a090c90598002c005000900100024b04160901109025904320980110020e401380148418243041088000,
    0x490090ca04024204900228921840804840920901940824040a4012210422000090d824204820900121104120804100880121024820c05020204122004084a00140404828808120824004844104820104124304044808105a2402480090082c120425904020004100a09104240b24024201225004200830005b000a4308c0416082810482080414402480410080d10d02092010c884120b24404080b0012582400400090110902c044b20864102806004400a0c1218203041088000,
    0x124130024865020121024860808100921804064000908124120220865020021104205804060921b04840904120024100b44104820104024820b00160a0410002430480814816406090410882400482016882090402080500424090594402096092032010022810481092c025804244a0182420482090012080592022410082082c104224162120825b24025904900120000a20100020121024820c0400ca04040825000a0084c120328808120824004820168820904124324050900905a2402480090096402c82088002880400082600400cb24024204904a00130140808105100220101a0610c12102410480090402d104120804104900921920b04b0412c14812c80590410800510080010410012216480c90480010010c80484d00404894010802172030885900602c10502090410082406510092010402142006892191082416422c12c10582c00400890010002c0441b416410c82098106090c1018204e01088000,
    0x12402440486810082002420490c101020124328100c20121024825804808821940806100108821100c2486812082400488410c821104120804100908124020404064160a0410432404590090c304840904120024420825008820904020804165100424104b0484092080110c02020502092c02582500403182420482090012090102434410482010410422100212082582c844804900120100a40104020121024804244a00140140806104008a20100c6090812082400488410c82092c120824864808920024020960b2082112040014402882c100800108100b2406482190090804cb4010122500418084c009104085820a04120820106100b20144024804100821907e0210482c82c10670106400890114002400400082482c82190486080c1026060041088000,
    0x124024860800c2092180402810090812412042406416010112020810590202412184090412002412808410c821104120824164b20164104b04840920830030825000a00a04040824070120a2020482090012088442082404490c904120b25908900920024020b00028805000c28008020804020c2c900908124021225000a0083014080810080ca20304840904120024125804b0c820901120824164b20920104b20840810005100a2800c021004100804185920820024204904a0018410c20114502020414402406c12102410480090442210412584410482090592400480412c02110420014402800610584010402010616480c90486012105480602d004048940108021442020b0414082410402091018402c805100920124324b04160905901a2116000890110042c0050009001044259043208350048004a01088000,
    0x920124004220844800c20008a28104882024304840904120024024204904160101120200860228a0410002430c120821104800904a00140420864104b2090402082880412c12412800500400883000602810480ca20304840904120024125804b0480812192c824100820920104b2084481080510582018500180410c820105920820024206a00264308b40101225004200c0416082810482080410d020b82100b20125824804100884120b208c0008901109024086000b00121824004b208641005204801088000,
    0x92012412430484092082102c020308800900124328110121824204820900120124004220848800900020004865020910304840904120024024204904a0014010980990600090194088090510102410480090480814812c82486482d104120804104900120100a00b0411006510c801905001004164804840c4030882f80982d00404894018082c105020904100820a4011012c10582486510092010402416400890110902c04406890c10182c00500096410c8204601088000,
    0x490410c02110422400080080912432810c121024104800904b2012102480408080cb20110804044808821940860908120824004824860b20821020b8410c82110412082096402882242402190090830884c101324404080b40101225005820a0412082010496082c103d00866100b2014402480482c90110902830486080c102200344110b0012c8240041088000,
    0x2482486090812402430210090812411082486500012102482084042084842003080490c90040482810812082400480490442082104503080880090002008090502102410480090090812410430084410812212000400490e02414084090412002412200484092090c104324000800821000c2120490ca04204820900120b2006402500482c124110802100808901064025000a0202414084090412002400422084014890584402600486110412080410432006402420490442090196400404480814010430488502102410480090490c021104224164c0210432084410482010410c88480c900121024824b00960320128004044808021c04828108120824004804865100021120b060108219042208241008208643240448049001201101020216c02c805680042d00602094014082410402085000920106090c83908402c8051009201040243040609021058007a00845001800259041088000,
    0x609,
    0x1609,
    0x9201210248248609081240243a080090812410430084410812212c80590490c90030484090412002404080484092090102122500590096402c82021012082c204820900120021104221005100864100a09102120825921844104820104024804044808b20064025900b2082182446090812082400482486082c82104402190402824408482096c821104120804100908124125804b0480814812c805904c0202430484090412002402432880010882110c820144810424104b64108820904020824800900300842808200fc096082c10d030105820a04120820104200821906f0830486090110902210482cb2014402480410082a803a003c01088000,
    0x920b04204024860b2080602420490480814012c80590403018010432016c12102410480090490c90590420014402810214c01090412e10432084410482010416010c024b0416090210d02070080cb0414082410402094012432430400890110902c04442090598402c8051009201040203a01088000,
    0x12412c80590090812412c805904800100128005004c00b20304820844120024020b2810400080510802050400ca20104b25820b0430081900d02026400cc0416082810482080410432500400890110902c04420c884120b20382100b201440248041008000,
    0x12402482040490cb0402420490091012196082080090812402602020582030402442084402c900121840904120024120b0014402820402420490500c02d104304c0c80002112000418490d02410480090482c005100a0810400c121024820b00160b04120004004040805964060904108824004824160028805120424300860029144020960c2130096010c020b8015810190442c10502090410082486400890110802c04411001881082416406c10218402c8041088000,
    0x2480490090812404022120410cb04060825004108900124340904120024000a20144180a0404080484092082c005825005820900020020205900864104220900120130100a21005020800121804305100825824804244a0082c12002086002cb20404821908120824004800144028045140808100148a20121820960908124128005004800b0410582c80091202410c840904120024000a20144000a04040828800980424104b243009081d003900d025804300801901330104860a04120820104008901101225004200841905f0210482c8248032003401088000,
    0x920124124304840920980030020860980940100b20850120921a0482090482c805021820c0400ca04024204904a0014010584400480080590c88090c12102410482416402824410c204c0502020414401090412c12102300d0208600a0960120324306020b0414082410490c90110902c0440489401080206004209059060203201088000,
    0x920821930020840910864121824864a0182420482090012110012000d0200a4010a0c121825804110c0416082810482080410902c044060002901225004180884120b240841088000,
    0x2480490010882110c83080402c12196082500c121024104800900908124104300844108122100b0424490e02430484090412002410030484068106090c10182406530096018082c10502090410082c04409800b80602d0040489401108241641088000,
    0x2482486090812410c80486810082002420490432082110103080500012192802c10c12080510480090090812410430084410812202122500490c90c304820144120024030804840920864104304244a0082110104c10490d824100a20900120b2012000400090886080c104a0006500c82204c02580582090112082010418081b00270106405834010122500482c8000,
    0x10c9,
    0x809,
    0x24804904048921900b04840920821045020160c20940124320150120905a0482090012012400422084402c94002800486402a024120b40904120024024204904a00821900b06104108005100a2486482d0241048009059003201218048408800689019060207e00089011808248650209041008206400901101020202601088000,
    0x24820864a00821024404184028921820b60908120824004804300908124128030800108821020c2014090c105b04840904120024108024300908180801940320344110901109020865820a041208201043008419022002401088000,
    0x920921824204904a0080590420488402824412432416c12102410480090486012110212032040000890110902c04490cb0414082410402096010c0202201088000,
    0x32600400890110902440410cc041608281048208041083258041088000,
    0x124100b04864028820024204904108005100a04186100921920b8090c12102410480090406400890110442c04407012198082c1050209041008201e01088000,
    0x24800144028921980804240908008901109026004400821900e10105820a041208201041088000,
    0x4904028808024204904029020124300804a0090590110902c0440501801243201a2020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x4904a00921920b0484c0050009219000200e01088000,
    0x1108219400240041088000,
    0x50012432c0041088000,
    0x43340041088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_13 :
    ∀ b c d : ℕ, 13 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*13+v*b+p*c+q*d)%56 = (1+13+b+c+d)%56 := by
  exact six_cert 56 13 [0x89,
    0x490490c12102482810102012102482810490c84802420490502012193004080410012414082600490c82000402400092090100422084114080c110004864b00910304840904120024120804100920a0410432404010882112c00580090e02416404090412002412080410088012102482810486096002c020004808b2010428090490d02410480090482010410c010904a0010582420490502082c120320860860b20120200844108121a04820900120904020804244a00140144000960908124140820c00180910100225000a00a2040486090496082400482410082092188482404082c82112400480442082c12c80590402000416480c900830121024828101020860021225000a00a2004402406410d024104824b0482010402431090c900901124004805000884010825900b2080412182c901920106204020800920a04040820064a00140144008804182024304840904120024120824b00960921a2402480090002110422210042096402c820104160b24064804184100020120004905020204128005005100220104420050120901a04820900120904020864804960920024000964808021104202104b20164100800105920324104024304800100024228021004454088810c020c03fc00218082c105020904100824804100877810821ba010c80590c801640880810125820b0480080012c821904110880109100de01300140418243041088000,
    0x24804865020121024804885020204204020800920045140824864100020024204900980901040825804108228101204870120b2020482090012110412080410090812402c02810102082192182404190018410420486812082400484410482010408482030482c025824204900228a04040820200110109125804b10120a20204820900121104120804102120821120b0096c901120124004800028805200820105920121024821805020204128020c00110a2003088090410d024104824b0882090402081090480890592400480114096402c82088402900410082c901921820180820800244a00840109d0050425c048006030105820a041208201051009201040221041f8121900b204041a012c105820044808a0012002590432082483002200409c20c1218203041088000,
    0x12402440486502020410400490c101020104000800c21100120004900810101940820b05900901029024310120821124320900120940220824100820a20044000964b20121024820044300a04120406104a0092c025880905101024104800904808921920804104108840004b25908900920024020140030a0002442c90090812410c02004502020412800500480c029125804b0812082400486410480890402080416410802592c824800900005100a24304c0100416480c90090812412800500502020414400880411130012036090812082400486410882090412582480090002592c805904108005100a0018c02100416480c9041000201808219048000a080912802100418085400c221402020b04140824104020b20144024804100821901a2016496082c108900044808802160028004b20864106a00940c0090c1018204c01088000,
    0x24860800c2082014080810c800121009906020244a0084010c22008409440416082810482080412202c805100920124324b0402c80d11402004480884812043000580096412002000486080c1300220041088000,
    0x92012402420490c101020104000805020204024204904108960120004005020121900c0441012182420482090012012402022404010c04514082430590082140482486812082400482501082190412c82410082012102480ca0590090190002810410c901021225004161024104800900148a20121825904820104004b2c000028805048804840920801128005004810a04104420185102024304824b0412002412028410490c96412080410410892002402014416002c0a402800400cb24064820100908124128005001908045140808105100220404820868120824125804b0480812192c824100820920024000144028244104420b0016084816480c90402090c10400ae01581a0080912802100481085208082c1050209041008212c2100b20125824804100805908100044808848160220ce2800c0012c8219048008001046004801088000,
    0x4900920821320044004800100140808104422024304840904120024024821805900808060a2000480820412808090416102410480090014896402c82416882090402080014402824413000484096004c84c10c220244a00840122030105820a041208201040f412c10582486510092010402004480884811402008408c20c121825904320a001200200041088000,
    0x92012102480486500012102480084410910012002210003092184088090402d024104825900908124120304044808b20104320b0502080012802016410882412c805900860105944064108820904020821000908124125804b0480c80012800404480820440482016812082412c80590410810588486410882090402082430411192022402480090026083480c220ca088080212802100602090194082410496082c105600864420b201440248041008481602207c081090c101820440b208641600280048008000,
    0x92012416102486042012102482084442008432004400480010014088090c120964104800900920021104264000910900100c24865022024304825904120024024204905900901810820884808806008a2811012182412c82090490c82104402416212210432082014482010416002190c900121024824b0096008412802000480882194088090c120964104800904160821120b10910821904100a2410082090c10c84480490012003d02202040401483a820420244a00c04160824b04820804106700b0090c88418402c80480892010402830486080c1140207a008416410c8300041088000,
    0x2480484092092182420490090c30802420490182892192c00484092012202430580810082002482084018016110126400090c900020025900b2102410480090092082180422084880090002000486018096402c84090412002402120484092010112022c80190080812800500416096402c84090412002402c20416510042412182014012d10412080410090812412032c804808109128020861a2080012c805908120824004800a45100220084800144028025a2082410082000602420490496012c128004044808800104320204b2016420482090012082c104221002120005100a0096882090402082430890092002400c2213e027004c0093011a0340809125820b05020904100820fe010c83781082004480880594402480410080210560078050081002c8219041088000,
    0x2480490090812412430484092082100602024022c86002432590480202414084090412002402482086010882132004400480096402c880905021024104800904a00905824824040a40b20064025000a0096402c880905021024104800900c0090594401090402890c004b64108820904020804900808901064025000a0082192c805910120a04204820900120029120b08802120805048800964861104120804100908124120304044808822000c00864b2016440482810812082412432084482c840084820144810025b2084410482010432400484120023804580132008434092c105830104a00a041208201041f4121906d02104808848100b2c805100920104020a800e800f8044259041088000,
    0x609,
    0x1609,
    0x92096412438080090812412c80486c101020104004904b20164104000804300809024204904b20164005a00844109100120004864a00b20204820900120864100a0910090812412c80590404013000422400402c94012432430812082400482190402883008480484092096402c84400480010012802016410a02412434090412002410c82014481042410032100090812412c80590480082192802c80402c02110420486812082400482190402890c084821005100025824225820b04340802107a00e8080c83608082c105020904100824304808848110820b4011c005903200380810b201440248041008000,
    0x920921824204905820921c04004840920b04104320204030821000b4400480090c164040904120905900a0810400c12102482c104110021900c24000910b2010428090490d02410482416402890c02181090400002902420490582082c220024000800b20101004184108121a0482090482c80504082408486010c14400096090812416084400480082c16400016680010640482084490c824120b2014102013008482880486002580440484580430083a020420de000ca01904430105820a04120824864808840160222104174041900b209000c800d88402c8041088000,
    0x92012196080484092034412430c10090812410182c10490c82000400484092086016082080010022c100b0484092013010430c100108821100b2500090c90010c840904120024006028101020121024800885820304026000844108140120024864321024104800900228a0410601090090812400582c10010c94002802400590082140482486812082400480114502090c084821064000121024804244a0014012002c80402c848005380904108921904800900228a04026010905100220004b0430090812412802c104800b2010432016091084840482190410882400482100502080014400880098002582982430090834096010c0212e0248101908b0106202090c140824104020809128021004420838805e001641240021032003401088000,
    0x24804904c00021960804c04a0082132002190490d82420482090012010c008a28102120121024800b0411094002800016091090010428090490d024104800900a60902140824300860029024204904a00140160820b04800100008b21910120821124320900120840008a28102120a2004400096486012102c000525804300801940320264860c04160828104820804160220244a008841083208a002c8180060203201088000,
    0x92012102482440810082016082016432012102482084404080612182016090c10602122500c12080510480090092002c12802018582080590c82c80480202412432014412002410c22100400ca04121806100908124128020b04030821900b21904800100104204864028824004821004810045140808105100025824202820b2081096012032430411082888082c104808904100820861a00809128021004180805902e003001088000,
    0x124024804840922020304024864100b04024204904108030101021904860121821225010120805120b2090012012400422084114086416080c10490c14040482014482c8240048048407a00ec20c12182580430081a00133010480892192082010409800b806022104a00840100b200841088000,
    0x92082110c80190402c168024325000028805020b40904120024024800844108a00100b20204a0092192182014082d02410480090090812410432190410880592802c10090c005100a0416812082400484400480106090c10182406530096010c02004480882194082410402081a8026002c04208091280201641088000,
    0x4900320921930004840920821100c0016802c80812802430402a024120b4090412002400c12042006500c811804425804808c041243281048208041015000a420c8841680202441088000,
    0xc9,
    0x2482084002c10912800014402880822182416c12102410480090008400ca0190602004480884814c024865820a0412082010404c0419220221041088000,
    0x24806104108140024420141220921820b80905821024104800900908124128020164108005100a2800090c105c0482c108120824004824300908180901901a200448088481602208660209601408241040208101022002401088000,
    0x809,
    0x490402c121900a4080410012410420014402824410d00486082c0844048609081208240048203200448088481602203c010c81018082c1050209041008202001088000,
    0x24804884028808020c2080092090c100a2080083080812802416004480884810442040405c121900f10105820a041208201041088000,
    0x124100a20200908124100a2486404012102482014c100921904000800908124100a243041000201280041609088088101602204400740219016001c2020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x12412800486402090c1040600280048008001098201001088000,
    0x100058009219200200041088000,
    0x1108219600280048008000,
    0x1240028243300041088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_14 :
    ∀ b c d : ℕ, 14 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*14+v*b+p*c+q*d)%56 = (1+14+b+c+d)%56 := by
  exact six_cert 56 14 [0x89,
    0x920921824204905020980024204905020921909004840920a0404082486810082002420490502012210402486480010010900484092090100422084114096002c02024490cb2040486090812082400482410082012414082404010882102442024990012186408090c121024104800904820104024204905020204300204084110109125804b05102024304840904120024120804104108228120b2096416112012400480402800616480c90402012102482810488011010c000884a00140144024b00961824204820900120904020800844108905904b4480490096402c820140860b24064820104c00121024828101020830006025000a00a2012032086091092c204820900120904124324050900905904b2480090096402c820140160b24064820100020848024204905020204021225000a00a2004400610010e024304840904120024120804110900901120b24800900a0012c80590402800616480c904020004404060800908124140808104a0014014400880580018412032086c121024104800904820104124344804900825904202104b20164100a00185920324100800104861020104004845004200884010401fe00a087c006021de2020b04140824104020920104021bc0330121920b2440408092c10582404401096410c824004000856808d00d801280138418243041088000,
    0x490090ca04024204900910a0404086080090812410022810488010212800500480ca20125804b0c12102410480090480890402082085090082592c824800900805140024305920324200820100908048940108020980180823000421304308c0416082810482080414402480410082190202416496082c10022404424090212c8219050009001000204c0014a0c1218203041088000,
    0x2482120490ca0402420490c10012210402486c80110012000484092082c03082404102090c024420841140800124320168120824004825008820904120b2590412c12406400610502080000432180403090102122500402c821104800904861104120824164b20825828320884028840024204904a00184140808105100220100c24064180821900b40904120024125844104820905924020964108005100a0910411026016480c90416010610080010410012134010602500420084000982408430883b88082406502090410082c805100920124324b0482c831000224044240b01104805904320b0010442400400090c1018204a01088000,
    0x124024404860228a04024204910101820024320800102100024204901900022920328104000101120204244a02024105820844120024420824304b20904020820960028805108020060908124128005000228a0404082880480c80d00438090c12102410480090480812192c824100820920024020144810205940000b4592032402446010432080402420132d004048940108020d0030883000d030105820a04120820106100b201258248041009059002240442408419004208c0b2086418002c0048609001000204801088000,
    0x2480490408202012434080410012102480c80080c02210102810480810912802210402c82c10422090012096402c824168820904104b2014411080d130004840880260b4010122500420081e80d02440480cb0414082410402092c105824865100920120b24044240b01101a2408408c16410c824304060b001400240041088000,
    0x12402482486090812410906080090c82000402810090812410426400880090010602810490c848000b8090590102410480090092090196402404010c045140820b00160940104204868120824004804305102104320844104820104100304840920b20064020884808821940808104a0082c40482084490c82400482880082e1043208441048201040260060009081b4009906a000a4048940108020c4000cc04160828104820804105300866100b20144024804100b0110832076008800d12c82190411080998002c0041088000,
    0x124024804840920821045022100910900020024861020805820c2590812082400480490410c02112000400c10804514082486402c10612c84090412002412802416092090100442c80410c82c005828100108821020c2486812082400482120482ca2042082014412c90402080490ca00109125804b0400010112020810402c10612c840904120921904224164162104100a2096482010432404480490012016480484092010912802210400092c02582810480880594402590812082400480084482c22842082014412c90402084480490012000c82c90192012104a809304404080b40101225004200901904424b0502090410082108090c83988402404482c920104020b8001090c10182590432081f8021140041088000,
    0x12402420490090d200024204900108821320044004800100024328104b2016430484090412002402420490590090110442830410c940028028104b2016410422486412002414402600002880542082096882090402080484092090182022404084894002802020502096402c820b04108824004804160c00005100a2408412d104120804104030121024802104a0092c025804044808821940825900b20a2020482090490c821108020b0402a104104b44104820104224024800900b2402420202108004c84000042d004048940125820b05820a0412082010410c8380002240461009059440248041009021057007a0b208641020003441088000,
    0x2480490490c12102480488090e020304004840920901064020880848940028025900b20a0440482084490c82400482416002880502042430412c864220824100820124020224040110940100c20404b2016414088090416082110480090482c005100a2100110c82590c844104820104024204904a00901925804b0480814812c805905022024144040904120921920b0014402802c109020964321104120804104900120164804840f0030883a80d0240841bc12c105825006020b04140824104020921900224044240b01120b24305100920104020ac00f016410c8203e01088000,
    0x490090830880f00052026496082c100328064110940160828104820804100224044240a0c121824166100b2014402480410081412c8219041088000,
    0x2480490408092192c804840920122024325900b2012102482030500096410400080404812102482088410c96402c824000800805864024870120a0420482090482c805048821900908124105844004b2016416400488410814010902486502102410482416402810210c80190510082582c00d024b04160829804d0406411434018082500502090412432404424090c10182064082c80e88402c8051009201040259041088000,
    0x609,
    0x1609,
    0x2480486003412102480c104060921a0402080090812406082180090c820004001160908124060804884100921800b2030084c121024820860108821101000164c0010912432c804800864100a2090012020402420490098000680422084091010912800486480090c10c8201441200240408001a090812410582600410c94016402400410880810c22486432080510480090102090c02182100510082582480c104a00b20120020b00160201004220850120921900a2090012020402602880400014c104b2088090812412802c804800100000b0116416002c00422084090c805104800901020a2010002006098082580442430090830080290042132000c8099092011402044041218240448208041080200a41c002f0083241641241021032003401088000,
    0x12402430c10090812416080c10490d020104004840920821804220840c0080582122500490c86440482400482c824004828100908124160826004030821100b25000a0012190c824004028905904800905020204024204905820821900c04c0410814016404400490e024100a24164120024140808104180121024820b0016094002802016091090002002190490c805120b20900120a04040824300860a20104b04904a0014016402086480010010900084410a024124324164120024140804c0510022010002096486012116010c024084208101902820f6106090c18082404490c9041008250042008350058008a082c8180060203201088000,
    0x12412802c104160b20064044004800821000a2014082d024104800904810a04040828800c2082582424c02580430080194032830486080c10022404410ca041208201040489401080210641809059004203001088000,
    0x124024820240030921900b20800908124104420864a0080590420190590000512438090482d024104800904860184140804840620010960120324304060815000224046020921940824104020b4010602500420080b820b240841088000,
    0x490091012190c82c10090801490212182580430080b00022404424082196082810482080410052d0040489401080241641088000,
    0x4904108064100b04884a0010612430910486090596404090412002402482190410880592802c100830805106000c0482c90c20482090012012110c101824065300960104424044240b0112432c1050209041008204a005434010122500482c8000,
    0x10c9,
    0x24824860908124104220164a00122100a00c0490c304120b80904861024104800900920806104205000c2080504880486418090596406090812082400480484408480c81900602404424096010c024866020b041408241040208118013044041088000,
    0x124128020840028805020c00b4090c10586082c80c12102410480090090818080d100224044110b0114c020864300c041608281048208041020202401088000,
    0x2482016090c805304004840920805800a24868100820024204904108005100a04884180030124324165822024164040904120024101900224044240b0110270040090c96018082c1050209041008202201088000,
    0x2480014490c244024200224044240b0110100034410c910102025805820a041208201041088000,
    0x4904028122104024864a00140120b04844044240b01104424404080921901a201e20209601408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x2482430490c804120b04904a0010612432416410012130010442400490c8080098201201088000,
    0x12412800486082c80402428002c00410c9001000201001088000,
    0x140060009219400240041088000,
    0x11082198002c0041088000,
    0x1240028243340041088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_15 :
    ∀ b c d : ℕ, 15 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*15+v*b+p*c+q*d)%56 = (1+15+b+c+d)%56 := by
  exact six_cert 56 15 [0x89,
    0x2482810102012102482810090cc20084004840920a04040804868100820004024000920a0404082080090c90002002018408012102482810102010912800610510080600432020091092c025840904120024120804104108025a2402480090080510442c901920c04121804308020804024204905020204128005005100220100c2406410c808100b60904960824004824100820105904224804b20164100a00885920324180820b0091090c100800100908a0084010282102018083d820420e6034083482032c105020904100824804100821900b2040496082c120221204b20864130022005800a001200200041200130418243041088000,
    0x124024328100908124024428106100420024204900228a04124360808100820024801145020204124300808800900024204900228a0404082406010c86032800488480814008482084490c82400484410482090592c80590481080504888480592012100912802100415804c105000920340820000322105820a04120820105100920124324b0416080112022120580896410c8204a0c008801044201848008001218203041088000,
    0x4904240921940804840920c20008a2810102082000400484092090212032810410c901000c04884160821100b2500486102410480090c820964120804100028805048804840920c00120428101020800000c04044808140100b0418410892190480090c820964120804100028805104421010900b2402420490496012c140824064340821928004044808805944060904108824004820b04b20904020824304028840424064805920920024068020244a00840107b0008434083980c224064110b04140824104020b2012582480410080112022120580882d82c82190410001203002200403090c1200200041088000,
    0x24801166100921940808104100124008b2180480ca04040820184808122000b22102120821124320904b20164120b44104820104048820884c0212016480484092092c02580406502080012800404480800591082880c120821104825900b20905a2082410082090c13008480c900b24124004800265a0080912802100481082d00c22006488088416082810482092c10582486510092010402120580880d10832590432081f8023002648608061600280048008000,
    0x12402480484092080c12c02080090ca0404082210880090002482404590082190582810010882101082016090c940304825904120024020b2880c820805120804100920b20120220204300a0410582210410880592802486486096410480090510210432082014482010402420490488010212802406496012c104304044808220084860904b20824004804164c01904100a241008219202240248059203240218219009081e403b868020244a0084012202040480c83681082c104960904100820866100b2012022480410082b804000084b20864141824304110811000c220041088000,
    0x124024824860908124125804b00848940020224044000005901004184b20164104220900120905800a2014012d10412080410486192016482480090012432800424496012c000c28104808005805228804b20164204820900120905800a2014012d10412080410c90112012400480032012102e801320b4088080212802100400ca01904424b04160a0412082010490c80112022016510092010402106481096410c8203040f80108013201841088000,
    0x24804865000121024822100420101120220180228a04100b25900b20424104224864120024000a20141220025b2084410482010410c82c900908124125804b04a0010112022086502080592c80590510182410422090012082c100a2100012d90422082410082086416482480090012412800500480c022125804b0480880592c805902121824204820900120005100a0910012c82c22082410082092016480c9001a090c02422202040434083a820420244a00901925820b04420b0414082410402080112022120402cb2014402480410090c12c82190416801f001a204001088000,
    0x109,
    0x12402420490410c021104244004b20164100b04865020204128060908120824004800c00908124125804b0480800612c80590402c04514082000510182410422090012082c00582120012c86442086410882090416482480090034082600c22008496082c120320244a0084011082c10502090410082120580881d000b24306100b20144024804b208641028203c01088000,
    0x12402482c20490c96402420490411082192c82400410800582602500090ca0412186090812082400482408400c86402420490480814012c805904c00005a00b04880228a0408482084490c824004821008320864004b2200102c82232084410482010402880c224b04160826000328065a00809128022105820a04120820105808a0c1218201640e004198402c8051009201040203a01088000,
    0x12412430484092096402c80484092096412432040090812412c80590490d82020402080092096402c804868100820100b0484092096402c820844040122100b2400090c94002802810c120805104800904320121024825900b2190016402400402c940028004860228a0412182014412002410c801900148121024825900b20b2012000400410814013000600490ca0430482014412002410c801905100025824225820b041bc03580660406417c02b868020244a00b0412022410402090c1018208a002c818801c00086100b2012c8248041008000,
    0x9201240243001a090812404583080490ca0020402080092091002444080490c02010182c200908124004220840030808000b84004860921920004002120805120b20900120121024820860108821045004885901100120024300860424100a2416412002400600484092002210582c808800900104208a00830008124310904028905904800900860029144000960908124164020884800100000b20b0010882104502020490c805120b20900120a2004402000012c10c161004840fc0014802107a0006500c839804420d41a00884120224864820804100520b2011c00590832064081080d8840259041088000,
    0x609,
    0x1609,
    0x490182092190120484092012202433080402c121024800844108228100b04244a00b2012432014486010592004090412002402420490410c021104220164a00b20020c04864029100120024308120824004808100908124104420864a00805904208a0083086412000400082d82420482090012090c02182100090812412802c80410c805805800844800864100a0486082d82420482090012020414400880012c90c02420c0200840a0901906b00ca011090c12022120410cb0414082410402084010540084002c8170204203001088000,
    0x490582094002802c80410886402602014090c900120b6090812082400482810486010c024204904a0082c16400c800108821000a20144800921920b60908120824004828101020a20004b0484580481080194032830486080112022120580892196082810482080412802100420c805902c002e01088000,
    0x130096012032430406080112022120580882191082c105020904100820244a00840100b200841088000,
    0x124000c2190582092180402014488012100212182580430080112022120404c80a824322105820a04120820105a008091280201641088000,
    0x124100c2016090cb04104000800908124100c20164100121900a09100c20a0002420490410880592802c10402824402432c80082c808084824308120824004820424065300960120221204180817004320480420b0414082410402080a0680202441088000,
    0xc9,
    0x2482016091080512430418582030402420490402c90c104004860830b0412800416090880c80112022120411096010c02086407000901082c1050209041008204041088000,
    0x920005124309100908124121820148100921804020204a0090580112022120580880d04c02580490c808801322105820a041208201041088000,
    0x124100a20200908124100a0486488080802422022120580880b001a2020010c960122020404420b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x809,
    0x2482004490c804024204900910121900804160908124128005004020105904024300909800a001200208640600090098201401088000,
    0x124024425004860905824204904a0010612432416486082008010442800490c8001010001201088000,
    0x3002200410ca001200200041088000,
    0x1304c009219600280048008000,
    0x1108219300220041088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_16 :
    ∀ b c d : ℕ, 16 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*16+v*b+p*c+q*d)%56 = (1+16+b+c+d)%56 := by
  exact six_cert 56 16 [0x89,
    0x920921824204905020921909004840920a04030824870101820024204905020122304024864100020120004840920a0403082080010092182002580212080902420490502018410442406410c00610c00488480880590420098490d024104800904820905904b0590402824416480c90c900121024824b0096002210000086404010912800404480802110420486812082400482410482c82582c820144110b24064844804900120140106020f8026083b800420e00420833820320b80030b0414082410402092012432416416090110902590432090211002082009450010442c0050009001000243041088000,
    0x4900228a0412432120c10012102480114502092c025804244a00140084828804808106004c2084490c824004825904820825900a04084860b2422402480090040402420122500420080290d02408410408410032806411080616082810482080412582480482c90110902c044b20864108326004400809902414006000b001218240041088000,
    0x2483080490ca0402420490091012194080810090812414030114490c20430400484092090212032810410c901029064042120821028020b0490ca20204820900120905a2082410082082202602c900908124020404065020204020224040848940100b20844420a20105840904120024120b44104820104004421205920324024204904300045125804b04a0082194181090480822011080098410892190480090482d10412080410481212016484480490012018080484d0040489401080210001e8039810824064308910100c2c10502090410082486510092010402c04406896410c820b4010018011002046106090c10182c0041088000,
    0x92012202430114502012102480116424092194082580090812440402580810082000408400c800424120004904b0102010402810490d90022002400080012102482404010c808140820b0410822808480210090c940004c25908120824004884104028825920804100920101804404044808204101004244a00821100020b0490c964204820900122104100a2096482010402602c900908124120424060228a04120204244a00424100020840148a2012c84090412002442082014412c90402082006592032402420490430010190442810410c90102800488042002110420098490d024104800910820805104b2410082084016480c90c900121024804244a0014014080810014892c025804044808148004c2590812082400488410402882592080410890092002400434424110c12182190090804cb4010122500420086080ba0210408085800a500184960a04120820106100901120b2480410084782c8219041d802e00410600486080c1022140041088000,
    0x124024821201a2092182c02810090812412c00488c100921904000804048121024824060808901104328101020940100b20840830964124328808120824120b20150820825a20824100820b24024204904a0014010c224065020204125804b0480810612c80590c12102410482416402a104104b4410482010412400480424006510c80488486012103480d02d004048940108020c4080c82c804424b04160b0414082410490c901184024165100920104025904320820001a243040609801100204201088000,
    0x92182011082080010092194080810212096412000490080c88410442404410ca04040804884b2016410420098490d024104800901220b00104b6410882090416480c904320121024804084a0092c025804044808204084825900b21008004c2084490c824004809104200825b20844104820b2422402480090010c02420d024404080b40101225004200884125820b0416000616082810482080410902c04482cb20144024804b208641218203040f400d1020060041088000,
    0x4900920121024824860908124109004884060921904000804b2012102480440c10102010400080022896402c804840921820204020800100921808a25900b2190002420490098082122002400486010c12c80486014c84802122500c121024104800900908124120200885060821928005004b20164104208a0416092194404090412002410900408412e10432084410482010402480404480810912800500022896402c800844108029144020b08120824004805844240825c20824308820904020804840920901820224040a00821808a25900b20a01804220840130921a0482090012084182c220970821904220824100821920024204904a00901925804b0480882192c805905100220101a00984108921904800904200520104b8410c8211041208041049001201218048417e02f405d00042d00404892c10582162029c04e000c2c10502090410082c04422810598402c805100920104020e2015c01e0044203e01088000,
    0x2480490090812412206080810082012c805900228a0402420490c10102010402018490c164008a28100830121024804c04108808164025900b2010c140804180848940004c6090402882400480484092090102122500403096402c80114502010610422020510082c100a2090012084802042096400c86412182c904820104024804044808822100c25900b20045140804180108821004c2486402882400481410420082596002190c820b241208041009081f003d00132408496082c101225004110838006500185820901120820104500829820b28304860b2012c82480410081c801e005041088000,
    0x24804900908124184024864b2012102486080810096402c82486402c860084828100908124104208a04b20164121820164800921940808104a00026100a2416412002402482c80410c96402c82084402c94008482810490c980004c2014482c82400482880110082582420490480814012c80590410c80590c20488502002110420098490c905904800904200102104b01905802104164844104820104038006e04b0416083482032d004420940108020bc003090112432410402082681402416406081c0840259051009201040203a01088000,
    0x92096402c824864048005824225820b0401080990032806407008410122500400890110432810482080412182030482c814108324084b208641440248041008000,
    0x920124024330800908124024404864030a0002420490404c30512438080402c12102482084114080626402016190090c124324000800805004c24168120824004804900980821100c2c80402c808220024004860005100a0098482d02410480090090812416402086416002112000488c108106101024864028026120b4090412002414400880412c12102480c80010c806120020164108228020c6810090c805004c24168120824004824300860825904404840f403089021076040641c003480442d004008901100c24865020904100820b0011810591402062006c16410c82c8041088000,
    0x24804840920921824204900910121901200160908124060a2024490ca0010c00484092082104500426002cb2013000424490c005120004005020864204820900120124026020841140b20024404244a00121920020140860a0410c840904120024024204904c0002192800500480082104501090002880510102810432102410480090110090c104b2088090830883180600006404c82d005302104008901101225004860a04120820104108018020b2106401080d02c8219041088000,
    0x12402482486090812418402486404812102480488090c80c100b04840920809000c2486402ca0002420490410800613002016590032012802486402910012002416502102410480090092013010420600402c12212800500090c80512002190482ca04204820900120121024820b0590002110420500c800130120020144040864120b28108120824004800a45100825832800420c4080c82e805700a0042090110902430490c94014082410402081f802d041640641021060259041088000,
    0x609,
    0x1609,
    0x12406080488c100921904020140880121024804308100820004024864028244084804240908300801940328304860901109022104084021901600185820a04120820104200841920b240841088000,
    0x2482c10402c86412432080083091002420490486080590400080490c10610c210904a0090596012032430400890110442c0444208100243202a0030b041408241040209401080241641088000,
    0x24821905820005104000801160184084804840920864121820804028921901006104a0010582422182580400890110902c0441808841043203e005000616082810482080410122500482c8000,
    0x10c9,
    0x490091080510102c10090812403082014490cb04020c04840920184100a4080410010610032500082c121024806104028820121824864a00140020b0408090818090110902580411081700270086404c80e801200185820a041208201041088000,
    0x124100a0910490c80196080484092080502446080490c82000402500482c124100a60804860820160825000a0090582420490402902010400080490c14010d02416481012110110902c04530096010c0205e090c813001c00220030b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x109,
    0x2482430090c804128024160920801a00824860020905824204904a0012210082486482c02012180484c00500090010002486406c00a0108201601088000,
    0x24804244a0092190080010090a000b0014002400400084c100a021041088000,
    0x4904a0010612432416402012150010442c00490c9001000201201088000,
    0x809,
    0x12402480484012001c12198002c0041088000,
    0x248248609081108219006140041088000,
    0x490490c9059801243200a01088000,
    0x43260041088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_17 :
    ∀ b c d : ℕ, 17 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*17+v*b+p*c+q*d)%56 = (1+17+b+c+d)%56 := by
  exact six_cert 56 17 [0x89,
    0x2482810102012102482810090c344109004840920a04040804870100424204020800920a0404086080090c82012c02400080012102482810102082012c02400080014c164020164010121024828104110021821310904808021104220164a0010612438090486102410482590482010412042c901920c0402420490502020412032086212010112022000410814014400487012082c204820904b2090402080408592032418080018090812414082408080c021884821804000901100b20840830b0012436090812082412c82410082024416480c90602212032400484092092c02582088480c821900025000808901004220841140121b04840904120964120804104860b2406483010c901120124004800920a04040824b0096042412800500510080592020418410a024124340904120964120804104160b24064864808900920024028000908124140808104810800125804b05100220100b0404480802110420486812082412c82410082024416480c908900920024028005a00848024228021004340876810821ce050086f820321aa011086488082c10502090412582480410084812c821904c0080210b0012c01ec02f804200482800c001600243048008000,
    0x490090ca04024204900910a04040820340908124008a2810490c81008480484092004514080810090c82000404400480012102480114502096010402486880090002002c80090812412032810480880808482084114082c00580424490c884404828804b20824120b2014482010416480484092004514080810410c424120220204a0082100522880090e024105825904120905900a24100820b2406482120403012102480114502090180431090080890102440084410822011082486c12096410482416402890402082c901920980100c64800908124008a2810496012c128020000148a20120220200108821404824864b20824120b2014482010416480c904861120124004805a00121024821805020204128024b00960a2004400488480880811082084090c96410482416402890402082c901921120124004800860a00008b04840244a0084010cc0210431805f8003280642d405502203010582092c1208248648089201040259043208498204220041e402f00132082008c20c1218203041088000,
    0x124024404865020204024204904400045124308104b00121024805808100820004004868800900100b22100420121024824060808901040810900108821100b25004160121900025900b2102410480090012d10412082c90192012102480408080ca04040810904808140100b2210410822002c224860b2102410480090012d10412082c901920840424064800908124125804b0502020412800404480880594400084410822812c80590812082400480096882090416480c91090192022402480090012412800500502080014400880410c805925804b0480814812c805904108824004800968820904164824800900810180820b06100420020c21900908340809128021004420852009d0406488081010c22122096082c140824104020805944024804b20864101a20f20c00880105e0084011090c1018204401088000,
    0x4904b00122008a2486212082000400484092010912800500502092c025828804808122020c25900b20821024340904120024004b64108820904020844804900120180824304320121009968020244a0088412202006500c81f804424b04160c04160828104820804100b2c80510092010402008420c80d13002200486080c1021000a41088000,
    0x124024804840920160109004860030a04040820800921820204020800100a0404082016590096402c804840920901029020860030a04004220840a0096402c804860148a20304820144120024004b04c0c820b24120804100920102128024b00960a0412022016510096402c80084410a024124320144120024004b84104160b2412080410890092002403010090812412800500480c006125804b0480880012c805904c0002110420486402882400480097082190416482410082092002402190602090c0242089010e088080212802100480c83f825820b0450083988082c104808904100820166100b2012c82480410082d841824304c00880103e004001088000,
    0x490490c121024802100912020124310904100964024204900422020304004864100a0412c805900908124010860804880820124328104b20164164004840920b20104224000980424140825900b20921821225000a02024100a24164120024024204900808901021225002120a0412c805904108029144004870120805120b20900120025909084105921104120804100908124120304044808806084828104b20164004220844c0080012432014482c82400480096481210416484410482010432400484040404c842820422104a0092c105820f801c803381403010480892192082010402c82a0840259051009201040203040e800f8044220041088000,
    0x2480490090812412430484092012194000484092091002206080090c96402c82810102012102482024c101020104024860b20a0404082c80090812416402084880090012c80590502090c124325000a00005100a0416812082400480484092082190582400080096402c828101020940121804300028805020b40904120024004b0484092090100442500410c96402c82810010882100522880090c805020b40904120024004b2c004200b24064844104820104024804044808140004325900b20a04024404184108220000a2486082d02410480090012c84010032c901921104120804100908124125804b0480814812c805905020204144000844108800100a0416812082400480096481084816480c9088209040208248009002d005900af0156096082c128021004110850809600044808821940824104020805908300de0b2086414402480410082a803a003c01088000,
    0x920124101224404b20121904000800228a0402420490480814012c805902120180008a28100108821000a2014490c905a04820900120025960021905920324320844104820104021000524b0416088410c220244a00840103800044808c04124328104820804100b2830486096410c82c8051009201040203a01088000,
    0x12412c80590090812412c804864030809024204904b20164104244004800100128005005020005100a2430082d824204820900120025824225820b0481081b020320601a0080912802004480884810432c10502090410082016406080e02c821906100b201440248041008000,
    0x4900920121024824860908124024404865000005824204905840a0012430016212012102482c804108228026010908800900020c2486402890c02182416c121024104800900908124104320b0410800588482400098010602432014102110c120b6090812082400480096090812432004400480010008482084114082c000a2014490c808120b28808120824004800964860822164804840d601a403300032210418002c804420044808840160224865820a0412082010402c82300320590432080d88402c8041088000,
    0x12402480488090c80c100b04840920809000c2486402c42402420490590082104502016212094002802400490c045140804170120864204820900120121024820864160821100b25000a00900020020144040a04020b8090432102410480090012c121024800884a00140120010904108228105820140228921820b8090510102410480090012c84012182c900908124128005004800805884800844108005100a20b0502010594402190812082400480096098080016480c9009081f400210c22406442083b80700004480880912802086602090c140824104020805905d00920b208641032003401088000,
    0x2480488090c005901804840920b2010420016098094002800014402892182000114482c90c304840904120024024204904a00806000b44004800821000a20140160802124324170120a2020482090012002584432088592012100292042006500c88410430004480884816022024490cc04160828104820804100b2060020c96410c8203201088000,
    0x12402420490090c80902420c22038080c80c01082004480884814182430410c80912802c10502090410082016418080212c8219041088000,
    0x2480486002c12102480018002c80802432080402824410c80484008400ca0190210210480884812182030405c121968030104a00a0412082010402c8419204259041088000,
    0x609,
    0x1609,
    0x92080582432014122012102482016432080510101090810082002482016432080502432080010018402120484092080590c820144100921b28006104a0010582420490402c86410402430090c10912802c80082c1020242203243048088481108207a018081a80432056008000a08082c1050209041008201641088000,
    0x2482c104028808030804840920b04100a24860c2042402420490486080530400486410002010102500482c124160820144860820124328004a00140120b04840920b04100a20800c201219280050059009059204048458048088481060221040ec01a0013248640a800f801310105820a041208201041088000,
    0xc9,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x490091012190080010090812412800500402012190400080481090c0242600280048008001043202c130096010c0201801088000,
    0x2482430090d004100824170005800a0012002486402c04c14c0258041088000,
    0x24820044a00921820b2010090812412800500090c105900824304102800c001600208648008001012001401088000,
    0x1410443000490c8841200200041088000,
    0x12402420982010010cc001108280048008000,
    0x12402480484012001c1219a00221041088000,
    0x24824860908124128004160908110821900a000c01088000,
    0x809,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_18 :
    ∀ b c d : ℕ, 18 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*18+v*b+p*c+q*d)%56 = (1+18+b+c+d)%56 := by
  exact six_cert 56 18 [0x89,
    0x124124304840920a040243203442401210248281021209218a082018090812414080488440092192c04080410012102482810212080c024320184100020120004840920a0408482580810092180402400402c80202420490502096002442080090c90002002016001084802420490502082192020084410822816102016416002c12430500510202412c840904120825920804106020121024828102120101120220184108122100b04244a0012194402431012096420482090412c90402083010202012102482810480c821820224040108821100b25000a00a20124320b1012096420482090412c904020830100980848024204905020424004300a64030901004220840a00a2004400486442202412c84090412082592080410602040404022600090812414081090480c821900c04044808805904208805800520124380904b21024104820964820104104420064c0212032400484092092c02580406010c806128004044808021104208a04080121c04825908120824104b2410082090c13008480c901120124004800920a04084824b0096094002802880402c901004220841140884124325908120824104b2410082082c424024308900920024030800908124140810904a0014014402086496012c101a0404480802110428090490d024104820964820104324044804900120105800b048601221090048450044208978140240844a409102032232043c08200f80440602092c14082410482c92010402600440087080c90160025803d805f008400308118418243041088000,
    0x124024328100908124024428101020809824204900228a0412c02486c101020104004840920160140804884100121964024000800802110804840920901940824040a4002110420488084894011080486510096402c860904028824104b2c90482010418080484092090214080810080890102122500410880814402000090c96402c820b04028824104b2c904820104180800184014121024801145020204104304044808140024420844420084160024860b21824100a2090412cb241208041060200064240648009080489401080211405008420003280641ec110102020de096082c16082404482090592c824804100980100420ae020c81e8022002641108061218203041088000,
    0x2482040490ca04024204904b0012214082486c101020104004840921820084820800100b20124324000800802020c25900908124120310904808204102000844108140101004184b20921905880904028905904820965921104120804104030121024804062120a04120204244a00805904200a45100964024305850120805120b2090412cb2422082410082080610800484092090212032810410c901028020160910821020c25900b20921c0482014482c824104b2c908820904020820190901920024204904a00424140824065100821925804b0480810612c80590410a02412432416412082596484410482010412400480416002c14000488432012134011082500420085201402406408084d804424b0416084708082404490c904120b2590510092010402408440083a805b0080106090c100c204201088000,
    0x4900b0042402432810102000582420490018042402442080090cb20064044004b20164024201322104048940108020064500816025820b0430881000022404410ca04120824164b2086414402480410098011002034486080c1013201841088000,
    0x92088402442024490ca04100b25900908124110810904881020124320164b2016410180484092090188482404410ca04100b25900b20821044026000028921c04824168120824104b2c901921904220824100820864024204904a00901925804b0480880592c805904c00021104200144028921920b4090412082596480c904161104120804104900120121804844404420b4010122500480c92c105820c4030882b80022404602092194082410482c96410c82c80510092010402430406081e0044203e01088000,
    0x109,
    0x920124101204884b20921900b40804100121013010824b0416090190122500420080e800224044240b0112432c105020904120b2590432090c18402c8051009201040260041088000,
    0x25820b0404c80194032d004048940100224044240b01104330105820a04120824164b20864100420506100b201440248041008000,
    0x2480490490c12102482030490ca0002420490010c424004224000800c00105804184028121b00a2020482ca2030484090412082596480c900908124104420864800805904208a0c108106100a0810490c029120b8090c121024104820965920324100c04840a00420826820320900308b40104424044200b01114024866020b0414082410482c96410c8240840c800d88402c8041088000,
    0x2480488090ca00101804840920980084825004108900020020b0402804514080810082c130144021908120824104b2c901920121024820884a00140120020841140005100a20b05020921820b2881012086420482090412cb24064804300908124128010904800100004220840910805008a2810090ca2004408090432102410482096592032410002430090801488410032026430882f800224044048940108020864500c0412182810482090592c82190420c8248032003401088000,
    0x92012410122486402c121024820862120821028020b0091090002002008490ca04120b21910120a2020482090412cb24024204904a00821900b00844800100100a0910416002c12432416510202430484090412082596480c904860121025010824064308822800224044240b0110122500490c90c18082c105020904120b259043208180060203201088000,
    0x490090c424024204904300122021a2486002880510400484092082192802084114082c100a04184800100124304165020204404828808120824104b2c900908124128010900108821000a2014480010010040486082ca0402602880c121024104820965920324024200422104308826000224044110b0110430830410c940108030105820a04120824164b20864102e003001088000,
    0x920921824204904a00805904200144028122320044004800921920b0114502202414404090412082596480484408480c816000224044240b01141824304060921901225006020b0414082410482c96410c8202e01088000,
    0x124000b04880028921b04024404100121024800162120005100a2486010086400c80424090800c88410022404424080992182030408402190160d00418094016082810482090592c8219041088000,
    0x490402c42412430910432012102482016212080512202190083012102482016091080512432190083082002420490402c424100a4080490c10616400c804a0090582482016212080510400486590032012800500482c12110191082404424090c1044207a00d4016024320420054340180825005020904120b259041088000,
    0x609,
    0x1609,
    0x10c9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x4904860424124300104a0090582486010091080412432430482c820024204904a0042410080010490c90596400c80486012130011082400400096012432042006880c0098201a01088000,
    0x24802104a0010612430416486082002420202210411090010432580430084c100c003441088000,
    0x4904a0012210022486482c004104004854004420b0014002486400096010c0201601088000,
    0x9200280841800208650009001000258041088000,
    0x12400480443400490cb001400240041088000,
    0x2480080210410cd0018002c0041088000,
    0x49009201219280241601604209219007140041088000,
    0x24824860908124128004160908110821900a000c01088000,
    0x2480490490c9058040243200a01088000,
    0x43221041088000,
    0x48641088000,
    0x809] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_19 :
    ∀ b c d : ℕ, 19 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*19+v*b+p*c+q*d)%56 = (1+19+b+c+d)%56 := by
  exact six_cert 56 19 [0x89,
    0x2482486090812414082486424012102482810090c201000c04840920a04040804864b00160101204840920a0402442580490c809304020164100124140825800b0012190182c804100020120004904808021104200180d00808100b20b00160121928005004b20164100a04165920824004824100820124140820864808021104208a0402c80812800500510082c12c80590402810596482090012090402082120090812414080810080890100422084402c94002802880013092192c805904028105964820900120904020804c0403012102482810480c821820224040108821028028801100026024325900b20805020b2c904120024120804100c00806109004840920a0410440086430010112022016410822016000098042092182c82014082cb2410480090482010404432019090192002420490496012c120320864a00101120200844108800004c20204b20164100a0416592082400482410082090c100c6480890092002400490502020412802406496012c100b20004808021104202104b20121900a0416592082400482410082192022402480090090c021821200908a0084010fe000843e4079820321d6038806c000c2040496082c120220864b2090410082480410086102042154024403b805c008001108110418243041088000,
    0x920045124308100908124104424041020806104200160910940028004184b20164000a2014486090596482090012110412080410090812402032810410c901021225004108884144004184b20121900020150120905964820900121104120804104240b40024204904810a0404082018480814000422084110010612c80590490c80540482416592082400484410482010400ca8480c900121009128021004810837000328064880810104424b0416080112023010490c964120820105100920104020344158041903c0042004ca0c1218203041088000,
    0x92096002c024861020884024204900b00045140808104420805824204904808821940800844108805928005004b20164144020b04028244020b2430592082400486410882090402080490480c101120208104a00805904200a44b20164004c04864028800020b20b05920824004824308820904020821000908124128005005020204125804b0480814812c805904108005100a0486082d824164820900121904220824100820920024021206800864024268020244a008401220240641e0038025820b0403080112022120410cb0412c824104020b2014402480410082c001a207c106090c1018204001088000,
    0x124008b04880030921840820304b2082002480440442000614080810590096402c80484026488080212802100500c92c10582052007c00612022120580892196082590482080418402c80510092010402830486080c1044202641088000,
    0x2480490090812410900024490c04512c80484092016110120486022896402c80484092082122002400416096402c804c04040940121820141220161020b2880c120b24104800900920901021225000a0096402c820840148a20000a2014090c80d020b80904160b24104800900112104121844104820104024804044808806008a25900b2002110420418002880504882486082e02430482c90412002402c28410c821104120804100908124125804b0480882192c80590510002110420014402824402430417012182416482090012082c10446410882090402082480090025004902042024496082c108b0106011080112022120580882198082c104b20904100820de2100b2014402480410082a803a003c01088000,
    0x920124101201164b20164008a28100908124404020204b20820004024861020860000a2014480012102482084c80096412000400502013012800486402890c13000600482ca2030482c904120024023001324b041608091280210040f800112022018580881882433010582096412082010407400212182c8051009201040205041088000,
    0x920921824204904b20164024420164100020140800144028110024204904b2016410402016430012194080014402910012000400090812412c80590480080592800500502082c100a0486013080814400881012090c164820900120864024225820b04130101968020244a00801120221204030820004320642020b0412c82410402090c120420382100b201440248041008000,
    0x124000d2486002c121024820c04030122164020800100005100a0810488012102482430590082000402020090c830100a0810c800026120024160920821100c00164161100120004c0402812196100098886090582182880c120b2410480090092002110420016880090010580014402820412430098404090594402430c120b24104800900908124004320184800821045020400028805040820b0490ca20120b2021012182416482090012010c1600048400a4810801940320ea1a0080112022100580880610690486416c40416082590482080410470064020c80d88402c8041088000,
    0x92012402420490090c809024204904048921900b0484092010c10c020164100020124320140228a0413000098090812410c024304100020005a04864028030140808104a00105920004900108821100b25000a00900100a01145020921804c04164040a20404821905920824004804840920821804220840a00900020020144160a0402430098082ca20044080904320b24104800900030121024800864a00805920004000028805008a2810416092194400880011602410c82c90412002412182100090812412802086480010010420014402804514080810510010580582121012086416482090012084016002430090826804c02032128023c001120220244a00840100c2086420803a080824304b2090410082008417c0248032003401088000,
    0x4904a00140004220844800805048820400228a0412432416110086440486090592082400482018486012100210032806404c80112022120580880912802018490ca0c1218301058209641208201048108419060203201088000,
    0x490490c12102482018402c121800a2014122012102482018402c82012182014090c106101025000a00a0410c804840920821100b25004160805048804188800900020028104320064101028804860b2410480090092080610420500002880510580418480010012432810432006414408090c120b24104800900908124128020164108005100a4400480082c00580486502086414400880481182416482090012090c0242204240641b4001120221204110832868020244a0090c101820ae2020b0412c824104020821802e003001088000,
    0x92000590102486402824402420490002c910024320141220980024204904a00821000a2014122082c005844004800921920b28101020a2040486090592082400480484006500c80112022120580881a002c08304860921928021004014c041608259048208041083202e01088000,
    0x490402c121900a0910090812410420014402882c00582120098086402430416480010014080810510182416482090012080c801120221205808815041824304060821900c20244a0084018082c104b209041008202c01088000,
    0x124000a2014090c910101021900908124000a20141220921c04021905900820001120221205808a0c12182030407800a824320185a008091280301058209641208201041088000,
    0x4904028121961021900908124100a0910090c864122020200908124100a0910116012180c82c804100020024204904028a0002442190410002012800500082c80802422022120506090c10182064018081500432040003080a068020244a00b0412c8241040208000,
    0x9,
    0x1009,
    0x1609,
    0x3009,
    0x4009,
    0x2486010582080412430500082cb2010400490c020b0410080486c10010590400080090812412802c104020b20104004164420801005a2430090980096012002000406882192202040409000d000c201c01088000,
    0x2482006c02012190080010482c12140016002580480080012432034403404c1013201841088000,
    0x124110820044a0090c10080010090812412800500083012190082c80410090c02422202040411096012002000426080b001a201801088000,
    0x109,
    0x248049009080300050098208658009601200200041088000,
    0x4c10442050490cc001600258048008000,
    0x92012402420490090c109024200e0018010c8040a00300041088000,
    0x92012402420490090c940120b04904a00921920b04840240040121900c000e01088000,
    0x24824860908124128004160908110821900a000c01088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_20 :
    ∀ b c d : ℕ, 20 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*20+v*b+p*c+q*d)%56 = (1+20+b+c+d)%56 := by
  exact six_cert 56 20 [0x89,
    0x124124304840920a04040804840920a0412432040090812414080810490c160101204840920a0412c004864049320100b04840920901004220841140b08100b21800848940020c24860b2080502182c90482c825a04820900120904020804905020901004220841140805824425004420a2012c80590402802c16482416412d02410480090482010402420490502082192020084410880592800500510010612c82486402824416482416412d024104800904820104109004840920a04040804044808021104205005100884020c2590090c80510002c90482c825a0482090012090402080506610012102482810480c82182022404402c82102442210083096402c824861220b24120b20968120824004824100820c20424064800908124125804b0010c940020224040108821110804184b20164100a20205920905904b4090412002412080410486192022402480090012414080810496012c144020164808021104204184b20164100a24865920905904b40904120024120804104161120124004805000121140108021de03ac073020321be035c110104424b0416090110902590490c9059408241040209201040218002a0047807500b400f80108418243041088000,
    0x24804865020121024805805020121901800165900121024824065020901021225004108029144025900b20005100a20204068b2406482096812082400484410482010418400484092010194082086480814011082084091096402c80014402892193002c901920825a0482090012110412080411090192002420122500420082e80032440408082a825820b0400890110902c044b20864120b2810482080414402480410080d1083207600800099218203041088000,
    0x4900910121940808100908124101204885020921900b0c804b2012102482404410ca04004220840a0096402c828800028805124326000c00905864820968120824004864108820904020804904a00901925804b0480822012c805904108005100a09104000921920b0c90412d02410480090c82110412080410490012010c80484d00404894010802406417812c105820aa000890110902c04430892190c82416502090410082c80510092010402078006890c1044203e01088000,
    0x4900420809124328104b2012102480210d020121940825900b20121024804044808821940825900b2082102440418402824416002486082cb2406482096812082400488410c821104120804100908080b4010122500496082c10410072011090110902c04430882192c82190482ca04120820106100b2014402480410080c101e003441088000,
    0x2480490404800612430590502012102482c80190096402c82080490c802000a2014880090002420490480814012c80590502002110420488402824414c00c14490c90596480c90412d02410480090403210410c844104820104026000424b041609401080208a000890110902c04430881c0243259043209059408241040209021840243051009201040203a01088000,
    0x12412c80590091182002432080010080512202006090812412c805908100820004028100028805320044004800100024225820b0400ca0190122500400890110902c044308815004320380b20864120b28104820804121826006100b201440248041008000,
    0x124024804840920a01821a20161900921800a20800830801824204909900b20100b2020090c820100a0418081491002420490486010c100b20800100121900a0418018190022002400482c124104208a0402d10012000488402810610042486d100029120b08805920324104b40904120024024800844108805920004000028805020c20b0090c029144024164040b24064820968120824004804840da01ac10191402d00400890110442c04430883000540486411816410c82416502090410082062006c18018402c8041088000,
    0x124024300160908124000c0016404012192202014810082002420490003000596402020490c80510402810102012102482c80002c86020402080490c045140808104c0010902420490190090c204020800100805101028104c00801928004164800124104226000848940000a24004160a04040824860814105944008805920324104b40904120024024820864a00821120004004028045140808100148921820b04504240b24064820968120824004804300908010801901320ec000890110122500420083600610086415002302c82190482ca041208201040c4041901a060041088000,
    0x490490c12102482018402cb20000a2486810082000402810090812412182016c100005104024864c00045140808104a0090582482084402c940000a2014091090002002810490c848120b28801100b24064820968120824004804904a0080590420014480010010c20114502020412432416424080196480c90412d024104800904860121102120320ba000890110902c044048940108020a4090c8228418259043209059408241040208180060203201088000,
    0x12412802084002880532004400480010010582810082ca2010c801905920324104b4090412002402420032806400890110902c04411081410122500410ca0c121820304b20864120b281048208041083203001088000,
    0x124100b0014490c244100304840920805800a2014810082012436500400c940028024160908124100b0014402882012180486084894002802020482c902024204904108005100a09104080122105844004800921920b0810510022016480c90412d02410480090406400890110902c04430882381402d0040489219080207400b016410c8241650209041008202e01088000,
    0x24804884028808100304840920005100a24864c00180024204900028805204020800100121928020c0432010590102810090800890110902c04404c81580240830486082190122500418080b02c82190482ca041208201041088000,
    0x920805124326000908124100a0488500092196400418432012110110902c04430880f00442430406080a82432d0040489401080259043209059408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x10c9,
    0x609,
    0x1609,
    0x490086080112432010002012102480c104a00b2010082486082c82012180430090812412802c800910804024320800100884010824300908300b0014002400400082190250440408084c101a001c01088000,
    0x12412180430490d004100824160920b0402442500490c804120b24080908124160825000a00121900824164860820024204904a0014016404010490c90590400080486012116010c02c0050009001243205602608110018001a01088000,
    0x24804244a0010612430416402000402424c025804110b0010432400400080d100c002641088000,
    0x24804904a0012216082486482d00410080484028130096010c0248650009001000201601088000,
    0x92002804c14c020864300b001400240041088000,
    0x2480490490c12100600442012090c96010c02c0041088000,
    0x92012402420490090c109024200e0018010c80404c0258041088000,
    0x92012402420490090c940120b04904a00921920b04840240040121900c000e01088000,
    0x24824860908124128004160908110821900a000c01088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_21 :
    ∀ b c d : ℕ, 21 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*21+v*b+p*c+q*d)%56 = (1+21+b+c+d)%56 := by
  exact six_cert 56 21 [0x89,
    0x4905020204024204905020121900c20240908124120200844108228100b04244a0014012c80590402880816480c90082c025930060908120824004824100820124140824044030821100b25004420a2012c80590402892196480c90082c025c0482430812082400482410082012102482810410c901004220840a00a20044025900b2080502432c901920105804b80904161024104800904820104109004840920a0404082018480880590422210091096402c82014122092186480416012e02430484090412002412080411090192002420490496012c128004044808021104202104b20164100a09105920324020b00970121824204820900120904020824308900920024028021004810854020321440880810125820b0480884812c82190410c80598082c105020904100824804100845007100ae00f0010000c243041088000,
    0x92012214080810442012102482088480820412802084014896402c80014402824402432c901920905804b80904161024104800908820904020804840244a008401220204040e412c105820044808848160225904320921900b30105820a0412082010510092010402034407c20c1218201841088000,
    0x24822100030921900b2590090812411082020502080592c805904100020100a44004800124125804b0480880592c805904108005100a09105300802164804161828025980860908120824004820b0882090402082480090088080212802406496082c104600044808848160220740b2082190c220164c00b04140824104020b2014402480410090c1018203c01088000,
    0x109,
    0x4904b20164100b04865020005100a4080410012412c80590402c04512432440402882000400484092096402c820164040a04000a2080010091002200484092096402c820164100a04000a2486c801100120004004a00b24024225820b0480c8091280200448088481602208400dc01582c82190407000598082c105020904100824306100b201440248041008000,
    0x124122004885900921800a20141020121024800185900808024300144028204020c20800920b20000b08b04040921900a2440410002002420490003000592182080010080512430418c801100120020c0482c12102482084002d100120004004028204020c2008090ca20044024161920808004b2430c12102410480090008400ca01968020044808840104420aa012c02000c224864320818800b30105820a0412082010406c04198402c8041088000,
    0x124124304840920806100b2c80490c805008a28100908124100c20161900121900a01145020204104004904030805a04020804028045124326004040940028024005920121024820184108140120020140228a04040800a45100921820b2c901920848004b80904321024104800900908124128020164800100100a0114502020414400880090c10596480c900160025c04821908120824004824300908810901906b0004480880912802100418802c00c220864b2086410490016602090c1408241040208801032003401088000,
    0x4905900320000a2014490c808204020804880121001914020044808848160220244a0084010c22032090c96410c82830402cc041608281048208041060220041088000,
    0x490402c121900a09100908124100b0014402803002434080410002014080810090812410420014402824432004400480010014080486510022016480c904810025c0486090812082400482032004480884816022074011080912802100410c81702c82190406080598082c1050209041008203001088000,
    0x920122100a2020400c12102480014402892190102c800908124000a2014810082000400424490c140008a2810482c8641648048400448088481013205040b401300c220244a0092192182590432080b800b30105820a041208201041088000,
    0x92080510100484092080502432180404012102482014500012196400c80404012102482014c101020104000804a0092192180430082ca0410602c90090880884816022066050081680c2204a1060821928021004b20864101600166020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0xc9,
    0x4900910121a0082010090812440080488486092192800500482c121024820085901004100824300860905920420810005800a0012002000408812190132032003c04c1220259041088000,
    0x609,
    0x1609,
    0x2480484092080112802c80490c10592182010090812412802c800830121820b4010402090c10400c0203e01108101043280048008001016001801088000,
    0x580430084c1a0024865800a001200200041088000,
    0x26096010c020866800c001600280048008000,
    0x12400480442580490c8141a00300041088000,
    0x490090812412800486082c90c0242028201c010c96010c0201001088000,
    0x12402480484012001c12194c0258041088000,
    0x24824860908124128004160908110821900a000c01088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_22 :
    ∀ b c d : ℕ, 22 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*22+v*b+p*c+q*d)%56 = (1+22+b+c+d)%56 := by
  exact six_cert 56 22 [0x89,
    0x24824860908124140808104100805920004004b20921900a0098592032412800500482c825824824040108821100b25000a0096402c820140130b24124326000c00905904b20b1012090c204820900120904020804905020901004220844420a2012c805904028026164804866020404120b20960b08c20105840904120024120804100908124140820864808805904208804b20164100a0098592032412431010482c82598408090c12102410480090482010432400484500420083f02032440408092c10582404403096410c826004400921920b20da2020b04140824104020920104020a800e800f8044243041088000,
    0x92004514080810404096412432080402810612002c90090804894010802806496082c10022404411080612c821904078021910024164308c0416082810482080414402480410080d1218203041088000,
    0x920809124325900908124180001144b20164101024864100020320000985920121024820b0810096402c824300028900124320200130b2406482120482ca20104b0490480882192c805904108005100a0488580002616480c90490c905980820966102024304840904120024320844104820104340101224b0416082b000224044240b01100c2590432082482432600482c81c08082c10502090410082c8051009201040203a01088000,
    0x92096402c80114490c005100a0910090812412c805900228a04000a20800100860320000985920324024225820b04048940100224044240b01102a00184b20864104320380308905910030105820a04120820104860b201440248041008000,
    0x124164020164040921900a0810400c12102482018402c90c024420800100921820c20200130b24064824160908124104220164800100100a0810584010614400098490c324120b00b0580082598088090486102410480090408480cb40100224044200b0110442082003096410c824864308819020b26006020b0414082410402080d88402c8041088000,
    0x920005964004864028045140804840920b2002440014490c045140808100908124000b3000002880510402810490c98002122500592090010600484092082c20402080402804514080810490c14012002c90082c30512042880412c124128020844800805008a28100910a2004400098592010590202006416082590903010432102410480090090800c809900224044048940108020b6014800612c8208643088029043041640c81801218281048208041083203401088000,
    0x2482016091080512432020400ca0402420490402c005100a0910c100921904000804040026164824160920805800a20140910820004024861020940004c2c90482c900024204904108005100a4400480010014080810510002612432416416002c109020964322024304840904120024101900224044240b01101225004200826000c2590490c81f80282060082c90c18082c1050209041008203201088000,
    0x920005124309100908124000a20140860980304024864100a04040825005920121024820b04028820004004244a00106124308104860b24120004004040a20104b00224044240b0110360d004110940108020184b20864102908304860905901810105820a041208201041088000,
    0x4904028808024204904028921901004840920805048860800910820004024860a00a04004c24161920864024204904029020104000804a00140109024865020026120b0c904800100144020964044240b01103c006e00a0b4010122500403092190c824304060814020b202e2020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x12410c82486402012102482190802092180082440090812410c804884020921900204244a0090590c14002400400081081402034090c808800c25904320b4010122500482c8000,
    0x10c9,
    0x4905900122121824864020004120b04854006000b001044240040009219140201e003096410c8244041088000,
    0x30880d18002c00500090010002026450080612c8219041088000,
    0x24804900908124164004884a0092192182416402012100c001614006000b00124324004000806800c259041088000,
    0x609,
    0x1609,
    0x109,
    0x24824860908124121824864a009059601044201c090c8048028340041088000,
    0x92012196080484092010912430416090812412800486082c90c02424c02580410c809800e001001088000,
    0x24804904a00921920b0484018130092190c0200e01088000,
    0x11082194c0258041088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_23 :
    ∀ b c d : ℕ, 23 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*23+v*b+p*c+q*d)%56 = (1+23+b+c+d)%56 := by
  exact six_cert 56 23 [0x89,
    0x4905020204100b02104b20921900a20805920900180804840920a0412182016810096402c824000800b24064830100848940020b04840920a0410582016410096412002014490cb24064830104a0014014400096090812414080810410082c12c80590402812196480c904a0014014400416012c022024204904808021104205004b20164100a09105920324180804865a00105804b10806800808104420b08120824004824100820a0084012032040496082c120221204b208641300220041ac021900b20b6012801c08082c10502090410082480410080f0418243041088000,
    0x2480018502096402c82486402824430402c904100124005828104b2016410402014090c90016480c90400c940028024160908124000c28104b2082012182014480092196480c904a00c0400522416012c121002128024b0416080112022120580896410c8207c0c008801243201640b800e80c230105820a041208201051009201040203041088000,
    0x24825900b20a04000a20141220121024825900b20a04000a2486488011010032c90410012412c805905020005100a2020c10102016480c90090812412c80590502090c10400080090d10016480c904a00140020b00a4090812412c80590410082c100a4400480012196480c904c0080814400880012c022024225820b04a0080112022120580882a82c82190412801f00432200402c81700c220382020b0414082410402090c1440248041008000,
    0x4905900808124320141020121024800164180005100a24864040910020c2c904100124000b40160910805024300c0404010616480c900908124000b20b0002882000408400486092196480c901008808120b2880012c121024804c08100820100a0488c80110012002c90192080180522416602002580440484006500c80112022100580882a804425904320825003e04864c0080590c2205a006c40416082810482080418402c8041088000,
    0x124100b0014490c045140804840920805800a20144040a04040804840920805906020140228921840820204880b2410400490402c005100a01145020921a04020805920324021204840920805921820140228a04024320800100b2406482500082c900024820164160805104028104c0010912432c904800100020b2020510002582420490402c005104020b05020204128004865920324021804165100220004b0088090812410420014480010014080810510022016480c90090c10596002040012c82c18400088098086420482090012080c801120220244a00840108300f60b2086410700086418c02a800b220041100190204243050209041008203401088000,
    0x24800144028121b00a2020502012102480014402803010042486502020410102c904100124121820141220860008a24864c0082016480c904a009058011202212058088091280210040c416410c8204c090c80c80c220164c00880121830105820a041208201041088000,
    0x124100a20200908124100a09100910802024300c0502020416480c900908124100a09104c0090c02180486410002016480c90082c808024220221205808819068020244a0084012c82190410c81300c22030002c90c130020084180b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x4900910121900821900908180a0012002430411080900c220864b20864168020244a00840100b200841088000,
    0x920b2010c82486402091002420491002086420082010490c14040402416592082040012182800480080010132038090c96410c820221a008091280201641088000,
    0x4900320801024340104020004024204900320a00128005004020004020b24305920324024201830005800a0012002000410c80e02c8219042608080680202441088000,
    0xc9,
    0x490090806880700c230005800821920020004b208641220204041088000,
    0x24804904a0083000602130490c905a0082010592082000c00c220346800c0012432800480096410c8201a01088000,
    0x12402420490090c11002420c220200110806004320405800a0012c8219041088000,
    0x920121910804841304880810100b04866800c001600259048008000,
    0x609,
    0x1609,
    0x2480484092012182120484092030412430416090812412800486082c90c02420c0202e010c809800e001001088000,
    0x490090c940120b04904a00921920b04845804300921900c000e01088000,
    0x12412800416090811082190c0200c01088000,
    0x1240028243258041088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_24 :
    ∀ b c d : ℕ, 24 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*24+v*b+p*c+q*d)%56 = (1+24+b+c+d)%56 := by
  exact six_cert 56 24 [0x89,
    0x920a04100b25900b2092182202c901920c0402420490502080592c80590402883016480c90602082002420490502080592c80590402892196480c904100020120004840920a04100b25900b2080510402c904800c04101004244a00140120b20960920a04100b25900b2082000402c90490cc04021225000a00a20120b20960908124140820164b20820100a24005920121980825000a00a2004402416412c82202420490502080592c80590480010016480c90490c140144008804c00905904b00884240121140120324b04160901109025904320980110020f801c003182432416414c0210030003a2020b041408241040209201040243041088000,
    0x109,
    0x92080582432014102012102482016091080512432020400cb2402420490402c005100a0486088080816480c900908124100b00144028204404004865920820004020206020900120b0490402c005100a0810486082016480c90880090018082020482ca20104b0490402c005100a08104100020164824864800100180800a4482c220104b0484406400890110802c04417416410c820a801281801100248640f0105902c0036030890218082c10502090410082c8041088000,
    0x24804884028808140804840920005100a0114490c20410102c900908124000a20140228a0412202006592032402420490002880510602810490c84816480c90430012102480014402810c14080810090cb24104026000848940020b2400092082c100a0114502020410402c90192094002802400082c808144020960920130100a4080410082c00582c90090c900121804305100220020420964110121024800144028820140808104a00b24120024860148a20020b0430424082590100c14090800890110122500420083d82c8219041c8034005d00864400827820b207e0308816801a10104860a041208201041088000,
    0x490402812212202486502020416480484092080504886014090ca0412202c901920121024820141220830006024861020b24064824400908124100a0910416102010400080592092192184400480090594400880412c12110110902c04404894010802590432081f80350054090c9801100241640a080c800424306020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x4905900921900804840921804200820100c2094012432c901920905804028100908124300840104020940028004865920820120b20045020830024204904a0014010080610410002016482486482c045140808105100220104b0484c0050009001060207e106096410c8248640489401080206400901059004202601088000,
    0x180b0014002400486080c12c820864308b4010122500420084c120b240841088000,
    0x490486012210c82486402000416482416092003014002190090c80412802c90482c12150018002430500090010002590490c80d80110d0040489401080241641088000,
    0x2482190486010c124340104020b24024221820306000b00140024004b20864101001304014b4010122500482c8000,
    0x10c9,
    0x490090812412430484092080102122500090ca00020b2c904020121024804244a0083014002486082cb2410080010090850081300231400600082192c82400400080c800e044041088000,
    0x4900920921824204904a00140106000c0490c90596480c90402012100d801a20300260d001243259043209001000201a01088000,
    0x24800c0130411080d104324404b208641400240041088000,
    0x490016030891010202486406896410c82c0041088000,
    0x2480484092092182420490091012192800416090808080980100086450080502c8219041088000,
    0x124024824860908124121824864a009058088044201c090c8048140259041088000,
    0x609,
    0x1609,
    0x24824860908124128004160908110821900a000c01088000,
    0x490490c9059601243200a01088000,
    0x43258041088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_25 :
    ∀ b c d : ℕ, 25 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*25+v*b+p*c+q*d)%56 = (1+25+b+c+d)%56 := by
  exact six_cert 56 25 [0x89,
    0x92096402c82014090cb24064830102020121024825900b20805106024861920c0408080098090812412c80590402824416480c904180808004c4080410012412c80590402812216480c90490c820004c24000800940020b0484092096402c820144860b24064820800100900020025000a00a20004b0484092096402c820144160b2410403010490c026128005005100105804b0088090812412c80590402902016480c904800121928005005100220020b00964810848024204904b2016410400080592032412800500510082c00582430082c025984020200b08848024225820b0480884812c821904c00880100c211201f803900432016418c02980420060081080e08082c1050209041008248041008000,
    0x4900028805124320205920121024820c0402820402432c901920808020c04840920005100a0810418092186482440083002602420490002880502442806592032410600418013091010400490002880512180488592032412432080013110012000400482c12102480014402820440402c901920820020c0098480010000522416012c12102480014402820410582c90410090c12432400080002914402416012cb0002420490098080504084080592032422002400486010c14400880482c025901020500908124000a2014102082016480c90480082c12432880486010c120b0096481082208400484004480884016022590432084880442018421c03e00700486402c8308051008000b800d80c230105820a041208201041088000,
    0x2482014022892184082c900908124100a0114502020416480c900908124100a0114502083012430c904240910004c04840920805008a28101020b24124320064300026104000800908124100a0114502090c16480c90490c820004c25000a00900020004840920805105828101020b2406482080010094002802400082ca20004b04840920805008a28104160b2410400080490c026120004005100220004b20200908124100a4080410002016480c904800100144020b00160105960000964810022045820200908808809128021004b20864107e00ec0030880106b00864178005904f007e00b800210c22034202090c1408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x12430084010402090c16480c904a0014014082190410012412800500402000416480c900c2012194082190510022032000096480090c02426002800480080012c82190418080912802430406081300c220164c008021098202801088000,
    0x491002180420082010592092192182190482c820004004850005800a00120025904320a0c121824864a0084010c22026002c84c1204220041088000,
    0x24806104a0014002442c901920921904000980228a04121804300908124128020b0016100416480c904100105804c20045020204144000960908180c00160028004b208641018208640308091280210042608059022002401088000,
    0x1240088a003000486096412002000490c80610c220244a00840100b200841088000,
    0x12410602190032012196480c904020004024241824304060c0012c821904800800100c20201a008091280201641088000,
    0x24804840920921824204904180030140025005920324120b2010090812400c820044a0010612430c90482c804004c0484030409c0120044259043209219200201840680078680202441088000,
    0xc9,
    0x92012102480486086812100d1011013040341641243300058008061200200041088000,
    0x12402420490090c11002420982020011080602c821904880810100c280048008000,
    0x490092012102482486090812400680424490c884120b048402e00540090220248643208058013201841088000,
    0x12412800500090c10596480c90090888081010c220864b20864101a201401088000,
    0x109,
    0x12402420490090c10902420c22018010c80402c8219041088000,
    0x2480484050401c1219140259041088000,
    0x609,
    0x1609,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_26 :
    ∀ b c d : ℕ, 26 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*26+v*b+p*c+q*d)%56 = (1+26+b+c+d)%56 := by
  exact six_cert 56 26 [0x89,
    0x490402820412430c906020121024820140910b24124330102020808024204904028830164804866020404021304180908124100a0810592032412432006488010610100484092080504082c901920121880800a6083003012200484092080504082c901920c04080824860830820004024000800905904b0490402820416480c90486010c02432080010090002002880482c82582420490402820416480c90416102010402486480010014400880482c82590440484092080504082c901920820004024000830921844024300860905904b2408100880802420490402820416482080602090002602880090cb0010583080482c82582042088100880802420490402820416480c90480012214400418580092198401080482c82592180430404c00610100484404420096410c82600440085880442150027804980870486482c83c006800ae0010822003000362020b041408241040208000,
    0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x24860100910b24124320040830a0402420490416100416480c904a00106124308104100905980800a45100825824860108020b24064820b0083082012432120482ca2004402190412c900024204904a0014016480c90410010614080810490c905980844004800825900200184860121300140025904320b4010442500420082402432600440090c120b207200108140098202a01088000,
    0x92010912802c90402082c20402080490c105805228804810404104b20884800124128005005920804024420804160a04020b28804320c0410022096480090c02428002c004b2090010002d0041809401043283048609801100241643089021026002801088000,
    0x124100420065920324124300104a00140120b0484092081410902c90192080412800500418090592040484092082c00582c901920804000824868100905804024300860a20104b0490084894016480c90402000402432080482c204005228804860825824204904a0014016480c90402000410402486482c20414400880602082592180485400600096410c824004000b4010122486420082780430600482c81a0024002601088000,
    0x124128005005920324020c2010090c820004028104810a20044020960908180d0012c8219041109001218208640489401080213043089059004202401088000,
    0x2480490090812410042006592032410c824864020905921840804100121010001e0590432090c14002400490cb40101225004200808820b240841088000,
    0x24801008304b2086418002c00410c90010002d0040489401080241641088000,
    0x430406096410c834006000921940024004000b4010122500482c8000,
    0x10c9,
    0x920124500024865920121009009825904320806824334006000b001400240041088000,
    0x920124024404865920324024201200344b2086410432018004c91010202c0041088000,
    0x2480490090812410d00424490c324120b0484092010912802c90192090592040484038006816410c824864080809800b140041088000,
    0x124024804244a00921820b0430090804411012c82086430880d100a002641088000,
    0x490092090c12432c90482c124024425005920905824204904a0010612432416486012100d80442590490c80b0010001201088000,
    0x490092012102480424490cb24024200f001a0b208641008005041088000,
    0x24804904a00921920b048401800a092190c8200e01088000,
    0x11082192c8219041088000,
    0x1240028243259041088000,
    0x609,
    0x1609,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_27 :
    ∀ b c d : ℕ, 27 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*27+v*b+p*c+q*d)%56 = (1+27+b+c+d)%56 := by
  exact six_cert 56 27 [0x9,
    0x1009,
    0x2009,
    0x3009,
    0x4009,
    0x12416480c90402092194082440602012102482c901920804000824864180c0408080424090812416480c90402000414080810602080112800416090812416480c904020004140804864a0014030400416410002002420490592032410080010502020410400486510010598404400480090c10442190090812416480c90402000410400080510022002430416480082c004b21200d0086400c824300908b20864120020004a0084013002200418402190560094002c81e0418243040608150098202c01088000,
    0x920b24064840104020921940808106020940120b0490592032412182010090ca0404082500418090582420490592032420082010002082000402880490c90580584400480086400c82018486012116410c828004800800128021004c008801243206800a000592182030481084c10c2202a01088000,
    0x490592032430084010402012194082430082d02010402190090812416480c904a0082c100800105020204104000805100864004b0088090812416480c90c021004100800104100121944008806100864004b4400480090c02422c821905800a00120020004a0084010432200506090c100b206c026081300c2202801088000,
    0x12416480c900910184024320100020a04120b2190090812416480c90400c940028020100020a04120b2190410002002420490592032440080610802080400082486482ca2004403080012e100121804845904320c0010602800480080012802486486080c10320016409000210c2202601088000,
    0x490592032412800500083012190080416502090c10400080090812416480c900d0082c020c40104020105904000805100220004b24300908b208641a0030004110a00120020864a0084013002200402c8110204202401088000,
    0x92092182420490592032400580489002086412432416002082000402880012c12116410c82040004cc0012182800490c800128021004c0080590c2202201088000,
    0x2c82190506090c10183000410ca00120020004a00840100b200841088000,
    0x590432080c1044202668009219600280048008001280201641088000,
    0x920b24064804840920b24124304400908b208641098202600380219a0030005800a001200200041088000,
    0xc9,
    0x2482c90192012102482c90090c106021204840920b24064824864a0010582420490592032412802430082ca0002422c8219041108108043203600500060220204041088000,
    0x920b2406480484590432080d100b0486488081010c2200a41088000,
    0x490592012192800416090812416480c90090c10580ca24300908b2086412202086406880900c2201401088000,
    0x24824860908124164824864a0090596410c8201c090c80480c2203441088000,
    0x12416480c90090812416480486082c90c02422c82190410c80700c2201001088000,
    0x4905920921920b0484590432092190c2200e01088000,
    0x124164804160908b2082190c2200c01088000,
    0x490490c9059641243200a01088000,
    0x2c8219041088000,
    0x48641088000,
    0x609] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_28 :
    ∀ b c d : ℕ, 28 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*28+v*b+p*c+q*d)%56 = (1+28+b+c+d)%56 := by
  exact six_cert 56 28 [0x89,
    0x3009,
    0x4009,
    0x92080112432010090812402440486402000402420490400d00412430010420c121024820c0091080412432440088180102420490c02100410080486018080100530098090812410584010402000412180486084894002802004482c820104b0490c02100410080488400c10912430098c101020120b0080412c121024821808020804000825000a0082c124320800100905a2002096080080d024204904a00140100800104100122320000984800921920b0290412c1021058061040081a010c80484c005000900100020f401d0036800c20c8016812190282416413001e80602058106090c1018202e01088000,
    0x92012202434010402012102480440400892190080010090812410600488802092180082440430012102480430c021004100824864008830004c04240908124400824300910804024300a64008026128004160908124105800b08020804000804864a00026100204168100820104b0490430180410582010002094012432430086010590402408412c121024804244a00140100800108100820004c2486082c82c120020964008822121821900908124128005008020804000820800980026024304164800100104b00b0400880610c82430090a000b00140024004000840807a001841c4021906600b4082c826003d0408486080c102a002c01088000,
    0x12412200440490d00410080484092083002442004490c804020c2440090812412180430430100412430418418002612802416092016810c024308020804020c04244a00140120b04840920861021225000a00804020c20b0490c820120b20040810825a20024000908124026025000a01004100804188100820105824170800801104b24004320064024204904a00140300804c0402010610400098490c90590584400412c10010c80190486012150018002c005000900104420d60030831024320ae012c10594182430406081d0028002a01088000,
    0x124024804304300801024340104020184004c04840920810021225000a0082c10080486013010590400080486082590440484092010912800500c021004100820b0490c8200040001a4810825921844004800124128005004011804024420100c20820020b00b04008102104b4400480090c024205100266000b001400240041808061043208e0014a0c120b2030401081b8026002801088000,
    0x24804900908124105800b00848940028004864020026120b04304320820104b0490084894002800610416100410080098482c82010c80190412c822024204904a0014050080610c02100410082486482c02010c80190412c02212180484088010850010602c005000900100c2486506090c1018241640d01021024002601088000,
    0x490090812403082004022c90c12432500418080410c80484092018410c20488084894012184010402086410600484092082c005825000a00106024340104020864121840804100825824806104a0082c02440418400892190082190810082012182096090812412800500400c029905800b0090c80410c82080481080d104b2430090818082b001334004110b0014002400486080c104b007e082c8188022002401088000,
    0x2480490090812412430484092012190c004840920801005a2184084892182802190482c80402420490084c80102442500090e00410c824164020830024204904a0014010580488400a00412432416402000410400080412c121020003e007600dc50018002430490c9001000205800801059004202201088000,
    0x12402480484092092182420490400810912800500090c064020b243048108040242021003e007000992182030410c806140024004000808020b240841088000,
    0x92012412202486432012102480488090c864020c0484034106090c1044202a003c121900c2c0050009001000241641088000,
    0x490490c12102480486032012102482190032092190000424090886080c1019002a004c821900e00186000b0014002400482c8000,
    0x10c9,
    0x124024804840920121822004840920109921824864a001058242019002e01108098043202640300061005244041088000,
    0x124024824860908124024324400908124121804860848940120b04904a0012210982486482c10212180484042006880f001a04864050110100c201601088000,
    0x1240248048409209218242049009101219280041609080540098010008640808050013201841088000,
    0x490490c12102482430490c940120b04904a001061243241648601211101044202a090c808001a201201088000,
    0x109,
    0x920124024204904a00921920b048401c00301219028200e01088000,
    0x24824860908124128004160908110821900a000c01088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_29 :
    ∀ b c d : ℕ, 29 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*29+v*b+p*c+q*d)%56 = (1+29+b+c+d)%56 := by
  exact six_cert 56 29 [0x89,
    0x12414082486402012102482810090c804000804840920a0404082010002010d109004840920a0402442010490c80102130418090812414080810402012190602004083011002420490502090c100826000c00921820c21804008940020b04840920a0410582010486010c02430418084894002802880012c820024828104c00804105800b04860921928005005100105904000804800124140808104020004128005005100121904020b04800025821820041008006024204905020204100800105100220104000804800100020b0096116082c10442430086084802422802100480080010890106011083d807200d0010c805905b009a00f800210282058018080c0098243041088000,
    0x92012214080810402012102480114502092190080010090812410032810090c804000826000908124008a2810102092192200440014c121024801145020204100820c0018084812200484092004514080810402090c024304244a00c2000522416012c820024801145020204100800100848921984000a45100905904000800908124008a2810102080412803080014892184402080482c025920020880240121024804c0502020410080488400ca20024320804160905920024300860848030804840244a008401200200041e4039006a00c2015c121900b2050412401d00602052005c04c1218203041088000,
    0x24830100228921930020100908124180820045020204100800100908124180820065020204124300104240830006004840920c04105828101020804024325000a00c20020b2880012c820024830104300a04105820104a00921921820045100220104006100908124180801145020204100820b0090c029144004164100025830844004800124128005005020204100800104100020024304164800025830820b0411084804c821900908c00809128021004800800106a00c400a0821905700164180824803a0054026090c1018202c01088000,
    0x12410023010090ca04040820100908124008b04880180921840820104880121024800b0602004514082430490c9400280008a482c90202420490430082c005828101020804121804306100905944000964100124026025000a00a04024420105100121904024164008025a20024004860864024204904a00c04008a2810102080400082080490c905960000964800100000c21904860121009930020244a0084012002000417802a8243200a402c824003a0008486080c1028002a01088000,
    0x124024204900860801180804865020204100800100908124100324306020045124308104020940020b048409200a4021225000a00a04105820100020a2004402080012c10c10c80484092010912803010400ca0418402010490c10590400080012e10010c820184800124128005006020045140808104020121904020b0016002596002190480090c024202820b80c00809128021004800800104320a4011c00590982430481081b8026002801088000,
    0x92012412430484092090c02182120090c83014080810402090582482008416002c128005005020204100824160860a20004b20800920b4002122500416002c140824864020905944024304100020024204900848940028006100228a0402432010482c22010400096486010c024204904a00140005306100228a0404082486482c820004000960320822121804840bc004c82d806020244a0084012002486414404c100b2030410c01a0024002601088000,
    0x920121024824860908124024328000908124030821844008940020c24865020105900821900320121024806104a00140105804180228921820b20105100220104000800908124128005000d00810020c20b05020105900821904100025a218243009081808228042007c011080912802086480090c1018201640c40021022002401088000,
    0x2480490090812402430450090812408002486022c121024800b04008940028000a6490c045120b24304020004024204904a00140008b20b00160c0412432416102080400082080486012101c0036002640c801683002024490c84012002000402c8100204202201088000,
    0x24804900908124124304840920121980004840920801128005000240029924304160228a04121820100908124128020b0016084804c80486082c0451408081040200259040034006400bc01580982430410c809128021004800805901e002001088000,
    0x490092012102480488090ca0010c8048402e005404c12182030403c121930020244a008401200200041088000,
    0x124024321900908124021a2486032012102480430432092190c22000090812404c82190090c80012800416090826090c1018204400740219016001c0c008091280201648008000,
    0x2480484092092182420490090c10d02420490486010c124328004a00905824801905a0012192802000482c12100c1023004000700099243202a00340029300202441088000,
    0xc9,
    0x92012102482486090812402432440090812400ca0424490c140120b0484034406400b00120486404c8058220204041088000,
    0x4900920121024804244a00921820b2210090812412800500090c10591082430090806c00c801a208648808101012001401088000,
    0x490092012212802430482c12100780442040490c80d1009002641088000,
    0x12402480484092012182120484092010912430416090812412800486082c90c0242019002e010c809800e001001088000,
    0x1240248048409201219280241601a002c1219007005041088000,
    0x24824860908124128004160908110821900a000c01088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_30 :
    ∀ b c d : ℕ, 30 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*30+v*b+p*c+q*d)%56 = (1+30+b+c+d)%56 := by
  exact six_cert 56 30 [0x89,
    0x24828101020921a0082010090812414082440090d004100826000908124140804884180921900800104240121024828101021804024320104180030122004840920a0404082430802080412433080084894002802416412c12414080810c02012210080010490c14014400880482c825904004840920a0404083080802080400082880490c82c20402416412c900020021200908124140808104a0013010080010580102012430080482c825905800b04860184109004845004200b00140024004000839006a00c2015c121920b209400a081d80602054026080b80d0243041088000,
    0x809,
    0x24820040910a0412436010083080402420490486010c14080810490c106100800104a00905824820b00160a0404082430490c80400082120482ca20104b04904a00140140804c0510010610080010490c905900220964800100100c0ca04320121340101225004200b001044240040008200243206a082c81400982408506090c1018202a01088000,
    0x490400802d008a28101020830030820100908124080824300860a04124360100c20804020b0484092082c00580114502020412430610402010580522880412c124128030800228a04024428800c20804020b20804160825b2002088480090c02421002050404894010802c0041809001043207c00cc10590260830486080c10d0202801088000,
    0x124180810104860184124308104a00140120b04840920c04100325000910a0404082486802090580082430412c820024204904a0014018400610502020414402486482c004104020964320064121804846004400b40106025004200b00140024864000819820b2430406081200d0202601088000,
    0x92082c180804244a0010612433080082d00410082880412c124128030102020c20020c2810090ca2004402010432082580402430090818098011002d00411094010802086500090012182416408810210d0202401088000,
    0x4900920121024820b0016094002802120490ca04120b21908020804104b04904a0014018080488416002c124324165100220100820964100121017802d06004400b4010122500490c90c14002400482c81000d0202201088000,
    0x24804900908124128005004160c0408080486082ca040408288011008258242020003c004c98011002830410c94010802c0050009059000202001088000,
    0x920124124304840240260807804424304060921901225004200b00120b240041088000,
    0x490092010d12432190090804c20c12182030403802191002d0040489401080241641088000,
    0x2482486090812402430190090812410c82486488012110c1018202c0048006824326004400b4010122500482c8000,
    0x10c9,
    0x12402480484092092182420490090c91002420490486012182122500482c12411000424490c140120b0484042007c00e00180486404800580d0244041088000,
    0x92012412430484092010c12430424090804800d100f008640281101020200a41088000,
    0x12402482430490c940120b04904a0010612432416486012100a80442440490c80800d0201201088000,
    0x12402420490090c10902420202018010c80400d0203441088000,
    0x920124024204904a00921920b048401c003012190d0200e01088000,
    0x12412800416090811082190d0200c01088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_31 :
    ∀ b c d : ℕ, 31 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*31+v*b+p*c+q*d)%56 = (1+31+b+c+d)%56 := by
  exact six_cert 56 31 [0x89,
    0x920a0402440600490d80412202010090812414082430091080102434010402000412800416090812414080810610082c00580486402000414400416012c02202420490502020410c004244a00140100820b00160105804b4080410002012000490502020412800500510022010080486c100105904020b0480090c100c21200908a008401a0030005800a00120020004148021900b208c018081c02042050034080b0108243041088000,
    0x12400582810486010c024304180130804000824160908124008a2810610082c10022500486080414402416012cb00024204900228a04040804884a0082c124320104860905804b60808100820009128021006800c001044201848008001243201640c804c1024002a0340a0c1218221041088000,
    0x92002c100228104860121821225000a0080400080484092080190582810610010912430098802080414400096090812412800500502020414400880013012190080010410082c005844004800864024268020244a008401a0030004030a0012002000402c81980260008434090c1018202801088000,
    0x809,
    0x24804840920184100225004160a0402430098082ca20121820104320121024806104a0014002442810416092194400880802080410c840804100124128005000d0080114080810510010580584010402086410402430090818081f868020244a00840100c20865800a001200243040608188022002401088000,
    0x2482486090812410022500610082c00582810013090594402190012c804024204904a00c20084004880228a04124324161100864004b201048608200801013205c1a0080912802018490cc001218201648008001020002201088000,
    0x490090ca00024230022004260808068020244a0090c10183000402ca001200200041088000,
    0x1304c008801044283048609219280210043408059600280048008000,
    0x24804900908040007030024304060821900c20244a00840100b200841088000,
    0x20c121820304c008801243201843408091280201641088000,
    0x12402420490090c110024204904180a0012802430082c10202420182030011080a0043220040308060680202441088000,
    0xc9,
    0x24804840920921824204900910121928004160908068809801000864340805000c204041088000,
    0x12400480442034490c8101013201841088000,
    0x12402430210090812412800486082c90c02422202040410c807001a201001088000,
    0x109,
    0x1241280041609081108219028200c01088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_32 :
    ∀ b c d : ℕ, 32 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*32+v*b+p*c+q*d)%56 = (1+32+b+c+d)%56 := by
  exact six_cert 56 32 [0x89,
    0x2482486090812414080810090812414080810416002c121824864a0014010082416412c12102482810102086002442500083092184402010482c825804460800908124140808104a0014014400418400892190082416412d0201040008048001211401080208c010850010442c00500090012432416426081a8004204c042080a8140243041088000,
    0x490022892184080484092082c140804884860121821225000a00105900820960920860140808104a00140005224861100105900820960111820024201225004200814102f14004180b0010432400482c81180d0240840500841218203041088000,
    0x4904240921940804840920122024328100c20121024830800228a0403082500490c90c021824161100825824204904a00140140806105100220101a2486482d004104b0010410002010c80484d0040489401060206e00c450018002486500090590002048106090c1108202601088000,
    0x4900c20848124328100830121024806104a00140140804180148921820b8010c020825900821900908180b4010122500411084c102100866000b00120b2400486080c1012021041088000,
    0x124024804840920848009024860228a04024204904a0014010c204885020204124324164240102104b4010402012101480270d00404894010802040090cd001800241650009001000202201088000,
    0x809,
    0x490092012102482486090812410900488486092192800500482c1210248042642401091280243008609059060048404e009401100442d00404892190802032003c10590042c0041088000,
    0x12402420490202010912800486432010582182810090840080c001328304860821901225004200807020b240841088000,
    0x12418082486432012118011002430406080682432d0040489401080241641088000,
    0x2482190090c106021204840920864121824864a0010582422182600411080990432026003000290122500482c8000,
    0x10c9,
    0x12402480484092012202432500082c121024804244a00921820b0430090806400b80d020864400808800a044041088000,
    0x4900920921824204904a0010612432416486012100980442020090c9101020201201088000,
    0x2480424490c10582420d02440410c80d1008060041088000,
    0x92012402420490090c940120b04904a00921920b04840240040121900c000e01088000,
    0x248248609081108219006005041088000,
    0x2480490490c9058040243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_33 :
    ∀ b c d : ℕ, 33 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*33+v*b+p*c+q*d)%56 = (1+33+b+c+d)%56 := by
  exact six_cert 56 33 [0x89,
    0x92092182420490502020402420490502012196802000090812414080810430010912800486510090c020b0096402000402420490502020412800500510022002438010082c0259008243021210201040280210040f001c002820640180c0010432016480080011082048050080a0418243041088000,
    0x4900228921840804840920122140808100c2012102482004502020412800500090ca2004402416012d004100804840244a008401060204e008404c1a002486402ca0012002210404c20c1218203041088000,
    0x92012202432810102012102480610022892192200418090812412800500502020414400880090c10596000096481100410082190410018080912802100411081480220086434080596002800480090c1018202401088000,
    0x124024404860228a04024204900180848124328104880121009968020244a0084010180022090c802900b300048608841200200041088000,
    0x124024204900860848024300c05020800024209820301a0080912802100410c8080418201640608021108280048008000,
    0x124024824860908124005804244a0010612432810482c86400c8048403a004c80d004420244a0092192182030402c8078204221041088000,
    0x4900920121024824860908124024328000908124109004880848921828004165020121024800b04a0014000532486082ca04121804300908124128020b009108000243041650202041440009609080dc01a8032005c0340821928021004094005901a001c01088000,
    0x809,
    0x124024321900908124024404860830109024241824304110809004320181a008091280201641088000,
    0x92092182420490486012194002500482c12400c82800490cc20120b0484030434080c0013248640480058680202441088000,
    0xc9,
    0xd10442200490c8099220204041088000,
    0x12402480484092010912430416090812412800486082c90c02420150026010c810100e001001088000,
    0x2480484040401c1219300220041088000,
    0x24824860908124128004160908110821900a000c01088000,
    0x490490c9058141243200a01088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_34 :
    ∀ b c d : ℕ, 34 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*34+v*b+p*c+q*d)%56 = (1+34+b+c+d)%56 := by
  exact six_cert 56 34 [0x89,
    0x24824860908124140824866100121024828101020921830820000908124140808104a0012214400098490c1a0120b2096486100410080484500420081700602052003081100d02486482cb001400240040008098418243041088000,
    0x18094010802130411080610d02086401490598002c0050009001218203041088000,
    0x124109024865020121024820c00180921840824400908124121804885020921900000984a00905b40101225004200810800c2034090c808820b3400401090c1400240041088000,
    0x2480430430012194080810013012102482180486010c124308104a0010582420132d00404894010802018410c80c80100416486090218002c0041088000,
    0x24804900908124105800b04a0010612430098482c10c144020960920109128020b00830a04004c24165100864104b0484050009834010442500403092194182430482c80d800f140041088000,
    0x490092010982440424490c14014082190090812412800500416002c024328104320a2004402096090808c00990d02d0040489401218203040681059004201c01088000,
    0x124024824860908124109004884a0092190c82416502012100c80d0202c106090c124325004200806820b240841088000,
    0xd02830486080c1043201840489401080241641088000,
    0x124124304840920121922004844304060807800b04864030b4010122500482c8000,
    0x10c9,
    0x124024824860908124121824864a009058088044201c090c804800c244041088000,
    0x1002034410c9101020201841088000,
    0x4904a00921920b04844404080921901a200e01088000,
    0x109,
    0x1240028243260041088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_35 :
    ∀ b c d : ℕ, 35 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*35+v*b+p*c+q*d)%56 = (1+35+b+c+d)%56 := by
  exact six_cert 56 35 [0x89,
    0x12414080810090812414080486086884802420490502090c021804860830109128004160908a0084010982044011080e01082086402c8090a0020085800a001200243041088000,
    0x920045124308100908124024428101020109824204900228a0404082000490c14008482416012c121009128021004340811001c0210490c805914020220810c001218280048008000,
    0x2480440490ca04024204900910121940808100908124021801145020204106000c0090812400580114502012192802000082c029024268020244a0084010280044010c80d000b2020050090c1018300041088000,
    0x124024404864300a04024204904a00140008a28101020921920b2120012c86412180484026434080912802100407012190052016486080c1140201e01088000,
    0x12402420490016010912800486502010588482190090812412800500091082c140804165100864004b24300908340812068020244a0082191082430402c80d0204201c01088000,
    0x12402482486090812410900116090c940106024160908124005825000a00121808a2416486010c024204904a0082c00582120490c90588482880012c121016801320541a008091243221040880059018001a01088000,
    0x920124024200e0018011090c104320244a00840100b200841088000,
    0x92012190c80484830486080c100b04865a008841280201641088000,
    0x12402420490490c12102480190490ca0002420490091012192800416090806080c0015008640400050108202441088000,
    0xc9,
    0x12402420490090c109024201a2018010c8040220204041088000,
    0x809,
    0x24824860908124128004160908110821900a000c01088000,
    0x801243205041088000,
    0x43220041088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_36 :
    ∀ b c d : ℕ, 36 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*36+v*b+p*c+q*d)%56 = (1+36+b+c+d)%56 := by
  exact six_cert 56 36 [0x89,
    0x24824860908124140824864240121024828101020921884824400908124140808104860121821225000a00905904b0490502020410581090490c14014402416412c12102482810102012212800486510090c120b209641101211401080207c042081c81402064090c9059028003a00445001800243041088000,
    0x2480114490c204024204900910a0412201090090812410582810102012192800500082ca20104b0122500420088410200034010c802920b20200010a0c1218203041088000,
    0x920910124328100908124024404865020106024204904a00140140804185100921920b00b0412c02210c80484d00404894010442044007012191402416506090c1018201e01088000,
    0x4900860848124328101020121024804244a0082c14082486082ca20121820960908124128005000910a04024328804000102104b2430090804cb4010122500420082190250830482c80c101a001c01088000,
    0x920124024204904a0014010581090490c90594400880412c12100d00180d0044209401243243040609059004201a01088000,
    0x2480490424010912802430082ca04024201400264110884104325004200806020b240841088000,
    0x490016106090c1108248640489401080241641088000,
    0x92086412430424090886080c10132086402834010122500482c8000,
    0x10c9,
    0x490092012102480424490c105824200f001a010c8841008044041088000,
    0x24804904a00921920b048401800689219108200e01088000,
    0x248248609081108219006021041088000,
    0x2480490490c9058040243200a01088000,
    0x809,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_37 :
    ∀ b c d : ℕ, 37 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*37+v*b+p*c+q*d)%56 = (1+37+b+c+d)%56 := by
  exact six_cert 56 37 [0x89,
    0x2482810102012102482810090c910022004840920a0412180430490c026128004160908124140820b0016012192800500510002582420490502020412800500510082c020b0096481084802422802100450081a800c205e010c8059026003808108080418243041088000,
    0x4900910a0404080418090812408482810486092192800500482c121024810905020204128024300860905804b04842104a00840104420184088121900b2032003c20c1218203041088000,
    0x24810904300921906000980908124128005005020204144004160160025960021900908420809128021004030821901a0016506090c1018201c01088000,
    0x4904a00140008a2810490c905844000964860121084168020244a008061243200a402c80c1204201a01088000,
    0x2480484092042412800418490ca0410c801900908124128020b008301219408219051000258242108203e01108091280243040608059016001801088000,
    0x210404ca0c121824864a00840100b200841088000,
    0x42090c1018208640308091280201641088000,
    0x8410442026490c8061005202441088000,
    0xc9,
    0x2480484210401c1219220201841088000,
    0x124128004160908110821901a200c01088000,
    0x109,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_38 :
    ∀ b c d : ℕ, 38 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*38+v*b+p*c+q*d)%56 = (1+38+b+c+d)%56 := by
  exact six_cert 56 38 [0x89,
    0x2482486090812414082486424012102482810090c030020c04840920a0402442430490c94002802416412c124140808104a0010612430880482c82590440484500420081700442052008c121920b203400108078418243041088000,
    0x490090ca0402420490022892184080484092082c14080810490c140020b2880412c04894010802038005c0219005241640381021218203041088000,
    0x490424092194080484092090c021824861020940120b04904a0014014080810490c90590902096432012134010122500420080f82432030082c90c1018201a01088000,
    0x124128005004160a04020b2880432082582420132d0041109401043283048609059004201801088000,
    0x2480490090812410900424490c140120b04840280048340101224864200805820b240841088000,
    0x9200280099218208640489401080241641088000,
    0x490490c12110c10442012090cb4010122500482c8000,
    0x10c9,
    0x1240248048409201219280241601a002c1219007044041088000,
    0x1108219020202641088000,
    0x2480490490c9058040243200a01088000,
    0x43205041088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_39 :
    ∀ b c d : ℕ, 39 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*39+v*b+p*c+q*d)%56 = (1+39+b+c+d)%56 := by
  exact six_cert 56 39 [0x89,
    0x2482486090812414080810090812414082486088012102482810486012182122500082c12102482810416002c124305005100025824204905020204128004865100105804b00880908a008401032005c00a4021900b204200600070418243041088000,
    0x124024328100908124006024864880121024800b0502012192800500482c12100912802100406800a8243201640340021218203041088000,
    0x490091012194080810090812412800500502012194400880012c864024268020244a008401043202c002c90c1204201801088000,
    0x490016094002432810482c864024204904a0082c00582486482ca20004b04840265a008091280248648608059014001601088000,
    0x4900908500805041820864a00840100b200841088000,
    0x20c12182030490c8091280201641088000,
    0x12402420490090ca0002420182018010c8040680202441088000,
    0xc9,
    0x1108219220204041088000,
    0x101243203441088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_40 :
    ∀ b c d : ℕ, 40 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*40+v*b+p*c+q*d)%56 = (1+40+b+c+d)%56 := by
  exact six_cert 56 40 [0x89,
    0x2482486090812414082486488012102482810102012192800500482c82594010802034003080a8243241640341021418243041088000,
    0x12250041108061043200a482ca0c1218203041088000,
    0x4904a0012214082486482c220104b0484d004048940100c248650609059018201601088000,
    0x4cb4010122500486080c120b240841088000,
    0x12400480442430490c9401080241641088000,
    0x2182030410c80610122500482c8000,
    0x10c9,
    0x1108219013201841088000,
    0x490490c9059101243200a01088000,
    0x109,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_41 :
    ∀ b c d : ℕ, 41 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*41+v*b+p*c+q*d)%56 = (1+41+b+c+d)%56 := by
  exact six_cert 56 41 [0x89,
    0x920a04040804840920a04121824864a001058242280210041108098043201640300021418243041088000,
    0x920121940804840244a00840100b0486402ca0c1218203041088000,
    0x124128020b05020105944000960909a008091280208650608059018201401088000,
    0x990442024490c840100b200841088000,
    0x4182430410c8091280201641088000,
    0x30404c9219680202441088000,
    0xc9,
    0xd1243204041088000,
    0x1240242043200801088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_42 :
    ∀ b c d : ℕ, 42 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*42+v*b+p*c+q*d)%56 = (1+42+b+c+d)%56 := by
  exact six_cert 56 42 [0x89,
    0x2482486090812414082440090812414080810490c140120b2096500420080b00120486482c8058418243041088000,
    0x489401080208640149059218203041088000,
    0x34010442500490c90c120b240841088000,
    0x132830410c9401080241641088000,
    0x430406092190122500482c8000,
    0x10c9,
    0x1240028243244041088000,
    0x43203441088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_43 :
    ∀ b c d : ℕ, 43 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*43+v*b+p*c+q*d)%56 = (1+43+b+c+d)%56 := by
  exact six_cert 56 43 [0x89,
    0x4905020121928004160908a00840100c2086402c8050204243041088000,
    0x912802018490c8059218203041088000,
    0x68020244a0090c100b200841088000,
    0x2648609219280201641088000,
    0x110821900c202441088000,
    0xc9,
    0x43204041088000,
    0x109,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_44 :
    ∀ b c d : ℕ, 44 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*44+v*b+p*c+q*d)%56 = (1+44+b+c+d)%56 := by
  exact six_cert 56 44 [0x89,
    0x490490c12114010442012090c9059004243041088000,
    0x122500410c802920b240841088000,
    0xd0040489219080241641088000,
    0x86082190122500482c8000,
    0x10c9,
    0x43244041088000,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_45 :
    ∀ b c d : ℕ, 45 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*45+v*b+p*c+q*d)%56 = (1+45+b+c+d)%56 := by
  exact six_cert 56 45 [0x89,
    0x2802100410c8059418243041088000,
    0x244a00921900b203041088000,
    0x1108219280201641088000,
    0xc1243202441088000,
    0xc9,
    0x48641088000,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_46 :
    ∀ b c d : ℕ, 46 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*46+v*b+p*c+q*d)%56 = (1+46+b+c+d)%56 := by
  exact six_cert 56 46 [0x89,
    0x5004030921920b243041088000,
    0x1109401218241641088000,
    0x10c12432500482c8000,
    0x10c9,
    0x48641088000,
    0x109] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_47 :
    ∀ b c d : ℕ, 47 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*47+v*b+p*c+q*d)%56 = (1+47+b+c+d)%56 := by
  exact six_cert 56 47 [0x89,
    0xa00821900b243041088000,
    0x91243201641088000,
    0x43202441088000,
    0xc9,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_48 :
    ∀ b c d : ℕ, 48 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*48+v*b+p*c+q*d)%56 = (1+48+b+c+d)%56 := by
  exact six_cert 56 48 [0x89,
    0x1401243241641088000,
    0x432500482c8000,
    0x10c9,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_49 :
    ∀ b c d : ℕ, 49 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*49+v*b+p*c+q*d)%56 = (1+49+b+c+d)%56 := by
  exact six_cert 56 49 [0x89,
    0x280201641088000,
    0x48641088000,
    0xc9] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_50 :
    ∀ b c d : ℕ, 50 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*50+v*b+p*c+q*d)%56 = (1+50+b+c+d)%56 := by
  exact six_cert 56 50 [0x89,
    0x486482c8000,
    0x10c9] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_51 :
    ∀ b c d : ℕ, 51 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*51+v*b+p*c+q*d)%56 = (1+51+b+c+d)%56 := by
  exact six_cert 56 51 [0x89,
    0x1088000] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem test_56_52 :
    ∀ b c d : ℕ, 52 < b → b < c → c < d → d < 56 →
      ∃ t u v p q : ℕ, t+u+v+p+q ≤ 6 ∧ ¬(t=1 ∧ u=1 ∧ v=1 ∧ p=1 ∧ q=1) ∧
        (t+u*52+v*b+p*c+q*d)%56 = (1+52+b+c+d)%56 := by
  exact six_cert 56 52 [0x89] (by decide +kernel)

private theorem exclude_56 (A : Finset (ZMod 56)) (ha : #A = 6) (hv : IsValidMod A) : False := by
  obtain ⟨B,hb,z,o,v⟩ := six_unit (q := 7) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) A ha hv
  apply ordered_six (by decide) _ B hb z o v
  intro a b c d lo ab bc cd hi
  have up : a ≤ 52 := by omega
  interval_cases a
  · exact test_56_2 b c d ab bc cd hi
  · exact test_56_3 b c d ab bc cd hi
  · exact test_56_4 b c d ab bc cd hi
  · exact test_56_5 b c d ab bc cd hi
  · exact test_56_6 b c d ab bc cd hi
  · exact test_56_7 b c d ab bc cd hi
  · exact test_56_8 b c d ab bc cd hi
  · exact test_56_9 b c d ab bc cd hi
  · exact test_56_10 b c d ab bc cd hi
  · exact test_56_11 b c d ab bc cd hi
  · exact test_56_12 b c d ab bc cd hi
  · exact test_56_13 b c d ab bc cd hi
  · exact test_56_14 b c d ab bc cd hi
  · exact test_56_15 b c d ab bc cd hi
  · exact test_56_16 b c d ab bc cd hi
  · exact test_56_17 b c d ab bc cd hi
  · exact test_56_18 b c d ab bc cd hi
  · exact test_56_19 b c d ab bc cd hi
  · exact test_56_20 b c d ab bc cd hi
  · exact test_56_21 b c d ab bc cd hi
  · exact test_56_22 b c d ab bc cd hi
  · exact test_56_23 b c d ab bc cd hi
  · exact test_56_24 b c d ab bc cd hi
  · exact test_56_25 b c d ab bc cd hi
  · exact test_56_26 b c d ab bc cd hi
  · exact test_56_27 b c d ab bc cd hi
  · exact test_56_28 b c d ab bc cd hi
  · exact test_56_29 b c d ab bc cd hi
  · exact test_56_30 b c d ab bc cd hi
  · exact test_56_31 b c d ab bc cd hi
  · exact test_56_32 b c d ab bc cd hi
  · exact test_56_33 b c d ab bc cd hi
  · exact test_56_34 b c d ab bc cd hi
  · exact test_56_35 b c d ab bc cd hi
  · exact test_56_36 b c d ab bc cd hi
  · exact test_56_37 b c d ab bc cd hi
  · exact test_56_38 b c d ab bc cd hi
  · exact test_56_39 b c d ab bc cd hi
  · exact test_56_40 b c d ab bc cd hi
  · exact test_56_41 b c d ab bc cd hi
  · exact test_56_42 b c d ab bc cd hi
  · exact test_56_43 b c d ab bc cd hi
  · exact test_56_44 b c d ab bc cd hi
  · exact test_56_45 b c d ab bc cd hi
  · exact test_56_46 b c d ab bc cd hi
  · exact test_56_47 b c d ab bc cd hi
  · exact test_56_48 b c d ab bc cd hi
  · exact test_56_49 b c d ab bc cd hi
  · exact test_56_50 b c d ab bc cd hi
  · exact test_56_51 b c d ab bc cd hi
  · exact test_56_52 b c d ab bc cd hi

lemma descend (h1 : H1) (h2 : H2) (h3 : H3) (s : ℕ) (hs : 2 ≤ s)
    (j : ℕ) (hj : 1 ≤ j) :
    6 ≤ s+j+1 → ∀ A : Finset (ZMod (2*(2^j*(2^s-1)))), #A = s+j+1 →
    IsValidMod A → Set.InjOn (fun a => 2*a) (A : Set (ZMod (2*(2^j*(2^s-1))))) → False := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [pow_one]
    intro size A ha hv hi
    have hs4 : 4 ≤ s := by omega
    let M := 2^s-1
    have hm : 0 < M := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
    obtain ⟨p,hp⟩ := unbalanced_even h1 hs (le_refl 1) size (by omega) (by rw [pow_one]) (by omega) A ha hv hi
    have big : 2*M < 2^(#A-1) := by
      rw [ha,Nat.add_sub_cancel,pow_succ]
      dsimp [M] at *
      omega
    obtain ⟨B,hb,vb,ib,e,c,x,ie,he,hx,form⟩ := parity_peel (by omega : 0 < 2*M) A hv hi big p hp
    obtain ⟨z,ez,_,miss⟩ := lift_hole B (by omega) e ie he c x hx A form hv hi
    have hz : ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) z ≠ 0 := by
      have proj : ZMod.castHom (dvd_mul_left (2*M) 2) (ZMod (2*M)) x = z :=
        ie ((he x).trans ez.symm)
      rw [bit_factor (by omega) (dvd_mul_right 2 M),proj] at hx
      exact hx
    exact terminal h2 h3 hs4 rfl hm B (by omega) vb ib z hz (by simpa using miss 1 (by decide))
  | succ j hj ih =>
    intro size
    by_cases small : s+(j+1)+1 = 6
    · have cases : (s=2 ∧ j=2) ∨ (s=3 ∧ j=1) := by omega
      rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · intro A ha hv _
        exact exclude_48 A ha hv
      · intro A ha hv _
        exact exclude_56 A ha hv
    intro A ha hv hi
    have hp : 1 < 2^s := one_lt_pow₀ (by decide) (by omega)
    have hm : 0 < 2^(j+1)*(2^s-1) := Nat.mul_pos (by positivity) (by omega)
    obtain ⟨p,hp'⟩ := unbalanced_even h1 hs (by omega : 1 ≤ j+1) size (by omega) rfl hm A ha hv hi
    have big : 2^(j+1)*(2^s-1) < 2^(#A-1) := by
      rw [ha,Nat.add_sub_cancel,add_comm s,pow_add 2 (j+1) s]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    obtain ⟨B,hb,vb,ib,_⟩ := parity_peel hm A hv hi big p hp'
    have size : #B = s+j+1 := by omega
    have recstep : ∀ D : Finset (ZMod (2^(j+1)*(2^s-1))), #D = s+j+1 →
        IsValidMod D → Set.InjOn (fun a => 2*a) (D : Set (ZMod (2^(j+1)*(2^s-1)))) → False := by
      rw [pow_succ',mul_assoc]
      exact ih (by omega)
    exact recstep B size vb ib

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H3_R1.H1 := by
  intro h1 h2 h3 n v hn hv cap
  have pos : 1 ≤ v := by
    by_contra! h
    rw [show v = 0 by omega] at cap
    norm_num at cap
    omega
  have eq : 2^n-2^v = 2^v*(2^(n-v)-1) := by
    rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le (by omega : v ≤ n)]
  rw [eq]
  intro A ha _ hi _ valid
  exact descend h1 h2 h3 (n-v) (by omega) v pos (by omega) A (by omega) valid hi

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1
