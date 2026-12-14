import OMAReductions.R_oeis_a259542_R1

-- Step oeis-a259542.R1.H3 of reduction oeis-a259542.R1.
-- The body below is the ACCEPTED root proof proofs/oeis-a259542.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a259542, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a259542).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).
/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @PieLord757 (upstream commit b41e989c4f80c0a9a913f3d0981520ec47796043).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a259542.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/


namespace RowSize
open OMA.S_oeis_a259542

def T : ℕ → ℕ
| 0 => 0
| k+1 => T k + k+1
lemma T_twice (k : ℕ) : 2*T k = k*(k+1) := by induction k with | zero => rfl | succ k ih => unfold T; nlinarith
lemma Tmono : StrictMono T := strictMono_nat_of_lt_succ fun n => by simp [T]
lemma row (x : ℕ) : ∃ k, T k ≤ x ∧ x < T (k+1) := by
  have h : ∃ n, x < T n := ⟨x+1,by nlinarith [T_twice (x+1)]⟩
  generalize he : Nat.find h = n
  have hn := Nat.find_spec h
  rw [he] at hn
  cases n with
  | zero => simp [T] at hn
  | succ k => exact ⟨k,Nat.le_of_not_gt (Nat.find_min h (by omega : k < Nat.find h)),hn⟩
def cell (k t : ℕ) : ℕ := T (k+1) - (t+1)
lemma cell_spec {k t : ℕ} (h : t ≤ k) : T k ≤ cell k t ∧ cell k t < T (k+1) ∧ cell k t + t+1 = T (k+1) := by simp only [cell,T]; omega
lemma cell_unique {k l t u : ℕ} (ht : t ≤ k) (hu : u ≤ l) (he : cell k t = cell l u) : k = l ∧ t = u := by
  have ha := cell_spec ht
  have hb := cell_spec hu
  have hkl : k = l := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have hh : T (k+1) ≤ T l := Tmono.monotone (by omega); omega
    · have hh : T (l+1) ≤ T k := Tmono.monotone (by omega); omega
  subst l; exact ⟨rfl, by omega⟩
def chunk (P : ℕ → Prop) [DecidablePred P] (N : ℕ) := (Finset.range N).filter P
lemma mono_count (V : ℕ → Prop) [DecidablePred V] : Monotone (fun n => (chunk V n).card) := fun _ _ hij => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hij))
def Rule (g : ℕ → ℕ) := ∀ n y k, g n+y+1 = T k → (∀ i ≤ n, g i ≠ y) → g (n+1) ≤ y
lemma succ_map (g : ℕ → ℕ) (hi : Function.Injective g) (hg : Rule g) :
    ∃ s : ℕ → ℕ, Function.Injective s ∧ ∀ x y k, x ∈ Set.range g → x+y+1 = T k → y < s x → y ∈ Set.range g := by
  classical
  let s (x : ℕ) := if hx : x ∈ Set.range g then g (Classical.choose hx+1) else x
  have hs (i : ℕ) : s (g i) = g (i+1) := by
    have hx : g i ∈ Set.range g := ⟨i,rfl⟩
    simp only [s,dif_pos hx,hi (Classical.choose_spec hx)]
  have hmiss {x : ℕ} (hx : x ∉ Set.range g) : s x = x := dif_neg hx
  refine ⟨s,?_,?_⟩
  · intro x y he
    by_cases hx : x ∈ Set.range g <;> by_cases hy : y ∈ Set.range g
    · rcases hx with ⟨i,rfl⟩; rcases hy with ⟨j,rfl⟩
      rw [hs,hs] at he
      exact congrArg g (Nat.succ.inj (hi he))
    · rcases hx with ⟨i,rfl⟩; rw [hs,hmiss hy] at he; exact (hy ⟨_,he⟩).elim
    · rcases hy with ⟨i,rfl⟩; rw [hs,hmiss hx] at he; exact (hx ⟨_,he.symm⟩).elim
    · simpa only [hmiss hx,hmiss hy] using he
  · rintro x y k ⟨n,rfl⟩ he hl
    rw [hs] at hl
    by_contra h
    exact (Nat.not_le_of_gt hl) (hg n y k he (fun i _ h' => h ⟨i,h'⟩))
lemma pair_rule {V : ℕ → Prop} {s : ℕ → ℕ} (h : ∀ x y k, V x → x+y+1 = T k → y < s x → V y)
    (k t : ℕ) (ht : t ≤ k) (hv : V (cell k t)) (hn : t+k+2 < s (cell k t)) : V t ∧ V (t+k+2) := by
  have hc := (cell_spec ht).2.2
  refine ⟨h _ _ _ hv hc (by omega),h _ _ (k+2) hv ?_ hn⟩
  change _ = T (k+1)+(k+1)+1
  omega
lemma seed_card {V : ℕ → Prop} [DecidablePred V] {s : ℕ → ℕ} (hs : Function.Injective s) (h : ∀ x y k, V x → x+y+1 = T k → y < s x → V y)
    {m : ℕ} (hm : ¬V m) : ∃ M, 8 ≤ (chunk (fun x => ¬V x) M).card := by
  classical
  let F := (Finset.range (m+9)).image (fun i => cell (m+i) m)
  have hcard : F.card = m+9 := by
    have hi : Function.Injective (fun i => cell (m+i) m) := fun i j he => by have := (cell_unique (Nat.le_add_right _ _) (Nat.le_add_right _ _) he).1; omega
    simp [F,Finset.card_image_of_injective _ hi]
  let M := T (2*m+9)
  refine ⟨M,?_⟩
  have hin (x : ℕ) (hx : x ∈ F) : x < M ∧ (V x → s x ≤ m) := by
    rcases Finset.mem_image.mp hx with ⟨j,hj,rfl⟩
    rcases cell_spec (Nat.le_add_right m j) with ⟨_,h1,h2⟩
    exact ⟨lt_of_lt_of_le h1 (Tmono.monotone (by have := Finset.mem_range.mp hj; omega)), fun hx => by by_contra! hl; exact hm (h _ _ _ hx h2 hl)⟩
  have h0 := Finset.card_filter_add_card_filter_not (s := F) V
  have h1 : (F.filter (fun x => ¬V x)).card ≤ (chunk (fun x => ¬V x) M).card := Finset.card_le_card (by
    intro x hx; rcases Finset.mem_filter.mp hx with ⟨hx,hn⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hin _ hx).1,hn⟩)
  have h2 : (F.filter V).card ≤ m+1 := by
    rw [← Finset.card_image_of_injective _ hs]; apply le_trans (Finset.card_le_card (t := Finset.range (m+1)) _) (Finset.card_range _).le
    intro y hy; rcases Finset.mem_image.mp hy with ⟨x,hx,rfl⟩; rcases Finset.mem_filter.mp hx with ⟨hx,h⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hin _ hx).2 h))
  omega
lemma loss (V : ℕ → Prop) [DecidablePred V] (s : ℕ → ℕ) (hs : Function.Injective s)
    (hg : ∀ k t, t ≤ k → V (cell k t) → t+k+2 < s (cell k t) → V t ∧ V (t+k+2)) (K B : ℕ) :
    (∑ k ∈ Finset.range K, (chunk (fun t => ¬V t) (k+1)).card) + (chunk V B).card * ((chunk (fun t => ¬V t) K).card - (2*B+2)) ≤ (chunk (fun t => ¬V t) (T K)).card + (2*K+2) := by
  classical
  let D := chunk (fun t => ¬V t)
  let A (k : ℕ) := (D (k+1)).image (cell k)
  let U := (Finset.range K).biUnion A
  have hmem {k t : ℕ} (h : t ∈ D (k+1)) : t ≤ k ∧ ¬ V t := by simpa [D,chunk,Nat.lt_succ_iff] using h
  have hU : U.card = ∑ k ∈ Finset.range K, (D (k+1)).card := by
    rw [Finset.card_biUnion (s := Finset.range K) (t := A)]
    · apply Finset.sum_congr rfl
      intro k _
      exact Finset.card_image_of_injOn (fun x hx y hy he => (cell_unique (hmem hx).1 (hmem hy).1 he).2)
    · intro k hk l hl hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases Finset.mem_image.mp hx with ⟨t,ht,rfl⟩
      rcases Finset.mem_image.mp hy with ⟨u,hu,he⟩
      exact hne (cell_unique (hmem ht).1 (hmem hu).1 he.symm).1
  let P := chunk V B ×ˢ (D K \ Finset.range (2*B+2))
  let f (p : ℕ × ℕ) := cell (p.2-p.1-2) p.1
  have hp {p : ℕ × ℕ} (h : p ∈ P) : p.1 < B ∧ V p.1 ∧ 2*B+2 ≤ p.2 ∧ p.2 < K ∧ ¬V p.2 := by simpa [P,D,chunk,and_comm,and_left_comm,and_assoc] using h
  have hj {p : ℕ × ℕ} (h : p ∈ P) : p.1 ≤ p.2-p.1-2 := by have := hp h; omega
  have hP : P.card ≤ (P.image f).card := by
    apply le_of_eq
    symm
    apply Finset.card_image_of_injOn
    intro p h q h' he
    have h1 := cell_unique (hj h) (hj h') he
    have := hp h; have := hp h'
    exact Prod.ext h1.2 (by omega)
  have hdis : Disjoint U (P.image f) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p,hp',he⟩ := Finset.mem_image.mp hy
    have heq := (cell_unique (hj hp') (hmem ht).1 he).2
    exact (hmem ht).2 (heq ▸ (hp hp').2.1)
  let F := U ∪ P.image f
  have hF {x : ℕ} (hx : x ∈ F) : x < T K ∧ (V x → s x ≤ 2*K+1) := by
    suffices hb : ∃ k < K, ∃ t ≤ k, cell k t = x ∧ ¬ (V t ∧ V (t+k+2)) by
      rcases hb with ⟨k,hk,t,ht,rfl,hn⟩
      have hh : T (k+1) ≤ T K := Tmono.monotone hk
      exact ⟨lt_of_lt_of_le (cell_spec ht).2.1 hh,fun hv => by by_contra! h; exact hn (hg _ _ ht hv (by omega))⟩
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_biUnion.mp h with ⟨k,hk,h⟩
      rcases Finset.mem_image.mp h with ⟨t,ht,rfl⟩
      exact ⟨k,Finset.mem_range.mp hk,t,(hmem ht).1,rfl,fun h => (hmem ht).2 h.1⟩
    · rcases Finset.mem_image.mp h with ⟨p,hp',rfl⟩
      have h := hp hp'
      exact ⟨_,by omega,_,hj hp',rfl,fun hv => h.2.2.2.2 (by convert hv.2 using 1 ; omega)⟩
  have hcard : F.card ≤ (D (T K)).card + (2*K+2) := by
    rw [← Finset.card_filter_add_card_filter_not (s := F) (fun t => ¬V t)]
    apply Nat.add_le_add
    · exact Finset.card_le_card (by intro x hx; obtain ⟨hx,hn⟩ := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hF hx).1,hn⟩)
    · let L := F.filter (fun x => ¬¬ V x)
      change L.card ≤ _
      calc L.card = (L.image s).card := (Finset.card_image_of_injective _ hs).symm
           _ ≤ (Finset.range (2*K+2)).card := Finset.card_le_card (by intro x hx; rcases Finset.mem_image.mp hx with ⟨v,hv,rfl⟩; rcases Finset.mem_filter.mp hv with ⟨hh,hn⟩; exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hF hh).2 (not_not.mp hn))))
           _ = _ := Finset.card_range _
  change (U ∪ P.image f).card ≤ _ at hcard
  rw [Finset.card_union_of_disjoint hdis,hU] at hcard
  apply le_trans _ hcard
  apply Nat.add_le_add_left
  apply le_trans _ hP
  rw [Finset.card_product]
  apply Nat.mul_le_mul_left
  simpa using Finset.le_card_sdiff (s := Finset.range (2*B+2)) (t := D K)
lemma count_pairs (N : ℕ) (V : ℕ → Prop) [DecidablePred V] (s : ℕ → ℕ) (hs : Function.Injective s)
    (hg : ∀ k t, t ≤ k → V (cell k t) → t+k+2 < s (cell k t) → V t ∧ V (t+k+2)) :
    (chunk V (T N)).card ≤ 2*N+2 + (chunk V (2*N+2)).card^2 := by
  classical
  choose r hr using row
  let c (x : ℕ) := T (r x+1)-(x+1)
  have hc (x : ℕ) : c x ≤ r x ∧ cell (r x) (c x) = x := by have := hr x; simp only [T,cell,c] at *; omega
  let F := chunk V (T N)
  let small := F.filter (fun x => s x ≤ 2*N+1)
  let large := F.filter (fun x => ¬s x ≤ 2*N+1)
  have hF : small.card + large.card = F.card := Finset.card_filter_add_card_filter_not _
  have hs' : small.card ≤ 2*N+2 := by
    calc small.card = (small.image s).card := (Finset.card_image_of_injective _ hs).symm
         _ ≤ (Finset.range (2*N+2)).card := Finset.card_le_card (by
            intro y hy; rcases Finset.mem_image.mp hy with ⟨x,hx,rfl⟩
            exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega))
         _ = _ := Finset.card_range _
  let S := chunk V (2*N+2)
  let f (x : ℕ) := (c x,c x+r x+2)
  have hin (x : ℕ) (hx : x ∈ large) : x < T N ∧ V x ∧ 2*N+1 < s x := by
    simpa [large,F,chunk,not_le,and_assoc,and_comm,and_left_comm] using hx
  have hi : Set.InjOn f large := by
    intro x hx y hy he
    have hh1 : c x = c y := congrArg Prod.fst he
    have hh2 : c x + r x+2 = c y +r y+2 := congrArg Prod.snd he
    have heq : r x = r y := by omega
    rw [← (hc x).2,heq,hh1,(hc y).2]
  have hl : large.card ≤ S.card^2 := by
    calc large.card = (large.image f).card := (Finset.card_image_of_injOn hi).symm
         _ ≤ (S ×ˢ S).card := Finset.card_le_card (by
           intro y hy; rcases Finset.mem_image.mp hy with ⟨x,hx,rfl⟩
           rcases hin x hx with ⟨h0,h1,h2⟩
           have hb : r x < N := Tmono.lt_iff_lt.mp (lt_of_le_of_lt (hr x).1 h0)
           have hcx := (hc x).1
           have hh := hg (r x) (c x) hcx (by rwa [(hc x).2]) (by rw [(hc x).2]; omega)
           change (c x,c x+r x+2) ∈ S ×ˢ S
           exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),hh.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),hh.2⟩⟩)
         _ = S.card^2 := by simp [pow_two]
  change F.card ≤ _ + S.card^2
  omega

lemma power_vs_exp (r : ℕ) : ∃ C : ℕ, ∀ e : ℕ, (e+1)^r ≤ C * 2^e := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt r (by norm_num : (1:ℝ) < 2)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨(N+2)^r+2, fun e => ?_⟩
  by_cases he : N ≤ e+1
  · have hx := hN (e+1) he
    change (((e+1 : ℕ) : ℝ)^r / 2^(e+1)) < 1 at hx
    rw [div_lt_one (by positivity),pow_succ] at hx
    have hcast : (e+1)^r < 2^e * 2 := by exact_mod_cast hx
    exact hcast.le.trans (by rw [Nat.mul_comm (2^e)]; exact Nat.mul_le_mul_right _ (by omega))
  · exact (Nat.pow_le_pow_left (by omega : e+1 ≤ N+2) _).trans (by
      have hx : 1 ≤ (2:ℕ)^e := Nat.one_le_pow _ _ (by decide)
      nlinarith [Nat.mul_le_mul_left ((N+2)^r+2) hx])
lemma tau_subpower (r : ℕ) : ∃ C : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card^r ≤ C*n := by
  obtain ⟨D,hD⟩ := power_vs_exp r
  let B := 2^r
  let f (p : ℕ) := if p < B then max 1 D else 1
  refine ⟨(max 1 D)^B, fun n hn => ?_⟩
  have hl (p : ℕ) (hp : p ∈ n.primeFactors) : (n.factorization p+1)^r ≤ f p * p^(n.factorization p) := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    let e := n.factorization p
    change (e+1)^r ≤ f p * p^e
    by_cases h : p < B
    · simp only [f,if_pos h]
      exact (hD e).trans (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_left hprime.two_le _))
    · simp only [f,if_neg h,one_mul]
      calc (e+1)^r ≤ ((2:ℕ)^e)^r := Nat.pow_le_pow_left (by have := @Nat.lt_two_pow_self e; omega) _
           _ = B^e := by simp [B,←pow_mul,Nat.mul_comm]
           _ ≤ p^e := Nat.pow_le_pow_left (by omega) _
  rw [Nat.card_divisors hn.ne',←Finset.prod_pow]
  calc _ ≤ ∏ p ∈ n.primeFactors, (f p * p^(n.factorization p)) := Finset.prod_le_prod' hl
       _ = (∏ p ∈ n.primeFactors, f p) * n := by rw [Finset.prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn.ne']
       _ ≤ _ := Nat.mul_le_mul_right _ (by
         have hfu : (∏ p ∈ Finset.range B, f p) = ∏ p ∈ n.primeFactors ∪ Finset.range B, f p := Finset.prod_subset (by simp) (by
           intro p hp hp'; have := Finset.mem_range.not.mp hp'; simp [f,this])
         calc (∏ p ∈ n.primeFactors, f p) ≤ ∏ p ∈ n.primeFactors ∪ Finset.range B, f p := Finset.prod_le_prod_of_subset_of_one_le (by simp) (by intros; omega) (by intro p hp hpn; simp only [f]; split <;> omega)
              _ = ∏ p ∈ Finset.range B, f p := hfu.symm
              _ = (max 1 D)^B := by
                calc _ = ∏ _p ∈ Finset.range B, max 1 D := Finset.prod_congr rfl (fun p hp => if_pos (Finset.mem_range.mp hp))
                     _ = _ := by simp)

lemma first_tri (x b : ℕ) (hb : x < T b) : ∃ j ≤ b, x < T j ∧ T j ≤ x+j := by
  let h : ∃ n, x < T n := ⟨b,hb⟩
  refine ⟨Nat.find h,Nat.find_min' h hb,Nat.find_spec h,?_⟩
  generalize he : Nat.find h = j
  cases j with
  | zero => simp [T]
  | succ j =>
    have hmin : T j ≤ x := Nat.le_of_not_gt (Nat.find_min h (by omega : j < Nat.find h))
    simp only [T]; omega
lemma records (g : ℕ → ℕ) (h0 : g 0 = 0) (inj : Function.Injective g) (greedy : Rule g)
    (K : ℕ) (hK : 0 < K) : ∃ u : Fin K → ℕ, Function.Injective u ∧ (∀ i, u i ≤ 320*K^2) ∧
      ∀ i, ∃ f : Fin K → ℕ, Function.Injective f ∧ ∀ j, f j < 64*K^2 ∧ f j ∈ Set.range g ∧ ∃ l, u i + f j + 1 = T l := by
  have step (i : Fin K) : ∃ n, let M := 256*K^2+64*K*i.val; g n ≤ M ∧ M < g (n+1) ∧ g (n+1) ≤ M+64*K ∧ ∀ j ≤ n, g j ≤ M := by
    let M := 256*K^2+64*K*i.val
    have hun : ∃ n, M < g n := by
      by_contra! h
      let f (i : Fin (M+2)) : Fin (M+1) := ⟨g i,(Nat.lt_succ_of_le (h i))⟩
      have hi : Function.Injective f := fun a b hab => Fin.ext (inj (congrArg Fin.val hab))
      have hc := Fintype.card_le_of_injective f hi
      simp at hc
    let n := Nat.find hun
    have hx : M < g n := Nat.find_spec hun
    have hz : n ≠ 0 := by intro h; rw [h,h0] at hx; omega
    obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hall (j : ℕ) (hj : j ≤ p) : g j ≤ M := Nat.le_of_not_gt (Nat.find_min hun (by change j < n; omega))
    have hprev := hall p le_rfl
    have hM : M ≤ 320*K^2 := by dsimp [M]; nlinarith [Nat.mul_le_mul_left (64*K) i.isLt.le]
    have hb : M+g p+1 < T (64*K) := by nlinarith [T_twice (64*K),sq_pos_of_pos hK]
    obtain ⟨l,hl,hlo,hhi⟩ := first_tri (M+g p+1) _ hb
    let y := T l - (g p+1)
    have hy : g p + y+1 = T l := by dsimp [y]; omega
    have hgt : M < y := by dsimp [y]; omega
    refine ⟨p,hprev,by simpa [hp] using hx,?_,hall⟩
    have hg := greedy p y l hy (fun j hj => by have := hall j hj; omega)
    omega
  choose n hn using step
  let u (i : Fin K) := g (n i)
  refine ⟨u,?_,?_,?_⟩
  · intro i j he
    have hn' : n i = n j := inj he
    have ha := hn i
    have hb := hn j
    dsimp at ha hb
    rw [hn'] at ha
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · have := Nat.mul_le_mul_left (64*K) h; nlinarith
    · exact h
    · have := Nat.mul_le_mul_left (64*K) h; nlinarith
  · intro i; have := (hn i).1; dsimp [u]; nlinarith [Nat.mul_le_mul_left (64*K) i.isLt.le]
  · intro i
    have hu : u i ≤ 320*K^2 := by have := (hn i).1; dsimp [u]; nlinarith [Nat.mul_le_mul_left (64*K) i.isLt.le]
    obtain ⟨l,hl,hlo,hhi⟩ := first_tri (u i) (26*K) (by nlinarith [T_twice (26*K),sq_pos_of_pos hK])
    let f (j : Fin K) := T (l+j.val) - (u i + 1)
    have hf (j : Fin K) : u i + f j + 1 = T (l+j.val) := by have := Tmono.monotone (Nat.le_add_right l j.val); dsimp [f]; omega
    refine ⟨f,?_,fun j => ?_⟩
    · intro j b he
      have hh := hf j
      rw [he,hf] at hh
      exact Fin.ext (by have := Tmono.injective hh; omega)
    · have hb : f j < 64*K^2 := by
        have hj := j.isLt
        have := hf j
        nlinarith [T_twice (l+j.val),T_twice l,Nat.mul_le_mul hl hj.le,Nat.mul_le_mul hj.le hj.le,sq_pos_of_pos hK,Nat.mul_le_mul_left K (by omega : 1 ≤ K)]
      refine ⟨hb,?_,l+j.val,hf j⟩
      by_contra h
      have hg := greedy (n i) (f j) (l+j.val) (hf j) (fun b _ he => h ⟨b,he⟩)
      have := (hn i).2.1
      nlinarith [sq_pos_of_pos hK,Nat.zero_le (64*K*i.val)]
lemma common_bound (G : Finset ℕ) {x z : ℕ} (h : x < z) (hg : ∀ w ∈ G, ∃ j l, T j = x+w+1 ∧ T l = z+w+1) : G.card ≤ (2*(z-x)).divisors.card := by
  classical
  have h' (w : ℕ) : ∃ j l, w ∈ G → T j = x+w+1 ∧ T l = z+w+1 := by
    by_cases hw : w ∈ G
    · rcases hg w hw with ⟨j,l,hjl⟩; exact ⟨j,l,fun _ => hjl⟩
    · exact ⟨0,0,by tauto⟩
  choose j l hl using h'
  let f (w : ℕ) := l w - j w
  have he (w : ℕ) (hw : w ∈ G) : 0 < f w ∧ f w*(l w+j w+1)=2*(z-x) := by
    rcases hl w hw with ⟨hj,hl⟩
    have hlt : j w < l w := Tmono.lt_iff_lt.mp (by omega)
    have hf : l w = f w + j w := by dsimp [f]; omega
    have he := T_twice (l w)
    have he' := T_twice (j w)
    have hx := Nat.sub_add_cancel h.le
    rw [hl,hf] at he
    rw [hj] at he'
    constructor
    · dsimp [f]; omega
    · rw [hf]; nlinarith
  calc G.card = (G.image f).card := (Finset.card_image_of_injOn (by
          intro w hw v hv hh
          change f w = f v at hh
          have h1 := he w hw
          have h2 := he v hv
          have hs : l w + j w+1 = l v+j v+1 := Nat.eq_of_mul_eq_mul_left h1.1 (by rw [h1.2,hh,h2.2])
          have h3 := hl w hw
          have h4 := hl v hv
          dsimp [f] at *
          have hj : j w = j v := by omega
          rw [hj] at h3; omega)).symm
       _ ≤ _ := Finset.card_le_card (by
         intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
         exact Nat.mem_divisors.mpr ⟨⟨_,(he w hw).2.symm⟩,by omega⟩)
lemma covering (K D : ℕ) (hk : K > 0) (hd : D > 0) (F : ℕ → Finset ℕ) (S : Finset ℕ)
    (hS : ∀ i < K, F i ⊆ S) (hK : ∀ i < K, K ≤ (F i).card)
    (hD : ∀ i < K, ∀ j < i, (F i ∩ F j).card ≤ D) : K^2 ≤ 4*D*S.card := by
  classical
  let m := (K-1)/(2*D) + 1
  have hm : m ≤ K := by have := Nat.div_le_self (K-1) (2*D); dsimp [m]; omega
  have hlow : K ≤ 2*D*m := by dsimp [m]; have := Nat.mod_add_div (K-1) (2*D); have := Nat.mod_lt (K-1) (by omega : 0 < 2*D); nlinarith [Nat.sub_add_cancel hk]
  have hhigh {i : ℕ} (hi : i < m) : 2*(i*D) < K := by
    have hi' : i ≤ (K-1)/(2*D) := by change i < _+1 at hi; omega
    have := (Nat.le_div_iff_mul_le (by omega : 0 < 2*D)).mp hi'
    nlinarith [Nat.sub_add_cancel hk]
  let U (i : ℕ) := (Finset.range i).biUnion F
  have hu : ∀ i ≤ m, i*K ≤ 2*(U i).card := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hi' : i < m := by omega
      have hsub : F i ∩ U i ⊆ (Finset.range i).biUnion (fun j => F i ∩ F j) := by
        intro x hx; rcases Finset.mem_inter.mp hx with ⟨hf,hx⟩
        rcases Finset.mem_biUnion.mp hx with ⟨j,hj,hx⟩
        exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_inter.mpr ⟨hf,hx⟩⟩
      have bound : (F i ∩ U i).card ≤ i*D := by
        calc _ ≤ _ := Finset.card_le_card hsub
             _ ≤ _ := Finset.card_biUnion_le
             _ ≤ ∑ _j ∈ Finset.range i, D := Finset.sum_le_sum (fun j hj => hD i (by omega) j (Finset.mem_range.mp hj))
             _ = _ := by simp
      have hsum := Finset.card_union_add_card_inter (F i) (U i)
      have hre : U (i+1) = F i ∪ U i := by simp [U,Finset.range_add_one]
      rw [hre]
      have := hK i (by omega); have := hhigh hi'; have := ih hi'.le
      nlinarith
  have hcard : (U m).card ≤ S.card := Finset.card_le_card (by
    intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i,hi,hx⟩
    exact hS i (lt_of_lt_of_le (Finset.mem_range.mp hi) hm) hx)
  have := hu m le_rfl
  nlinarith [Nat.mul_le_mul_left K hlow,Nat.mul_le_mul_left (2*D) (hu m le_rfl),Nat.mul_le_mul_left (4*D) hcard]
lemma record_bound {g : ℕ → ℕ} (hz : g 0 = 0) (inj : Function.Injective g) (rule : Rule g) (K : ℕ) (hK : 0 < K)
    [DecidablePred (· ∈ Set.range g)] : K^2 ≤ 4*(Finset.range (641*K^2+1)).sup (fun n => n.divisors.card) * (chunk (· ∈ Set.range g) (64*K^2)).card := by
  classical
  obtain ⟨u,hu,h0,h1⟩ := records g hz inj rule K hK
  choose f hf hg using h1
  let G (i : Fin K) := Finset.univ.image (f i)
  let F (i : ℕ) := if h : i < K then G ⟨i,h⟩ else ∅
  let D := (Finset.range (641*K^2+1)).sup (fun n => n.divisors.card)
  have hD {x : ℕ} (hx : x ≤ 641*K^2) : x.divisors.card ≤ D := Finset.le_sup (f := (fun n : ℕ => n.divisors.card)) (Finset.mem_range.mpr (by omega))
  have hd := hD (x := 1) (by nlinarith [sq_pos_of_pos hK]); simp at hd
  apply covering _ _ hK hd F
  · intro i hi x hx
    simp only [F,dif_pos hi,G,Finset.mem_image] at hx
    obtain ⟨j,hj,rfl⟩ := hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hg _ _).1,(hg _ _).2.1⟩
  · intro i hi; simp [F,hi,G,Finset.card_image_of_injective _ (hf _)]
  · intro i hi j hj
    have hj' : j < K := by omega
    let I : Fin K := ⟨i,hi⟩
    let J : Fin K := ⟨j,hj'⟩
    have hne : u I ≠ u J := fun h => (by have := congrArg Fin.val (hu h); dsimp [I,J] at this; omega)
    have hedge {i : Fin K} {w : ℕ} (hw : w ∈ G i) : ∃ l, T l = u i + w+1 := by
      rcases Finset.mem_image.mp hw with ⟨j,hj,rfl⟩
      obtain ⟨l,hl⟩ := (hg i j).2.2
      exact ⟨l,hl.symm⟩
    simp only [F,dif_pos hi,dif_pos hj']
    change (G I ∩ G J).card ≤ D
    have hh {i j : Fin K} (h : u i < u j) : (G i ∩ G j).card ≤ D := by
      apply le_trans (common_bound _ h _)
      · apply hD; have := h0 j; have hsub := Nat.sub_le (u j) (u i); nlinarith
      · intro w hw; rcases Finset.mem_inter.mp hw with ⟨hi,hj⟩
        rcases hedge hi with ⟨l,hl⟩; rcases hedge hj with ⟨v,hv⟩; exact ⟨l,v,hl,hv⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact hh h
    · simpa [Finset.inter_comm] using hh h

lemma subpower_promote (b : ℕ → ℕ) (hs : ∀ K, 0 < K → b (K^2) ≤ (b K)^2)
    (hL : ∀ r : ℕ, ∃ C : ℕ, ∀ K, 0 < K → (K^2)^r ≤ C * K^2 * (b K)^r) : ∀ K, K^2 ≤ b K := by
  intro k
  by_contra! h
  have hk : 0 < k := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at h
  have limit_ratio {x y : ℕ} (h : x < y) (A : ℕ) : ∃ r : ℕ, A * x^r < y^r := by
    have hy : (0:ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    have H := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0:ℝ) ≤ (x:ℝ)/y) ((div_lt_one hy).2 (by exact_mod_cast h))
    have H1 := H.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/((A:ℝ)+1)))
    obtain ⟨r,hr⟩ := H1.exists
    rw [div_pow] at hr
    have hh := (div_lt_div_iff₀ (pow_pos hy r) (by positivity)).mp hr
    exact ⟨r,by exact_mod_cast (show (A:ℝ)*x^r < (y:ℝ)^r by nlinarith [show (0:ℝ) ≤ (x:ℝ)^r by positivity])⟩
  obtain ⟨r,hr⟩ := limit_ratio h (k^2)
  obtain ⟨C,hC⟩ := hL r
  obtain ⟨m,hm⟩ := limit_ratio hr C
  have iter (i : ℕ) : b (k^(2^i)) ≤ (b k)^(2^i) := by
    induction i with
    | zero => simp
    | succ i ih => simp only [pow_succ (2:ℕ) i,pow_mul]; exact (hs _ (by positivity)).trans (Nat.pow_le_pow_left ih _)
  let M := 2^m
  have hM : m ≤ M := Nat.lt_two_pow_self.le
  have hx := hC (k^M) (by positivity)
  have hxy := Nat.mul_le_mul_left (C*(k^M)^2) (Nat.pow_le_pow_left (iter m) r)
  have hh : ((k^2)^r)^M ≤ C * (k^2*(b k)^r)^M := by
    calc ((k^2)^r)^M = ((k^M)^2)^r := by ring
         _ ≤ _ := hx.trans hxy
         _ = _ := by ring
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hM
  rw [hd,pow_add,pow_add] at hh
  have hyp : 0 < ((k^2)^r)^d := by positivity
  have hh' := Nat.mul_lt_mul_of_pos_right hm hyp
  have hle := Nat.pow_le_pow_left hr.le d
  nlinarith [Nat.mul_le_mul_left (C*(k^2*b k^r)^m) hle]
lemma full_dims (H : ℕ → ℕ) (rec : ∀ K, K>0 → K^2 ≤ 4*(Finset.range (641*K^2+1)).sup (fun n => n.divisors.card) * H (64*K^2)) : ∀ r : ℕ, ∃ C : ℕ, ∀ K, 0 < K → (K^2)^r ≤ C*K^2*(H (64*K^2)+8*K)^r := by
  intro r
  obtain ⟨C,hC⟩ := tau_subpower r
  refine ⟨4^r*(C+1)*641,fun K hK => ?_⟩
  let F := Finset.range (641*K^2+1)
  let D := F.sup (fun n => n.divisors.card)
  have hf : F.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup F hf (fun n : ℕ => n.divisors.card)
  have hD : D^r ≤ (C+1)*(641*K^2) := by
    change (F.sup _)^r ≤ _
    rw [he]
    rcases x with _ | x
    · simp only [Nat.divisors_zero,Finset.card_empty]; cases r with
      | zero => simp only [pow_zero]; exact Nat.succ_le_of_lt (by positivity)
      | succ r => simp
    · have := Finset.mem_range.mp hx
      exact (hC _ (by omega)).trans (Nat.mul_le_mul (by omega) (by omega))
  calc (K^2)^r ≤ (4*D*H (64*K^2))^r := Nat.pow_le_pow_left (rec K hK) r
       _ = 4^r*D^r*(H (64*K^2))^r := by simp [mul_pow]
       _ ≤ 4^r*((C+1)*(641*K^2))*(H (64*K^2)+8*K)^r := by gcongr; omega
       _ = _ := by ring
lemma positive_hits (H : ℕ → ℕ) (hmono : Monotone H) (hp : ∀ N, H (T N) ≤ 2*N+2+(H (2*N+2))^2)
    (rec : ∀ K, K>0 → K^2 ≤ 4*(Finset.range (641*K^2+1)).sup (fun n => n.divisors.card) * H (64*K^2)) : ∃ M, ∀ n ≥ M, n ≤ 512*H n := by
  let b (k : ℕ) := H (64*k^2)+8*k
  have hb := subpower_promote b (by
    intro K hK
    let n := 12*K^2
    have hT : 64*(K^2)^2 ≤ T n := by dsimp [n]; nlinarith [T_twice (12*K^2)]
    have hS : 2*n+2 ≤ 64*K^2 := by dsimp [n]; nlinarith [sq_pos_of_pos hK]
    have hh := (hmono hT).trans (hp n)
    have hsq := Nat.pow_le_pow_left (hmono hS) 2
    dsimp [n] at hh hsq
    dsimp [b]; nlinarith [sq_pos_of_pos hK,Nat.zero_le (H (64*K^2)*K)]) (full_dims H rec)
  refine ⟨64*32^2, fun n hn => ?_⟩
  let k := (n/64).sqrt
  have h1 := Nat.sqrt_le (n/64)
  have h2 := Nat.lt_succ_sqrt (n/64)
  change k*k ≤ n/64 at h1
  change n/64 < (k+1)*(k+1) at h2
  have h2' : n < 64*((k+1)*(k+1)) := by omega
  have hk : 32 ≤ k := by by_contra! hh; have := Nat.mul_le_mul (by omega : k+1 ≤ 32) (by omega : k+1 ≤ 32); omega
  have h3 : 64*k^2 ≤ n := by rw [sq]; omega
  have h4 := hmono h3
  have h5 := hb k; dsimp [b] at h5
  nlinarith [Nat.mul_le_mul_left k hk]

lemma lower_sum (D : ℕ → ℕ) (q j c M K : ℕ) (h : ∀ i, M ≤ i → i ≤ K → j*i+c ≤ q*D i) : j*T K + c*K ≤ q*(∑ k ∈ Finset.range K, D (k+1)) + M*(j*M+c) := by
  induction K with
  | zero => simp [T]
  | succ k ih =>
    by_cases hk : M ≤ k+1
    · have h1 := h _ hk le_rfl
      have h2 := ih (fun i hi hi' => h i hi (by omega))
      rw [Finset.sum_range_succ]; change j*(T k+k+1)+_ ≤ _; nlinarith
    · have hT : T (k+1) ≤ M*M := by nlinarith [T_twice (k+1), Nat.mul_le_mul (show k+1 ≤ M by omega) (show k+2 ≤ M by omega)]
      apply le_trans _ (Nat.le_add_left _ _)
      nlinarith [Nat.mul_le_mul_left j hT, Nat.mul_le_mul_left c (by omega : k+1 ≤ M)]
lemma seed (D : ℕ → ℕ) (hm : Monotone D) (h8 : ∃ M, 8 ≤ D M) (loss : ∀ K, (∑ k ∈ Finset.range K,D (k+1)) ≤ D (T K)+2*K+2) : ∃ q > 0, ∃ M, ∀ n ≥ M, n ≤ q*D n := by
  obtain ⟨M,hM⟩ := h8
  let L := (M+10)^2+10
  let q := T L+1
  have hq : 1 ≤ q := Nat.succ_pos _
  refine ⟨q,hq,M,fun n hn => ?_⟩
  suffices hh : ∀ n, M ≤ n → n+6*q ≤ q*D n by have := hh n hn; omega
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases hsmall : x ≤ q
    · have hd := hm hx; nlinarith [Nat.mul_le_mul_left q (hM.trans hd)]
    obtain ⟨k,h1,h2⟩ := row x
    have hk : L ≤ k := by by_contra! h; have := Tmono.monotone (show k+1 ≤ L by omega); dsimp [q] at hsmall; omega
    have hk' : 10 ≤ k := by dsimp [L] at hk; omega
    have hkx : k < x := by nlinarith [T_twice k,Nat.mul_le_mul_left k hk']
    have hl := lower_sum D q 1 (6*q) M k (fun i hi hi' => by simpa using ih i (by omega) hi)
    have he : M*(M+6*q) ≤ q*k := by
      have hm : M*M ≤ q*(M*M) := by simpa using Nat.mul_le_mul_right (M*M) hq
      dsimp [L] at hk; nlinarith [Nat.mul_le_mul_left q hk]
    have h4 := Nat.mul_le_mul_left q (loss k)
    have h5 := Nat.mul_le_mul_left q (hm h1)
    change x < T k+k+1 at h2
    nlinarith [Nat.mul_le_mul_right k hq,Nat.mul_le_mul_left q hk']
lemma boost (H D : ℕ → ℕ) (hmono : Monotone D) (hbound : ∀ x, D x ≤ x)
    (hs : ∃ q > 0, ∃ M, ∀ n ≥ M, n ≤ q*D n) (hh : ∃ M, ∀ n ≥ M, n ≤ 512*H n)
    (loss : ∀ K B, (∑ k ∈ Finset.range K,D (k+1))+H B*(D K-(2*B+2)) ≤ D (T K)+(2*K+2)) : False := by
  obtain ⟨q,hq,M,hM⟩ := hs
  obtain ⟨L,hL⟩ := hh
  let Q := 2*(8192*q)*(2*q)
  let Z := M + 8*q*(L+2)
  have hbonus (K : ℕ) (hk : Z ≤ K) : ∃ B, 2*K^2 ≤ Q*(H B*(D K-(2*B+2))) := by
    let B := K/(8*q)
    have hlow : B*(8*q) ≤ K := Nat.div_mul_le_self _ _
    have hhigh : K < (B+1)*(8*q) := by simpa [B,mul_comm] using (Nat.lt_mul_div_succ K (by omega : 0 < 8*q))
    have hL' : L+2 ≤ B := (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp [Z] at hk; nlinarith)
    have hDK := hM K (by dsimp [Z] at hk; omega)
    have hB := hL B (by omega)
    have h1 : K ≤ (8192*q)*H B := by nlinarith [Nat.mul_le_mul_left (16*q) hB, Nat.mul_le_mul_left (8*q) (by omega : 1 ≤ B)]
    have h2 : 2*B+2 ≤ D K := by by_contra! h; nlinarith [Nat.mul_le_mul_left q h,Nat.mul_le_mul_left q (by omega : 2 ≤ B)]
    have h3 : K ≤ 2*q*(D K-(2*B+2)) := by nlinarith [congrArg (fun z => q*z) (Nat.sub_add_cancel h2),Nat.mul_le_mul_left q (by omega : 2 ≤ B)]
    exact ⟨B,by dsimp [Q]; nlinarith [Nat.mul_le_mul h1 h3]⟩
  have growth (j : ℕ) : ∃ M, ∀ n ≥ M, j*n ≤ Q*D n := by
    induction j with
    | zero => exact ⟨0,by simp⟩
    | succ j ih =>
      obtain ⟨M,hM⟩ := ih
      let A := Z+8*(j*M*M+j+Q+10)
      refine ⟨T A,fun n hn => ?_⟩
      obtain ⟨K,h1,h2⟩ := row n
      have hk : A ≤ K := by by_contra! h; have := Tmono.monotone (show K+1 ≤ A by omega); omega
      obtain ⟨B,hB⟩ := hbonus K (by dsimp [A] at hk; omega)
      have h3 := lower_sum D Q j 0 M K (fun i hi _ => by simpa using hM i hi)
      have h4 := Nat.mul_le_mul_left Q (loss K B)
      have h5 := Nat.mul_le_mul_left Q (hmono h1)
      have h6 : n ≤ T K+K := by change n < T K+K+1 at h2; omega
      have h7 := Nat.mul_le_mul_left j h6
      have h8 : 8*(j*M*M+j+Q+10) ≤ K := by dsimp [A] at hk; omega
      have hK : 1 ≤ K := by omega
      have hq : Q ≤ Q*K := by simpa using Nat.mul_le_mul_left Q hK
      have hm : j*M*M ≤ j*M*M*K := by simpa using Nat.mul_le_mul_left (j*M*M) hK
      nlinarith [T_twice K,Nat.mul_le_mul_right K h8,Nat.zero_le (j*M*M*K),Nat.zero_le (j*K),Nat.zero_le (Q*K)]
  obtain ⟨M,hM⟩ := growth (Q+1)
  have h := hM (M+1) (by omega)
  nlinarith [Nat.mul_le_mul_left Q (hbound (M+1))]
lemma all_hit (g : ℕ → ℕ) (h0 : g 0 = 0) (hi : Function.Injective g) (hg : Rule g) : Function.Surjective g := by
  classical
  let V (x : ℕ) := x ∈ Set.range g
  let H (n : ℕ) := (chunk V n).card
  let D (n : ℕ) := (chunk (fun x => ¬ V x) n).card
  obtain ⟨s,hs,h⟩ := succ_map g hi hg
  have hr := pair_rule (V := V) h
  have hh := positive_hits H (mono_count V) (fun N => count_pairs N V s hs hr) (fun K hK => record_bound h0 hi hg K hK)
  intro m
  by_contra hm
  have h8 : ∃ M, 8 ≤ D M := seed_card (V := V) hs h (m := m) hm
  have hL := loss V s hs hr
  have hseed := seed D (mono_count _) h8 (fun K => by
    have hx := hL K 0
    change (∑ k ∈ Finset.range K,D (k+1)) + _ ≤ D (T K)+(2*K+2) at hx
    omega)
  exact boost H D (mono_count _) (fun x => (Finset.card_filter_le _ _).trans (Finset.card_range _).le) hseed hh hL

def cand (p : List ℕ) : Set ℕ := {y | 0 < y ∧ y ∉ p ∧ ∃ k : ℕ, p.getLastD 0 + y = k * (k + 1)}
lemma next_eq (n : ℕ) : a (n+2) = sInf (cand (pre n)) := by
  simp [a, pre, cand]
lemma next_good (n : ℕ) : a (n+2) ∈ cand (pre n) := by
  rw [next_eq]
  apply Nat.sInf_mem
  let p := pre n
  let k := p.sum + p.getLastD 0 + 1
  have hk : p.sum + p.getLastD 0 < k * (k + 1) := by
    calc p.sum + p.getLastD 0 < k := Nat.lt_succ_self _
         _ ≤ k * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨k * (k + 1) - p.getLastD 0, ?_, ?_, k, ?_⟩
  · omega
  · intro h
    have bound (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.sum := by
      induction l with
      | nil => simp at hx
      | cons t l ih =>
        simp only [List.mem_cons] at hx; simp only [List.sum_cons]
        rcases hx with rfl | hl
        · omega
        · have := ih hl; omega
    have := bound p _ h
    omega
  · change p.getLastD 0 + _ = _; omega
lemma prefix_mem (n y : ℕ) : y ∈ pre n ↔ ∃ i ≤ n, a (i+1) = y := by
  induction n with
  | zero => simp [pre,a,eq_comm]
  | succ n ih =>
    change y ∈ pre n ++ [sInf (cand (pre n))] ↔ _
    rw [← next_eq, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i,hi,rfl⟩ | rfl)
      · exact ⟨i,by omega,rfl⟩
      · exact ⟨n+1,le_rfl,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | h
      · exact Or.inr rfl
      · exact Or.inl ⟨_,by omega,rfl⟩
lemma uniq_odd : Function.Injective (fun n => a (n+1)) ∧ ∀ n, Odd (a (n+1)) := by
  have ne (i j : ℕ) (h : i < j) : a (i+1) ≠ a (j+1) := by
    cases j with
    | zero => omega
    | succ j => exact fun he => (next_good j).2.1 ((prefix_mem j _).mpr ⟨i,by omega,he⟩)
  constructor
  · intro i j h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (ne i j h' h).elim
    · exact h'
    · exact (ne j i h' h.symm).elim
  · intro n
    induction n with
    | zero => simp [a, pre]
    | succ n ih =>
      obtain ⟨k, hk⟩ := (next_good n).2.2
      change a (n+1) + a (n+2) = _ at hk
      have hp : (k * (k+1)) % 2 = 0 := by
        rw [Nat.mul_mod, Nat.add_mod]
        rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
      rw [Nat.odd_iff] at ih ⊢
      change a (n+2) % 2 = 1
      omega
end RowSize

open RowSize OMA.S_oeis_a259542

theorem oma_root_main_oeis_a259542 : type_of% @OMA.S_oeis_a259542.main := by
  let g (n : ℕ) := a (n+1) / 2
  have he (n : ℕ) : a (n+1) = 2*g n+1 := by have := Nat.odd_iff.mp (uniq_odd.2 n); dsimp [g]; omega
  have hi : Function.Injective g := by
    intro i j hh
    apply uniq_odd.1
    change a (i+1) = a (j+1)
    rw [he i,he j,hh]
  have h0 : g 0 = 0 := rfl
  have hs := all_hit g h0 hi (by
    intro n y k ht hnew
    have hmin : a (n+2) ≤ 2*y+1 := by
      rw [next_eq]
      apply Nat.sInf_le (show 2*y+1 ∈ cand (pre n) from ⟨by omega,fun h => by
        obtain ⟨i,hi,hv⟩ := (prefix_mem _ _).mp h
        exact hnew i hi (by have := he i; omega),k,by change a (n+1) + _ = _; nlinarith [he n,T_twice k]⟩)
    have hnext : a (n+2) = 2*g (n+1)+1 := he (n+1)
    omega)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by change 1 ≤ i at hi; omega : i ≠ 0)
    exact uniq_odd.2 n
  · intro i hi j hj h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by change 1 ≤ i at hi; omega : i ≠ 0)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by change 1 ≤ j at hj; omega : j ≠ 0)
    exact congrArg Nat.succ (uniq_odd.1 h)
  · rintro y ⟨z,hz⟩
    obtain ⟨n,hn⟩ := hs z
    exact ⟨n+1, Nat.succ_le_succ (Nat.zero_le _), by rw [he,hn,hz]⟩

-- Tail (Claude Code): H3 (SurjOn on Set.Ici 1) is the SurjOn component of the root's Set.BijOn.
theorem OMA.solution : OMA.R_oeis_a259542_R1.H3 :=
  oma_root_main_oeis_a259542.surjOn
