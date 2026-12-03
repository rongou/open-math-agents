import OMAStatements.S_oeis_a395970
import Mathlib

namespace OMA.R_oeis_a395970_R1
open OMA.S_oeis_a395970

private def start (B : ℕ) (c : ℕ → ℕ) (i : ℕ) := B + ∑ j ∈ Finset.range i, c j
private def kids (B : ℕ) (c : ℕ → ℕ) (i : ℕ) := Finset.Ico (start B c i) (start B c (i+1))
private def parents (B : ℕ) (c : ℕ → ℕ) (i : ℕ) := (Finset.range i).filter (fun j => i ∈ kids B c j)

private theorem start_zero (B : ℕ) (c : ℕ → ℕ) : start B c 0=B := by simp [start]
private theorem start_succ (B : ℕ) (c : ℕ → ℕ) (i : ℕ) : start B c (i+1)=start B c i+c i := by
  simp [start,Finset.sum_range_succ,Nat.add_assoc]
private theorem start_mono (B : ℕ) (c : ℕ → ℕ) : Monotone (start B c) :=
  monotone_nat_of_le_succ fun i => by rw [start_succ]; omega
private theorem start_lb {B : ℕ} {c : ℕ → ℕ} (seed : B < start B c B)
    (grow : ∀ i, B ≤ i → 0<c i) (i : ℕ) : i < start B c i := by
  by_cases h : i<B
  · exact h.trans_le (by simp [start])
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  induction t with
  | zero => simpa using seed
  | succ t ih =>
    rw [Nat.add_succ,start_succ]
    have := grow (B+t) (by omega)
    omega

private theorem parent_unique {B : ℕ} {c : ℕ → ℕ} {i j k : ℕ}
    (hj : i ∈ kids B c j) (hk : i ∈ kids B c k) : j=k := by
  have aj := Finset.mem_Ico.mp hj
  have ak := Finset.mem_Ico.mp hk
  rcases lt_trichotomy j k with h | h | h
  · have := start_mono B c (show j+1 ≤ k by omega)
    omega
  · exact h
  · have := start_mono B c (show k+1 ≤ j by omega)
    omega

private theorem parent_count {B : ℕ} {c : ℕ → ℕ} (hs : ∀ i, i < start B c i) (i : ℕ) :
    (parents B c i).card = if B ≤ i then 1 else 0 := by
  split_ifs with h
  · have hex : ∃ k, i < start B c k := ⟨i,hs i⟩
    let u := Nat.find hex
    have hu : i < start B c u := Nat.find_spec hex
    have h0 : u ≠ 0 := by intro hz; rw [hz,start_zero] at hu; omega
    let j := u-1
    have hju : j+1=u := by dsimp [j]; omega
    have hj : start B c j ≤ i := le_of_not_gt (Nat.find_min hex (show j<u by omega))
    have hjk : i ∈ kids B c j := Finset.mem_Ico.mpr ⟨hj,by rwa [hju]⟩
    have hji : j < i := (hs j).trans_le hj
    have hr : parents B c i = {j} := by
      ext k
      simp only [parents,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
      exact ⟨fun h => parent_unique h.2 hjk, fun he => he ▸ ⟨hji,hjk⟩⟩
    simp [hr]
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have ha := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).2
    have low : B ≤ start B c j := by simp [start]
    omega

private def tags (n B : ℕ) (c : ℕ → ℕ) (i : ℕ) :=
  if i < n then ∅ else insert i (kids B c i)

private theorem tags_touch {n B : ℕ} {c : ℕ → ℕ}
    (hb : n ≤ B) (zero : ∀ i, i<n → c i=0) {i j : ℕ} (hne : j ≠ i) :
    ((tags n B c i) ∩ (tags n B c j)).Nonempty ↔ j ∈ kids B c i ∨ i ∈ kids B c j := by
  have eligible {a b : ℕ} (h : a ∈ kids B c b) : n ≤ b ∧ n ≤ a := by
    have hI := Finset.mem_Ico.mp h
    rw [start_succ] at hI
    have lo : B ≤ start B c b := by simp [start]
    by_contra! hc
    by_cases hsmall : b < n
    · have := zero b hsmall
      omega
    · exact (not_lt_of_ge (hb.trans (lo.trans hI.1))) (hc (by omega))
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hx
    unfold tags at hi hj
    split_ifs at hi with hs
    · simp at hi
    split_ifs at hj with ht
    · simp at hj
    rcases Finset.mem_insert.mp hi with rfl | hix
    · rcases Finset.mem_insert.mp hj with he | hjx
      · exact (hne he.symm).elim
      · exact Or.inr hjx
    · rcases Finset.mem_insert.mp hj with rfl | hjx
      · exact Or.inl hix
      · exact (hne (parent_unique hjx hix)).elim
  · rintro (h|h)
    · obtain ⟨hi,hj⟩ := eligible h
      exact ⟨j,by simp [tags,not_lt.mpr hi,not_lt.mpr hj,h]⟩
    · obtain ⟨hj,hi⟩ := eligible h
      exact ⟨i,by simp [tags,not_lt.mpr hi,not_lt.mpr hj,h]⟩

private def prefixNeighbors (B : ℕ) (b : ℕ → ℕ) (i : ℕ) :=
  (Finset.range B).filter (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))

private def quota (n B : ℕ) (b : ℕ → ℕ) (i : ℕ) :=
  if i<n then 0 else i - (prefixNeighbors B b i).card - (if B ≤ i then 1 else 0)

private theorem overlap_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    1 < a.gcd b ↔ (a.primeFactors ∩ b.primeFactors).Nonempty := by
  constructor
  · intro h
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (n := a.gcd b) (by omega)
    exact ⟨p,Finset.mem_inter.mpr ⟨hp.mem_primeFactors (hdiv.trans (Nat.gcd_dvd_left ..)) ha,
      hp.mem_primeFactors (hdiv.trans (Nat.gcd_dvd_right ..)) hb⟩⟩
  · rintro ⟨p,hp⟩
    obtain ⟨hpa,hpb⟩ := Finset.mem_inter.mp hp
    exact (Nat.prime_of_mem_primeFactors hpa).one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha))
        (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)))

private noncomputable def newPrime (M j : ℕ) := Nat.nth Nat.Prime (M+j+1)

private theorem new_prime (M j : ℕ) : (newPrime M j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem new_large (M j : ℕ) : M < newPrime M j := by
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (M+j+1)
  exact (show M < M+j+1 by omega).trans_le h

private theorem new_inj (M : ℕ) : Function.Injective (newPrime M) := by
  intro i j h
  have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  omega

private noncomputable def labels (M : ℕ) (b : ℕ → ℕ) (tag : ℕ → Finset ℕ) (i : ℕ) :=
  (b i).primeFactors ∪ (tag i).image (newPrime M)

private theorem labels_prime {M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ} {i p : ℕ}
    (hp : p ∈ labels M b tag i) : p.Prime := by
  rcases Finset.mem_union.mp hp with h|h
  · exact Nat.prime_of_mem_primeFactors h
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact new_prime _ _

private theorem labels_touch {M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ} (bound : ∀ j, b j ≤ M)
    (pos : ∀ j, 0<b j) (i j : ℕ) :
    ((labels M b tag i) ∩ (labels M b tag j)).Nonempty ↔
    1 < (b i).gcd (b j) ∨ ((tag i) ∩ (tag j)).Nonempty := by
  rw [overlap_iff (pos i).ne' (pos j).ne']
  have sep {a t : ℕ} : newPrime M t ∉ (b a).primeFactors := by
    intro h
    exact (not_le_of_gt (new_large M t)) ((Nat.le_of_dvd (pos a) (Nat.dvd_of_mem_primeFactors h)).trans (bound a))
  simp only [Finset.Nonempty, Finset.mem_inter,labels,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨p,hi,hj⟩
    rcases hi with hix | ⟨a,ha,rfl⟩
    · rcases hj with hjx | ⟨u,hu,rfl⟩
      · exact Or.inl ⟨_,hix,hjx⟩
      · exact (sep hix).elim
    · rcases hj with hjx | ⟨u,hu,he⟩
      · exact (sep hjx).elim
      · exact Or.inr ⟨a,ha,(new_inj M he) ▸ hu⟩
  · rintro (⟨p,hi,hj⟩ | ⟨p,hi,hj⟩)
    · exact ⟨p,Or.inl hi,Or.inl hj⟩
    · exact ⟨newPrime M p,Or.inr ⟨p,hi,rfl⟩,Or.inr ⟨p,hj,rfl⟩⟩

private noncomputable def encoded (n M : ℕ) (b : ℕ → ℕ) (tag : ℕ → Finset ℕ) (i : ℕ) :=
  if i<n then b i else (∏ p ∈ labels M b tag i,p)^2

private theorem encoded_factors {n M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ}
    (ht : ∀ i, i<n → tag i=∅) (i : ℕ) :
    (encoded n M b tag i).primeFactors = labels M b tag i := by
  unfold encoded
  split_ifs with h
  · simp [labels,ht i h]
  · rw [Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0),Nat.primeFactors_prod (fun _ h => labels_prime h)]

private theorem encoded_pos {n M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ}
    (hb : ∀ i, 0<b i) (i : ℕ) : 0<encoded n M b tag i := by
  unfold encoded
  split_ifs with h
  · exact hb i
  · exact pow_pos (Finset.prod_pos (fun p hp => (labels_prime hp).pos)) _

private theorem encoded_nonprime {n M : ℕ} {b : ℕ → ℕ} {tag : ℕ → Finset ℕ}
    (hb : ∀ i, i<n → ¬ (b i).Prime) (i : ℕ) : ¬ (encoded n M b tag i).Prime := by
  unfold encoded
  split_ifs with h
  · exact hb i h
  · exact Nat.Prime.not_prime_pow (by decide)

/-- Complete a finite seed by attaching its unfilled degrees to disjoint blocks of children. A new prime labels each new edge. -/
private theorem extend_graph (n B M : ℕ) (b : ℕ → ℕ) (hB : 2 ≤ B) (hnb : n ≤ B)
    (pos : ∀ i, 0 < b i) (bound : ∀ i, b i ≤ M)
    (pre : ∀ i, i < n → ¬ (b i).Prime) (blank : ∀ i, B ≤ i → b i=1)
    (exactD : ∀ i, i<n → (prefixNeighbors B b i).card=i)
    (cap : ∀ i, n ≤ i → i<B → (prefixNeighbors B b i).card ≤ i)
    (slack : ∃ i<B, n ≤ i ∧ (prefixNeighbors B b i).card < i) :
    ∃ f, Valid f ∧ ∀ i, i<n → f i=b i := by
  let c := quota n B b
  let tag := tags n B c
  let f := encoded n M b tag
  have cz : ∀ i, i<n → c i=0 := by intro i hi; simp [c,quota,hi]
  have bare (i : ℕ) (hi : B ≤ i) : prefixNeighbors B b i=∅ := by simp [prefixNeighbors,blank i hi]
  have grows : ∀ i, B ≤ i → 0<c i := by
    intro i hi
    simp [c,quota,not_lt.mpr (hnb.trans hi),bare i hi,hi]
    omega
  have seed : B < start B c B := by
    obtain ⟨j,hj,hjn,hd⟩ := slack
    have hpos : 0<c j := by simp [c,quota,not_lt.mpr hjn,not_le.mpr hj,hd]
    have hl : c j ≤ ∑ v ∈ Finset.range B,c v :=
      Finset.single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    unfold start
    omega
  have hs := start_lb seed grows
  have ztag : ∀ i, i<n → tag i=∅ := by intro i hi; simp [tag,tags,hi]
  have hpos : ∀ i, 0<f i := encoded_pos pos
  refine ⟨f,⟨fun i => ⟨hpos i, encoded_nonprime pre i⟩,?_⟩,?_⟩
  · intro i
    have kidsAbove {j : ℕ} (h : j ∈ kids B c i) : i < j ∧ B ≤ j := by
      have hm := (Finset.mem_Ico.mp h).1
      exact ⟨(hs i).trans_le hm,(show B ≤ start B c i by simp [start]).trans hm⟩
    have graph : {j | j ≠ i ∧ 1 < (f j).gcd (f i)} =
        ↑(prefixNeighbors B b i ∪ parents B c i ∪ kids B c i) := by
      ext j
      simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_union]
      by_cases he : j=i
      · subst j
        have hnot : i ∉ kids B c i := fun h => (Nat.lt_irrefl i) (kidsAbove h).1
        simp [parents,prefixNeighbors,hnot]
      rw [and_iff_right he, Nat.gcd_comm, overlap_iff (hpos i).ne' (hpos j).ne',
          encoded_factors ztag, encoded_factors ztag, labels_touch bound pos, tags_touch hnb cz he]
      simp only [prefixNeighbors,parents,Finset.mem_filter,Finset.mem_range,and_iff_right he]
      have qpar (h : i ∈ kids B c j) : j < i := (hs j).trans_le (Finset.mem_Ico.mp h).1
      have hold (h : 1 < (b i).gcd (b j)) : j < B := by
        by_contra! hj
        simp [blank j hj] at h
      rw [Nat.gcd_comm (b j)]
      tauto
    have dop : Disjoint (prefixNeighbors B b i) (parents B c i) := by
      apply Finset.disjoint_left.mpr
      intro j hj hp
      have hz := (Finset.mem_filter.mp hp).2
      have hlarge : B ≤ i := (show B ≤ start B c j by simp [start]).trans (Finset.mem_Ico.mp hz).1
      simp [bare i hlarge] at hj
    have dpk : Disjoint (prefixNeighbors B b i ∪ parents B c i) (kids B c i) := by
      apply Finset.disjoint_left.mpr
      intro j hj hk
      rcases Finset.mem_union.mp hj with ho|hp
      · exact (Nat.not_lt_of_ge (kidsAbove hk).2) (Finset.mem_range.mp (Finset.mem_filter.mp ho).1)
      · exact (Nat.not_lt_of_ge (kidsAbove hk).1.le) (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    rw [graph,Set.encard_coe_eq_coe_finsetCard,Finset.card_union_of_disjoint dpk,Finset.card_union_of_disjoint dop,
        parent_count hs]
    have hk : (kids B c i).card=c i := by simp [kids,start_succ]
    rw [hk]
    congr 1
    by_cases hi : i<n
    · rw [exactD i hi,cz i hi,if_neg (by omega : ¬ B ≤ i)]
      omega
    by_cases hbi : B ≤ i
    · simp [c,quota,hi,hbi,bare i hbi]
      omega
    · have hb := cap i (by omega) (by omega)
      simp [c,quota,hi,hbi,hb]
  · intro i hi
    simp [f,encoded,hi]

private def adj (f : ℕ → ℕ) (i : ℕ) := {j : ℕ | j ≠ i ∧ 1  <  (f j).gcd (f i)}

private theorem finiteAdj {f : ℕ → ℕ} (h : Valid f) (i : ℕ) : (adj f i).Finite := by
  apply Set.encard_ne_top_iff.mp
  change {j : ℕ | j ≠ i ∧ 1  <  (f j).gcd (f i)}.encard ≠ ⊤
  rw [h.2]; simp

private noncomputable def ns {f : ℕ → ℕ} (h : Valid f) (i : ℕ) :=
  (finiteAdj h i).toFinset

private theorem mem_ns {f : ℕ → ℕ} (h : Valid f) (i j : ℕ) :
    j ∈ ns h i ↔ j≠i ∧ 1  <  (f j).gcd (f i) := by simp [ns,adj]

private theorem card_ns {f : ℕ → ℕ} (h : Valid f) (i : ℕ) : (ns h i).card=i := by
  have e : (adj f i).encard=i := h.2 i
  rw [(finiteAdj h i).encard_eq_coe_toFinset_card] at e
  exact_mod_cast e

private theorem square_fresh {f : ℕ → ℕ} (hf : Valid f) {n p : ℕ} (hp:p.Prime)
    (sq:f n=p^2) {i:ℕ} (hi:i < n) : ¬p ∣ f i := by
  classical
  intro hpi
  let near := fun j => insert j (ns hf j)
  have size (j:ℕ) : (near j).card = j+1 := by
    have hm : j ∉ ns hf j := by simp [mem_ns]
    simp [near,Finset.card_insert_of_notMem hm,card_ns]
  have sub : near n ⊆ near i := by
    intro j hj
    by_cases hji : j=i
    · simp [near,hji]
    have hpj : p ∣ f j := by
      rcases Finset.mem_insert.mp hj with rfl | hnj
      · rw [sq]; exact dvd_pow_self p (by decide)
      · have ho := (overlap_iff (hf.1 j).1.ne' (hf.1 n).1.ne').mp ((mem_ns hf n j).mp hnj).2
        obtain ⟨q,hq⟩ := ho
        obtain ⟨hjf,hnf⟩ := Finset.mem_inter.mp hq
        have hqp : q=p := by simpa [sq,Nat.primeFactors_pow,hp] using hnf
        exact hqp ▸ Nat.dvd_of_mem_primeFactors hjf
    have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (f i) (hf.1 j).1) (Nat.dvd_gcd hpj hpi)
    exact Finset.mem_insert_of_mem ((mem_ns hf i j).mpr ⟨hji,hp.one_lt.trans_le hg⟩)
  have leq := Finset.card_le_card sub
  rw [size,size] at leq
  omega

private def withEntry (a : ℕ → ℕ) (n v i : ℕ) := if i=n then v else a i


/-- A certificate consists of at most n squared future labels, each a divisor of the prefix product. Their overlaps supply the missing neighbors of each prefix index. -/
private def PrefixFeasible (n : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ i, i < n → 0 < a i ∧ ¬ (a i).Prime) ∧
  ∃ k ≤ n*n, ∃ w : Fin k → ℕ,
    (∀ u, 0 < w u ∧ w u ∣ (Finset.range n).prod a) ∧
    ∀ i, i < n → (prefixNeighbors n a i).card +
      ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a i))).card = i

private theorem compact_of_valid {n : ℕ} {a f : ℕ → ℕ} (hf:Valid f)
    (hh:∀ i, i < n → f i=a i) : PrefixFeasible n a := by
  classical
  let all := (Finset.range n).biUnion (ns hf)
  let t := all.filter (n ≤ ·)
  let e := t.orderIsoOfFin rfl
  let P := (Finset.range n).prod a
  let w : Fin t.card → ℕ := fun u => (f (e u)).gcd P
  refine ⟨fun i hi => by simpa [← hh i hi] using hf.1 i, t.card,?_,w,?_,?_⟩
  · apply (Finset.card_filter_le ..).trans
    simpa using Finset.card_biUnion_le_card_mul (Finset.range n) (ns hf) n
      (fun i hi => (card_ns hf i).le.trans (Finset.mem_range.mp hi).le)
  · intro u
    exact ⟨Nat.gcd_pos_of_pos_left _ (hf.1 _).1,Nat.gcd_dvd_right ..⟩
  · intro i hi
    have dvdP : a i ∣ P := Finset.dvd_prod_of_mem a (Finset.mem_range.mpr hi)
    have wr (u:Fin t.card) : (w u).gcd (a i) = (f (e u)).gcd (f i) := by
      rw [hh i hi]; dsimp [w]; rw [Nat.gcd_assoc,Nat.gcd_eq_right dvdP]
    let low := (ns hf i).filter (· < n)
    let high := (ns hf i).filter (n ≤ ·)
    have loweq : prefixNeighbors n a i = low := by
      ext j
      simp only [prefixNeighbors,low,Finset.mem_filter,Finset.mem_range,mem_ns]
      by_cases hj:j < n
      · simp [hj,hh j hj,hh i hi]
      · simp [hj]
    have highmem (j : ℕ) (hj:j∈high) : j∈t := by
      obtain ⟨hn,hj'⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,hn⟩,hj'⟩
    have cardH : ((Finset.univ : Finset (Fin t.card)).filter (fun u => 1 < (w u).gcd (a i))).card = high.card := by
      apply Finset.card_bij (fun u _ => (e u : ℕ))
      · intro u hu
        obtain ⟨_,hg⟩ := Finset.mem_filter.mp hu
        have hge := (Finset.mem_filter.mp (e u).property).2
        rw [wr] at hg
        exact Finset.mem_filter.mpr ⟨(mem_ns ..).mpr ⟨by omega,hg⟩,hge⟩
      · intro u _ v _ he
        exact e.injective (Subtype.ext he)
      · intro j hj
        let x : t := ⟨j,highmem j hj⟩
        have hx : (e (e.symm x) : ℕ)=j := by simp [x]
        refine ⟨e.symm x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hx⟩
        rw [wr,hx]
        exact ((mem_ns ..).mp (Finset.mem_filter.mp hj).1).2
    rw [loweq,cardH]
    have z := Finset.card_filter_add_card_filter_not (s:=ns hf i) (fun j => j < n)
    simpa [low,high,not_lt] using z.trans (card_ns hf i)

private theorem valid_of_compact {n : ℕ} {a : ℕ → ℕ} (hc:PrefixFeasible n a) :
    ∃ f, Valid f ∧ ∀ i, i < n → f i=a i := by
  classical
  obtain ⟨hp,k,_,w,hw,counts⟩ := hc
  let P := (Finset.range n).prod a
  let L := n+k+1
  let B := L+k+2
  let ix : Fin k → ℕ := fun u => L+u.val
  have inj : Function.Injective ix := by intro u v h; apply Fin.ext; dsimp [ix] at h; omega
  let tail := Finset.univ.image ix
  let b : ℕ → ℕ := fun j => if j < n then a j else
    if hj : L ≤ j ∧ j < L+k then w ⟨j-L,by omega⟩ else 1
  have inL : n < L := by dsimp [L]; omega
  have iB : ∀ u, ix u < B := by intro u; dsimp [ix,B]; have := u.isLt; omega
  have ilow : ∀ u, n ≤ ix u := by intro u; dsimp [ix]; omega
  have bp {j:ℕ} (hj:j < n) : b j=a j := by simp [b,hj]
  have bt (u:Fin k) : b (ix u) = w u := by
    have h0 := ilow u
    have h : L ≤ ix u ∧ ix u < L+k := by dsimp [ix]; have := u.isLt; omega
    unfold b
    rw [if_neg (not_lt.mpr h0),dif_pos h]
    congr 1; apply Fin.ext; dsimp [ix]
    omega
  have one {j} (hj:n ≤ j) (ht:j∉tail) : b j=1 := by
    have h : ¬(L ≤ j ∧ j < L+k) := by
      intro ha
      have hj' : j-L < k := by omega
      exact ht (Finset.mem_image.mpr ⟨⟨j-L,hj'⟩,Finset.mem_univ _,by dsimp [ix]; omega⟩)
    simp [b,not_lt.mpr hj,h]
  have hb : ∀ j,B ≤ j → b j=1 := by
    intro j hj
    apply one (by dsimp [B,L] at hj; omega)
    rintro hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    exact (Nat.not_lt_of_ge hj) (iB u)
  have Ppos : 0<P := Finset.prod_pos (fun i hi => (hp i (Finset.mem_range.mp hi)).1)
  have divP {i} (hi:i < n) : a i∣P := Finset.dvd_prod_of_mem a (Finset.mem_range.mpr hi)
  have bpos : ∀ j, 0<b j := by
    intro j
    by_cases hj:j < n
    · exact (bp hj).symm ▸ (hp j hj).1
    by_cases ht:j∈tail
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      rw [bt]; exact (hw u).1
    · simp [one (Nat.le_of_not_gt hj) ht]
  have bmax : ∀ j, b j≤P := by
    intro j
    by_cases hj:j < n
    · rw [bp hj]; exact Nat.le_of_dvd Ppos (divP hj)
    by_cases ht:j∈tail
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      rw [bt]; exact Nat.le_of_dvd Ppos (hw u).2
    · rw [one (Nat.le_of_not_gt hj) ht]; omega
  have bound (i : ℕ) : prefixNeighbors B b i ⊆ Finset.range n ∪ tail := by
    intro j hj
    by_contra h
    have hn : n≤j := by simpa [Finset.mem_range,not_lt] using
      (show j∉Finset.range n from fun hm => h (Finset.mem_union_left _ hm))
    have ht : j∉tail := fun hm => h (Finset.mem_union_right _ hm)
    have bad := (Finset.mem_filter.mp hj).2.2
    simp [one hn ht] at bad
  refine extend_graph n B P b (by dsimp [B]; omega) (by dsimp [B,L]; omega) bpos bmax
      (fun i hi => (bp hi).symm ▸ (hp i hi).2) hb ?_ ?_ ?_ |>.imp ?_
  · intro i hi
    let t := (Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (a i))
    have eq : prefixNeighbors B b i = prefixNeighbors n a i ∪ t.image ix := by
      ext j; constructor
      · intro h
        have hj := (Finset.mem_filter.mp h).2
        by_cases hn:j<n
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,hj.1,
            by simpa [bp hn,bp hi] using hj.2⟩)
        · have ht := (Finset.mem_union.mp (bound i h)).resolve_left (by simpa using hn)
          obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [bt,bp hi] using hj.2⟩,rfl⟩)
      · intro h
        rcases Finset.mem_union.mp h with ho|ht
        · obtain ⟨hjn,hji,hg⟩ := Finset.mem_filter.mp ho
          have hn := Finset.mem_range.mp hjn
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [B,L]; omega),hji,
            by simpa [bp hn,bp hi] using hg⟩
        · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (iB u),by have := ilow u; omega,
            by simpa [bt,bp hi] using (Finset.mem_filter.mp hu).2⟩
    have dis : Disjoint (prefixNeighbors n a i) (t.image ix) := by
      apply Finset.disjoint_left.mpr
      intro j h ht
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      exact (Nat.not_lt_of_ge (ilow u)) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    rw [eq,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ inj]
    exact counts i hi
  · intro i hn _
    by_cases ht:i∈tail
    · have cnt := (Finset.card_le_card (bound i)).trans (Finset.card_union_le ..)
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      have htail : tail.card=k := by simp [tail,Finset.card_image_of_injective _ inj]
      rw [htail,Finset.card_range] at cnt
      dsimp [ix,L] at *
      omega
    · simp [prefixNeighbors,one hn ht]
  · refine ⟨B-1,by dsimp [B]; omega,by dsimp [B,L]; omega,?_⟩
    have out : B-1 ∉ tail := by
      rintro h
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp h
      dsimp [ix,B] at hu; have := u.isLt; omega
    have hn : n ≤ B-1 := by dsimp [B,L]; omega
    have pos : 0 < B-1 := by dsimp [B]; omega
    simpa [prefixNeighbors,one hn out] using pos
  · intro f hf
    exact ⟨hf.1,fun i hi => (hf.2 i hi).trans (bp hi)⟩

private theorem append_fresh_square {n q : ℕ} {a : ℕ → ℕ} (hc:PrefixFeasible n a)
    (hq:q.Prime) (fresh:∀ i,i < n → ¬ q ∣ a i) : PrefixFeasible (n+1) (withEntry a n (q^2)) := by
  classical
  obtain ⟨hp,k,hk,w,hw,counts⟩ := hc
  let v := withEntry a n (q^2)
  let W : Fin (k+n) → ℕ := Fin.addCases w (fun _ => q)
  let P := (Finset.range n).prod a
  have past {i} (hi:i < n) : v i=a i := by simp [v,withEntry,hi.ne]
  have now : v n=q^2 := by simp [v,withEntry]
  have total : (Finset.range (n+1)).prod v = P*q^2 := by
    calc
      _ = ((Finset.range n).prod v) * v n := Finset.prod_range_succ v n
      _ = P*q^2 := congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj => past (Finset.mem_range.mp hj)) now
  have qcp {i} (hi:i < n) : q.Coprime (a i) := hq.coprime_iff_not_dvd.mpr (fresh i hi)
  have qP : q.Coprime P := Nat.Coprime.prod_right fun j hj => qcp (Finset.mem_range.mp hj)
  have qw (u:Fin k) : (w u).Coprime (q^2) := ((qP.coprime_dvd_right (hw u).2).symm).pow_right _
  have qq : q.gcd (q^2) = q := Nat.gcd_eq_left (dvd_pow_self _ (by decide))
  change PrefixFeasible (n+1) v
  refine ⟨?_,k+n,by nlinarith,W,?_,?_⟩
  · intro i hi
    by_cases h:i=n
    · subst i; rw [now]; exact ⟨pow_pos hq.pos _,Nat.Prime.not_prime_pow (by decide)⟩
    · have hlt : i < n := by omega
      rw [past hlt]; exact hp i hlt
  · intro u
    rw [total]
    induction u using Fin.addCases with
    | left u => simpa [W] using And.intro (hw u).1 ((hw u).2.trans (dvd_mul_right P (q^2)))
    | right u => simpa [W] using And.intro hq.pos ((dvd_pow_self q (by decide : 2≠0)).trans (dvd_mul_left (q^2) P))
  · intro i hi
    have card (z:ℕ) :
        ((Finset.univ : Finset (Fin (k+n))).filter (fun u => 1 < (W u).gcd z)).card =
        ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd z)).card +
        (if 1 < q.gcd z then n else 0) := by
      simp only [Finset.card_filter,Fin.sum_univ_add,W,Fin.addCases_left,Fin.addCases_right]
      split_ifs <;> simp_all
    rw [card]
    by_cases he:i=n
    · subst i; rw [now]
      have empty : prefixNeighbors (n+1) v n = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hb,hne,hg⟩ := Finset.mem_filter.mp hj
        have hlt := Finset.mem_range.mp hb
        have h : j < n := by omega
        rw [past h,now,((qcp h).symm.pow_right 2).gcd_eq_one] at hg
        omega
      have z : ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (q^2)))=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have h := (Finset.mem_filter.mp hu).2
        rw [(qw u).gcd_eq_one] at h; omega
      simp [empty,z,qq,hq.one_lt]
    · have hlt : i < n := by omega
      have old : prefixNeighbors (n+1) v i = prefixNeighbors n a i := by
        ext j
        simp only [prefixNeighbors,Finset.mem_filter,Finset.mem_range,past hlt]
        by_cases hj:j=n
        · subst j; simp [now,((qcp hlt).pow_left 2).gcd_eq_one]
        · by_cases hlo:j < n
          · simp [past hlo,hlo,hlo.trans (Nat.lt_succ_self n)]
          · have hn : ¬j < n+1 := by omega
            simp [hn,hlo]
      rw [past hlt,old,(qcp hlt).gcd_eq_one]
      simpa using counts i hlt

private theorem eligible_next (a : ℕ → ℕ) (n v:ℕ) : PrefixFeasible (n+1) (withEntry a n v) ↔
    ∃ f, Valid f ∧ (∀ i, i < n → f i=a i) ∧ f n=v := by
  constructor
  · intro hc
    obtain ⟨f,hf,h⟩ := valid_of_compact hc
    exact ⟨f,hf,fun i hi => by simpa [withEntry,hi.ne] using h i (by omega),
      by simpa [withEntry] using h n (by omega)⟩
  · rintro ⟨f,hf,h,hn⟩
    apply compact_of_valid hf
    intro i hi
    by_cases he:i=n
    · simpa [withEntry,he] using hn
    · simpa [withEntry,he] using h i (by omega)

/-- No earlier index admits a smaller entry with an extendible prefix. -/
private def MinimalPrefix (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i < n, ∀ v < a i, ¬ PrefixFeasible (i+1) (withEntry a i v)

private def FirstUnusedPrime (a : ℕ → ℕ) (n p : ℕ) : Prop :=
  p.Prime ∧ (∀ i < n, ¬ p ∣ a i) ∧ ∀ q < p, q.Prime → ∃ i < n, q ∣ a i

/-- Find a cheaper feasible entry when every previous term has at most two distinct prime factors. -/
def H1 : Prop :=
  let feasible := fun (m : ℕ) (b : ℕ → ℕ) =>
    (∀ i < m, 0 < b i ∧ ¬(b i).Prime) ∧
    ∃ k ≤ m*m, ∃ w : Fin k → ℕ,
      (∀ u, 0 < w u ∧ w u ∣ (Finset.range m).prod b) ∧
      ∀ i < m, ((Finset.range m).filter (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))).card +
        ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (b i))).card = i
  let put := fun (b : ℕ → ℕ) (i v j : ℕ) => if j=i then v else b j
  ∀ (n : ℕ) (a : ℕ → ℕ) (p : ℕ), 1 < n →
  feasible n a → (∀ i < n, ∀ v < a i, ¬feasible (i+1) (put a i v)) → (p.Prime ∧ (∀ i < n, ¬p ∣ a i) ∧ ∀ q < p, q.Prime → ∃ i < n, q ∣ a i) →
  (∀ i < n, (a i).primeFactors.card ≤ 2) →
  ∃ v < p^2, feasible (n+1) (put a n v)

/-- Find a cheaper feasible entry when some previous term already has three or more distinct prime factors. -/
def H2 : Prop :=
  let feasible := fun (m : ℕ) (b : ℕ → ℕ) =>
    (∀ i < m, 0 < b i ∧ ¬(b i).Prime) ∧
    ∃ k ≤ m*m, ∃ w : Fin k → ℕ,
      (∀ u, 0 < w u ∧ w u ∣ (Finset.range m).prod b) ∧
      ∀ i < m, ((Finset.range m).filter (fun j => j ≠ i ∧ 1 < (b j).gcd (b i))).card +
        ((Finset.univ : Finset (Fin k)).filter (fun u => 1 < (w u).gcd (b i))).card = i
  let put := fun (b : ℕ → ℕ) (i v j : ℕ) => if j=i then v else b j
  ∀ (n : ℕ) (a : ℕ → ℕ) (p : ℕ), 1 < n →
  feasible n a → (∀ i < n, ∀ v < a i, ¬feasible (i+1) (put a i v)) → (p.Prime ∧ (∀ i < n, ¬p ∣ a i) ∧ ∀ q < p, q.Prime → ∃ i < n, q ∣ a i) →
  (∃ i < n, 2 < (a i).primeFactors.card) →
  ∃ v < p^2, feasible (n+1) (put a n v)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395970.main := by
  intro h1 h2 a hx n hn
  rintro ⟨p,hp,square⟩
  have noCheaper (i y : ℕ) (hy:y < a i) : ¬ PrefixFeasible (i+1) (withEntry a i y) := by
    intro hv
    have he := (eligible_next ..).mp hv
    have hm : y∈{v : ℕ | ∃ f, Valid f ∧ (∀ j, j < i → f j=a j) ∧ f i=v} := he
    have hle := Nat.sInf_le hm
    rw [← hx i] at hle
    omega
  let s := {v : ℕ | ∃ f, Valid f ∧ (∀ i,i < n → f i=a i) ∧ f n=v}
  have hs : s.Nonempty := by
    by_contra! he
    have hh : a n=0 := by simpa [s,he] using hx n
    rw [square] at hh
    exact (pow_ne_zero 2 hp.ne_zero) hh
  have hm := Nat.sInf_mem hs
  rw [← show a n=sInf s from hx n] at hm
  obtain ⟨f,hf,ha,hfn⟩ := hm
  have hcomp : PrefixFeasible n a := compact_of_valid hf ha
  have earliest : MinimalPrefix a n := fun i _ v hv => noCheaper i v hv
  have fp : FirstUnusedPrime a n p := by
    refine ⟨hp,?_,?_⟩
    · intro i hi
      rw [← ha i hi]
      exact square_fresh hf hp (hfn.trans square) hi
    · intro q hq hprime
      by_contra! hadd
      have hlt : q^2 < a n := by rw [square]; exact Nat.pow_lt_pow_left hq (by decide)
      exact noCheaper n _ hlt (append_fresh_square hcomp hprime hadd)
  by_cases simple : ∀ i < n, (a i).primeFactors.card ≤ 2
  · obtain ⟨v,hlt,hv⟩ := h1 n a p hn hcomp earliest fp simple
    exact noCheaper n v (square ▸ hlt) hv
  · push Not at simple
    obtain ⟨v,hlt,hv⟩ := h2 n a p hn hcomp earliest fp simple
    exact noCheaper n v (square ▸ hlt) hv

end OMA.R_oeis_a395970_R1
