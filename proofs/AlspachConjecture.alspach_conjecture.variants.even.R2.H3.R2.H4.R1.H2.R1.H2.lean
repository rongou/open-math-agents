import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
def liftCycle (f:G →g H) (hf:Function.Injective f) (c:Cycle G):Cycle H where
  base:=f c.base
  walk:=c.walk.map f
  isCycle:=(Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle
theorem lengths_lift (f:G →g H) (hf:Function.Injective f) (C:Multiset (Cycle G)) :
    lengths (C.map (liftCycle f hf))=lengths C:=by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun c _=>Walk.length_map f c.walk
open Classical in
noncomputable def coverage (C:Multiset (Cycle G)) (e:Sym2 V):ℕ :=
  (C.filter fun c=>e∈c.edges).card
theorem decomposition_iff_coverage [Fintype V] [dv:DecidableEq V] [DecidableRel G.Adj]
    (C:Multiset (Cycle G)):IsCycleDecomposition G C ↔
      ∀ e∈G.edgeFinset,coverage C e=1:=by
  have h:dv=(fun x y=>Classical.propDecidable (x=y)):=Subsingleton.elim _ _
  subst dv
  rfl
open Classical in
theorem coverage_cons (c:Cycle G) (C:Multiset (Cycle G)) (e:Sym2 V) :
    coverage (c ::ₘ C) e=(if e∈c.edges then 1 else 0)+coverage C e:=by
  classical
  by_cases h:e∈c.edges <;> simp [coverage,h,Nat.add_comm]
theorem coverage_lift [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (f:G →g H) (hf:Function.Injective f) {C:Multiset (Cycle G)}
    (hC:IsCycleDecomposition G C) (e:Sym2 W) :
    coverage (C.map (liftCycle f hf)) e =
      (open Classical in if ∃ d∈G.edgeSet,d.map f=e then 1 else 0):=by
  classical
  rw [coverage,Multiset.filter_map,Multiset.card_map]
  split_ifs with he
  · obtain ⟨d,hd,rfl⟩:=he
    convert hC d (mem_edgeFinset.mpr hd) using 2
    apply Multiset.filter_congr
    intro c _
    simp [Cycle.edges,liftCycle,Walk.edges_map,Sym2.map.injective hf]
  · suffices h:(C.filter ((fun c=>e∈c.edges) ∘ liftCycle f hf))=0 by rw [h];rfl
    apply Multiset.filter_eq_nil.mpr
    intro c _ hc
    change e∈(c.walk.map f).edges at hc
    rw [Walk.edges_map,List.mem_map] at hc
    obtain ⟨d,hd,rfl⟩:=hc
    exact he ⟨d,c.walk.edges_subset_edgeSet hd,rfl⟩
open Classical in
theorem transport_decomposition [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r:V ≃ W)
    (hr:∀ x y,G.Adj x y↔H.Adj (r x) (r y))
    {a:Multiset ℕ} {C:Multiset (Cycle G)} (hc:IsCycleDecomposition G C)
    (hl:lengths C=a) :
    ∃ D:Multiset (Cycle H),IsCycleDecomposition H D∧lengths D=a:=by
  classical
  let f:G →g H:=⟨r,fun {x y} h=>(hr x y).mp h⟩
  refine ⟨C.map (liftCycle f r.injective),?_,(lengths_lift ..).trans hl⟩
  apply (decomposition_iff_coverage _).mpr
  intro e he
  rw [coverage_lift f r.injective hc,if_pos]
  induction e using Sym2.ind with
  | h x y =>
    refine ⟨s(r.symm x,r.symm y),(hr _ _).mpr ?_,?_⟩
    · simpa using (mem_edgeFinset.mp he:H.Adj x y)
    · change s(r (r.symm x),r (r.symm y))=_
      simp
def edgeBudget (n:ℕ):=if Odd n then n.choose 2 else n.choose 2 - n / 2
open Classical in
def Realizes (n:ℕ) (a:Multiset ℕ):Prop :=
  (Odd n → ∃ C:Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition _ C∧lengths C=a) ∧
  (Even n → ∀ I:(completeGraph (Fin n)).Subgraph,I.IsPerfectMatching →
    ∃ C:Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition _ C∧lengths C=a)
structure IsAncestorList (n:ℕ) (a:Multiset ℕ):Prop where
  bounds:∀ x∈a,3 ≤ x∧x ≤ n
  total:a.sum=edgeBudget n
  middle:(a.filter (fun x=>6 ≤ x∧x < n)).card ≤ 1
  fives_fours:3 ≤ a.count 5 → 2 * a.count 4+6 ≤ n
  fives_threes:2 ≤ a.count 5 → 3 * a.count 3+10 ≤ n
  mixed:1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3+9 ≤ n
  four_gap:1 ≤ a.count 4 → ∀ x,n ≤ x+2 → x < n → a.count x=0
  five_gap:1 ≤ a.count 5 → ∀ x,n ≤ x+4 → x < n → a.count x=0
def shape (n t f p k:ℕ):Multiset ℕ :=
  Multiset.replicate t 3+Multiset.replicate f 4+Multiset.replicate p 5 +
    (if k=0 then 0 else {k})+{n}
theorem one_ham_shape {n:ℕ} (hn:15 ≤ n) {a:Multiset ℕ}
    (ha:IsAncestorList n a) (hh:a.count n=1) :
    ∃ k,(k=0∨6 ≤ k∧k < n∧k∈a) ∧
      a=shape n (a.count 3) (a.count 4) (a.count 5) k:=by
  let s:=a.filter (fun x=>6 ≤ x∧x < n)
  have hs:s.card ≤ 1:=ha.middle
  have hshape:a=Multiset.replicate (a.count 3) 3+Multiset.replicate (a.count 4) 4 +
      Multiset.replicate (a.count 5) 5+s+{n}:=by
    ext x
    simp only [s,Multiset.count_add,Multiset.count_replicate,Multiset.count_filter,
      Multiset.count_singleton]
    have hb:=ha.bounds x
    by_cases hm:x∈a
    · have h:=hb hm
      split_ifs <;> simp_all <;> omega
    · have hz:=Multiset.count_eq_zero.mpr hm
      split_ifs <;> simp_all
  rcases Nat.eq_zero_or_pos s.card with h | h
  · exact ⟨0,Or.inl rfl,by simpa [shape,Multiset.card_eq_zero.mp h] using hshape⟩
  · obtain ⟨k,hk⟩:=Multiset.card_eq_one.mp (show s.card=1 by omega)
    have hmem:k∈s:=by simp [hk]
    obtain ⟨hm,hl,hu⟩:=Multiset.mem_filter.mp hmem
    exact ⟨k,Or.inr ⟨hl,hu,hm⟩,by simpa [shape,hk,show k≠0 by omega] using hshape⟩
theorem matching_coordinates {n:ℕ} (I:(completeGraph (Fin n)).Subgraph)
    (hI:I.IsPerfectMatching) :
    ∃ e:Fin (n / 2) × Bool ≃ Fin n,
      ∀ p q,I.Adj (e p) (e q)↔p.1=q.1∧p.2≠q.2:=by
  classical
  let mate (u:Fin n):=(Subgraph.isPerfectMatching_iff.mp hI u).choose
  have hm (u):I.Adj u (mate u):=(Subgraph.isPerfectMatching_iff.mp hI u).choose_spec.1
  have hi (u):mate (mate u)=u:=hI.1.eq_of_adj_left (hm _) (hm u).symm
  have hn (u):u≠mate u:=I.adj_sub (hm u)
  let R:={u:Fin n // u < mate u}
  let label:R × Bool → Fin n:=fun (u,b)=>if b then mate u else u
  have inject:Function.Injective label:=by
    rintro ⟨u,b⟩ ⟨v,c⟩ h
    have hu:=u.property
    have hv:=v.property
    cases b <;> cases c <;> simp [label] at h ⊢
    · exact Subtype.ext h
    · rw [h,hi] at hu
      exact (lt_asymm hu hv).elim
    · rw [← h,hi] at hv
      exact (lt_asymm hu hv).elim
    · exact Subtype.ext ((Function.LeftInverse.injective hi) h)
  have surject:Function.Surjective label:=by
    intro u
    rcases lt_or_gt_of_ne (hn u) with h | h
    · exact ⟨(⟨u,h⟩,false),rfl⟩
    · exact ⟨(⟨mate u,by rwa [hi]⟩,true),hi u⟩
  let e:=Equiv.ofBijective label ⟨inject,surject⟩
  have hcard:=Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hcard
  let r:Fin (n/2) ≃ R:=Fintype.equivOfCardEq (by simp only [Fintype.card_fin];omega)
  refine ⟨(r.prodCongr (Equiv.refl Bool)).trans e,?_⟩
  rintro ⟨i,b⟩ ⟨j,c⟩
  change I.Adj (label (r i,b)) (label (r j,c))↔i=j∧b≠c
  have other:mate (label (r i,b))=label (r i,!b):=by cases b <;> simp [label,hi]
  constructor
  · intro h
    have h':=hI.1.eq_of_adj_left (hm _) h
    rw [other] at h'
    have ha:=@inject (r i,!b) (r j,c) h'
    exact ⟨r.injective (congrArg Prod.fst ha),by
      have:=congrArg Prod.snd ha
      cases b <;> cases c <;> simp_all⟩
  · rintro ⟨rfl,h⟩
    have hb:c=!b:=by cases b <;> cases c <;> simp_all
    rw [hb,← other]
    exact hm _
def Smallish (n fours fives:ℕ):Prop :=
  (n∈([15,16,17,18,19,20,22,24,26]:List ℕ)) ∧
    3 ≤ fives∧(n=24 → 2 ≤ fours)
namespace SmallishVerifier
def graph (n:ℕ):SimpleGraph (Fin n) where
  Adj x y:=x≠y∧(n % 2=1∨x.val / 2≠y.val / 2)
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.imp id Ne.symm⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩
instance (n:ℕ):DecidableRel (graph n).Adj :=
  fun x y=>inferInstanceAs (Decidable (x≠y∧(n % 2=1∨x.val/2≠y.val/2)))
private def cpair (a b:ℕ):ℕ:=
  if a ≤ b then b*(b-1)/2+a else a*(a-1)/2+b
private theorem cpair_comm (a b:ℕ):cpair a b=cpair b a:=by
  unfold cpair
  split_ifs with h1 h2
  · have : a = b := by omega
    subst this; rfl
  · rfl
  · rfl
  · omega
def code {n:ℕ}:Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b=>cpair a.val b.val,fun a b=>cpair_comm a.val b.val⟩
private theorem cpair_step (b:ℕ) (hb:1 ≤ b):(b+1)*b/2=b*(b-1)/2+b:=by
  have h1:(b+1)*b=b*(b-1)+2*b:=by cases b with | zero => omega | succ k => simp; ring
  rw [h1,Nat.add_mul_div_left _ _ (by decide)]
private theorem cpair_inj {a b c d:ℕ} (hab:a < b) (hcd:c < d)
    (h:b*(b-1)/2+a=d*(d-1)/2+c):a=c∧b=d:=by
  have hb:∀ x y:ℕ,x < y → (x+1)*x/2 ≤ y*(y-1)/2:=fun x y hxy=>
    Nat.div_le_div_right (Nat.mul_le_mul hxy (by omega))
  by_contra hne
  rcases lt_trichotomy b d with hbd | rfl | hbd
  · have:=hb b d hbd;have:=cpair_step b (by omega);omega
  · omega
  · have:=hb d b hbd;have:=cpair_step d (by omega);omega
private theorem code_inj {n:ℕ} {e d:Sym2 (Fin n)} (he:¬e.IsDiag) (hd:¬d.IsDiag)
    (h:code e=code d):e=d:=by
  induction e using Sym2.ind with
  | h a b =>
    induction d using Sym2.ind with
    | h c d =>
      simp only [Sym2.mk_isDiag_iff] at he hd
      change cpair a.val b.val=cpair c.val d.val at h
      have hab:a.val≠b.val:=fun h'=>he (Fin.ext h')
      have hcd:c.val≠d.val:=fun h'=>hd (Fin.ext h')
      unfold cpair at h
      split_ifs at h with h1 h2 h2
      · obtain ⟨r1,r2⟩:=cpair_inj (by omega) (by omega) h
        rw [Sym2.eq_iff];exact Or.inl ⟨Fin.ext r1,Fin.ext r2⟩
      · obtain ⟨r1,r2⟩:=cpair_inj (by omega) (by omega) h
        rw [Sym2.eq_iff];exact Or.inr ⟨Fin.ext r1,Fin.ext r2⟩
      · obtain ⟨r1,r2⟩:=cpair_inj (by omega) (by omega) h
        rw [Sym2.eq_iff];exact Or.inr ⟨Fin.ext r2,Fin.ext r1⟩
      · obtain ⟨r1,r2⟩:=cpair_inj (by omega) (by omega) h
        rw [Sym2.eq_iff];exact Or.inl ⟨Fin.ext r2,Fin.ext r1⟩
private def pathOK {n} (b:Fin n):Fin n → List (Fin n) → Prop
  | u,[]=>(graph n).Adj u b
  | u,v :: vs=>(graph n).Adj u v∧pathOK b v vs
private def path {n} (b:Fin n):(u:Fin n) → (vs:List (Fin n)) →
    pathOK b u vs → (graph n).Walk u b
  | _,[],h=>.cons h .nil
  | _,v::vs,h=>.cons h.1 (path b v vs h.2)
private def edgeList {n} (b:Fin n):Fin n → List (Fin n) → List (Sym2 (Fin n))
  | u,[]=>[s(u,b)]
  | u,v::vs=>s(u,v) :: edgeList b v vs
private theorem path_edges {n} (b u:Fin n) (vs) (h) :
    (path b u vs h).edges=edgeList b u vs:=by
  induction vs generalizing u with
  | nil=>rfl
  | cons v vs ih=>exact congrArg _ (ih _ _)
private theorem path_support {n} (b u:Fin n) (vs) (h) :
    (path b u vs h).support=u :: (vs ++ [b]):=by
  induction vs generalizing u with
  | nil=>rfl
  | cons v vs ih=>exact congrArg _ (ih _ _)
private def codesAux {n} (b:Fin n):Fin n → List (Fin n) → List ℕ
  | u,[]=>[cpair u.val b.val]
  | u,v::vs=>cpair u.val v.val :: codesAux b v vs
private theorem codesAux_eq {n} (b u:Fin n) (vs:List (Fin n)) :
    codesAux b u vs=(edgeList b u vs).map code:=by
  induction vs generalizing u with
  | nil=>rfl
  | cons v vs ih=>exact congrArg _ (ih v)
def codes {n}:List (Fin n) → List ℕ
  | []=>[]
  | u :: vs=>codesAux u u vs
private def adjB (n:ℕ) (u v:Fin n):Bool:=
  u.val != v.val && (n % 2 == 1 || u.val / 2 != v.val / 2)
private theorem adjB_ok {n} {u v:Fin n} (h:adjB n u v=true):(graph n).Adj u v:=by
  simp only [adjB,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at h
  exact ⟨fun he=>h.1 (congrArg Fin.val he),h.2⟩
private def pathB {n} (b:Fin n):Fin n → List (Fin n) → Bool
  | u,[]=>adjB n u b
  | u,v::vs=>adjB n u v && pathB b v vs
private theorem pathB_ok {n} {b u:Fin n} {vs:List (Fin n)} (h:pathB b u vs=true) :
    pathOK b u vs:=by
  induction vs generalizing u with
  | nil=>exact adjB_ok h
  | cons v vs ih=>
    simp only [pathB,Bool.and_eq_true] at h
    exact ⟨adjB_ok h.1,ih h.2⟩
private def nodupB {n}:ℕ → List (Fin n) → Bool
  | _,[]=>true
  | vm,v::vs=>
    let p:=2 ^ v.val
    (vm / p) % 2 == 0 && nodupB (vm + p) vs
private theorem bit_add_pow2 {m x e:ℕ} (h:(m / 2 ^ x) % 2=0) :
    ((m + 2 ^ x) / 2 ^ e) % 2=if e=x then 1 else (m / 2 ^ e) % 2:=by
  split_ifs with he
  · subst he
    rw [Nat.add_div_right _ (Nat.two_pow_pos _)];omega
  · rcases lt_or_gt_of_ne he with hlt | hgt
    · have hd:2 ^ e ∣ 2 ^ x:=Nat.pow_dvd_pow 2 hlt.le
      obtain ⟨k,hk⟩:=hd
      have hev:2 ∣ k:=by
        have h2:2 ^ (e + 1) ∣ 2 ^ x:=Nat.pow_dvd_pow 2 hlt
        rw [Nat.pow_succ,hk] at h2
        exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos e)).mp h2
      rw [hk,Nat.add_mul_div_left _ _ (Nat.two_pow_pos e)]
      omega
    · have hd:2 ^ (x + 1) ∣ 2 ^ e:=Nat.pow_dvd_pow 2 hgt
      have h1:m % 2 ^ e + 2 ^ x < 2 ^ e:=by
        obtain ⟨k,hk⟩:=hd
        set r:=m % 2 ^ e
        have heq:2 ^ e = 2 ^ x * (2 * k):=by rw [hk,Nat.pow_succ];ring
        have hdiv:m / 2 ^ x = 2 * k * (m / 2 ^ e) + r / 2 ^ x:=by
          set q:=m / 2 ^ e
          have h0:2 ^ e * q + r = m:=Nat.div_add_mod m (2 ^ e)
          rw [heq,Nat.mul_assoc] at h0
          rw [← h0,Nat.mul_add_div (Nat.two_pow_pos x)]
        have hq:r / 2 ^ x % 2 = 0:=by
          rw [hdiv,Nat.mul_assoc,Nat.mul_add_mod] at h;exact h
        have hlt2:r < 2 ^ x * (2 * k):=by rw [← heq];exact Nat.mod_lt m (Nat.two_pow_pos e)
        have hlt3:r / 2 ^ x < 2 * k:=Nat.div_lt_of_lt_mul hlt2
        have hlt1:r / 2 ^ x + 1 < 2 * k:=by omega
        have:=Nat.div_add_mod r (2 ^ x)
        have:=Nat.mod_lt r (Nat.two_pow_pos x)
        rw [heq];nlinarith
      have hdiv:(m + 2 ^ x) / 2 ^ e = m / 2 ^ e:=by
        conv_lhs => rw [← Nat.div_add_mod m (2 ^ e),Nat.add_assoc]
        rw [Nat.mul_add_div (Nat.two_pow_pos e),Nat.div_eq_of_lt h1,Nat.add_zero]
      rw [hdiv]
private theorem nodupB_ok {n} {vm:ℕ} {vs:List (Fin n)} (h:nodupB vm vs=true) :
    vs.Nodup ∧ ∀ v∈vs,(vm / 2 ^ v.val) % 2=0:=by
  induction vs generalizing vm with
  | nil=>exact ⟨List.nodup_nil,fun _ h=>nomatch h⟩
  | cons v vs ih=>
    simp only [nodupB,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨hnd,hall⟩:=ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hm=>?_,hnd⟩,fun u hu=>?_⟩
    · have:=hall v hm
      rw [bit_add_pow2 h.1,if_pos rfl] at this;omega
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact h.1
      · have:=hall u hu
        rw [bit_add_pow2 h.1] at this
        split_ifs at this
        exact this
def valid {n} (row:List (Fin n)):Bool :=
  match row with
  | []=>false
  | u :: vs=>pathB u u vs && nodupB 0 (u :: vs)
private theorem row_cycle {n} (row:List (Fin n)) (h:valid row=true)
    (he:(codes row).Nodup) :
    ∃ c:Cycle (graph n),c.length=row.length∧c.edges.map code=codes row:=by
  cases row with
  | nil=>contradiction
  | cons u vs =>
    simp only [valid,Bool.and_eq_true] at h
    have ha:=pathB_ok h.1
    have hnd:=(nodupB_ok h.2).1
    have hv:(vs ++ [u]).Nodup:=by
      rw [List.nodup_cons] at hnd
      exact List.nodup_append.mpr ⟨hnd.2,List.nodup_singleton _,fun x hx y hy=>by
        rw [List.mem_singleton.mp hy];exact fun eq=>hnd.1 (eq ▸ hx)⟩
    let w:=path u u vs ha
    have hs:w.support=u :: (vs ++ [u]):=path_support ..
    have hw:w.edges=edgeList u u vs:=path_edges ..
    have hc:w.edges.map code=codes (u::vs):=by rw [hw,← codesAux_eq];rfl
    have hl:=w.length_support
    simp only [hs,List.length_cons,List.length_append,List.length_nil] at hl
    refine ⟨⟨u,w,Walk.isCycle_def w |>.mpr ⟨⟨?_⟩,?_,?_⟩⟩,?_,hc⟩
    · rw [← hc] at he
      exact List.Nodup.of_map _ he
    · intro hn
      simp [hn] at hl
    · simpa only [hs,List.tail_cons] using hv
    · change w.length=vs.length+1
      omega
def expected (n:ℕ):List ℕ :=
  (List.range n).flatMap fun j =>
    ((List.range j).filter fun i=>n % 2 == 1 || i/2 != j/2).map fun i=>j*(j-1)/2+i
private theorem expected_mem {n} {u v:Fin n} (h:(graph n).Adj u v) :
    code s(u,v)∈expected n:=by
  have aux (x y:ℕ) (hy:y < n) (hxy:x < y) (ha:n%2=1∨x/2≠y/2) :
      y*(y-1)/2+x∈expected n:=by
    simp only [expected,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
      Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
    exact ⟨y,hy,x,⟨hxy,ha⟩,rfl⟩
  change cpair u.val v.val∈expected n
  unfold cpair
  rcases lt_trichotomy u.val v.val with hu | hu | hu
  · rw [if_pos hu.le];exact aux _ _ v.isLt hu h.2
  · exact (h.1 (Fin.ext hu)).elim
  · rw [if_neg (by omega)];exact aux _ _ u.isLt hu (h.2.imp id Ne.symm)
private theorem family_of_rows {n} (rows:List (List (Fin n)))
    (h:∀ r∈rows,valid r=true) (hnd:(rows.flatMap codes).Nodup) :
    ∃ C:Multiset (Cycle (graph n)),lengths C=↑(rows.map List.length) ∧
      ∀ e,¬e.IsDiag → coverage C e=(rows.flatMap codes).count (code e):=by
  classical
  induction rows with
  | nil=>exact ⟨0,rfl,fun _ _=>by simp [coverage]⟩
  | cons r rs ih =>
    rw [List.flatMap_cons,List.nodup_append] at hnd
    obtain ⟨c,hl,he⟩:=row_cycle r (h _ (by simp)) hnd.1
    obtain ⟨D,hD,hc⟩:=ih (fun s hs=>h s (by simp [hs])) hnd.2.1
    refine ⟨c ::ₘ D,?_,fun e hed=>?_⟩
    · simp only [lengths,Multiset.map_cons,List.map_cons,hl]
      exact congrArg (Multiset.cons r.length) hD
    · rw [coverage_cons,hc e hed,List.flatMap_cons,List.count_append,← he]
      have hinj:∀ d∈c.edges,code d=code e → d=e:=fun d hd eq=>
        code_inj ((graph n).not_isDiag_of_mem_edgeSet (c.walk.edges_subset_edgeSet hd)) hed eq
      have hcnt:(c.edges.map code).count (code e)=c.edges.count e:=by
        rw [List.count_eq_length_filter,List.count_eq_length_filter,List.filter_map,List.length_map]
        congr 1;apply List.filter_congr
        intro d hd;simp only [Function.comp_def]
        exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq];exact ⟨hinj d hd,congrArg code⟩)
      rw [hcnt]
      split_ifs with hm
      · rw [List.count_eq_one_of_mem (l:=c.edges) c.isCycle.edges_nodup hm]
      · rw [List.count_eq_zero_of_not_mem hm]
private def mask:List ℕ → ℕ
  | []=>0
  | x :: xs=>(1 <<< x) ||| mask xs
private theorem mem_mask (xs:List ℕ) (e:ℕ) :
    (mask xs / 2 ^ e) % 2=1↔e∈xs:=by
  rw [← decide_eq_true_iff (p:=(mask xs / 2 ^ e) % 2=1),← Nat.testBit_eq_decide_div_mod_eq]
  induction xs with
  | nil=>simp [mask]
  | cons x xs ih =>
    simp only [mask,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl
private def consume:ℕ → List ℕ → Bool
  | m,[]=>m == 0
  | m,x :: xs=>
    let p:=2 ^ x
    (m / p) % 2 == 1 && consume (m - p) xs
private theorem bit_sub_pow2 {m x e:ℕ} (h:(m / 2 ^ x) % 2=1) :
    ((m - 2 ^ x) / 2 ^ e) % 2=if e=x then 0 else (m / 2 ^ e) % 2:=by
  have hge:2 ^ x ≤ m:=by
    by_contra hlt;have:=Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt);omega
  have h0:((m - 2 ^ x) / 2 ^ x) % 2=0:=by
    have h1:(m - 2 ^ x) + 2 ^ x = m:=Nat.sub_add_cancel hge
    have h2:m / 2 ^ x = (m - 2 ^ x) / 2 ^ x + 1:=by
      conv_lhs => rw [← h1]
      exact Nat.add_div_right _ (Nat.two_pow_pos x)
    omega
  have hb:=bit_add_pow2 (e:=e) h0
  rw [Nat.sub_add_cancel hge] at hb
  split_ifs at hb ⊢ with he
  · subst he;exact h0
  · exact hb.symm
private theorem count_consume {xs:List ℕ} {m:ℕ} (h:consume m xs=true) (e:ℕ) :
    xs.count e=(m / 2 ^ e) % 2:=by
  induction xs generalizing m with
  | nil =>
    have hm:m=0:=by simpa [consume] using h
    simp [hm]
  | cons x xs ih =>
    simp only [consume,Bool.and_eq_true,beq_iff_eq] at h
    have hc:=ih h.2
    rw [bit_sub_pow2 h.1] at hc
    rw [List.count_cons]
    split_ifs at hc ⊢ with he <;> simp_all
private theorem nodup_of_count_le_one {α:Type*} [BEq α] [LawfulBEq α] {xs:List α}
    (h:∀ x,xs.count x ≤ 1):xs.Nodup:=by
  induction xs with
  | nil=>exact List.nodup_nil
  | cons x xs ih=>
    rw [List.nodup_cons]
    refine ⟨fun hm=>?_,ih fun y=>?_⟩
    · have h1:=h x;rw [List.count_cons_self] at h1
      have h2:=List.count_pos_iff.mpr hm;omega
    · have h1:=h y;rw [List.count_cons] at h1;omega
theorem certified {n} (rows:List (List (Fin n))) (m:ℕ) (hm:m=mask (expected n))
    (hv:rows.all valid=true)
    (hc:consume m (rows.flatMap codes)=true) :
    ∃ C:Multiset (Cycle (graph n)),IsCycleDecomposition _ C∧lengths C=↑(rows.map List.length):=by
  have hnd:(rows.flatMap codes).Nodup:=nodup_of_count_le_one fun e=>by
    rw [count_consume hc e];omega
  obtain ⟨C,hL,hE⟩:=family_of_rows rows (List.all_eq_true.mp hv) hnd
  refine ⟨C,(decomposition_iff_coverage _).mpr ?_,hL⟩
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have hadj:(graph n).Adj u v:=mem_edgeFinset.mp he
    have hne:¬(s(u,v):Sym2 (Fin n)).IsDiag:=by simp [hadj.ne]
    rw [hE _ hne,count_consume hc,hm,(mem_mask _ _).2 (expected_mem hadj)]
private def pairCoordinates {n:ℕ} (h:Even n):Fin n ≃ Fin (n/2) × Bool where
  toFun x:=(⟨x.val / 2,by obtain ⟨k,hk⟩:=h;omega⟩,decide (x.val % 2=1))
  invFun:=fun (i,b)=>⟨2*i.val+b.toNat,by cases b <;> simp <;> omega⟩
  left_inv:=by
    intro x
    apply Fin.ext
    by_cases hx:x.val % 2=1 <;> simp [hx] <;> omega
  right_inv:=by
    rintro ⟨i,b⟩
    cases b <;> simp [Fin.ext_iff]
    omega
private theorem transfer {n:ℕ} {a:Multiset ℕ} {C:Multiset (Cycle (graph n))}
    (hC:IsCycleDecomposition _ C) (hL:lengths C=a):Realizes n a:=by
  classical
  constructor
  · intro ho
    refine transport_decomposition (Equiv.refl _) ?_ hC hL
    intro u v
    change (u≠v∧(n%2=1∨_))↔u≠v
    simp [Nat.odd_iff.mp ho]
  · intro he I hI
    obtain ⟨r,hr⟩:=matching_coordinates I hI
    let q:=pairCoordinates he
    let g:=q.trans r
    refine transport_decomposition g ?_ hC hL
    intro u v
    change (u≠v∧(n%2=1∨u.val/2≠v.val/2)) ↔
      g u≠g v∧¬ I.Adj (r (q u)) (r (q v))
    rw [hr,g.injective.ne_iff]
    have hp:(q u).1=(q v).1↔u.val/2=v.val/2:=Fin.ext_iff
    have hn:n%2≠1:=by obtain ⟨k,hk⟩:=he;omega
    simp only [hn,false_or]
    constructor
    · exact fun h=>⟨h.1,fun hh=>h.2 (hp.mp hh.1)⟩
    · rintro ⟨hne,hm⟩
      exact ⟨hne,fun h=>hm ⟨hp.mpr h,fun hs=>hne (q.injective (Prod.ext (hp.mpr h) hs))⟩⟩
structure Key where
  t:ℕ
  f:ℕ
  p:ℕ
  k:ℕ
  deriving DecidableEq,BEq,Repr
def Key.lengths (v:Key) (n:ℕ):List ℕ :=
  List.replicate v.t 3 ++ List.replicate v.f 4 ++ List.replicate v.p 5 ++
    (if v.k=0 then [] else [v.k]) ++ [n]
private theorem shape_eq (v:Key) (n:ℕ) :
    (v.lengths n:Multiset ℕ)=shape n v.t v.f v.p v.k:=by
  by_cases h:v.k=0 <;> simp only [Key.lengths,shape,h,if_true,if_false,← Multiset.coe_add,
    Multiset.coe_replicate,Multiset.coe_singleton]
  rfl
private def unpackRow (n:ℕ) [NeZero n]:ℕ → ℕ → List (Fin n) × ℕ
  | 0,w=>([],w)
  | l+1,w=>
    let p:=unpackRow n l (w/n)
    (Fin.ofNat n (w%n) :: p.1,p.2)
private theorem unpackRow_len (n:ℕ) [NeZero n] (l w:ℕ):(unpackRow n l w).1.length=l:=by
  induction l generalizing w with
  | zero=>rfl
  | succ l ih=>simpa [unpackRow] using ih (w/n)
private def unpackAll (n:ℕ) [NeZero n]:List ℕ → ℕ → List (List (Fin n))
  | [],_=>[]
  | l :: ls,w=>
    let p:=unpackRow n l w
    p.1 :: unpackAll n ls p.2
private theorem unpackAll_len (n:ℕ) [NeZero n] (ls:List ℕ) (w:ℕ) :
    (unpackAll n ls w).map List.length=ls:=by
  induction ls generalizing w with
  | nil=>rfl
  | cons l ls ih=>simp [unpackAll,unpackRow_len,ih]
def verify (n:ℕ) [NeZero n] (m:ℕ) (v:Key) (w:ℕ):Bool :=
  let rows:=unpackAll n (v.lengths n) w
  rows.all valid && consume m (rows.flatMap codes)
theorem verify_sound (n:ℕ) [NeZero n] (m:ℕ) (hm:m=mask (expected n)) (v:Key) (w:ℕ)
    (h:verify n m v w=true):Realizes n (shape n v.t v.f v.p v.k):=by
  simp only [verify,Bool.and_eq_true] at h
  obtain ⟨C,hC,hL⟩:=certified _ m hm h.1 h.2
  rw [unpackAll_len] at hL
  exact transfer hC (hL.trans (shape_eq v n))
def keys (n:ℕ):List Key :=
  (List.range ((n-10)/3+1)).flatMap fun t =>
  (List.range ((n-6)/2+1)).flatMap fun f =>
  (List.range (n-4)).flatMap fun k =>
  let p:=(edgeBudget n - (n+3*t+4*f+k))/5
  if (k=0∨6 ≤ k)∧(n=24 → 2 ≤ f)∧3 ≤ p ∧
      3*t+4*f+5*p+k+n=edgeBudget n then
    [⟨t,f,p,k⟩]
  else []
theorem smallish_key {n:ℕ} {a:Multiset ℕ} (hn:17 ≤ n)
    (ha:IsAncestorList n a) (hh:a.count n=1) (hs:Smallish n (a.count 4) (a.count 5)) :
    ∃ v∈keys n,a=shape n v.t v.f v.p v.k:=by
  obtain ⟨k,hk,he⟩:=one_ham_shape (by omega) ha hh
  obtain ⟨_,hp,h24⟩:=hs
  have ht:=ha.fives_threes (by omega:2 ≤ a.count 5)
  have hf:=ha.fives_fours hp
  have hkm:k ≤ n-5:=by
    rcases hk with rfl | ⟨_,hku,hkm⟩
    · omega
    · have:=ha.five_gap (by omega) k
      have:=Multiset.count_pos.mpr hkm
      omega
  have hsum:=(congrArg Multiset.sum he).symm.trans ha.total
  simp only [shape,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton] at hsum
  have ht':3*a.count 3+4*a.count 4+5*a.count 5+k+n=edgeBudget n:=by
    split_ifs at hsum <;> simp only [Multiset.sum_zero,Multiset.sum_singleton] at hsum <;> omega
  have heq:(edgeBudget n - (n+3*a.count 3+4*a.count 4+k))/5=a.count 5:=by omega
  refine ⟨⟨_,_,_,k⟩,?_,he⟩
  simp only [keys,List.mem_flatMap,List.mem_range]
  refine ⟨a.count 3,by omega,a.count 4,by omega,k,by omega,?_⟩
  rw [heq,if_pos ⟨hk.imp id (fun h=>h.1),h24,hp,ht'⟩]
  exact List.mem_singleton_self _
private theorem all_realize (n:ℕ) [NeZero n] (em:ℕ) (hem:em=mask (expected n)) (m:ℕ) (ws:List ℕ)
    (hk:(keys n).length=m) (hw:ws.length=m)
    (hv:∀ i:Fin m,verify n em ((keys n)[i.1]'(Nat.lt_of_lt_of_eq i.2 hk.symm))
      (ws[i.1]'(Nat.lt_of_lt_of_eq i.2 hw.symm))=true)
    {v:Key} (h:v∈keys n):Realizes n (shape n v.t v.f v.p v.k):=by
  obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp h
  exact verify_sound n em hem _ _ (hv ⟨i,Nat.lt_of_lt_of_eq hi hk⟩)

private def em22:ℕ:=0x3fffffffffdffffffffeffffffff7ffffffbfffffdffffeffff7ffbfde
private def em24:ℕ:=0x7ffffffffffbfffffffffdffffffffeffffffff7ffffffbfffffdffffeffff7ffbfde
private def em26:ℕ:=0xffffffffffff7ffffffffffbfffffffffdffffffffeffffffff7ffffffbfffffdffffeffff7ffbfde

private def ws22_0 : List ℕ := [
0x77a40755fa26825eac08856c6cecbbdbe147b4be74cbeac30d7ced89c69b2ff7d1a5f9d5c9ffa7a179bd23a243f976b62efe733acd1b9af5dd0add3bac53d44b3bdbca170bb424cf769b4c53b7a9ff88d4789d9b4523948f0aafbdbd98754706ff0194d9533d3429db9c1712d970b73bab2d3577a63ca2be0a185,
0x17768c63952d065db17ae6effbb128d1a6f9c50371f55bf2a282ffcbf2f53cf7b76c0a00471ffb2a2b561cbea1abe471d7ba324138f3044b948e98e182ac5ea275f5ff3a9d96968aebb17c76495fd8bf7a6f3543b48ff8010d4da31aba6265ad4b172ca7a2ee3220c74625b26dde6be4a79e2e9d340d20df79ebe7,
0x1ff9c4d74ce49b563c69290ce51287d021bbe39c79d2f39115b299d6e0e4d8fcede61fcac970954fa19eaf8c968ba977da14a2bedade292f2aca7260a696873a9938b9422d68ff548553ac720b818c84fccbadd3d363e6f2c051d9e87c8f8b1d5ce838f5f85eddf50db3871ef42baeed90a0718cbca37e19816dbb,
0x7e3de32c66ffccc437e8f169ef34a36cb46bb2d973ab6233080b64200bd79cc43caaf5b4d474933d946c90103cf95eac725dccfb78db6305b87cef4738a092c45cef4b9c80cf19b4648c0edd2e547fa788dd9b5e7752ce626442752e7c93894d5172656d9604f46346a3b5401d62388d6370df90cfd07312b435,
0xbda7c1d0179c8303176c90497a3bff6f80c492eb476eee12301495b9d44d25bd9809cb99a677d4390d57cafffbaec3284a781c6a96f2f18e9ad7879cc9582360ffd9087d5b3490c0b45de9904956a5533b9d258ba911ea41fca1d34819df54778d203e28ff1e9f645261da62f9f114e0f218bb40d210655bebfca,
0x73b153a01c9cbf7a040287ce911b7a9094e133d35aa681e3a01afe04019e722c4a30b97e127e4543a4261ec8c787abf7b9d0541ef1c18d8ce27b0fddab7dd3c2b3a3657b4618fccaa13cbeb3def703ceaa13afba153fbdb85fad09831b3d42630b7e8b541cd9dd3271e9a70e8eab47f917a785f463ac9842003cf,
0x4401705c3fbcd5be29ebaacd60bfee0088ef1065009e9a6e4b9a48fe2f7ddc59de8a41c7a6b8affed337ab4cda5da884367b2ab3b182c6cbc7dbbc3b7d3fae37b60993f08eec755fe93f580a9255ba5344490f840f7104abb071cda06b7a593c95fa29638e334d57aa73f144bfba058be8cd40e82f22105e5f240,
0x5ea1604abc1bab7f688b83a64c0043d8d6ef2ea16af0e07ee70bd88ca37918ab294a6fa1124708c8e13d414838db692c0b12dc998827a9f22728e6de0b7a9d9f608cd6526dd3a400805d036bdd1de909a25882554490e0ca4d561c19f9cecca839592f5c7b9341df877e717cd445b9488bf4e25c7916e4a260cdc,
0x180bccc73d18e242e62393bb321a422bf8dae98bf9c54adfe1be5e73f31621e3f497011a08b544d74868f71b662daf3f66e7bf85624fda6f55a74e349d9bb0feb4bf0e5198530909f75940c911f0c5961f70b388fbdf0e34d654c2434bd506529b54c6f2a7703e97261262e42488d030c9b2fab04609bd7df8db4,
0xe63f7a826f48cdf2a18db32c149d284d790f3a7476152edeba850cc07a328f2642257d90db3aa5b30dc08497329e37e33031fc3944baa666b3f572b3f30738ff16edd58abe2a24a625708e8834470ede2bf5e7c89702e1760966dceb6ae38ab0f31d17e059e1e101dd90e09742c71cdc763b1ffce3ac6f5df29c,
0x8a5c6597a2a28731ccd1094d01d23a9e2eafb17ace369a943ce0600f97bc418702d3fdfe5f3a41df2d5a3d02b6b21bbc4f8876b774f48d5259db1fc3febe98492c862b25cf7e725e2b74c2f0e0bb65959b7d49283f93d8e176118d5c393288000c254416cfbea370690a47e9c989ba02616c5434fe89d75c7e0bc,
0xd7accbc4ea2ff0a3e91a7d3254bac289241da382f12a16351e2182ff1eb6ce1ab632c7ffbc535f29ecd14bd24b25e905845568b4cabbd3602cf87f18d66f34f3ec7dd7a1e175c1f56adfc1a4b7bbeaaee061b9aa9e98b562fecae1ee21fe710065e8687f6b8e5b2a776a432de948807b9d45e60f9799b13aa1b64,
0x19138614cc33469c2fc8be8085c816137abce56c1576bdf1e0ec3d67bd524b486712f301629cff2bf5d9575feaeca991c5692fe5bea525194ebbe82099e5a3a8d18d9675ee29478cc827addfdb206d0eaf9b6966e46a7f95a24d6eaeac18b1a3c5beed6f07f82e6fe12dffe1b1901ba3cae81f94a44e6fb591ecb4,
0x8ce814feda27db8c5f7f743184ebf9cf498950f1cfe3f866145a71f68570896cc34897e5b74b33a1f2b8563d3f0a4f01bb869e254236eb47fb0080c6a1404f6b091650ccd79e1023e52be9b5343ed4925652376fcecd4140eaa74bdce6a841c6f60bbe042a55f44c5232ac6f043017d32b391d6be87c5a58ab6a7,
0xf65f1c44c3195b24ba778a2bb65bc1dc048180180f2c8ac0b5f16b31ab79a89c10c7ae207c9f262bb0182983eaa8f269a208d21700813c21895c46575494f0f0248ab4ffe426b41dad7f1d6d79614bcd9f42494026ab16b4622d847d38edccded3e228b74798b633af4385aa8f438c899f317aceffef5eb96837d,
0x1f3779c58468a9dfdca6e35c6287d05bb15ce452216de29c8d2aead18980c544cd2db5eab7e278687b3ae82e80bab51385e2e34d3d034c63cde7884ee2276630e34da5dcf9246f71a7b211f4c469ee0abf6f6eb9e1ab2d44c6733f060e88f198230e3056027ed20a201eaa2f19a0a5a519ef0b9df7ba6670fba09a,
0x10bbf5dd90de06358dddceae223ac18bcacc41bf3b0f42400fb5285e62138bbb80d78f8a4f48a7c9390000931cd3d06e62bc691c3c203edb17d3d8038572fb0d792a562fd1d80ef43f803764b1f54fc371d4614f05000d04a45b6c6d8aa5542f9fe091a1d0c9b5199ce08bdccb40a1f0e56cb1d8d15af0d43f921f,
0x105eb1b3a2993030cff3465c4a1e0e71066c67c997995c26db55177d031bc8d6055856508b7757b8f897888974d725f5c6893c9a905003d938b701701194ff0618c87d310d5b803cf47151ea804aab003e41c61504b891d0773e6304861a884a651ff167fc9450659fb6d2f766acdb88d24300b57ac6b145dca269,
0x1c8a4645c4c2b94e59d9f9cc8d35a30e965538171ab6e28ebd2b5a35acb2f90ecf0f8dfc9e24aa482b05de2eaed6cb05911731d1743c0948505eb14d52952509aa24abf5c4c15e7ff8b13da4a389e04c6c98a559a88f17409a5a24847452e88d073b34d1d43baaf51e1942b73dd20effd662ecd754b99fd849db02,
0x124a454210e52165f87489e62bf8e66a2be7f9b5d270de5993b4885958a927245c29811ae752dbc7838ecd447c10330918d07f399374cf7cac53e650349a993269ff9ce733d7e50cfedc2a55d7f021fb388497861acf637561507283f3ff0e648c1e33eb78013a13be36dc68fb0b911016b7ae21a09c6ec2067765,
0x906f30340de29efa105a6bc088ef42d908e52f35b4c1ff6211d0a79c427274ed17a6aceee0a0c08230223e9478cfa1971773fccf91bbd226b36f915703d95b396a26fe0dc34aa8ca51a5becb6dc46be449e5e2ff9c13d11fc236eb17c84fb8fa25414154f77c01398b1347cc0674f6711cd5513994846ddd0c317,
0x107bf30805eab052cb1e94c08969dda8b5b83f07ce765218d67b98f708d77ea04e8a92a5fcd845519daa7ab2605ca8b37172fa64787c860cde38dc944e9391b797d4eb40792445647041ceaea3ffe8e13deda89c493f5769e88010f2a1406c9e0f979334307b160a689ea49423195c9d8efaa57500eeb7fbab736,
0x1e358420533091670907d682635f3be30f2f9daf31fcd66acf7450820ad038c19a06fd380a7781dd15974dd15fd0d440b33d9f1b4253a5521d26df4063d89f25c82fdb3654732b6bb676b5871b68dff289a3f04aaec21d64da4d2b0cb30abb7ea58c68a1530182dad442e46262864d84fc2815aa02e9f63f7e0db3,
0x423fa54b7e87c844448ea3758cf178f6fe48a54e081d824ad920233f784754ace152215dff5084fc7d5037851cb1b9b25537516a39d1f24cb4d0951d208767dcf394e64e57ac5d59f9815c7cf0b19df2fa446c42bd797a19715091c56180206fd78de5ac2ce6601e2c104792643e85f99a6dd88df408e355c1d17,
0x1e3b842f7d027ce3c918183b6314861077cc9f69c049003b582612d45bf0a69a545552a5a50c562b6ba2c157574b2cad3bcac06bc79af0e1896e6be35067c5a23a7c86cd21364983e8041938f3f439de9ee40178de5eaf75737c2b59c376e3e8e182fd456e7b098d2159b6dd7ca9b74aa83588273fcd1fa8fc12b8,
0x98630a3c0cf31988e43ccd06a9ee1e605f7d5705e0d81c733f4ada073e2d24d3341fdc706ee3fcff24557bd1d4ff73d3a13edf1774407a4466635cefc2b7a520b5cb7ffef0b04a880f009f806f4f91a8ef07c1a1b9b5a27a860dbc4aa6f799edd5b1320c857c6ca629a9baa877b0b5f00f712546dbac510175e5b,
0xdb4edca0704842e7a998356d64c096eab00ac06044d916f15fb50daa86016151d8d1485e8c8f4c819d21fedefe12646bb1d44394149edb178ff72b72ee84053eb4d7e3f9973d3b713741008a17fb977b5d7eb084e16cbe723145024a7c78cf8bba838961262d39d58c05c8eff23ae0c5318864dd7477d70be60b5,
0xf93ae4543d9b5ab4be015cfa6c2fc1170fc70754bb9a4a51843f29f30da10b3310d92365a379b746e28c190799d41727d4c0921ff84014eb122843441958a96969c7770c68f75ab312700da23ab37577b01b8596a003b57907f8583208faa04fcdd312dca63ea1ff312845c23dfd34beb273bd9354bf4c1fe301f,
0x36150096081b41618de36cec8bc3225b2c44eaff68c40dabce1b98bb816765bb8aca585b6ea27e5ca1c5c2eb022846d5f0ffb0666f02defd6894cf121af37c92a44b62fd93911cce1a8e31cc8aed8ca32a74cf266dc46b6de395bc2489551e1e58bc412199663b130d05437794b01b4c0bad708abd88e7f8140a0,
0xfc52359b44052bc8eba34c8b0c4bd58ee1dcc8c3af9d2e58ee4bd4105acdfb85f1301e0e640eda1e83a4a7bc505b888e8b3c35b0263ec3cb94a8aa4ee33da2ced4d7d224b603b0d6bb487ef1d733e674f4a1592269b6dd7524a9c448c597501b86f6873f2720cf44ef99699dc30b32b2ec94b7dd276aa281e3f7f,
0xdf3fec070d871ab03336b8283f9b8da3034d14d5359be0cf553bd5aa62a9ad95de017b6f008b2afa1c24310c79c14927137eca93fed80ea534480971831976642076cfb6116713eb467ada919be6414a5230ff9436cce79dabe086f10603539c12fc1deb08158f73b8102f5aab9c84defe2149ae2be10f429963f,
0x4f3385c8a39c7d6461ce293aed5d814e894be7f3894c7ac6ffab34cbaf33d89a1112386adef451ca37afac52add2f49177ac4a0920ccd70f58169dfa70c7211b6549e39674a9dd83be400bb61550d11cd479eec15eca56418b153cb16493aed99e3c7a4688df2a513fe6035c40309bb061a3600736e48628e9f30,
0x77eafd195b90f7fe68bf9b88bae9e80a3d0af57bbc681c770800208a466ab4d6eade9d3646df662127bee071a82161e7f8e134e744ed9bfa82f1dcb33eee7b6fc71836d0434ae2b492fe6fa930f3da928d109360ec022bce703b24ca8b0aa67ccba4a04efd97c7517202ee02f457dda1930d040590c271463a131,
0xd1719d988e1a6bbad785471bbb0d3d304a34ac14237ffd8a54c548fc86b55ad99ac5560a0d15d84f96eb5faf0280ef9e0dd9e126974ccd0b299b315ae048d78190af40319bc0dcb3fff0d4679768fb761873ca1e0295b0f05f3d155f83a471af292407b3fc9708a668406d72a22e24bf8334b3a49a543bac6ab81,
0xd3ab966bad10fcba0da6b188048a11b9bf33ce26f56b95ad31aef618d276a1b06006d11583a87e110be4a1a7d1c3cc4d970058df28924616786998f6af3f597b5ff8defca854b0ae1e22dce1ab448660cdf170b7b40b653d47fd616d83aa8226be9df07ff209f2485c78ca9c44500c9f9be78fc13a2085298fb89,
0x878a98e44238826d0fee84c885fde30f4ebccccb0af58c0b1ee723e5379f8be5017d5e2472ed7b7daf66131d789461f416e291eaa15ead857c2aa6a02db8043395a3800d601d3c6038eaf09b20434133b27d0cb29772f83c965e22ea681cc9e301bd4db2045d5b651a68a012b908099546b90ef5c9add38036466,
0x13b21340c1b0373690c447d54ed9228ad4eee1e9dd4764481fc9191ee61c748bc183b2485994cc10eb52c3c5bcfbbcaf5403bd052f9d41b03767793fa64018da09257bc7dfbc0190b7f23eb7dc25eefb49fa936c764f7b005d7c759a6a3fa108eef01fb551bb958ed0bc8e415f4a550a9e10047414134d31b49996,
0x16fec9811c05411f43b9f0cab1f8f32b0b346c6d556924484b5c910e4ecb3e24cbbde0373bafbad62801750eb1eb2a49f017dc7140aa7dcdd43603c729d0a5e6d66dbcb53e5ef63027e060115a9eef3aaa1e6ce95d6723166faf7f3a365a45d12d31fa946d5addebce8007e3d1a26612201824fc1372520571110f,
0x1e0b3fe930ea3fc2f448f19b95e4b2f4025a3c1687588582d178a5d96986f2ea920bcc6b04c34027366c3100fa30764bb3afe868f252ca94c809edb9d9126fa61731eef98bb73e2cc1d521c27e8819730cf0422b4461d170589099fcad57386d1092bac3b0db284ad181a1e3ccc668bf2347d1ffe43e04b5d04fee,
0x1706e7c78a6798e19a9040b52d514e4fcd154f45fda2b84eadd96660e442003ffaabd3508d47582a817258a87ee11626f8c96a1a051f0786508b20b8f18ce028d8f3468128394fa9a80ae123167733296c9073ea1a53e0ce0b06ba3527fddc3a0b54f96c75cf040b133ee9a7c01f26019561a636b56a42d3af1fc4,
0xdb1e25e4590e504d627334efbd4afbc89374aea185817e1806f2dc2d699f14a0648be785cd083ac5a40d638bb3fcad86698af1a42a6fbdb1648a14ef22441ed12e9d43e97ac8ae62e0b71d57cf7234b47958cb2f4153eaa41b8d7e9624d2636e9bd82667fd8b9b88c151b88705f45d8936f93b747db60478d0632,
0x1c4046b9e87fc6e0e474ab6184ad10f32dfc8c9522666ddc79933d1bb1fb387add4e7c231804a3cab43093f3b7f02d4380c41c75e250bbd6548251a818be5cba98b82a56278529a22c9976fe4a0058b4b1a3a8361811d99320a3c58b2ba2bddfad8b3d2e643783ab937b213e41cf221eaff4a801d70cab22568784,
0xc87e5c487be3ac6da8fa1b381a7260c796b81e16bd15ab0f5b339b8348063542ff904d60b67012893cc232a1abcc91ea158af1f3ac72506117c8193f7cc417a9f4df23151e14caa9ca040b661fb3143f9727a37d3008bec60ed02ad6f2f3def7b95b74b20291b20d9779997e7f2febcd95ba7b8dec4943c3e93a1,
0x18d43ac6629d647ebd95ce593ab5fcb69de1e1c93ce741dfa2ec0b64fe7bc7a840c006b6278e1a83ffa830c3df432213a5a7de540d4a0955ce29d39b57208a9adde8426a2dad9659eaf4f76dc77fcbd185e06bd12392e90d878a8db37b796b4cbae254a60a79cecbc30d4e43c1cc20cbc77852381b276dede22e3d,
0x1150dece82dbce78e15d573f10bb1e757e36bb80bdaa06fa0a8fc500c84152cd2b0ede3168eaddacd4f7cd8313912985261c86023a0584398dbf6d8716cb6d29f21730f045c9a78365fefb36bf4ad63343ad6c60d415282e76e467d38a6c4c2fe2286c9b4569ab577b8231d7ab1457a30c11aba056b4afab0cb69e,
0xf805eaf2039c2c4b53e4cc5a77071ed4588536425706f6b717ccba1879001d6f5306415fd43fdc1dc1b43dae736a66f13b412b109c7c9a0e6623762d23b6948e3c9fd691bced70e8c8113acd023dd84c39818c90ee113ec7055957228f997d97de90ffa0667b3abc86744df354f27bf52425a68f0cc87db175a8d,
0x1a8634871ee1c29cf3c3f31f0788a34a88ce98994775775df72b8d373de04774c27487fb81197bd4ecf40a3d1949a75d2ceb0e7c60bcf63d1c2d3298b1855447f74e95a377d476a607d308d692452cda9b658b09dc4f641ba7276464d301d24e8931bf7fcf55f91a5ca266fcaeffcf0f7dbefe20dfb79f77d9f272,
0x21084e5391df797c3c82c5ca593d3454b8f5af604187f9a3f66a9df5972732db83b1541c95470ca99a79fff21b3b485ffac42957c7a24060188fb32fdc948ad35174c2e384235e31dafd7f7711b86f6f845e654fab895e7d037dbea2836e0c7b627d05ae74157051057d3e3c894c07cc3e08a5f259cf4be93eac2e,
0x1c8c54a6fdef18f0df2c4a1d803c5379d56b6edf04e0a403de0cf392116b4e2f10cd671c9d2fcafcd2120c0ba2f36c65d89234e0920ea666235fcb25360116af67d035b0a7dab3214ddb2c7277dd0468951a5a2582ef7bcb848d53aa0b312c2f240b7c808e508f692f176f86cf6af296124526db1da63530c4e248,
0xc49cefb5f7d4c047a2acfd608ce714fe833aa1ada71c79177aa6aa8b8a1addcd8837b79b14c51c42c9d91a7650e992a60da4b071ee604441eeae48b0199cd97816d54fddc54cbf058dd8122dddd4f7b2049971adf00a7d02bba4af47f6fc7946bacbe5146e14e57f23e412932a37ebad9bd71a183a789266d1e73,
0x1286dc30c79d5f7b8fb2db2b892c4b1f6ddc2c2a2c1e2db9fc2c8957810d7ad6b41f03710c18214d01c3a451415c237d7fa1e9bf1770bdfc2116ae33cef2e53a9738b9d1ab27db0237bb4675f14fb5552d1d2f8b8dc1fc585d0ae8d3fccafd3f9aff26e44372c7c991e2d18da8c82aa58d58af79c7415abc24421a,
0x157ba6b74e526b124142b76f608a744b1c7b96c2b1439ca7362e540d4f7945d79bce63c3348287f8d80fbe63bd31c16313ac698154ca6f651de0b3c2dfd5f23ab6cfbb80ad17132dd3bdb39e1364b4576ab5685223827d5c566368953082ecacefe28191d92e2d6c85b26bbb8ea6ea94d952528a67fbe5dab05d41,
0x83a130e12ba96d9fc77a4882623b8a78e79a30d790e7e7f1b6e694fdd24a002773cbd7d83791b10602d95085c6d28fa89035a9a670155443f1d4149ae7b4d7e77e076e0ea5e824b9344b5e782c4ad6f64aac3355380093a2ef7bdecd6ac039b56d8327c6bb1807599efe3acf5e055c865b003a57c9697d009100e,
0x1dad3d215ab402f4c7776dc8b661334ed8bd3c406fd9423f747ff213ba7a3aeb54fe291b99b8b3ce34b26d8ed5b7d70d03039abd5061d14e9b55cee26c4ab87e622a65873e60a9a7e3d2041e0559c5c876d2ccb7626a0b1fbf0258c4e565fae78ca0d83e3d68399f0bd32d9b25ccc7befda84734ac3fb7b2a93606,
0x2965290011df4253b04c0bea84e64ba0503175151c77bc807711d9867c7632024e9172c616f686d1e5c5f0e9cd24f560f19896de2809eff29f250c967a0bc39e61ceb89d6e5c48c380606598c0119117b1a4108a05447a4d3fd2c57c56482d559b1983f3c57b816cd0d11f04bd9a41086f8a90b4152f2a0be04c,
0xeb3c658bbf2af5ed5204e246e0dfbc740735c21fb09683b1509f265282f12a021732498f21f5f126e021e010b283baaa91e8582f79b2f19e6d71d0479ed1afb1ba9edf3476dab5dc88d8fd2de2a3e2d015c9be75771f8b4ee643783e5070e1510a04a7adfe5472b9dbb7647ec2e115aed851902b115b409fd80f5,
0x58bf4b5da60ea96ad94bd70001fbf07d82a948f99fdb1831a3dad9d347a9242b7b133d3e2678a99001f55eb8bb308ee295391c73149e03da9197b7648872f48214d8c00e86eb68cb3b527a7c49ad0b48e5c7cfb3819780461230860734a2a4e99e85e9a635518708e5264e7e82ecd32c5c7f6d73cb104cbbad1ae,
0x18e91134f3f350e3a34a1da27fcd69ffffe4923803a12f04a9be563e7a3e61b57d8af32874a47421284d11d0f81660c4d09dd5f826d8c2051205678818f61fffd4f7752b01c018df9e9b552f7c3e7e33a1e473d7c1052e63e4cfa7ba5a04b9ab3d2ce1c06fa8196b19c5e37f7c00ffd544c88c758a3f59082b2989,
0x6181f4a9185a26c84fe448d5cad7ae1d7cdedbbc33a432a4b7ef671f46221b1398829078d1cbe559a3d68d77ec78dd7ddd086ca9ffcd32e8825cb9668cbfba82ff327ce724ae425cfcc5dc1385a3ef751231196e5b9037e42e235cb8c89ec612c9fe481881304a2e750078a55ec32712975669f81859e018fe14a,
0x1e072a9ea45a8ce3a0137823570397ecc9cbf15f5d797093059a30813d69aef0d90f7febb21510207fbd8afd86de740f5326bf596bd07382cad8add43268020fc320a6ac9c02b53802193c4c4961463e6b4b173d201ca146f0965f369b8ca2571c805d89e573c32399c46026642010c2baca8c574d187bf406c63,
0x874ac58636e6bfebc0d02fdf34140d845ffbe83abf2f52e813ee6d059710808005c59ddcf7003d11c0d8d01ff0312704a40c6398496b4ed5eae1b3bd50e80d66b2402fc4aa662f14dc87721b6305d5b8cf72aba210b2ac6ec7d177810a9ed6a909cbb1c86546f6906eec8c067fb0197a6fc29bf110feff1bfdb9c,
0xf8c41b800c7c7ef67553531514e92450feb8dcec6b3980c25a4328a399aed8553e9a22dacc9d0b900e6077db22a6db02148c057fa7fbc817bc98b316075734136d2261c72315cb53a0c87d2742b561d26db83445879535c7f26316834464a43f22565749b1d288fe613e66c69d388275fff8d38696c3f4e083ca1,
0xfe4824f80dd0e13f3cbb89ab585ee65f9c2bf2c0770f5d4acb612a32808fa6512cebc8f65eaa4d3d504fb7ccaf77932c091f0d31690b5337b76e71476fa23d1180a063763fa86e9ba09b085cbdfb71a5bfeba1d95dc1aeb61195091fa06e31dc3c372a0ed8f161d4ab705f8ab94e4e095c4a8b320e9367222fc3a,
0x13fb3d56f57f59a066bcae1347d0e8ef2247aab30c69a959d8b6c8a7d5af5ec92769bfdd0b8ef8cd0aada0d998e22591bc1ac4a63519282eb5689f736aa49a0771d9abcb106458ec32d4f866a4d2af5d5c1e5c7eb00811f7e2e96801aa4d224c4719644d47b183374f81c4d8e99ba3a283fd4e7801ddc89b69601f,
0xb1b5bd593a1f8d935aa3bc95285ce5eaac44a4673f526f4be5eb796153eff9bcca1277a9fabb168c4a85259bd89be15a7713b3d15b89d4805ac11907ea2aff649ee9542a749e669cfe8896dcb39ce0265160867a3368220bbbddf77244f59fe38aa568b3ce36a8fb4a3b3d814958bdb27b2e0f9fde5194248a2b7,
0x1953374ef8ed297269bdb8f26acf193ee180543ec2d6d9d0ba3965db343d925add24dd5bda993bbdcf1152f0150abe5d48f77b39cb8eebb6dc011132dabaf1395a79369a35091b5b9ac46912e3a5acfb2208a062cfdc19e5a202adf730b4e33cbe792271758d05657769bde86d83bd80cd4fa0c33eb02a1384dccf,
0x199a2a15a83b0499e4f2d9b3b8935697ddb09e1792383f71cb4d43922aece0a7b10841199fed3cead9ef1398f0f7e672665d4825263cfb52f23a48699eae044abaf01bc16041ed6f333e83bcb66b21c54a1a1ab910685f09f506dff196e81a41e9ed0750c72e2400f02a92510e31ee3ab1e806a0ff0da128001a1f,
0xc8290f810222c719913d7428ace1c0f547594984d394842aa470a32aa15cb1c6d9ca798ef5b7040e814d23c0601b76a94289b4a143ad9903401a1fd2956f33fdfe3200b80de008ef404c86f67288bda0d6d19f494fef834a49e4af5426fee4a826bea1511bc0d1ee17a7057373ee628011d7d38d1e96f453cc97f,
0x1106eac74b2932b1417fd5ddfc9b82273467b1e6215183997518a2804e4217156baa7a5a6bc6a96a3434a1d771c91c51e7816cc3bfe91dc931c1eafa82b3f9a98c9131d130c901fcf52c8232a5eb5d96c4264805656c2c65bb99f126039cd709afc96ebf03b7da6b1ac2bca91cc32f6e70d511141e65054653b21b,
0x1620c76d8f9f63e8f83199fb12dde400e7b9ce3ccb614ff58c22ec003bd1852059ac375d4bf1ce9548dff2a4e5c6654bb0ceab3ce7cae11083e97b9a057c9f53718d8e25d15c4ed60292c1915d7e80c4146453f7f2233266be92259b70bb23fc64c52f0b873462c50ba5ab47c78ba8f19fca74242cb9ff395bb215,
0x96d5e66119a586b6fe1cd107ba1ea37d256b0e0434f3fb6cbaf3d03ba4827e687f26563926ec5620177c3fe8b693685886e7e7d06166bb0e86ba4d75ac6abbae6bb3e44fb99500d1a7828e8d843e0989edd0f0fe28bf27e8da21925057a3e6f827143ba193c22692dd94d558ae8a31ff94c6a9e274ccfe6168004,
0x1908e945328718783a3b5522a6a3a217f26acd95e1a9dc6b49f1d0fe1d1da86e21d71a3459ac1238ea991dece10e980f8f28c9079ef699a56748110ec117a829e200a855ef8f0659b7fd81a03ccd671884cc629fcf9514065977b7e918de3cd4edde5aa3e9a2c84b1ced080536674bc91ff785fea4a7ab8b20e547,
0x11027686cbd7def536289c4d969e2d4370c5efaa29613b14b41e2daaeed5164b35c59d5b7d3e7a62516133515a2bf7bd207843e96a05121c99faa01ab5e436961b64854541acbe113d6e4fb4b41975b073cf8ad556da055cac8a4271bc6939cdb5f5af31e569574496e9ea80cef57c6b6f40667ab31e4dd24873a6,
0x7c0b1435aed805c5f6370ee22e060750bd4e47080e171bfdc8dc925104b02b6c0b37bc9d61915bf57b29d112251f766b70926249ff70787569e3d862585711f1d761862818ec8bb2305f28697398e911bcd9cbbeaa02cad08886ee245761a0263974d4fb38ab10528357e2e17ebb3f3d2fb5d3439cd545c2219bb,
0x25118ddc35fcd2eee2ebb33b69e31c3ac5a915ca85d7e5e3b4b2606b155cbd6219b8eab0b3ca87e39f2c546604ad32de2cf58d191946b5d7cc63842d5bc78cff4fba0842e77aac98bc2989c453ce7903f817317df9f52f1ac3aa9c04a538ec5bbdf2b7f2cbdd4ebc61c5b155de1094ebf211b1c9d06a79f0d99a1,
0x211d77934edf2167163f2a96cd197cd0c8c945f7f93d5be759edeaa92696ba4a6c422612cf4a7c8064cb8c2e7b1d5e536ab2df545cf1ed2769a88060049b0e567baae07596068aeee1e47e44f64f364d651a30b6d2777376a27f16c8738ab1a7b52612bcf2c61806bb014f03f1e1881bd6af94c68adf75ea2cad05,
0xe543af5368203fd73b5f52980e8b3c26b54ac89ceabbe01b3ca3ccc4a5bf8019746d4d83b7f0f21870ca116235799033c6f96170ffd1ecdf4972ce30f5ab99d054e0404bad99093e11823f430a1259426d9f35c12c351ce3124dcd42e2aca58eb4c1bbccbc44b0f9cd42235b9f4774c203bbaa2cd1210f6a934fb,
0x48b2db4f33efffd8a61dde5e13d2b1b8c32df5dfd37375ffa1fe6b28614f61c5e126632018272855c2d29d1c7debfda8409bd2d170029238078471d6e62f9586fde981a3cc80906a78f3fcb301ac0b799b502e32bca82b2439c5a76882c39b9b8be3a73ce8b1b70b12ddab1fae8deb3f09e507ae6dd821b6015a8,
0x10600baa9e52ad59db7f796ad79179e99dda35b6d00a5c34b4bc648445f90255f0bf6d849455d9ee3d194f1a40ea039bc1b5a78f3712215474b5c74ee0d4c8b623a5306be031c6294956855a934546221272b56fe771e8e3b1fc9382178f0a769b62a2e1158f4c135af317e56e9c79ac59a8c23ff81ef9c2094bbf,
0x13d56da5f12f9de26d8e119087b495154bfb5ea9fb281fcd0582024a6caba4522e9801e0c733ee64256f8055553b78f619814968981c05679055865a40109fb173340f203de278ecc12282394376a6a3f7660ed7a813486a22b4d90078d6736616e36c560f37eb8030367848af2dbc391368aa19364dd634f04daf
]
private def ws22_1 : List ℕ := [
0x115b88154a4386f54f5fbb7ce2b8ec020dfeaa3c45ef013a69eacb0642770ed340b9654c8e6b3198b959903be6548f58b9e6dead9ed1c45c660edef6bced389e1504e4c0b999174d2cc90ebb84ffc9eecd1a1b9cf4404ede322f290290c74387d8115562cbe87ae32268ea0956d353ce8a4c5b64ae1cc0eed5eb27,
0x3b9ac6bf941ba790339228e355baeb8afeb9078aee792f7f2d91e044d45d29fcfddd24adbbbf00f5798f3c5e399d50165359e0d2b20239d4c701d5042e241085865858f9cbd80791f954f4e57c7cd2589accfb07c77b42a70632a933c51a16ef4c07d6f871de66793174115074b4f5c2c5f8ba70a18aa6287a7b7,
0xa3f5f45ef7512da87609714bc2297449303edb8e99dabfb737571b42ed6b473cf84413ac325f7cb2616d7d24bed14edcc8e3e00e5ef54434068739a0d0057ca9361e36541668f8b85c3a94bd0d0b51da0c4f47e6038d29179c8ec0a37ca1a16b43db6bb69901e5957d3425b88ecc53c7e9ade3ec112afe8cb643e,
0x9519e21d79ca6daa4dad82501e1b3f24fe39ec9ec8c6ae1b48ae51a5a77084c7b05003a35a7b9a63e883c092b61b04224f8b5355568a5c843acacff51bc1806ec99e8139557e89cf846493c2bd02a572e8ed6dbc3e47588692fb411d6795e3203cb6868fcf28a5f79556ce263adc19f5395e1a66c92beeb16112f,
0xd416007f1cf98887e5903f207ed5dbfb517e3bb27ab7fbed0fc514f71fe87a7784510b656c62ec30d777c797c0a183a7925362d54b90fec803c038d75cf5c7e414d941c91483ad5057a0264c9eb3b6c7be069daa3a0d3fd0e323b295ded58c1469a627e3d13a063620e4d1d53f17f5092cdc123666feede0f758e,
0x1c452ecfad2074dfe435249f36fec306c846d9127019e8125ecd8f10e804c7231eebe17e3b2e1a9ed6588022d67ee50ded384d7a89e91a75d9da0ed11b7809223d461ad8a9ae95b3bd77142de2de85d24bb68f073c29c95aafab875d3fb8c49a7076ec410f8fbd416c7d9db33247bf59ce8652450925ead199540f,
0x18c7e68985bda87064483e2cebcb37b2b39dbd766a8e743156e8f926aa57173467692b5813facd98a6ecd2fb70f812fcd4de771985fd1fa61b861b77eba965a4b54e6d8635aa205cd4befc9a88c2e88e074d6c48b634d3054eb531382bf36d386cfd3ad7ad6474a4fb132b154d14a144bdaaf3575adf14667883cb,
0x109050408c0da171566cb259a50c2991259b69b7979f81a9bb20dfa2ccacc60e993c71f26569eb4b25c31f784d00bf9018c22942970e1c016d2fc1494f1681d79cab40a17885ec539959f93ec714b867928e7101921dc1e7ebdc5e0aafc9f9456b0e8ee2a6d955e5574415be0b41391e84596d266ff832b90b77b6,
0x18bd1bbcf6839c68e7757012d2e9500d8a8951f1ad98778f98a6641468e3664f540689da1e1555ff0fd674d488693dbc7529e24eda16c8967a2bcc2022bc5ef24dde6c0f6450de21775d60b011b7e162d0b817047aef7c7f2ccc040b159aebc157e3c8b6184b5bc880e467cb3a0242bfc4a2a7a5484e5bbfab68a5,
0x7ab885cd007b64554f10bdc51cab0e2f3501b2480c508b118d562aee1afe6a0d0cd7b7f079c074811ae2f2237c255a51b5562e2ba8ebf7e0e2ec4d88956db59b20f67ac654b27801f2a42ea64e24015327466052328dacbf90641307d85d819fad5aac491bb76892e456a4a74458abd1e273d908cb866c6b5496b,
0x1bce8d53b133517887e660bbb861156d8a1d5d3e0915408f8e1b2da22e3e111a23d38e839cba9edc5a8c50efde604c9e7db95bf2af5ff1a7b2581df0eae165b04e8f79013825f7d7f8b39e4165015b6c58d0011e2a58d1c398b7b4de4f865929583b52707eb037ee8e97501634b9b362c4f641038634513faedf4e,
0x1300aaac16b209b649a25a6a02beeb19b4e88a2cadc217db6d7f609d98a96b0fbacb7473b85b5c663d15dba900172815eaeea9cb16b4a7ab0471342a9b084edaa11c5491bac7ea50313375785ffe3acd85e33f55ac80ab7dce2d0961d81eea287ef455f4c4796492abe50f5f07ca5fdaf6f21ea91a53e268d3b6f9,
0x8cbb2efad677ecd23e5db4aabe80dcdc03902a947305cd1d92b1532bdac2cba1e2962036d60bdb5903524ba6d896a432cdeac224c73e3e2064051ed6fe65cbd513a2f8ea28446fb2f4293b10ef46df207d4d7e8fc8b3f17cf7354ce47298860055a7e1fa886df2989fc61b4a719cbcf692f340ceca5e4a55c4b06,
0x151fad85e88270ed6b434b53758d994cbcdb91fbb69ddf0fc8439cf3e769626cc96c09b7a7fee6181020ff7fa725286b98a0c9b8ee31d49896cbc568fd42d985c454039300ecd1aabba21e6fa06de99009648213b9955415dcc1aa232f0f81ed53c26731cd0af02733d6c57eea72247a6e843921eedc5232d7591c,
0x126fd7d93923c0e54c4738ba9f073c477eb69c467baa379a4a3d4bc5e9da7105496ead6e1ae858030bb64bc3f840321eaa2322f80aaafdcc08782900aa3e5a0ba509dbf43b64384d5c908472cce303edc7e8f6dc9227e26f981758e3d0c34cc2870699eca90fb4ed7aae0d10bd1f8c6d96c5588b1669eb3b43fbf3,
0xa0f6530e9cfad404f27b364c2bac698186be51db161a50bef2ccda690d0bbfc317c04c8d875f7d11915f7879681b8e47d6c0a1e374b03e398477575a6c1d4236df39dc9c97822463fc3b64d0f881b3dce1e05f46d8893ba0b391c74cf811cc0dbc4e23660bcb9ac082c63b982110768cf1e44f76a41ea51b05dd1,
0x3a82f68b05d534e40bfabd1d0cb53a102bfd1368c60f3c42671d1e3820397863f4193997a6e5ac073a17a0f30e865cf63930b8a2aad3d1ea40f63fe752859f689b2be8a999cca389768abc560e71abb19c2bb6a897f42e816e8122b1e6ca444bdee40c97df9104911b6d4d22b2bb0a0e6654a2b941a960e4a32c4,
0x18d2684350b1d5d1a78cdc9e3809f79d425df820d7f7c886cccb7a7339c9a2aa49cb1fde2d6cc47a7d438a17027301c0fd8c199516be20755cf37ac254176e632414ea062fa99024010504801146c0ab5a3deb90f10cfae95d44aba3c3bd8bf6a723db6fcd64f0da1b2e7b8a73c2493154269eebe8ae3354447430,
0x1ed3b47e7e70bbabfb9db7f63f8718cfeb9f82b3de145e88e9513f640295a4daba664f4d61bab403cf5fb25c7173b0ae97172b5371c92b6c5ea60f3998ea6834b1cbe4023c59469b2f3287e8b7fc1ceda58cc0431a654e5a6bc5555c58350216b059d273627a3ff69a95238e59e7d6e3102cd76873edbeb4271816,
0x492195b921e40902dd7c35200bd48c4fae41e4c142682a9e68d45e8bd1ce6d49a82082d84a56db5dc43d1bf990ce72067c92225668384ef5c51a911e18eaf749e670fc7282ca53c987fb8e6f66376289d6d78599d4413979634c9516e355e1184bb8c077f7f2a40207d644527400ad1495a3797042dfbddb5d172,
0x11246b0804a49671db3546dcee21940bdde5dd6f706a7e6408682347e020e81002302ef851e5b2e4da69a6fe9da313844fc802038f706f64dfc052f9d993115786204ff7f458b05d328e20afbd010531f2aa85f30ac48b22ba1c13afecb1dbe9dae9c15bae34eab3273995e87e7c36242634a58ed6b84d5fdcf176,
0xd9be9ccd7b902ad033b47b6c3bd4984b8e487e57e872817be1f35df6bf5d50beaa803b35942f57458c90dfe1ab1638a7906d789a1e66e682aacfa5ff264456346ebf13ca16812cfe7632edf4c8c2d06a861e180dfd2e4819e2b4114ef55ef741cfc00dea4bfecebdbca073bec4b5be9af1b590692a08f9907b7d8,
0x1f7c79398b5a1910ad35db4cd289aa3cf8a0083bd46f7967e94f6938acde7f8d1e6aae24ef6e5b4bd80475bd228eacf39cbefa821a99794128e7bed05f2ac13740ce18e749e38960cafabec276111e8e31f0f8c9c859da6121883b45570fd28bf1c335430f8e074b81aa17e385361925786815c2e4d3379501862c,
0xcb9196f2a13dab398ff0748a17a6855b791c6fc1fd1557911a9a600b55d8fc3c5bba8f6a5eae1dac5a972ecd9a9a64c92eb2020d2faf483d3a21ff128602e32d137f3592648fb9b55c817a901971c8f093e24f78e1c6a0f019335ab9f3ee064f91779fd05ac6d10f30f6925b8442354473c37c20914aef64b6a9a,
0xbc7d07979bfcf8a15ad619e49f1ac8a2a2b78f3ec76849d28736149de715b1d2a5388c939dff48d5022b458e7eba2bd0fa028b8044c4e1bce1db1a1232227cd08833fdbf627d35c46160c7162da0320f76feb3ffae4080050175c34195e65920b57fbd4e2d7baac4eebbb6b71fd1bcb8a8c4027fca4321a39ee2b,
0xc4bb2d6cf2b54757a1a68e10aa3c2ac9dae38d56ab27ed1c40a0165606cbf85151f54c2c70c723644e0a789e9bea5c67e8a3d724a968c2a45f803f6e920312e3711ed942cfddd3d2a96e37f56e7830524a88c74d82e4d2e8477b06255427574aad0b55a2037af3082d5fbab539199bb0ac2e0db2d0a2c32503186,
0x1e5740d82809ed665c0f26e81b6a0faa07b1b2142ebc2364dae2276638374c2d45960bc40117e0aa3e66cbf6c1e698facc8994e036690a9ad8fa798219cb48dd34a170a48744ed1f96093db364aa44835947ec8ca3a0e5b6d2f2b56854e33ea02c004ffa2a6fd20410e165f450816a8659659f1ca8b7f0994231b6,
0x172e525bcd382f13de5b67d7ebe91970c3d6cdc751e124d0811eb95f1b41cada58718314e906888c6346cae0eff820ff8597b56d0fee0bd88d87452daa51bf7bb7fe8029eea61521b585c628bc2ecc9ba23561ba1185a4b7dd27defef59f7b4315e158aaeeb037cd270cc1381f0197bad57d857b53270ce5781488,
0x197f6c9e919ae36c060c0314db124afa6095c2918a86f51e7318f476605b58af41dd728a9beb7276ea9df4e0dfb022104609fc325991de2075ecfe7446e2fb108630db41238dee17986eaeefa848c02594383131182817ab28fe394b740eb13484eb8afe4f4b2cb4c02ae0e348ea99aadc4823ed6b5602cedf8940,
0x760964f9b2280ac64bccdc2910f8bfe2048f8b4c7fda2175d7237e3f775c02953a65347926cf4aa17db2e4d3806f270e6a2fe6abf7910b64a86fc6ad5ca1ed46f8f865c7b98927aec4dfd20729e60d0285fb7f2d42aeb23cdfacb71c6761dee4c911f43a60aa2593d4015467a183c4b706ff9d41e8c0d3bebfdf0,
0x106f484f72b222180277dc10a92dd009301d445b22988a13ca262ebb1881de9fe6e8c75de3bfbdca3ee80853d51ec8a8ed4e5d46b0dfda84da2c0ac0ca6e4af3ae6f637898ce69ba4c8da676dafb88245b52e643867dd7fb504088de0d00d65a947f4134d9657c87c4b2d575f943f4844ef759d6fda89aa78298f8,
0x1c376cfe01ae96749182ba7d52f849abf32bb9a9ba7f65d0889a351b867a7d3a217be8a8686365ccb74a15485bac95d0e0a587015663202501aec1d3e792119f849e196533d32fca45a5b52d344556bc54082fba695c1b45b1072fb344d0be0b819faf978dacdb196db157de906619425a52132cea0b75dc40c538,
0x1b27142cb8b110d193d4b21a7e30798e12a7416e0845adcba3397874060d150701b8a94f7e259ebf09a1891c0b5671e53230a0fc7f2fc5a017ca5c66815a5a0d66e99100c5344f17cc492b3d429e3b052eaa90c41a617c0e8c9bcf35401ffae16e4f791bb52afee3e42b10a5557dae78e432a3105bc60005241b09,
0x1e1f8e3bdb3aec207a2db8211f3c7eef441a0dc80b8829cc80d77bd8efc3b3dbfef6f36d3e26cc68d3cbd4e7b5b75bbee6eecd0588fe56b3b1737a2d38331a9d19cf4025c276a96c03753ff7b248a03eda03b47953d55c944f59fd08bdf2f0a8af95d86798474734af3ce04048e9f386a90a68f3a8bcf5afab2d96,
0x21268ff2df4cdabb578f750db33f44c40fefc60d25d6f87a15f6dab9fd1df3fbd7fc02169defe7260aaf8d80d1dcec55a23500cdb4be077589edc90bc1273310ed49ee707d55ac5f79255dde7c47f15040ff896275acf942d7cfd72eb78a2f2717f53707b55e82ed750ff2e8744d21ec3e50893e630d7c76d08125,
0x18d616de29c4342c96573b2b4811ab4abfeb420cbb9716696e29f4b1be99a42f7353944320c7c5c3c5dff946265e1a437f24297e05fb7fa8628dfe189529732eea132789c0b06d819d6ac395e157fcb86e5df9851c133f2d16412d4b003354bef0ba9f519b7b29b90e3a652f489ea4634f87610be52da77155c0f4,
0xaa8a8a7ff2be0cf7c90d30c05939b7f6546a14e244ed395bdeff2173436bc6a33228ca34d68159c846ed85f6dc934c349a9e90eaeedd24ab95a4d2602f92d8cbe5292f5e3965260918908cd88fc8223dc5dd6cad987149a93aff0e6ea7789f27e3ca6f965475f0a0d880d61a853f4d557e87b7a466243976bdfb6
]
private def ws22 : List ℕ := ws22_0 ++ ws22_1
private def ws24_0 : List ℕ := [
0x6ca95bbdbba921a3e3e27c516102f3ddbd88af2b07dc2efbea6094054597f29e2de2830c6c8811cb5f18e5f339cc090ec4f7cfe3a49c7366076fc87847e8ba1b6cb5ea7d86af365870971e8629a766b95ad946d0ca76c0c22c4bb56f45e65479c885dda904e9bd4e7871e0d113e0cfc2910d9951f47ced5a4d842f6ef91106b53f150691315955a45e89fe0602c813b00d42ee23aac8c8,
0x242f1dad7ad8833894ddc843c496117118fcf9faafeaa98aae0e288b5f99b82bb699dfa577887fa128bfbc12374df258493c52dc1d2afe2e6a83497c234a1d954cfb2adb785c88115a895f1c319e45d77494b1e662c1c4acecd0204c5d91fa45838def7d2cd165aad6cbc01f459190e3a6732b08c79dd505d3536d9fe0d4b6a7aee41b90f1e367f39b6fa896cd18b5adeb96c80f0ff36c6,
0x32cade0059e6a193bfc8248f8ab4c85cd9be758aeb142b7f4cea3284ad2d83309640669acb133a06bf0d14101ab437d7a45bc118454349abfed161447d93a57cd9c0603abf07c391df43b39b5c2b836f12634434e912a01e961e350f1dba82252148e324fccd4a5c4e23dc00e5c83a269a9ce9288b17d917534926de32ed14ea3e8eb50c308c0aa3fd4a04c11dcc0993b66ccee176b76d0,
0x1b7a20f38a4027416bc07ea0aeea57d4a4fd606d60a5df71ffaa6d6398f793f8c0c8e3f92ae0ec25781f3ef49a6589588981e64331e7cf13a2a390b603150d0db8a01467511949dd3a1b53d47ab0b683e36dc2d02dbe36465e086007d16fa0f4d56c440bb562eee62117a88b1ca317480f2677c0dc791525a1ea087a74f76d785766175f55fb6bc9d963dcc93cc1dbc4acbd56a84025dab,
0x2e8881803d86b204deb088457dc456827c67604a0d1e4f76cc1ead8695c395909976bd553a3429975c321476a98e7ced927d3c4fb5dca768350b942f22ebde730206b955a7bd1d3cb102b1e3ef86e81a1c7c66204f0c0575b42f6507f0c23e612785c530eafa221eff0f7ac2bb4a962b5aa253a71d811adc7655bf0850f01e8f21edc5b3cac664ed2124861af6993b87f0fbbd69c1c0615,
0x4c4cb8b1f1d2647cbdf7c43a7cd4b308b51ec1a82357be38d42f519e1ff0f9d2204fe4cd7c384c37b6ba2fb40e4345dffee09daaa2d5f747ce1179c34b20e39e0b0ad96389046867df89129fdd014591fb6519276bbbfa3b63290b8b34cd47d835f653e97560411955abfa888d3658ed55f7f3bbc8b497ee2ceb3ee72b1a13ac961d79d5ccf3c92405d583a87c4f35ab7a1603befeda72d,
0x20f095499e4205cc9ee9a37b5553580e083f1308aed4eb75efb599cc7b8364d9bdd57ac88e8672eb0719f2797a3232c7dff966dcd90a318ef851fefc9a76b94b8c84fe1be90c0ef0223893d40feaa4589d7d424fba3659874dabebf87a92b8aa9c5d92504507f743ca87e27c66ebd572cb4fc5bdeb58d923e246e3358f5c76b6c9a07d88e68e91e60ec0b25721c73175a4cec8d067b3a21,
0x55da13f074c3c8956b3ff7a3e1f32a7c97ddb8673173b67f0351e01cd733537e7302dbcb9903cf10b3867826104b679fa10a44d24a887adefdec477a73926d5eab028e5a8066955b6ad9191f9cadb6e66717b9ed5aeec0d7d788b16e1e09ecebec6311c0fda34aece3e04e946cb7c15028ada5c3d934a1284e24c1db5ee91261bca8f93c56cb9eb5d8c53e89330b80ea7491d403246f611,
0x2f5e9108d323778e68a07b9ffbc251ed55c825a8dadbb4c2a2d54f6ff0f3404769f525fc43dbae66a8b686619fb19dbef804e4985a4e0205fbca1b6da53576ea5ed4395fa0b5879d6fe85f32f3854f5aa0d7d10fc17f497b2dbfce0d2e535cc047322614df004abe6c97691e3297925a3538c58147e3889367f9c1d15940ac07e7df7229f42d3cc550ce6da97ef3c93e45775bbca2a5395,
0x352fd64de6b1ea64ca613ebbc0010c2d3231c286fb160697e7cb7e16b192f6771e93d1b24ee5c6465d7f190deaaadf2c54b8328fa0450abbfa0abb7528d6c877ba05670695bd07b6db538e885400a03a24ef298e4957db8579b77b5a80ba36589f0bfd57d33f5bff3db02ff7add48c0d85b51ac85e583985e38caee911d3d3192d8be79b824ae07af19b0e5375caf082ef781887820def3,
0x4546576409c5e20fb8b91c1b5205023a0c7bca9b3dbb737cdf2bbf5ae07af8755b8ca7e736a05be9387d0d711fb2ffe59b47d71fb53f889834e1a2a6c65a2d6f47f46ed511bf7be0c37b990ec5e6b83af00874c80d2f0f93db418d4188a8c0337d967c17f1dcca449a26cbf904ab271569fd9564bcecee351a0855616cd22f2b9c69aab1a36b4725c1836c15ca898c1f769d8d5e3db181d,
0x3f3a35fb3449f871f6a827addab9ddf2fe5f9a26d4f4937c2a5a9b37253e6b9f1fc40fe8177c2108f2f4ab8258a4a0be1b1f51d48ff2e6a033a1e57e80c27234d765aa210b85f9c2c7ee6f3479f3d983d8ee05106eab0c973f1c525ca3a22d775bfcfb169ee1258b981af1fa3431e38930bc8a66b4700b0d254af7448d94aae5dc331b6c71c961f76846cfc077dcc1c4325f16db708fe8,
0xc5c758b1d593af309b37d242c0233ad4068393316026f43d59977dade430edfa1e18db7b7d52ff04c83f303d751fe2ac00673f7b0f133bd1d9528946228ab633c420d4c4d138b3bd486c729e812e3bcfc1d77ca16501df4c91a62ee88f694cd85c04a09654ac2cfb26ddf45e8918961c7c51be6fc9751c1bb60aceb849ead7dfd9fd8d3d1604b01e29c7b99c80ded499b2c61cbdd69b8e,
0x4f6428dff126ff691f85b56f5a3ef51e5fecb23139c663b4a179037dfe587e222ad534422725431300bf8733d7430ca130f50becec32daca438028fc5128c0d98dfbc2f9c3e693ba0bb3f3ed08c38211f60ce872ac6a76bf4ae882d86feac3400c585f7675a4d05b57f4183c80f1a5a8115410bb4798815fe1be6880ff3536459a9c5f5bf2cab11d44c82f94dbacfd2b40ed42795d9e645,
0x148e520effb2d37fc2a97424fe9a14af66a1fa2d00f05f583091bab99e2602a32514c958634f392f246e79e881c9a96f1d3c4a5f0a1513021019aa398eb978a8d486268769fed2aad12c66e3b1f801693d1601679546b86a3bb82b2018eacdace9b362a972e4a59049e9cadd74857529d1631d5ca1f257d727f9ba567d72b37b3e3403060f76fe06cf4e075a32ef10de06962efca3d1dd3,
0x3f64c1414b75b7e6f843283173918bdfc3d790157291bcdf537ea99f98a7e199c3f37f6469cc5d8fddc9864eaf31c4c79796d1a85959acafba0922ce56a8db0411c774ea9b883868808d06c9fd86ad43588e54abff0f1a17381467b55cf48fb6bdd0ff587dc5150d070159c52307e94b4f62f584db8ce5b7b4c21c16d0493387b6bc1b1d25c25b01b412a5c01230ce984e0b92ab1f43dc,
0x390eab931b4322b28ddc98ada559c5cc3b199adfd59fb08ca4eaafacab4e7f07d9b65e716926f5d75aaf87cbf9a3a542cf5458daeef9403e86a0c1fde0d4bfa8fb593929c6002dd5fabf8114e994f736214db8493bad0623ad21d47493d5af3cffce10e1b0d0e829e470dd12bdaf4f5ac75d76509ef67d376b02abb8878c1a63ed6376d4f6b01d7cdde0d4ec7c6f5b80f182c73c85eac1f,
0x419b6d8a879c5353b5c976237e768f76dda5d9826a61aa74d9421f3a97d38ffc16719435d05994f4a605a1a6087da1d9751c89edfadec01e039d0dd2a47dcf4d12df2f6edad67382376b4694f8fe43e211f37f4dcdfe7e4283326a5f1bceb9f4ee3c2d16674aedb527896636478a2b86240c4b9a93ebc4b653054d04717c2c8f614af33ed32245b4e330a007a2ba438493331592437029d,
0x111a0f1d3af0abe233b84aab2ca43f97e4a1c5de1854d4f89b6ec00d32936dcbae069c941ae27e8b415aac3560b944ccec4c061184609f7d2e09c8f9f0ed62fa0e381af83f2d37f191ee52cf99078922d48f65490474b3f2d66d54cc5642f429c35fabaaea9b31b4cf54432d0c2516108aa01af21cad52017889bb7091fdcad6ec013104ecc54867078bed940b2e1c52a9a5a977842a2f2,
0x498be86754a66b77cc65cf2bcde7741f7ee7000b4b63a2d6f3782cf5cdf628faf48b571c98211f71b292b8e73f2f8afd8dd5d91c581a9fe5b83de0dee842750ca97ae382ad5037abe37c62d8abe35170df5658c484303af05e9cb77b314e17f4d81320226891f3d7e3d2f4019776c778fe2a5e929632d497f85532cbc2e1adb52d10e6aea2792a4d08c13738f08555a4c998b151854078,
0x466fe658b510de1ec9d8386a3f52695bfbdef57f71377895be122d1d32b724ed75010d8f8f4b780a4e229b1ad45d8ef79b6b47516b394f4b36a14eeaf1e77b9f2bce5512d3329b778d4b97f436dc9362276b2a23da7da842091cb3135536db07bff79c00a46fde0f13fde1f0fb0ed2dc28d6156bc3902008ae52b1115fa1c7b8f4ddfa1209aa3e5c00f4ecec948da8aa84049b0ca4da4f2,
0x508c25210bf1c8e13b9e2c99e742140e14e24342a60a76b40de9fa22b930d7505b9071b5bdb6ad1532045df87d0fc1fff9f02a30b16ff80ab83bb95863f85d3926c1bf7cbe99307d1d11b5f60877297ae29b7251d693680c16756dc3ae9af995e6c7ceb46f374eadbeede0fc1af2e205c9a8f8a387080858701c62041352ebb9432018786f7f1a66654b83e49f6cca22730c16b4fcec484,
0x137e0f831919cdda2fe2efc62ec13e0f8659597779549b2b0982d1238dd6551e185acad0bafda336157e6fdb4e9dc2be15f9356a726421f655a1fe1ce671dc4e6a80e964fb63bed7aa22a7aec07e9e0b0e0cc11a98ca1c4e2a54c1ad27386388c58153a52dacbdf13304442b8a52275b269782b52d5a1be5ba430f3d44da1e73568e01e6a95a6f5f2bd16ece55b65b86d03909f1c2cad7b,
0x1f9e85cb2433bec323175db211da3c6852820e40c5b8e3e79d7744b3152a5bce07127b082173256a97e8ffe3c1a658b6b1e986934436ff2f5e3a93d22c81c8945ef30237bd7573741edf5f8eba4aff2cf6962006ed428f75f9a81b32cdc395b1f0269d69fcb18b0cdcce7cd0f7f2b57e182d647e91fb3958174a46aebac2f9e4314f130569e355eb40714f0ddd7eeef906d2ea86e306cda,
0x186327e519c3fe6951800e957615ae69ecb8d03c294baa7319a7196f61950d2488d0247549f57ca7952bd986df52887d9f5e372ac1fe493991d1fa0983e1c97b74b87d0ec0ca68eb88d47c7f73cf897daad34bad5cc8fd94d159db8b81de459c9834ece0643478731e1f47cb29e20f8c9f2397533cf2ee46e8f97ecfeb04a76c71750239bac06c994ef8531298bb851d1a4b1518b27d31b,
0x38a095df5c133965a5697663629e83967dc5f7cda2928b115908de1fbb1a61d0260a4e76a5eec80699e9eed3fbc8ef9feb903676b44d15cfd37d95c0b3bbd6c70f7675bf478b560cf967cb039af20bfc0292ef477674ea8351beaeae5eb917c4b903147658a2153b681dbe250575c8a98f3b8036fc7771eea982f8c3ef78f2b55e49522a2ba087df340f68cf2772f44ae5f308c1069d29c,
0x4fedc4885b488f71ceeac83b00ce647bba0e99d4695e71c24fbae235645c6d04785b4b97f6bafe6f3124881f8467ff66a60a27b5344c5cafba4cb355e8763738c54a4e68ca2b0badd7a523a6723f2285113f0d1dc1796ee3be62082e0e709725258aff139fba3fcf8cfbe51ea1bac3189e02b8d8fdede3513aa957e49c556caca2ab76e0d8ea2946367c882e2905b9cf4f7f4b22b28d6aa,
0x19f0cdac9188e4f2a7786ced489e0d9b47333c7ddebecd30971f27e1ec9c221d5e99953786ba6484a3a95d8fd45cfc4560a716be7664004ffa29912bc13bb82702c8e73dd7a1ddce6a10ab179d313e749da77badb8fd5b345b5bdc9f145574f836563518f89a162436835d134bb7be02a7be21a0561868824a86c21e12ae1e6bb32bc5b830557723cf6a108c553e48f5f0b1f29f518f99b,
0x3718bd9b5325a3dc8f816927016cdc3e85b168707ccb0e62eee676ae2bcb54ff047436c3225e8ec24842f351aa5da7899ccf9f9417de9f2a1e73810c80493b3f5564dc2c6728668dcd3cad351bd95fc0b72b466e4d5dacfe76d886ba423e211c6d500703b58420f811493c09ed86d222cef7122d0518105a5f718213533f432b7b50bf1b9b386ffaffce558ac039ab9a484991801dc9a0c,
0x4b3b7b051e7b6bb602115770d0718c69472c201a122428ab4231f4743a344422d6bda48d3eccb91af6dd07017d6234ef8ae867f47481a92b604c68939d149488a4389a29e9fb40b8bd606b7544acef892f488433ab0a741bb4fadcfeb08d1d55cadc15a5b869a393a31830477b59991e7d538dd2d2502387825234cd8857fe36428799d50d84236e175f7a59a14e188a9623c48bbdac156,
0x54bb901fe9cebef87347a337bb0a4cbd27b732c6d1f183fb57edfbd6fd6649e61530601527ba7ead69d70fa0507166bffb2d12db084661961e865254a4daa66e64bb0285303ee526e436a7f7bbbb4a7171b93e860556eafa249d8c3bbcf044951633a05f41a72fff63e35dc4cd50f33741c1e74814c1655996cb10647c3326bd2af69390e8555ad823bed7e4284b47242cdf9f22cd818c7,
0x26f5b03eb6a1e8c7db69dde33184df06058e1c81d10769793b0a0b7ffff553adf571ab59e4aef7cecb54be95bb23ba7ca864261bda6f4b8503bed3798a967cf78b2ec60c09a79a1dd9a05919286a7fcc08c7133e2cbfce8f793c023ab0d6d22b62b1b9dcc0d8a31e99a4883a0261d4bddff58c23f9cadd6b870e41c917beb1056bfbf1d160de99a5b9cc83064bd4e2f8dd27461402f1d32,
0xdde2c2a1a1518a098f78756bd8c8a7784a32e4a4da59f3eaa5e599a173df2a72299e512b24421d73f04308041d6ae45d2c6d659580defee9d2dc53c81950ae1fee38dfe73d326749bff0aa506b66951fecbab5f4455fbefc8f92c02a7387b3ad860222029afa1da51181445a4f92baabddb2fd77d70295a74ce7e7057f354bcc18bed700392cbcfba5475cbb934a5663263be5a69bfd78,
0x4d830324de70a5d32fb773c4f1548f3a31c788260a4d553cb173f184167145b9cbadc0d1d3f9151c8e65e953b39d29a0355cd5c6a8f3466ee93978747f311eeb5b961c76d2d9cb34fffc06b6f553dd23f295bf0870a48ad85eaafe75be5c9adb4617fb05ea4a10d81add8a9d913a58966081e656948cfa7db9d6b4bfbc9db7cd4b0218bab60a00d316646f5bdbbfeebff7fddb675a03533,
0x467c4e1d5fd1dea0da4af12eb0b74a95d21abefcb6188d0e7621f1c2fac01478a704c1553720e4b3f6797cc2f2d898c0e79af5d847514331127cb1f54ef8485c1451156ca28ecd4855c58bfc707931f0810c8a795d3b71310745e4b12bac3f67736e39b51471785553544f82c9fdd337e1a19e7f2e0e1e1a8b4de22b066f0f1f20738a8d8afba43e15f7fc1215c77d10883407d98c7b21d,
0x5044c93091d269aab9da7bbf1957843d0d42dded259cabb36452efb0d4595906faf839cc18204316deff15d00e917486a2c58aaf142f2406956015f0fe09b4bd04df4711c5a05db6eef0cbcd8a481ab086470b240639413c29b5f8d5b23eff1512ecb5c52db2d20ac1beef86d615048a3961397bab20b9bf18a2e1c7f0aed3fe83159b2a623aeca4e79a65487373aa2f3e019a7beafc4d0,
0x3d5dc9cc837160b3ada66b6d108ad66259043d21267c4fee8e17006c432139209dc6d92b35bd6aa43c9f6dbf93e004de410fe622bad7e3b1c4a01f6eb3e64890644ba7b02e901f9a03f8dd32103c4c3033f10351672399427a1537b01379dfaa6eecb25c2bdd20ad48144a004678e68976dd0dd40010bce11d0db16102b35e58c5c10cb9c2c31dd20ff1626446cc4b8a91fdf6cd572b6a7,
0x41051fecfbee3427e276f59a8702226ee8bdeb0a54cc55956cb49ec1505bb4fbfdd2af86de4d3dcb7cb2e5e950cc07795357de1d853e3e348a0cb98fc14ea5bf97b483188711d7a49aac6ac60f67eedd3db8c085d2656eca2ebfc181316a4a770f03027c3570f22f88da957fb66071e7316d6396f67acb27773d8c4f343272ae80f691c79b531e13d37e37a6517b435f2a3ccc2efabb17a,
0x3fa30e52963c5a57e290ed4f30ae8a3d8ec590d7f329afb997b85387df81e47b4ed7646005095c39768f3a54efad1e13234ee75bfd456775108451b17c208821239173e0c865414a5e46313dd0fdb0f0aa29dc0d6eace16f6bdd284a48df90a0401ff83dffba743a84030c2b1da43ff6a2d034a82255772b238e82f76491f2e2f573f3227bfc0c0b9efad8d15ddcab52f8571408c3d7b7,
0xa87811c7bd8b56da4e72e4c181f63bf22c8f02ef7621b14626f5a1d6fb31c61677184e27dffadd785045cdcf01ce3e41beea2d79a6c152c3838c0d1b2d6858ef02cafc3ba3e396fa1de94ea21764f5e6d66db019b6d3b4939aff73b667833ed7ec51fd757c22061b7e786138d6752472a98f36424be30b84adc3931662c55004320b3046f7a4b9ca04a4eac9a595dc50e772bf137be69,
0x302798800095a9a5ce86ea1094e0b7efdf44adfd6537c7e94cadf1a4202b58cb315a3057b2f61a5b8005bb474c953476a3edbd2d735c4575d227b82a0696c354445c153f2f667357dcf871aab835ae12c15bfbefd4cb5780af143255b8fc4e217407c887e8ecdc62ecd1df165fbe949f1be81318f870e50916b826db95fb1e4e624e1f5b37e44262a798031fd461f4d072ea1ffc721bd54,
0x4b799bde515c15b884e03a4b7d6acc8d185c6d39f5f0582fce5344a71a3e8ed6c34066272946090bce18bb5d339512e4ebb1e169f69b6a2361bc2411d9c213445ee143b32d2973673075beabe1f0e53d8f88c113c05603146c8904b8e5408e97d3abe383a087d1b92244fb1b7523fffb129f28ec93f08c09a4c40dd2c29f10af4e909a7b902aedd931ce6a8b543892599af1e208b9b5057,
0x3e9153c61b869f40b0844f45dbe7ed49cafc836dafc8adbc74a360972f61f2062991b8d050713b343f99e967fc0c9b7a20e9dadf1230015cbf352ab6357c18c80890c0903636ec81b4138014a5739861db8bee789535a29d59a194ab6b4d7ee1ca5e77ce74eaed2b73dc0de55fc50def056430d1a9ad7519afb1245756613ccedb05dc9b515b24cc5a4e2ce1bd0792355297c2eef47b361,
0x19b0c74b040fc2033a87a566d6b3ad1c773c9f9cba2a64c667ff4730ff7cd7695cb4c90d011f357a9b2e2fb5fc9b8303b9649493102cbea6c663b8c94e8a25ccfde860c970fe909834d0d32a01ea17a5230a77d4ec535bdfd09883b65224064ea1329a04f19270e1cb1b2b22b7ce596979a1b4e72a6fe636a4480e4ffe7379b61349804d123a341651e31214ca6804f752ce4598400ebd,
0x328912f7c53325808295b44cf1e8a76ff361dd8232dbed03a526c358b61fe9fcd084eb593a4142b3e0a3cd8903d4943e22ebe4c7449699656c9ee8e3746e71a9ea2eb53ca34c5588edbc9975a75c7e08acb9ee961ee2cc75437b094bb1faca3d3a86855f260370b6e1762e709b6be5657e46abc457557066f0dcf701729631e76a37c35cd8fc9cf422ab18bc3a0c4023ac9ecd3abbecb3c,
0x1c482b33bf7ccd2869eeb73d1005c28d4331bf93b4214a74a25deb836da296cc13fe6595303669e9186e470847898369a370159b0132e6c4b81bf3387224ba2368ee45ea62875b64bb17a667979c7833e93669f3052fabe11ab55253e9a143617c660c373aa1b209474811da279d21309988dff82f0482e70edec217238a141d9f2e39cfe96e685c71a03fe3a0c289dea4689baa5dc0a97,
0x1c7c1373745c0fcc20f6c9e21fb205cb6eed0aaeb4935dabbad238f1d124d26eef674f9cd3abfe393c71cece6b73b1943050dc3ee2aca3b44ce4f5cb8370aeb1686e1ee82a3c92acd5ddb990f8257e265e1c8e5a2aa79568dad5b3fce5a780bdd0f33774e7c1340f7c171fa0ab09f3fecd746e5e267414e990b5a2422d8179cd7d28a2db009a5989db33f52dfae6130551b6a02e07e03cd,
0x3b8ab82b8892121bc16428020b46f32114e50f80c308d25fc5c341105ce624605745eae64d8bb124125b31cbe8930ee3a533726b49ed487d7385df61b514e9cb577d2346783fac096006e79990d9d9b3b71702b724caededdd68731f771ea6b98c427d4c6bc1eb0a21892bf73ceab215abcdee3cb0f9b797bf50006b7f25ad0b118c1c446b7cba2fdca576bcfd4be10845d656f29020a10,
0x3509939f85d7960cdb3e38ed55f97d7d8cf2ea1bd2fb588290c477a8ad07c7188c06a78a442d69a79a1878945234e543f5cd686f22dff567a03ab5a2507e58b4b1061fbcf93a591082e719239b1a218886bfd448c436dac2da5b32aea56b81013bd3e929439687c6c5e21885e35cf094ab61e94ff353d97eccd3477a83f1135f8e32f75b26b34a38dd57521e31511a31f7ecfcdbd1cc630,
0x3b18ba767270f2563e9f856b14b06d4753028cb7ab6db160ea528de3798340a50b163c400c23a9262e4459edc1af1f8ff305ab9843a2c54e12db9b0a96d26be67c23e3a5bd2bdb797022b599d061e23590f2462841552b6183d0a4482d52efa6719850c595f69a87a20bd89e7eb5a3df60913f15e92cc072308d5950ee853048975cb7ceaf721219cac5e623cf555ffe2a1e14cfe14db87,
0x2523f9161f2cfa1444c3bd6cc4c87f150d579fd8d42d761f9cac5e63671c79303ed2f7675536653d7b4285601467959be58db245a26aead8cb23c2d46f968e2f4e975fdc88ee6c87653d29653719b513aa10cc0b71debe6688eb11f16676a0068fcdb3cc292724f1ee37e62c7ad7e0c35403149a557be241893f0d43a11fac1d1ee6bc89d14d1450fad3015176b49ee2e618854f0480e15,
0x52d979782985f91cc970cc67861c47fc1da20a923770626af73d99d8cc5d843048fa4f68a361786d961d3cade17ade81c6272bb861adeab19edf1fec954568ace9a5ff348aae5f57f3b1f3746ac9c0771e45e3ecf68af6ff4398fc1224eeeef2d6308f6fa865532a19cfb0c277745115a525f57176d1a41a075223963cfc0cfe6778bd4ccbe420f0c6750e46b2ce863d7fb95eb8402e3e7,
0x165c3319fb200e138f6f0ca9797d5a6ca62b06e6f157a5f7d105ce11f17f5d2b22c4cc67b2fd7809a53851f004d4636c0922c74241d838637cfe74d2bbbeb8bf8836a9b4778a1d1486f0725be0d59572d187f7f17f3b7eea2d3c6f8df690aee391322e8defa665a9112386131d0708f78a093362abe1c3c330850cc9918a38162578feb9f77ca0c207af2a91cf89c04cbe75b973f5622d3,
0x1eabdfcaaa18e0557d2d474664e43bb6d819bc1aed1e48f76279889b68f4a676e913bfc66c5e34d66e51f188ad9a6409c974cb0ae1e1eb69b9ef6e7b7a5881bab951e9d569a45ba400158df18079e10172231f62618ca43bf19a5820348145b60ef996a2015a747c54a8af3b8cdce4d43a48e57ed9ee78e5b300f235b6e0026d112536acf2e302accb4bbe8231f7c0ab9e55713f7124927,
0x2e9750efc8b6f824b88983bd29685fcefbaf90765efff99fc3f593d26063fffc891f337319780da9184ad0d3b67f2ebec5be88faf1d3c4cda32b3f27327dac50b8175db934aa45b17d882a1f101951ac684f47ad9aa96252177c149408978cdeb002b8e042fa99f9baaac819760a89204384b429b6242af3223c9b76aed428bd916de852dc3acf247e22bb195e52bd490bf945cb8b271b5,
0x1c6924bb8e7615b22517824ed5c6e10f20cb1415429c38011eec911d1848522dec7c1f2ec813efd6a92a727afc0936c02ae054e83cf4120fdb722306559a4c7ae612d7223894d5bc37219cd1ad03ec1978da4f1082c5a9d4f706629dee00ef40b6cc8c108a55f061257172bb07fea519042846218aae345a032e4e66352116ea0818e5f0c5fe24b506afb4f0e23a264b46e892d8d2e59bb,
0x872926e76af47f707691f4fa02dbf3347bd1e02d5e88ac45f6d92b5e839e3300a97cc48890bb7d5db0f105a935b2c07f64864a986eba8182e18d784519bfccf305cfa846410df236f6be6b2dbff43325cc9d024bc10ff6ade11e0af5963aa52ac51dbb3d07e227fbfb2332fc97be6a84209f799c42166dadce60a98771929e4a37446670b75be46740e86e72a2cd4ffcb10310358e3124,
0x18dae59eac3a8845a3a0464a920196a7a95366980cc0a2817f1f69f064c2055c74d42f6ac9eaf922b6345fb2923d0b2d721698cc8d4fe31ee5e078551ab11fbe0c637676b98cf65ca3c72fd9ffd212898ca806c0a964c7005e757db097dbca78d4baa5c65ba1a40dd5f4394490cafce82f1a416f9cf44a1780e73bd7b7fc2739f9b6828553e6cee4ef4b48603d5a222f28930ddf42d8f74,
0x2e0248e7d3790d1301da088b0a91c2a735fd4c104e1f9c4a3fe00e7322beafda4bb6d005d53ee91d724da04e2505ffeb1a6f91f6d0de05f1af3594ff1da9ae5467972a4c8422f2c61f32d43551364ea7b97c7b3089a090f48baaa97736d752bceeba8780bbec0e51e04957b8d86b0751b79139ddbc6911ce5ac7ffa28929dbbcab252d62502d37450ddd80ff5de2bb2627bebfdde374e4b,
0x966575fde5a0c6559df07317b3c9e5201fd45c39f9eade52af3d1f07212e2ddd09476b01a2d41f2661a8d52aacc2c452a18f68bbc7406265d5843edeeb65ed49e3585dd06e54b3b5180939a9eb892bd592fbffa262b855a2f348435a407556ac902dd2b6ab73ec7b2717a21db203ea292639fe7d395568c3452270d8fd933af883d2ece103e8d351b295f1265e02962948a4c825f84643,
0x1f81aa41e35c594d384b3bd3504409543429f21779603981fe56c060511cfc1657b07f50db5f262b90f58f87ba64ae82f684c0fa8df8416d6d61600acc2559e723a0a00b65d1ba906b7a07e52f1654cfc608eec8d4164324a6ecbc66726eee1fde7e6a73557d784d1da941cb80a122a02ee694a3d136170dae5b79ccff4a0153bf933e3b6988ef33f926156688cbbb729b6ba4b8b4e6c75,
0x226b007fb3e64508da46d32e3e139912ba974d5997c153a22951b1673a2c2951acf025f000690d025964e73927402fd58f0ef4ba30101930ab6a86786de0457e2112fcfd3a850649ef5fab2debf05d7d51f2d2b5b3c102288514de582258bbd7d01b2577854890d9339c421322641c4607d70a23296297b633305d158cbb1b18f9fea9cb68d8cbc26290955607e34cd708b41ff5facedf3,
0x5520dd8152e9ace009304f853a19695dca29c0cece4e03f1aacd54132d350b4049cf6a8e2a6b631390ea4ce7e01ad0f8e5bb7095b05954c2b53ab89b23ec687b5204f806921d5e6c6ffbd4eea21e4c7c8c9eef220ca005609e45ce9c8aa7d260caaaef7dcbd07ca3d318b8514c77bade55068b59b0ea53f01c90cbfe1a00556c83586fedabe39778cbac70fde397ff968e28c2ebad77ae,
0x3f005ce6cf655ee68c81bd82e79eedad29750cdccec6a3061c427703f3ace8a489672ae42d0ad6ea607213ab722bcce41988eaf11fc65e25a61ee5671a5e38158b1aef51f3080fa2fee59541acfa5d369358f5fff48601c8d882d3f2a73dfc75a8d82c7e8b1f51ce3c4adfe4a85cf46ad3d6b5c970ddff99b562f433c28c83d5c4272d44b62d97897f12fb482f47fe9232dc1d944e22de8,
0x350cbb4f0c2f0a0162b4e03913b7ce38c5f16143651ede6c96ef21326db862dc6d2bf40860455656d8c283f4b5f9dfae85a4c27d9be24b57be86e9860494e8d9f55573d449df59417744c0f2983ab7ee2f2d3e42266ddb9ba4a8c7064517a88237082d57b2b666ac00bf2e75296a8cdbbda2d28e5bc71652a063f6cfd46cfaa2ff58df34523b8b0966e2392fc24c8c42ec3f90e51bfc6f0,
0x1bb518b7eece274d8df26d1a77d220e404092a972c944628a056cc8f62b6c54d04298e586c57f83944311a40d7c5b416e91c38bc26031630b1b4a7551dbf8547790976795af86063a96ad2b8e07daf4ae83382cb4526f6ed2b97f41eb6da659b76320745b5aa9971f102e915d879bd2795bf88c38ad76eaed327715569d909663e34bc572563fae7caa5dcd901d29535bd5bae05c6b81ea,
0x20fb4bd05b90e86ce7d7ad4dddd38fb89288bbf9147bdf87a7636c3468a99ffd98edc2ed31f363a3562488e9235c1d86093c68efebd8d69531c9d182633419f7a0817889d2f49774e9c8c1766e5fe5a7e4fcc681859ad173924631713661a44e5278f55d8a17478d473039da3ebbaf5e33b079d3969a9046952b253a5119ba6fca54b578193b31465995cf336a1efd6a5bf245016917db9,
0x98d6b06cab7237db53171704351ec9109106d29b2ccf9842569ecfbe782d61e61a2026f262555786f37dd19bdf6bfad119d567a8a1c265eeba7785103bad8aa3e015200113d0b3c47c6b6cc4d507ded1fec55f8cf1bf1187bb8234c26553e80807d08883ee8259b8472f63fc3ec5f5d8ec7718c51e7507872edad16345c5398896eb9d1dc741b1ab6de6b3ddeb289dfaa2e2a3ba3e474b,
0x23fc6da1c33b411240e1f5be8b1faf722ee55f41e64fd946a97190aba30b78d44f5648eaa356267f558c649b97b3ecfe14efbe60849861f1cc88393e40fb09bdbe2a1ce9ccf8b2e50891f1f5cf680227975e74f2128147194ea7cbd4b2202b17e35312c8a6030cc4c760523b1ee4e2224bbf341370ae2576fe1944f56ca15f64b3ae202240b7b4745cd43fae31c17154b34db4f1cd6d2a2,
0x47f2e40f38174563d6908e47463b718500e0b74cf43c6676ee17bc983af27eda57ddeda461539cc74595e7fd2faa32f61de35062c05c4c89aa1d9f5e78b53f436072a0e339b77ca15d013b4ffca8d48493cfd5a82a802f974e50af430403e7625ab229e9d216e7c6b5cf3a041cbfe3c374c5d97f0c7098093cdbc81622adc57c8b68f4307568967ae8b2c8a2b969906cee68eafb246f42,
0x47a3635143ea799b5faceb858d27013bcabf5725ae4fbccf0ecd73e9533d30bce0c52f6cd1c8f036772466d22982f894443680b68ea51872d49d7843a7e29315d78d32f8b9e11cedd25986bcf816a5619ecb5f0bb02399a9115a590bc063d862672fd357f7e1fe344c7ae1f4faea395185e1065bafae1b3cf3374b8943bfe2972cbf650c37cac0b8ed34d77a9411ac749183a5fc8d1f138,
0x18c817a2121380ccd9365f7a719a410943642368aab130dba91f7b7cd22e018ff8274c35f3f3e8aec38a0fa690acd614d40d1c7dba7a0ab1116ccbc785505933f60d570720b8b55199e6e1b49459492f85ec94438f034e0f0345738de8fcff1809929b2d277e37faf12d9017344eb9f6792e7003af978b8538a8be33000ea863aed59d52a55ef40752e66cd799950d9bbe1f62e08f27e6d,
0x17da4e57d26af51b933555afa8c98bbd83cc41fd01513669dbe22e8a692a3f0bad4d659853a2a1bd05f76b45ebc3c59ae7211c8aaff0e3b3ceedf11d8ca0b3adf379886697bf7158c222a1595652078dda8a4677044c8f28bb973f1b74a8358a2f7ff2fdc2dbb37dab0efcc542f89ea9b7aba8cedb2a5e0e6e3d6718f8445e62106a7ff95e2dbcc6a2c2b01e16d4b4e8ad9030406fc74cc,
0x212b84ed5352bdebe039505ffa31eceb2a3a44f7a7a1fe7155ab4acfd35c0d592fcc2eecb1f135ff3cda3c325648ad8a7d4f72857d279b7ceb37e652535cc79f7c2fa044eb971aac9772a761027df8db7846ab6c1a927677a403fb0089103d048a1e7fbb101d292978ca5420f8acad2558272da059d6a9ec8775a05a2dc6e53482bae56c9fe8bf1040ae8b6322b5c74ac1f2e4cac95cf1a,
0x4bb9cb6ab694762b97e2be13885f3c94b0dbe98508c4c93ebeed787f2fe28602ea2e9fbc1fe82e476f604d4491732bccaec8ba5d40d76bf1962cd1c239e5068f61abe396f1b9d6d0ccd19bf6ce5b5e37dc4434cf1dd7912c7a0b2af76ca83a9677aef042c00b4816fca9b6e80feb0d0ea83fc73fa04373e6a244171171b8ab899e9ea43f674152920e840324492442d090dc612cfb31130,
0x1dc852ffff764bc144c48dc1ea8b3d4d8edd14a2936013eaebf00191cb5c8a74bd9cd4821354a655488e632a4cc49bac6f33065718506e90098be636988f8f5f2f933a53b80bf5a3b8352887b1dce91437d3f8498a1de02c9feea884df278d6a438b73f77e4f66d14c6e61a3b4929bb718aede845c6f829b34913609778ff0390afe871c48fde38bb6ef91f65333eef7be1c20ca4a9d07,
0x1444cb0307daa31df720b4eabf3014211ccf567547e015f4ea877a301a45f9fe8aba51fb7d4e4a985e885e531826c8ec1d452a8235acac5cdd61ed2de3f9d9982d12d3d06e75fb6fc98816bee834cb3600128ed71d457c9b97ddf0bc37c6eb203aa7f686ad388a0424c7e7ce7d21d75288e70eaa3de88c0dc63c08fa2bc9ae5fb10b95cd242db52b641c1c2706e996833824a6044e329ee,
0x2eb4d0b4f824c3e0d9ad8f70da28d83a45594d27ed2a633b9d647de272065acb921dd2b5b512fb8008a73f22545c304a2758733a226a08200831040f27c819cb077f3efce30a5f9ed7ccd1c7a187393202bdea00a2edaa573b182377c51aa0815ecaf4ec4b70f4cfe0c3ca31943a6a27b5796f0020e45a5a5f495a1dcb3ada529628960ed2c7198069ed3896052307a512da9b88f9091c,
0x3b30b38c632d73d5fc52dd028ee9cb7f7f92cafeaaf40afc3583515daa71124b55e53c31993917275f58a1ef49c83587e3e1cd57222c2911b665c65c09fa33320e7795f6ce489c6f09d8240e826d3eeae209c68520f380c770cceed2075510269a2a0cdca5c17871aba507a59781c2e4b777be66d84e3f2d92943506761fa99eba04870639a3d9fdc38074fe0ca83d16183b177cea3fcf2,
0x12401022d94b040395e883f3bca452bfcfb3d56e6d6c000bcf0fa5ef3b31e2ea4bfd9fdc43f355e305993ea6796d155aae86f299f0bdb01d39ac0d8ebcfbe40927672713c847d849a52998bdaa586b8d928f4965ef37c4cfbe3e9d3b15991577014030ad891bb77bc44569730adb65e17374bcd342236a265fc4f36242477ebf1c88017902e4946ffaed0f90e90e3e012e40234f9855a3e
]
private def ws24_1 : List ℕ := [
0x42eb513194d793e415e94df25e8b01bcace025df71908bac88aeac294f8b964208c71c8bfdaeeb14faff54a756f5bf15bcc09485f5b006de815b2aaff4be6298e1db803f48c7e94d09065be6a1ac7c3f6411e264fd9a5e7ed06e63440cfbd2f35774778dde9fca159bb678e504eb804bfba0184bd03263e0a0c8db0b26083cee67534834d6cb622cf8e412fa1495a4234c0523c5b0b1fde,
0x1d8a710211cad08bac06abd121cf0dd238930be4f86f8084046b0655385ad2acfeeb97977d75ed0eab3f1d62d5a4c242e6297ce011fb597b2044b43fb32fcfef30b9bef9843d1d0c101111dd7a9197227175abea05d442242eb27ceb9cf566e710697a80c30536021d53727b7fba44624a54283631de146d182abef4ed772c13348e10f44a1b8e395cd1b5a366d1febe904a075825da5ed,
0x132ab2d4c062a23aa4dc94263e5876185ea1c19d31e21fd1f65486bcde1d237baadd50eefcc758282e26dd93620f2f6c5dff8371c218c72954c7ae8469a6e9481d774046213847fa0296b7fde945a1dc4d0f027d8daa95de1be5ce87928bcc1cbe74fb7174f4223a9a918c4494565d3d719715060d1e4c4cb2bb50dee62699c22a690b2b928fff9af82f9f89491b29406ba0a566e0e9557,
0x3b9e313d405f5b9cd7b0305b6438724de76f1fc9524aa1d06d34efd917bb4cd4865ffa3d3c22c7ba13368c4ddfe30fbbab77334cc332d0ebc9353021a14d3ff8df58975c99803fea1c07925e765574624aab2558f1a956c709ff5cd25a9db45526eaf40d978ec5f090c964d3b39e1457fea7c029fc426e3d766f53958bc05a5201abfc4b74a1c980cbd29c5a5cd22e365314a5a2576a6ad,
0x6574b53cff6ac2ce5fe4e0f7d4a8b467b7a272bf81c86e77b4bca6e4e87e32cb61b7e5db4e6c2528dbbe09e30fe5c6cfc6a3ab7a3b3760dca1e3f1b6ec943b26bd000a5545fe22e136545ac65a31e62b5627fad3861c6679a96004e95d69c1ad21b7335b67bf3e17e21d57428ea79859d20f33c71430d04ae8f0fc6c3d444c2da33f8baf2714160b8b5e0e918513b573fe2f0f8ecb95dd,
0x1905837b139bf61a215fe23f043525b890fc1948f20bc14d4e05de1929a6fe2b6743bd5d62d3da4c5fdf7cbc146158c5479ef775d9824742997476c5f1d62e58388017ac3a2d3a9bac00fb52b1a3498665da9ad41df42a181b2ec8ca9255dbb611b680c1bacbefc7454fb57db4ed679b1ba3d3355f4411e7d9b0819763ca5d44f09e09308043940b52fd65a31d6fabc3ec3149ee49f3818,
0x2c1a394d627418ae2a8e95d3fdbc28dcf835cfc27f40d8eb8453fdca71c9a89c535f755995a292b827c31fbbbc2d8bfefbb1b902b387ae55bdb8ef3a61887ccc550fb6971a5b46dee3c179330b546a79e2adcd3dd7ccc351603f65500761438f72e261c9b54a75be7f7ecee8b76993865dec22ad354e13320a3b66b016dae6df62e86fa0a3ac5db0cc40372c8e9d08bed738b9989f8babf,
0x4fc6d2aee0b9e291e3502a5c345adfb17560a1872d21fcfc2966563ab8bcfbb581c8cec9102499780729902dc100e97cfad06bd988df51ae10b1e1c422bdcc2c3d8188d77df5573a94c969790144d4ba396fc464402aa56a93b3352d78f03f5fb31b84c8b51ae43bbc2b3f63502cbc373bf66088acde0779c176bd977a4250dc6da34c38e95b4f8a8c67fa455402a81835814be41036c88,
0x3f35ed384157e8449f8779d49ad21c5e7a8206c5398a842341ac35b592b68ce571e94721e6c32f4484352d042a07020231c2bd40361f1069dec5738fd65453f5b02b2b6214167f8e313bad7a3e434ece89a3ba41f1f111ff2fd32f942146397be22217a30264c3befcc0d0db619daef45cf3c4858e53d01f8506320e39fdccb78a0473c4c8bf0e43476655af85474f9e9e2bd06478728cf,
0x30e95ee9873dfccb027fa10f6e0a6472b870fbe6bed0c86ee0458b47b498acca8ed3b25f7385d2a54289ea57fc668d8fa9bd59b45e480354340b39d2661743cc524c964898a8e61bc5686b6339999a09c97dc9844631a3e49ee4b3a5205efa9993bd51d05f37b3c32f680e607a75aaeb35d00433856dd0d06302f85d7b948034dc827748ef4bcf43dc3fc7fa8ec8bc19bf0344eb8c138aa,
0x4164bf027d37388d6cf0c8a14baea92fbb1688a7588b08a762b6097ebe5b4625373232b2a580804a92fb60e23fdda87bacfa6119da03ef964c0e7b2b3a20eeffa48f53aa9f676b5fb06698ca635133b86458e353bf500af036fccedaf7b14cccd8f15299e52a2f1fe6a39452a53c76ddce5f8a1de686da9e92db267e2e499b86a5cc99d3111b2ae434cd6505ea5f679e3cd5a9e0908cb46,
0x143c5eda2f4815ecb6cdf90209c5f1950543e50839446ddf746df4cb2136635d1e61d420b1967c0b238939bf2ac4bbcbe8b11947abbf22cf99406a3b950bfe42ce747a90a5e59c57d8f9a9160752a18ec5e91e1729dd9dfb0aa7860b0c0129f220d20f9f5cdb00b508f17402d35afe575d898b73fe478d38a213db1be9c2ff930703285ef9fcf6a684b51a1c5ed3172b5d3f86f9f02b65e,
0x34d91b3809a2d12d222666fac4304f1b17a8805192e4613c8b01f2e569f83dc4baa8d53628f1ca6aac9b5e37328fd130472d89d7cef82635e0d419bfc75bc2b3c640b980407f9f4288e054cdd19e331e1a6288f13887908804fcf9fdce035f282bde78c6021a26bd48d9375bc64e5427473b99ef1c471632c8e68ad7ff96d65f909caf2e3276547301aa1d675a588efadab31ab6f22b6c1,
0x10b4dd622e5eb9f89cc3af64bc2e372e9ed1b1fc86352f9f254d129a6d3bf30bd50bda9b63fe97d615065150b0f5ee96cb44d965336e8878fdd6c3db437003b1dec50b3241348f49805ef8ee5ea96e9e40ffd606e71f808ce53cce917f40af556c647e78d9d1ddea3990cd0e785ec3d96a9be17e6d40dac5fc30beb22d66c04ea8465c9a746275b0adc8a227d79c2bdb682178c42cf937,
0x1be5b7a02d8369b33685ef7ec8b5e5d3f8be77b12c0ea9cc105d3945518c600cb081146d4cfd537eb9b2335cdd8ed2a0390271c0ad3a611a07e1d2ee476605f328aa834f477c1f2ab96bcc4135dccd4fe4473db0745a157ebd7323dc76b0c6e7c68fe39574d6bf1501f5b907f5ad0eee8a9c76ac4d66f315fc4ebbd41292989f70b5aead3fa94d787c02b10d94d85a9b850fa370811366b,
0x20a0ce082f59cba22254e70ef3bd5f5d723ec2d5e5c1675e7a9fc6582bc36c64c5e46545728438dbe4079845ec0f018fb51b591dc17d4c0fe3e33b4c279c9bb030f31bb1f4f42935575cfc444f07db503fb01d5506bfdad30e0c750444b906341f4e5a8d95a46f273c6b34194eeaa1a6e7a392f7f5df0d5d4cdd229752486c5f1a4e136042d7998babf76a3b87cf5c11f0ff4c9c7e6af8b,
0xfd26ec6d4e5b49505bc1ebfefa649a3a9fba73ccbe7be184df4f63f1aff5ef72c00845bf0a8e37572994dc8b2074c21a0aa3c311b0fbfcda7d7c38e71ae331c6183ddd15ed286a35e228f587025d7e7ce0c9f474735292478725d3e9611c2722978bac681f70c333bf330f8c45d21e897d7a632763bd6f462f51d63b545aac479c789e686d7dd4c6f60ea627b0c41045855daf12600c22,
0x384c666d56c25db7bd0eb2abfd359855940cceba1d1905d267c87e2021841f3f6d9207fe5a3dc1cce9448fe0a04284cf3a13201ae370e6a2588aa8fc6753c36e12f92e19107d6c87b760caef3ca3e67ee09c788251007682569074cf7a2c95f3ed42e23a6d69c8f6d945d5eb9f0404f62a9a079864ddb7c2a90a908bf2c2cf350f7a84183214623d51af6353da5aa7b2f7c847505a3d24e,
0x3c830b72e10e2e6473f9c4d0d56e0d567bfafaee1066c372c3007e1d092cb87e3986edf05967632b6c079bbc7c0dbe1e14dfcb5dcb0eb47ca085f97d567d169d51c743cbd748cdb571a31ecdea7708a2438edd56cb8323368ca02d9b3a5a3e31331769aa5c778aceb2ed3bb6ee9abd5ccb55d46f1949680170737b220afdb206ec710d3f04ccf1e309f6294774d3ee91d5542cd7d236f17,
0x113d29b7fa9c4e4b17d2bb4ca3068373e6fdb02d63432cc87d099b83786a2aaeceaa19736e6cde3badea3dbb5c10fd4d7438a37a826fc8f06335cf9a2ca7032d3f8c3adf777d2eeda532b753e38b30c75e3a7e1f5fc172c9139e3c377b9bf1cc80c5a9f2a30d79c595ca2d702fc7f444b5745419efcf268d684ad8ce4ec165f7beef22379987527c6db70e0dbe6c0ff527172320e6b789f,
0x35002b1e8aa18abde4bb199f4df708dd98f79ac9920b5384773e3e4b700709422f62ead4dec5b85da90a6f67233eb839607803f7fc2acd130b0b3d691387ee7b89e75763dc38698080cf84c7c0bc3a6916bcd95c25398f2c34512fcb2d071b21e66652da83c4e5f6056b1387eb9663ead54aca86f89cad60a5c17b091aba17e89dfec48818edc08eedee5d2cfabaf5e4ca8c083802a73ca,
0x141b6bb523ef44b164ceacf2bdf1b62a3051bfcb62add28670f258b9b830f4b59103b74ad4a9a00619ffeeae73beb01ae67041cffb8afdf44b9a6483f2146a969b904a2b8878edd81b7c79ef10c2fd61a07c61c5d5652c59e0b902e9466f8d6c389c062895825d84075111b58e909a45bb5fecf56d4c1d64399f9ba249e0bdf76a8cd8293fe24c2c25b3cbe4577763bc3642da2e182a814,
0x4a3d1605057d2c0301f3160366570855d7091c934c3125511711246ad951b91371d3bbc9e2a26e8990ac2b6616d078fecf4afbf5673a383118cea02faf41d86e07e548d270a15dfaa54a66af1fb3a6d7ae9bf60ac4520c72d5b8cea5936a8bedf33029124c76537b6b90ac26c8b59eba4c4c08114a3840cfa5aef1005d73b8660fef46b8e49d918ac821184ac62f6d7ac3d90a7766e8bc0,
0x2ce712907cd0d463ca2f878e8865f581b268ec6533953329b342b9313fbfdde7ba45ea9ce4a10c17bb57517ccc54c7cff35aa22263b56da4c4ce400b381b65ed5ee842080a61cbf22c90e9871437fbfd91dced00376e405d3bc72ac2be9a0b83aade5fa1c8bab9b8b5304e735a9d9956168a9873d63f378d2a7a3c9be00a0a8b5ea14f58ab00987a4ac8b12dc90f235d1c2ef8a2775db51,
0x1100fadabc7325c71218bdd305bb7608503783f9585c3462da495fe8220ccf0bee190d52f892241e63a7dabda7289f6225ad9523f6f4cd945c9dad2256d2aa2885467d36ba4a42994947133d30df14ff129faa38229d30e31779d963502dad79377baccf635cc5c137395dbc9089d3b8e9f9748142dfde847f8cf5813b03d994e602bb6f6ac53dd01a72ad8ee83460b0c0e6e988361b4cc,
0x192b2ac71af731f354753d5d569d1312f41048475db408832563531ddc54927193c5c8de698023eae826fa91f7bfe975f8c673c7a7488017bd1f1508dd3d62a4ecebbb17642788ebd9b30a824af46036506119fe70de196d44ab07c655bd29968831c7319f3820c487abdb47c3b35bbe8994535d55539a2c00937588b9e4bc5af93b2ef0e7962aea158b92043917a3102d4dfce6c471a19,
0x14e24fc64e21aae4494aa2b5acbcd01755ce0dc60878a11587984ca1b168fa543ee8fc1f36051fe5832dbf20f54d23c2f45e67b7828c72833e2272708ef5e12d52c14bcfabfa79a3318eb677909781d5b77ba8e0eba639aa5a890b2be5d43124841a16645e672a68e0a298e5f0967ee3f1e59351188316ae2a9f0f1201f56d2c994f8c4f4ecb47941a8361dd5720f450f1ecc581bb799b1,
0x2bfb2e2bd184f03ade97f57ea5479ece27c65e567c955d2a30913c73584b0edbe137816669424fbe6cae8654e5cf236095a9411f04790431148dc73b7c493a353fc94d8488e48b6012482117a1e929bb4548f07f7542e4e91e397bd9dc829d26f0190df3a5e7b7371fdd5c40fb3c79704fe503ba23182a0055f72349875e79f192438eb4be6bc1c0051193c996463a993b9816788f95c2,
0x4bbf0ba6c595156cc4fbd4ab4fcff0e8cf9b652c7ed6f2aefbb5755fa8ca1ab9cacea7b4232dc790df44864366b2f3eb57ed1141e3e2cc99e8c7a2c889ad27fecb163a36c51b4aabb402a364a68c3f56fb7bea6279fe24ed81990e5d585d829b6849f115e26286bda49d8d6b66e7504e723ed99c0f7d66892f86457bc46b697b1fa4fcefa3e2c2c3e827edc8873194571b4d8acdfd9b8d4,
0x3c6c413a3328dc212fbf08b358869764c73445f24d757d4fe590fe541783a889a273da135b82b60f5dab54c199982c21a61a0c0f560e780271c2ae54ec073b396b989dca0e1282c2358aeb288bf0797cea2e95d7478fe2b3ffcc3d00cff88847a839dd974799bc9baa3a56e20ed10cf76b8eaca1b55ac595199e737a9d8f7dd1c4efd7e77f673b24fd4596a4900bee8dba1c4b755e104c0,
0x1fe94c25c547a30eef1c6284db47ad5e3cc7e96c3351b580c015e7adbfb73e92f699554d4dc16719daa7d77f0fa08002be1caf80904b6c4d73d8baf0a42321559d11101e8f61892adca694e150b91b8b3f20059fa4ed7f0716f47094cd58bd47b39ba41458e37f68de305b6148df3864ce27a9d9599b4b76d794c5cf3f7553cc370f6fc46510084ee5d3e68d1752bc7c81a8d90ade1f538,
0x4f9b44c6edadeb9c0ea021a5c3537a29698870646983bcf0f6cc5f87a20b2ea31d1a8df6d41601dac30daa6c31d3a71b3843c61395b52d86ce10e335afaa8a78f2d13933822fea5bf849559b3a06f86002f77e7c89f0f7f5e100ffbd754ffd45278300b0e26f9f7b2320c7a39148143cb9a8716c9c496e5b7097979fe5d987be7f819d108b2202011f08916c3dd9a9945cdec6f6d098f66,
0x3018d74ed89402be2fc4a612ab6b7fbe1104910e662b4ef2ae7caf5447aa420702f089c25868eedf13fd6d276a63567da6e70484be714d4f4f6e46e94d8e4352aa4af170b325ec222628b43f485a17e50156c60b3dd859de0372ba75f87e1bfcce3617fdeaacdee667b5f468014a1838b7e3722b04f492d1ac685ca8a4d5c7b834ab02d992adb50460a59644fc4ff0a5dabbb33b8b53b02,
0x4b4e4488e4a291f58512a0c62b0f8749e86acc6d6dc72c0840c2bc114caeb0436bacdb63978d48fc2dd92087cf03007a53eb26cbaa327e7cf2efac2756d005524ef8ac929c4990cc815ba91b134852a9ff371bfda1d3c2d951e2aa0e5c5fab8b08b2f5acb6159a00c8f8c1470d69bac1274a02fbdeb2835c12c9b5986cce9d49b9b3b0a2506c09b88daeda58e5d386da6b9f34ad310963a,
0x424e95400001e2b63f3483a1faf595d8fe312ae8aa9b14de802196aac3420fa58067a2ff7372c5ce638af408fc59134787c0ce925c0cbc0840332abb8237d29045398a419bf6c65ec7bb47c72768c450c7f1952b1d1ade914adb4574d604a176d4af34725aae66e4ae7bc78e8b98bb3e5120d869f5bea219814fb7a5fd30732761413967167913e16323783e7f95c139972f2fd40b79e21,
0x1b6c887c3683c06dcc7d286dbdf589567b4e6ba671c5738589c7ca1201ce0088ffce9d279847ac39f3631066f7c741ef9442da0ae950cdc5cb496e3789106886fe8fb6299cf9767cea61418af403e6ab72a96689efed36d67bdc027f13e3a1063ced567550bf9b711d6caadd93a217185374bf897aa6e1003404b1ad7a39dae2b79e419da4d30bf524ee2e8ab015bbf64855ea20a9ba3a0,
0x12165c236e4828ee57f12464983111bd11c20ebb7cc2751eb00b7f3a108673a2f160c4244b2e8b47a51dda0624ac934d01d6d6eb52ca1298c7f1f88de6cb1a98d140e5db59f1e68fc2ccf4835baba9c3e7b7cbf419e402961de06130e79c3ced7f670580c0d7773df037696524a1756a7f287e02e8818a97cf3d8e1399da421a8eb1f0d9ec7687bde2f3997cb64af7033f69c7a59c0a80d,
0x699fb4978a6cef5dd24585b66867377a900153765b038b22c64418262b42b1e9f4b17058bb31c5cff21b3517577e0038bfc3b02470447f16ac883c0443378f8fd9a0ad4455102c77454992f5ddae8b5d9b09e3e54da7b8eb598ff7364a65af9f58943fca0fd40fcb8b488d0d180f9fb4bf5cb87db1f703f40c91c5b625be8d09f35b6da23c13a571e05ecb93ee79f7eb2b658cfada257b,
0x20a3a7a02079a20cd76dc6e4a47d15d48d73e2b8bc3117f1e6bc7dedf0133dea9bbc307eebe2efe77fb2aa76b7eca40eb31d218c607ac6643ae5c6db02b2a9ef6071694c5f5f5ef6f69298bf809070338611f7047510f7df98b63d8e6e2d0f6272c6a99af350f7201752488ece541800511530b242eaefc32ac70884e9d7c8bc9e40e1b223ab3fb1537c54f30a33d4a914736a35f32194c,
0xced16cb3b8c51da289231feea365516fdc4c5dfcac4fd4f75ad145644240c8f9cb9c4dd53d3297de2ac72ebbe97500af85aacfd5e4b5b1a5b91f65587fb4200ad0e36b5903039dff4935c250b1133f02f64f500c81ba57e09dc376660e421664d1f662df804a04ef647650d28ef94f9adbe40ef52fc5164417eee1418020e58134ed78ddca8d44c343fd150189146f06df728747bf20f1
]
private def ws24 : List ℕ := ws24_0 ++ ws24_1
private def ws26_0 : List ℕ := [
0x3c8d40df531e31dbdfb47be56e0cee60ffa1fe7ebd1922ccd11346df6b1f9cdf487519d665e754cf760f77668dfdf02227c26bb90f03e17e42d517eae7d5ae2d7ea2cf10913e570439b332dde964a8b7afdee05c6631dd88d0da68828c6ca5d0d563af0569a9fb6867aa46b192850be6bb24ba978e0cf6fcaa4a76401ac6db7729b159a6785c3716f3a630b5d23de9bb0f842f49ffb0d3cd12d156e426a160b3a6c280036563c6e8fc8e14394fcf75f6d0a242742b5e087,
0x1b15bf981054dac62ef923ad9d6925e166d3726ccabf187f692b200336c38f78f842b42334c4074357f99346da2621f550962b47d14216c84b36c9d46c85398f77301b6e4a6d07d6f65348de06efcdd1ea8fd87a6d62e6597568686af32dc35e621d37051ca4281a32404cfd50cab52474a6dc7b55d04f3a2c92ac401aed430eb11082bb43d89246415a0e8efa9be1075b9e6936d18fd3edf50cbcfa72b45d4d4228f3fc4f63a2e29f495743cc8da9f584a2d1e31db6340,
0x4ce11ddf29c9acbedc096730d51e552c541c881655174057892fe098c9de01f28e694103e914d798ca17d920f76ad0e0a568802278e970600440c3a2f6ec6ec56b3ee953f9dbee7701e2580680c9717285b3f8e9516f88b5c01810e36e5c304e7961dcf66c570b3453ad0c159a15b9219080d5c12cd1a3683d49b604f381db25403e72088acbbb3d05d6799e95afc96284fc1abc206f1994676466aaa4fadc621c18585fa6471e1f1901ca2723eeafc5c31393d909238b5,
0x8cbf393fb5a44404db821e6173bda3e365d3ce60380ba34f6ee57a1dce10ae016c74de6bcc745ca8d9636b9e86e80112ff0cca19e62d23bea73092e132bc803f5e9c4b1fba4e141c0bf6d4d6d648fcbacb22cdb03aefc8db7c3b219d9b5267dfe129157d06130550b72272847dc58b612891f677cad79286b95969697e1c07ec3ad55fe7650864577fba9267572eb04f8358e7b2d278622865334dd2bfc5b136af3a8be74747483e112e8af7eec598303b37c770106cc8,
0x50c796c07932e81e8c8c54bb3b2012342c026e636bcc38f27c6a9b73c2b525c83080ccf4ab2d694f3ccd338326a917fbf51510a2a39f515743535ee6bb2e932e2ecbdf88b9a27bcbfaa64e592919c9128a18a630dbc664a53cee881f292ecdcc8ba15be0adbc256cdbe4af1906e7b6ee2c65937d511568f7f4d0ba7625019e8670046a775086b735571a4f603e9ee3d524363699dfb270d7498a20ae1fe339b9fe9608059aecf3519b8da6c2340d7b274cb85717cb6569e,
0x4bb829b3c4031ac027a75e652742b366bfdca62a7c32f77bd09ade88ee0f2ecb61495e0bdb7b434bf6dc34f1cca1ebae5c4369120c5f13efbe00e39482656e327face3e8d8f47b5bed26909b9435676147666bc33cf4921255c93cfbb25013d2cd8c85fa67d6be61c35a3c61ce36616a75cea8b3a75c463726e728fecc283c24375eb5468f88882fea9d66b1fdbabc2360ed9d1632ab7cc111c7bb10566d1801d88d9645384249b338ff8f1841441e1c9232ddac26bc048,
0xc51ac19cfbdbb3466b12f843c4caad4ffa1695fc7978178dac10d4c61ae7a85f490b7dbe1b16dbd128162d606d01e0a02a768425a12c0cd419cea484b7197a0a5322cb5e23c0f640e1966f5418411cfc3ad2e1404bd45a26c7fee09a2bfe6bb371fb428b65bf536d0857678ca62b474794abe5f83af928cd535e169d17772e4235e8ceacb014d57fa880ec39fdb8b23be459fa86b4bc920671e858914c3fe8d35514abc83385017c04c2e64443e90a06dd09830f1a16f5,
0x4a0ef6883e2dedcb1cb3e71d4b153e1d296bafa250450c57df716b72884e2b8496ec96bc8bee056eab452dc0909a1e7f310a2c54cd5fbc1b5c26ce6c265893b5d5c13eba353bfc88d333a331acffda5f98476d13ff28884683b4371dc392eec1e4792f54349611e983e76fb61a4aa86ff0ff644915da4bd1d8a2c53fcd574fa01e9f6d5daf28c26110773ee546511cb7fe331e4608e6e7b1f3a45e65ce7d571ccdae94c3ec06c9735bd40cc3b455cd3811028cec6be70fb,
0x1d34adc0c2712d2b9794c27435df7ba546f7a863befc603f67b4b7e62af5d1aa96a6756bf4b1f59fcc76513c3e6bde6e0f58a576d0567614ad8c4be0b39baf703ac0c7e2f6a9de1e2b3fe14fde3bfb6b36fae79b61498d6963aa24b2a296de8bb5b73a6c368ccc4a2003fbcaff4a77fbce065ea6578545d4d77d0b2198be0ccabaadebda37d9bd7db4ddf97effe01bb1fa93177ba4beca7620c42b72a5eace4a2f59e874275f5abced6f89bb1cc5d74fea72cf9d6e22689,
0x32d86b2fe6c6add022242e2459153c80f498744896e45395d8f9a5e1c3b485f1f44eb5af352196c2ed423cfb2419a3443fb2d7c18d11a172655513359148bcbb5691eeaebc0a3a33767facaf3f06d5778e8fb85e1be748b09fdf095950e461d5cbd9feb76af62315ef4c6cd0bfecd66c206eab4c0ad64221eba955b76761f64ad8d9a7f8d178ccf209a4755b6313b53f71059943e6b05499fa39e5ce824dddaaedddb4d38f3c1501fddb33cf22a2e534a13aa9fdcb6c562,
0x5c3a54496f702146d99124f0a6a13ac2f0352f2ed57338b12a41e0b2c79a12825cd7078685b56de2504ead759ed7e3e1f692cccd5ebdc67f39cdf740f2618bb67c2c867437de1c2fc029649c7d702f86252d50e77444c4b2cce8a31b4b32023c3a9a6e60d0d4897e45853b7ac6798f313562611172f259667df0c356147498736b948a527773fa0d7c972cb8e3a7b6e5452ddf5f59a639777854bde4833cd043629e059ac869f782faa0c45badf6b4af7cf14e55d273f9e,
0x1720778188bcaf7ff8d8180ed7013cab00fbfa666b0783d04f3ff5a09eae8e22d3d747003935bf0ad3b4c2a2cd9c3dc78c0b1260fe770af2d8dc280db917ebdbfa1019256628f0f937ec817490a015565e84eef750c04174ad1588ed32091db007861c4c54fc69a268de24bc077df11ca8cd78408c1cb964d1854c8f23480b63081ab250f82f77a67badcd156510924063f4cca878162e2ae93de44b46f492b8a9946bb24fd9c2d950fc9869a87b982db613ce26106126c,
0x1a7d7ed222a417041498a5d0ee4a011cd47380ff41020c26bf39c0d2144fc050d64266987b7765049f02b80c0e56b2981a4bba6b05fabdbf31c2b8cb0617421c35facc767df2ea77378a98383ecdbcb05a463efece37ceedbe15eb9c7a054b0c2e56b7a8efbc01d5d4db4d26dbe498aa3a5e73e4153f76011a86283de24b885f67faef29ae0cce42952f7ff2c11e5aa57b11317f5e01b474024943c5036e509cdedaa76ffd0a07107cd56707dc8959d22a86cb35db2dba3,
0x485dd8feb0cde7b1bd68087678f05b1d6f92eb4541cdd9c4cc80c011083fb7f151ea9ef8b7f046298118a49fa8fc7c65209e30bb88fc2db7cb6a47f87f9df2fc98b73c43214b2cf9e7ede8ccfcfd31259c47cd42600aa12b303a99ce75cc423c2268139adb0cf63ac836ea050d635abc502fd8b6feac3b49a47efa9bac5bb203d318a35767fd260255de267eab304a915ef1c84e21c0d0f7a20361f193a3fb5556f16df4b49e33939a81a044be7f4cb4e24e1a7b1c5203c,
0x5a21574c2f325363b82b5aa6f73dc944a9c4994fc658c8ad1e15eceb699a9ffc112aa73b0dd8aa06d1660875085052b5bacd6ca2411dee46a847b57c72c01fc5b3144329222eb8394ba359c212851c66332f8841811364c1990d15b3344cf9b486bace7860b96c916068b25e236bde7a66694b94a9bebc96380bed58bbc9112318eccfbfa5b8057c2f7c8c1cdb8099b10289e8f4ad149877f886bac30f6e839868b5d44f3337874507448987a4932e8dd5dbe18964b4458,
0x1c3b9d25fe6cd96622f52e5d565bfd35a52fcaf5e4a02a302a5895c973471f50d1cdde1c0dff9f4edf7e50e586dcbfcefbfe7857eae5a2a072aae6c56b10130f141c63cefda425d2c85cca84d3f3b8a9c29ea25ffec1668e0e8f46fd5cba71f20fcaf04681cbc39f41358509731a92a7ed8e70e02cf2db3562f1203a2a9ad2548cd3ad6c7558ce01417a7ba00b6fd66f7c6b6a64a033e64ee4eab8e196b39d968ab4e7cf2a3b00f3b415f92a49e55e88d5cf4fcfbf0b2a0,
0x9b5bb6946b72f4c727c7fcde973b2c47f463834fe681b5a6e1917ef7908fb3af237c30b4bce7817dba8fa18e642d897d3d90f84aeed723b2e6d424f02f97b69db15fe0d03afedb78f59232bec238111d65dd42612fce3376f899fb43338702a9535bd866170e5076127142a87982168670e44cb368b9127d77c22c96f3702e94eace4e2b0b516b164423166cc7cd3e079fc80e750c30e46bb925f77fd834e0125e4ecb27c29e52186e9150948b450ec21808353babca81,
0x47eb5f4ad67816dafa79376a37b6b5d15f8a8316fa2101c41b143da4001ece4b08ff59fece5e75da435c08c434175ebe15082e9299ac52ccd5bdc945c164395a5695f3bdd1d2b6e5d5e165d5c341bab24a728ee3ac4114bfb447d5a665fb2bbbbc155e95c95e7a5e66ef40a271c277c81caba51fa0ec0f0e913bb57cd9fb1667b81b4825e3fede06d29bdc9a20f9e5d8c46fdb5c6758a2712bea99bd8a01ef213ff35c0310f9ce335d8c4d4d9b6fb5a670a1f5651bfe5d9,
0xdf88dcf501fec829f14f669ec18e13ce71c3327a2f7e793fe30b5eef3f323fc2a5de443c5afa3a5d47918932d45efab699869387cddbb4aa055c7b461ec605c20894f2af0f20661c38b2c7ec01b2265075651b527909e0b91809d6812dc434c6b228ce374e9febece599b42c18825890d433371025aff6e14c4c8a58b7febd2d9bb51f04d0fae546ace855e7e06075cadb770a9152e528b503f2ce186c099058ec3b1587e511a3589ba7dc7d362358a1f8841639e7b722,
0x1c8537635647ac7c10a4da702bcacf4863eb37c31f82e17c533800a0890882df898fee603c3850ce11b3dcbcab1ed143317bc9130d0db9e9d3f88f21039c7eca50583e06ae735a81e7ec797ef21dd38b2af3e20032eb04527238019bc4e27070e390be297cab77a97aa6c8982b5c672d10a33a820731b5833fcf381fc69766818459b96aafeb4c732ea52f2373befc16ea9f25373813c270ea18eff5125b046f75921859907373a87a3d1cc2384d4867a3b040bcf74b41d,
0x4fa884005f1bff51820386c7d4154db906b4c6e16db3c3895b51006db613711c1fd00a2d3fc20e2ab9b738268e4e5a8df4801f199a1be066825cc8380060c05f1f9b7e6db616b2bc8a67848a2ff1fe9f0ca67ce51d54dc111242b99a97dbc0cae8412492bb89ad7e7d05e915e64c67bcb821ea30cb5dab40e9b6866054693e79fcd91d2eeb98c59920e88a4c9227d9c199da93c86c4cf2c351fc9a0c10410c01f9c53cf2e151136bb18cab8e547eeec081154c3997a29c0,
0x30af3b06356367f55277a5a73c052678f962e2c36af25799544d533d488850af7050dcdd0fd14306a599c4abc701e7b4ce1b578a6da562d03e02108ab92be1166edb89ffbc5f6ff0de3ffdcec7f414eca8bd8d73e7d649878d19cf95842e1117cc398b03240d49c2ae980ae901fd9c717015d54499c24e8bbab16e60c7e9f000d2fe92edba20cfcad52727c8fb2a1e14af4cbb21ba00cd6d64b19c5eae42de2e149ca0112223ba31166cb5b6f594e04500c84de35e0f0f8,
0x381e55a12e618152de939b6dcf4972a5a351b883c37c301b2d99cb478d9a9ed20e5b43f49ceefccca4ac4248d2f143896a61d152b01c3b00c805a0d0bd3c0a16a94a26deb5d5b77ba4d74715e63e0d2da34120a85c30b841697bd8725acbd38c88f00ead1932f722c58d7a91eb585cfabec32af8db125a27a087e3fe7dcd3e0b6a6cce556392ac8ddab0e0963f0032c8954b423ce6cfd80800873dca299de2dd3386cd7b5650af23b99aae13ac7e38bfcb08a7b4d290b4f,
0x118064b3e10055e287e8868b27ec3a11e109491d1c84c862700331b7ddea621faa25c7377754c2e086c1e0f867db0eae48465532bd0f6df4c414ab919d0f12a5023f72a5b3d4e71e44c0cdc399fb89b36b87f0b16c07f3fea6820ba08efa724987f06eea46c8b229126d6dbb6a07bc3a8095907b1e5bddf8ff64fc4c3671b3ee5cfb6e10f1b56ef207bf8673ba9ccb4085ef4af15c725208660331f3f838c8e6913a72fde94724a7a07f878ad742744d6592e3dd5f6d2ae,
0x24863aac9957ebb23c320adcbb0bf95728f84635d58bc67212edbc92a8bf473c87fdf54b4e23389042dd513d598ab7619d99c324576ab31b4d454e08981848c127a4bc97609348534998fb7d5114955d9c408262846f96260573a3eca8b3b6c40a7e64ac7ee2f9703e2b6f6f4554799da0f39dcf648c54ddd9e48e2f5eb32a3b91140031fc3642eece279f0770cf3f231ad10220fb0f0bedba5a8a9d0e3d02a194a2c8609ef3273b030f024184d32f6f65a515aec9919d9,
0x12c749239df6c67a22220e8591c368a844532bc4a1aaafff2fad969d015ad20d43ce534107964526e86a17d16ff35dd3db2f4b01b98d21b606f6cda7e478f923f5c1dd9950f507bc196b2183cb39a458a7a6a50263a5041da9ffaf219447a0942b72645b4dcc95efa36c3e94b55668f737e9089bdbb0a2009199b061f46a24d7a762220394247f0b1ebbe1e71586617247c8e4a4efe7a48600d40e02bad4324ee6a8e8ab9b5e5c224abc061298d3fe103e25328ac6eef3,
0x23ec3a6c638a3a40dc2dc578647db72d2f95ebfd1d2a2389701378a177dcc0b7f399719f6b8dec00cb044b4e95b1408adb2af5b759d2d4c9f15c2df4b83ef7a9b83b0024fbdbd27d0013dc0797929c11206e8e70c9a5b6cfb488e971c4932c1c0bc112e693fad1b4b38d988729e9261a3a3dfb90e6810acb0e0e3eaa7993a96dd3501878b1077003f6b6e59fa00a8f046bbb5216cb275e6bbbf0c9827d520316773de7d8e92ffcd663138716f7d3eb0ae4afa99fae43bb,
0x399d23fa0781b7deb7ee4b6baedcb3634c5ac5645c3f34864a76eb85c39c4abba8007ab8040f6bd3fc09289bc5b8f6fb57c57e4d360ceb05ce76d690c6fab13ae267d118afe64655f29aad1306ba00f9f8e28d01115fa7d89da240959c844986e10a88a340de0bc35de8df621aca7cc5c9787d601269c05d0d62bf4344ecaf1edbc45da795614f41b3894b0f3499b6bf8bf97f5c2b691522a8a990bfe7285b6c6bf38cfd0b32c7de284b693a744ba642b8bde4c66b7efa9,
0x1ee9ba46c3355e25049fa3e94645ce4eee5edda783b0a90cbd4d415dc3a156baa2de1cb72a4566bec0a1de6664e96aa4b5d22ff8c265cc113cd15a15af1fbdde2b9ae2508ab8578e1c9859245896983b6fb654637c922d559fe91e442b5cec88c58d589c33b0b0d60aa84f1a167cf2c3f330462e1a72d75c6628ad211fe8a3816132284536cd460b29ffe0976f4338dc61fcaf7f1e8451c819d78d984bd083a9eb80daaf171f61378106d6929a455a60cf27503194bcf07,
0x31f29b997de3c51c5ffd531992d069c6cb104c30cd59da0c835fd5fa5bb0bb776b05998bc635e1fa0ec406042f49903065cb8580b7c9e08d44a524af9c3a491febfa84cc3a63daede1a0a57e9d167b232a8251cf6d748eab39783c6d5f117c8442322bcdbc8c89c4c456af91033367af59b36b06060f2a18d74cb67d9cbf726f6aac10fd04b688af9b417f0eb07d37e59b6d7dda8294feebf1ad6b15aaff07d68886d3863f5da7a6f268c895a1e3cf1d07b31bad327aeed,
0x4ed48a26fc02a655b6252d9738a8e17f7f2867fb3164d0fc16aea415063bcf950495ccf8f71e311cf4f3553849fa8e91dcb46da56d7994793d0560e0e13ae58d61603991687ce2a36f3fbc42cea05c17abb0c16c936e512d4ced19d74f327fffc8139ef464939ffb4abd18e9135d2106a114aa7dac300e15be35258e536afac2441321f1b2fa7a7838f39b8c307542ff0c405743dc1075f5c0a98018830d5061ed6544d74111136566237948ace09573be8822d1068b862,
0x1d2d47b637b43ec9018d34134e29a6e8d9778089b73a5a8001e3dacd51ad4913a1542f412d5526da0df55019997f2326553591c3dde0eb14bf4f430e2f5df78d66f193f47c082b1a63051e8f6d1bcdfb5a5ce0167cad09ae1270a1788483e58cfe527501fb9a78fb5a07597eb74350e3c2d6823968bccac11a0e53cc279f9d9634c0d42cfde235de7c4d0910d8e2702ba2c4cc5e821f62201c80f0ade7b57fc53a99d5d8cd470a45a7883309777e5f8b3d01532b41346ac,
0x34bf24dd72aeae162ec2db89cd9fe31bc1e68d446909acd902374cc802fe37134eea44757369ef56043aaabd773454d11e99abd626b64997cd6659ea3b9937babb7d92d8c8b5be19b46f7ed0c2744d398485d6db2418faa675e7ce2542bee83e0eb37bc838a81c286e1b5e59bb5a8237d76ca871618db6d1b0f1c508e7503d2f78d1d8d1f399970e81791f634ba85e85b00ff65358ca2d2604aa2af886125d9f6d82bfe2298b593652194e33e5915c1063f78e98b15dac9,
0x1608ed63c34bc544e476daac246eee7a1b9d8662cf53543189314e9b854044e57fcef592d13bf681d376e53880fbcab354cc895293065e21a837986ea863e9caaef4132383ecc2ea5df92da7cb854b3add4be9f83894160f590f25419112a8ab466c0ae6cc6561a8142d80777ae7bd8032d838dcd7c885d066c8fd8100c0d6419eac24d385601934ee22bded82c5451786a702ba6eba85cea7712f0ffe6c98df8b04502910e9d40024d2148b7acc5f34dc1121f394a68f5,
0x3116192c3fc9fc9664eb6aed818fdcdbba82ace057a94202ed6fe2c0c74eb610de450ec7cd590e9570dd2e03da1ac1835e586f6939111ba4f09e049a04ff85085301407a3861d8df7f66e3335c38b76e0206a4c255b8973d507c146f52d0d85d6e9d83c94bdaef4d4e013d1e97530ab6bfb708e9505f81477cade40f49ee449a7181d43c51e717bc50f77d2778b6feb5ed1a35a7597597d7b0352cd8b0a4e68a38312b22aa86cee7fb993434e95a4f5fd29eeeca9a0eb7b,
0x522d652725e07f7652f0c7ec5428deebea8c8e8e18ffd0e6401609a412efc54fd37a926607c36c1c5883db621a9c15fba6495f9ffed20cb4f25d13b22c337426658295e3ceca12c2f63765417eb2d67bf83626078d638ad931fe73b13730d30a813a3651d0e3c35b3c901afc0b1b4098a8f7f3d4ba7de084d39a02ea6359ed4c57ce1ff58cca8929046fa02145636e07b5b3b8228ea0083b9af93b7f0450f3dc49d5f173426c034f22910bb7ada8b021de835d7f3eb5ae3,
0x3232ebcc75cde056141fd254f7ea6ea54a5d766e746c564155f41e183f85b31bb6531258cd7e4eee3b9b318249a0d048155e74632ed1b3028bc12e17c101ae1e87fd0c1ce2c3b8cf21b74e0718c49d815a0535f8898f8339a25ad917067bc0fcf9801a66f548e581323d1e653c2382f3318962a2e46962b57a68809998f9d49c2dc002ac5f6bd6a95b145eb1d751eab2a943c5ebee970d338a331af5a58a31516875b5a3e2a1805237f1ee8acbd225bff7fd41ecdd928d0,
0x552d23646c9e4269f3989f88a084f0f22a9237feb49f9ff6a88fd8c6bb372d1b5a33666031f121521b082bd4e82331d41b700f7458e64b4b7b829d4b8ff12e871c9cefaa4b3888e2abb2749a481dc188ae0af004f79a70905d90faaa8e89caf4a906c350df9bcbbd254bc2aefbb197c89d036b3feaaf2491d42d19c167374bb4f3634c0bdfee3ff4daf15afbc656dc2783d36d6cc7e48980a1d49cdf673a14a1dd4d89932da9d866c57e5ddcc85b474487cf7aab630bf37,
0x33541ff0701eaf11a8113fbad9462eb12c77eb6a8aac00c0a7b113939ad8035d66d04829f21438b62fd779e7a12c4120dbc978024a9af1896bce887b824e49be56e58f9d31a68e5e139a7f3af8c2504f1c30e4c4f0c83fb6fb6bfcd35e17bf6b0d2b6bc953842605c28bbd41e79f18e862ffcb2705be99ce6ed587611efb9235f4000efdd6b004006c7ba9af321f00152ede20219f93bc45e03ee0f9799b5621ee2d8f74fbf0d57f49c4d56764f9602737e638a9007bbc9,
0xdd2b283fb2f903c04d7a047948bf8bd5c71a5e1966fcd4e269212085a4e912572be1e8476b3024ff2b97f0fc8955defbda32ba337466088aa2243c5f048778ca50796d346d00a7fa0522f359c2efcdba1ec894c00832187872fbe39c8b0019f41f3b3e0fd688303284c8264394e4a0c05ed904982b2f5e4f6f5f67eb20440d8bae42810f5fe5181fcad02f642e892db213fe1bdafb27c4c8520e874ec581f45fb5772df1664d421f8a4e1ae54f8004375418d26b555f8c,
0x3d804915a7d0915e04ecb5f7c7eb664fb93fdc675055c38a24cccc45e01a5f9959278a97f3411f2823b29183192fe947e3170d9ac85283e05ca94e6506aabc810b4418298485d7d941ef012b80f25a5790c031201157cf233962364cbc94b18efd4bd389b8bfac813944fbcd63e53018047742b77ae7fa3bfad32c1eae10a42443fa4c541bb7a06d69ef771b86dbec7eab1bcce9172d1f436a15474f6311c5bf3499530e5e345d9e7e67cf2d26276785ab63aee596c1022,
0x1df4f517420802684447b0f7b440711a8e4386f587d28aa56022725fb10b1120ca60ec43604e4cc1e80d043acae4832818ac7076c99c6456f16ff834c030b6c05e61123c90c909591d6b61f15f56ca4089e88aa4e5fbb5162dfd7d9e44830ca4a9cbb75eb524d2e81c8a3ee3fbed1c3f08616746ceda72884a93db7f854ea0c70f86f02072e960e66ad19ea029457637359729cf834a5e28567afbce2213cb8c8e9556189786a46d3d6fa61be88186a8ad5c6385c6e640d,
0x2c3206f203baa783a061782de91c5ee2348f8e565ac62cf9339774ec81b7e6edad90d908f0da5df482b2b97ce7a10946aa4218c2c84662247ca7951e3fbd14cae28883c1ebee69b00e78849dd08192bd55b8e257bc44621e802a0b7cc0f58e83ee7b677bb95a8cf88babfa12e8720a4e5e26bd1b116ee0bdaa93e94fb798626d1d46797892ca8c3ac0485a46966e49fcb9927bdea10b9d31fce79107362bdf02983c4bc1b5240d47a7a02a40379e1aa40769a36d3582b15,
0x4bd6292b6216f3570e07aea22a78d6cd92aed718a52b303962ec981f801ebd23ba189f122c1a7db7679a6ae502209bde9a073835e521e4e7339e8cfaa7cbe40a19754a0df7f3d8f93e22aceab20b279fc42c8990efc76cd7f756249b3f202bce2d1f4923ce8f370c70341e937896b3b76e8525569338d8fe02938c698979206071145ad8a6c2e63dc221170be0bb37ca724f47fb1c0239cf0367a85773f056b98d50704df835a84a5d0c9531cb712831179a9cc9430a0f,
0x7bf1bcf6a8692c63290c3efdc89273ecd62fb6f05efd8cfabde219190f273b83e226e939ffa03929a80d1fe3ab19d87c4b700146bb0d5a908b6472ee3f8e7ca1e6b01c67d27827f7386365fefe134eebd3479aeb48a25ad23d928b306274ada52aeb353419b1a4bb299d6d3326d40793c6608ca5bc42d8a7d5dc90512ea84624e4aee332466709bd1e079e49077d47b7891beeaf72b8727bb47d674b879a7b21c50b08ae5223e5b1c757c6c2b52a4190b17c569eb8820f,
0x46d4593150afa4ab3daa5de3f207b33b67efcdffe488571c08fec61736558bf185484014ced66c6330c3f9693154ff9670e4d23d3a8ff941e79f7ba4e51f6c8351fecff5857dda07922899ce0c57da976d5e6a6a493751048c504cfb667df8e0cdf2da9139863b8d0ade9331c0bfbcd26ca3e724dd3d8a4a07c60a059e96769037fba70a94d2f00a04af6807c89b22d790b950863f8febb7ddffb138d25a4e11587fcbb575dc2ea82f0b60bf740ed036c7a9b6b27892d48,
0x33381d939dbd797056dc92b9ea8d8efb4e16da71685ccb621e2b4cb3a5ff66edc0ef3357f7712f88327f4e80e3300d941c21b78e1eb575e58b41fa8b05df82569b8aefba0767b014ad5b50068661e7ed3b368bed66f9af622857a0a5394a04899fc3ccdca0455e7811457542e82ef20bd3ae18d354e4d673a91534a757f49bb796e39442388e9737ec0684d1d5f3a5d8aff8183d2b31bde2f86d671c86f711992844694565857d08f6f80d5b9c9d815664a43148396f5cd,
0x4a3f9a56de5c79d3c76af15451dabaa5689e59b7a6801d9e51f8181e5948417773705ce4ee64f630bf48a0af7278767d3d77391c4f678b486a99c6322481f68806fa3b6c6e0aaa9ae4e71f8c1b38830f586b32b26d8d98cbbaa2d1e4e2d2886e017a89e8bfaa4cec3f1a9f2498da6f945213a471574493f181d3535bbad8f0f5f6094aa157942d6d59a645acb98461e5fc47571493864e6ccf6553812b96b9ac99820c434573b4f63550d6fedb45127b75af16c423f20d,
0x1cc9101d1a22b0a54379ea72f179c2a9a0bc23d073b951dcd7d39951c31701da05bf8e0b1fa9dbd02621bfceea5aa1a77d0ab3b7370bba2dfdbbba10a589285c55704aec0dae501fd97297e7e46a6288821b24cc116cb65841268b504ec23b17564687aa20c39cefc83ea643deae6c78642049f5a3458a20b6c3a45129cce33a0be837657143ada5bd4c6a1c6cc2b5cd1f0ac3344578eeb39867089e5539390456a4a0b4c4ab6750c926286f82bef93c5b88eae40357216,
0xa15e4eae687f8870e0c88c95705fc9ec866223d31b964bc903707a569c95f43e96f121d9e2485393f95c0c1f85000f2769916eae59c5d4f925c4a2e875041bc0512b95028b7ea135be83993a1a5b6e0e222862998b342d281bbc39e8b74001687d6c18b4f2f3737638eb7eb5e5b11f70fe31bc7b49671ea94976e013ca739bbd28911b43f62bb39a63a4a12c833d9dd350ac8ab4ccfb76620a11abee27ceaf49724863e20694e9d6cb1a49ff5c220c32a212a476b6b0d0,
0x1c6175d2f6ead101b191df34e6f662f786ad36af5bda73d38162d15bedb23ac3e5c5ad0683a8d0181831c8d24ccb7230d16c3ea1c72310d4af06580a49636b5d74df013fa79cf83393b89f430b26ca085bb6e815d2b5d048dc480515ded3797ebcb69f721a62127ba733a67a836b80952cd3cc22a4178a30db328dc80b1d4e27f5266dc5af434850ae271d1070e0334e729da4edf12e8a8e0c10d297768713221b89a6063494d9f43e1aa5c49f43136a3701079c7ffe731,
0x4bab21c16d72c4d246f4a082c89ef6c548213e280ea020c56579719ce699d4d9d3b52518f7fb40c698ee7235890762092a88a310166e1fbac48f1859bdb1cef9fe2ea49010ad49e7c2eb51c94e69b4ba302b8e9c299514d0524a884951b7ebe3f3ea963705c622f78a6398072158da4c08cd61c5fc19ac634a45e146826b8c1d1af9916e3a87d8e4acf7ad367e78b42f36b518631040e430c8646d54240a2d18142c8dc0571d10dd6696af42906c7e2dd16f564876209d7,
0xb8dc5dda1fd05e4f60f25c2c2713818ffe6470bc019a57431096c9d1877e8f3678e53ec740430687ec39b2b4d5fadd338afa41694c7bea95f10b809758b53eec23797f5da966771b409d3694eb8daef015091dca28f3c09b096f37e1c5ec14dcea6bd1c2a32db8b597dcb6d884c5dbe371116ac95b20bc5f20dfdcc8ae84e3d33988790c391935dff7db646513492023a5281d2d28012993c52c4bd075734090075f7943042a6750fd8698f831d99c71c27b3fc7b9e48a,
0x21f1bd1564614e7f4ec104295037ada6e3fdd37177b5fefff13525cd31f2b2a9db1b84cee36fac57c1e5ff72390dc87967a4edfc5d3ee29cd03d31716727a1afe07df9851d02ba4e1138f08dbf2e2f581bcd70632afbf61b42eac9472ca02b7f2c09864e98e0d98d9dc9244902a7bd0e677b97cde020b79323183c223ba290573c9905d7028be98b98f9cf35128c24ac0048a411316c6e0bad03f23e6f406227db7a07c7becbdd67a41d8c4809ed872da03b79bafc5e038,
0x43c2ef5f46cc2ed2114490250b1e1e1576c70183a00d8d815a3bf0cab2ec4cff4c0361e3aa3fc32963fec25497292c75b2d9aba7f8f467ac5e06db22c63940da190a2c00160f6581eee1f06420196b088f15f55f9bb0bc0b92511078a6f2dcabe91d62d25f62240838c80c0b493a098254af44e586be8a94ff91b8743c2c89af5b66e2a3d221aa04464bcf910fcfba0486b4bdd4b6f96389be25783820c84306b34016a3b07f28874a4c7716aa53d2e62696a669ed7877a,
0x48751686b1cbdfec9e63cef9e0a44373e68e489f83b8d8c8d2bb1479924170c67d4ef101d64c00e34d00c2261615f81f56e13affcf5a8d700fd9207cf7c99424559e646970100f8967abc7e3d1fa4d467fe7d01fbd745a5d86d06d4ea9ba3ba1d3e06df6e551c2941cb9a8ce89b7f1a113e4ed3e094957dd1b6366e8aa62c445a563761791348a676adbbb580f11af1a271b450463e9bc23750056cf5adf4097cf97c92debd8a7687a22611da8c56d5b8b28313e25e6503,
0x1c35654d55c2202596f7c56f99457cdac67e52d4f33cee18be549d3388f62f05f2ad4119872b97610311a557b9732c7e19766e0d146fd92055dc0a9ac3347d8fdfbabd17d4bfbd4c23842a061df31856fb1a1bebc57cb259c891a35fb4199605d035b9e3f7178b56fb8d13b9986a227151b3668b9c8fd138e6e193500efa469e3d30febee69823dc91ff75cf11a9c6993af80124bc08cd744c8c84eb8f19077affaffda1c72e822ebb5cf29d7df545cc71113b8d9e0ab48,
0x2d4e2ce44a1d0c79ac28626d11cd6f277f263c221fb91323f6bc6d27ae763489eb30432765839e49d726f978628d4224f8faea4a30eb6c3bbc60a10441c9a4657a48fc68a52b6f4531b67eec63cabcee15098b61317d6826d9b0b8eec58da629724ad49cfb86a1e777886932f5f07290e7bd77ae75e4e2718db0737cfbef2d04d001618bf4c7c521401da0a10208d87fe897f6f0de3af0918efc618625f12bf8a92321e16a1c9670ae9db09178caefabd4051ae350456f2,
0x2c017f91974d16190ea17d9b25e42ddbee42f16e6f477933b7db67bc6f17188949eefbd1c5ac2a25310149e6c91f0d1c00657be027047e12034b48630d42006712e99451cde9eb820c91f67f727199935e716be3eac860dce98023d7cfc5f1e2d923756b42421288157d10e093e2e91d91d23c58c5a836d15932371a35976b58c2781bdea816f5863d1ab172bcd274d97b0cf778bfe376ddd7a551e7c5d6b55e0cece3c2bd3484be7532d8d5327f23b3999712dd24de3a4,
0x5792400be69e109cfb6bf2ed894347ef1260a47d0d063dc4b78f560a88b98f7ab3d50295dcd232d254bffc5116ea40910c05f0488349511cdde2f8a335483ebdf242d32fafb71f2198f8d1b5dff08b9f32688f109429ead621cbe966e5cb57a6c9aa053f5893887d5c3a07dd560e4f4817668529da0bac9066a063d3e93abf4a4354a3b0a73933e22ee04f97088476ea64f591ddf73c662a129a096c5d53eb2d49294e73b57fc38d09e22b20a16f4e127fc69223fd55454,
0x20433e23d7826b7dd008f8c3236e6d50d0f0398a6535f2d3476a14271caceefad7f04d139c5c21abfdd835e759efacf2d83dbe7ae5f58294abc012ec603a0002ccc9e3777a15bf498c13f4b8d8797faa98cc23e8061190f78e2d7a79bb9171f92fa5f4c037822e923081739492c16e3ce438e4c497e47cef89ba2547dcc7fa057e6f92f6ced072c1425d24e121c95394d38ef5a9a89aab8499b7e73f4c65d0cafbbfaf5239f9b45078cd86f68c67a44f3ef9e2ca3888a9e,
0x2f0568e6f4f972757a34a953434e1a4f9d2c2f8e5794d2f8568352533afc9889b5d1508255e6616481f311738592937327f7b863d5f28ab539779e567b143070803bfbedacad0e8c5d96e245e6bd11367b18edf0803d8723c703a1ec275650329db5caa856a7260d45ae15685caa52031430542c53c72568d50d47a60d25642a5ea6d167bb1810ce9a994a4ebb47a03c0f6c116aabaaafaa22a61aed5859130702928ee328829648cba61b0b3d99d16e2a382589cc99a90,
0x12f3a9424f9569d55f7014b4760bae8f6b1106da2de96a9caa239a865015d020f03363733cda8d520ac1f00927af7ea4cfb456ab4271a87e2411d0ca6c743b01aee3be72c381b2c8dece5e2c5c6a27e6a7cf13daa3516fe0b8899392a7c356a0e5e4947b10546d10453695a3001093b793d10f2b0fdd40d630bba165d3184569372a2b923b82571578c799f80f111fe51cbc295745e2f16baf0030795e1d8a0a8e4c48da9798c325026e0da396504c673dca62a09977a16,
0x2bb538589def416651a2c6aa4465cfc6d01603d8fa0177555a513082e612afefce3191d273c9f19604805a2f0e8640d814b7290429003f51213bfe1ea89a4c40f8fb1da468566cad2313ad176b56c98bf2a2fea9e9f33c15a8e5d81a8dd69e75259d90e87e836b84426bad6b8641da07e7d4fc4a29a68a451ce362cff5fcb46bd471d7df25dd8e9839bd5e93daae9c5c9e1d8e8e575f3f1c231d3e17c982344a9481160865585848d4612f891a95795bc8cc24a686e391,
0x329b2f6edefadc36ec2d0176a1a392b38b3b482e1292935c539e43cb78019bd2a83a1b34b7321d88fe5637d1332c907a59709fc5a9d757d74f05b11c31d889884a0f5d737c0b10552280dd7efc8d742faa7c0466e8296446e33cafb328ff3aeceba3412f45da5554db925261463135251ae8463bc3eecdfd5643d2d07c90e252cf51e88f27ca147f228ffed6f1e100dbd4f29f13f214a6bdace1c1b399a16f3b9c591b7d47556764368a76bc3328d33bab03bae1f99f3ff,
0x35e0f5a18d9eb60914b7ccf81e609366e6b575ed0ba991e315097797b84f3357be41a0c7a699cad035da37000b1612b379f7893475b102b78bdbffede0b4e05f37b10697f161ea5158b5b7b575f720efacc62d6f185825b8dc8cd80a68bd26c3039a0529199f8e18c666e3da80e4381edab5c6aa97b6ca320ca80ff21394498e2d74f5633a0c0aba760cbcbdf30bb4bf9b5d2ebb83e27220c5527f72332330534a3cce8e38984ea5c350418c09bb7caccd6689e3104a59f,
0x3907304cffebe4563ff6cf02f347be4408459ec37f39d6abb26cde2edfddf9649365afb8a30a85f56fe4ae87bfc67513b4828c13801eb81a1136145a9a6fa1bba51c34179d21e76efb5850004c73c269da1158e3693539b0a5f84ada5ca48a970252b7c1b04f5445d9afbd7a3cce5b0742f3543a6df0400a226259a9ed081e547165e5dc9fe20d567e745c914a3d8a350abe53ac6df84f5fa4964ab475393d6a50898aa0ee2244da1f458ff586a4ae001f6342cffe7a068,
0x57770e2f58b03e22696aef469809aa450ddc2ed7f8e436de115afc5b4d5aae8e33b60c618956a7fb8b81f1a49e50ea55c00fce112907e3a60e2160f4690e331c7bc84095bd329d6943c470d21212e677485e25d7b10f6820aabd45d0b46366025b1d0e9f03bfd82cb1935a49e0dcc1d17f1ad5fd1438575f074f7d707e915efcecf0586dc96e3484e38eac156c4347e572111cc383e2d164b124c44480caaea4ce361ea4b95fd62956b139baf383e6b7645760a2eec70f2,
0x4f8dd6e26ca1f8bf53027ba8752241f8c6c99dfb8b53af8ff2ea97f32aef20cc7067c4c83f514e898f898b59b17f140b462808660bc925e910a623f37e076ca9b8811ccb4938dec94c989c351461d91d9a32529096be1dda52b7c7d6479ba135697159d57b96ead1457e717104ea5b2d60753dc58744d9b4ad2ab14435a655bf3912f0b3100313e162cebe25f8769d0dfb0a9bd19e861fd8db5a7cbffdc1d4de13a626d34a73fcbdbe4f58ec4becd8ead9de2e93c511cc5,
0x2e49e07086bfa1a9a0e319c84630e0f66a2da8bb6a031f5453d6bc7e7ed0bcd0dc01e0ec05f7703ce61a013f6c67588450a848e2e953eccdca75d378aa944e2b0a1a1ba6ee7c53373fb1a5b1400043222c8d82d304854fbf3e0d607d6972fbdbabd6f5ea2684ab1d8175a4481718dcf7f1b88c58d0e2f48c5c934e9365dc71a95111a0920b99faa339af7317365c6d888d20e7addaeba510c43fab8e1a1dc3c9998946fa6c0ddc5452188e381378e260bf52a662e9e02d9,
0x9f729c064603bc019736c351f041d1f9a5abbf74e8f03d722e1571f466663af40691f3fa80812a4f17afdd7d0d9b27cbfd0085f3134a2cf4f73883f8621f8376ba2ea439501890e1024815842fbbb6f0465f14948dbdca1f6bd666e70c97322f6d3cfdaee2e3fd6c432ad365c3a1913de61467828402c36b283f2bc5aeb82830b70d5e429ab1bc7f894d2c1ee7c5d4b8b17169f2e54624066c7404d5c7d7e872744685390da99ec4d6fc104e7450b1fc75ec71f367f80d,
0x5346fade8495de32aa53c280da14b132788ea8d846ea9fdc99ff706a259f4231cd4502b8a1b25431057102a7718f90ec6ec8eb7d9306afe3264b128cb0451cac28b34c73d532b98495107ca298a9d22434497f953a3e496fc56fdbd5cca058ecc8e8414bd80d9bc36dc0f5404d99526ee72e1977e58e24e6cf392a147fa1384a39c7cba47d0f18908ac0442f221047709fbbc00b54b57ad16acc5fc743692b382686b6457e34fb63b46253edcbc28d8b4b42582ddeb06bf,
0x30d4888838a400e5c9b362063142ab6d5381c3e924aab96c5dac5f046d1facc0793684de6da20db7d580618e03e883d8c96e144602c83e151e7418fad2b729b297c99f2634c8af67fdba084bbcd1af53e47e242d4b5725cd15e27dee29f0753cfd55cf68c5dd09a1b00be6f26b74deaa7398ee7fc7506e55a2ff012c4b62dd2246afd32c0d0c2840c88041ed7ff74329495ba283a48ce8f39770c8c0e461357d4ea2275594b58cc8b19b2bc7657edf39cd8e2b216dce550,
0x2188402d92137ccc9f1ddfd32d9d6fe145d68a4b81681de7a195bfc753a8083978bfba283364d8aaeda60d186634d3e30ac3e86b9b10c9668a5d0693ef25ba7eb30db5e44f827364c2c0c4c371f64f33d9b81994e08497de5aab4e0a43ad56acbaa64068a60c1e525f70af99dc2df49d070e3118e8e9f73e16ed174716ab9ae7b52d6ec29aaf90e6d7606003f619457940333fe6a40fbd42a579b420bc21d2709f7bba3401d08e9cf2542fca8d6653e36b45c212bfb852a,
0x52c426df17e1ca81c8a1587e3e1cf9c809dcfb5facd819937b871f0eb18c16308e4cc77820f48fa0d9282ec224bb3afd5ca6ceabe6b265fa5be12e34863216367bdcc6c3c3cfc80d0a87b3f9217e7465242bffed3dbc9c369341698b9d5920faaf3e706ba71053ef77cd7e45112e4e5bbe3fd94158377909e5baa13f18afec208d51d929d95d89edf0c19ada08314694670ce529fe36f45cdc60fa5737c4aa611bae354ba89c3ac1684249a40f46938f52f138df37394dc,
0x21a04171c511029515b15808fe96c90ba3bf90f4e16bdb83c4985d4dd27d2360f6f3cd4e9f0abe3215fd3b4a7fae6b0ef5979a5c4753d4ca88523a58a36351f4829bac35add0c874a9e466d49c1701daf0cd2e6f8f133578a6e1357d48631c3d59423e00539679ac3bcecf8336c1c73719c86f5704f8c3c64c3e61cf150da282e808da72487fbbbd58e886c3ecf497e204cbae3b2178e288abdc2ecbee84dac8ff807f9da5740cea8e1387a1b3411516d2410c7c49d3d2b,
0x5b39ef19c3800aa7b5ed2865b5bf18fc03417aa2a36da0afc27b882a02c003f469dcd17c212d236a45aaf4e5ec704ee403d187043b6c978cb49dc7495f2be6cfcf3f27b4816362de303714d9a1f9193f7336932428be96e4d2f9399baa171118a64626aa985a0ad576f7b13115f4b7152ad2f173eabd3b6672fc6c905925108ddc83e45f7bf8e6f29f315646a368664a202ee59d7ed2d4407801115cad3b625c311170b8eca1fb2cdfe9861f0cac69c3d97fc8e29e12d5d,
0x52bd8ca2ff16ab0f3388693a06c7efa37fc7f2f957124bb2b4c31c1fa658d036f14f6d86b91b46df2072eee51fdd55c7b3caa98ef815367729e867446fcb73b5fa7207cc7cdf2429b6f1ba006a9289266284fc80a3ff7d8744bb9438fa51611dda8c526eea234ee375b2d8c0c2a003583b634c4ceb2db1f7e7511ad22a574d918a3a29d547946eb81f5818abc315f7416bb387d75cbb62cae43ed76ec743844d83a2a39fc61033d3a306d784be65f626e58a47f54c8f937,
0x501230555f0087e28fcd14d57bd46223aab5152a3c6627a47f2f1dc430968ae076fb6bd3eed1824e205a447969b437678661227a9e2e460a87bf53900aaf215c0a3e6264999e6468889ef1dd08340c4241c1c2e78e39bc6f193db1194b9a6cd04c7c764cbdab9e3cfd8d137346ddbb87952afe4e4df0906ecf3ed814fb2142e315bb628bd5d54c0246f1cee03f84a951c18d46c1625885b8826b55a04db94dadd104b9a0e65c950eaaf70eba3b1cae758ed22b226a4956d,
0x336590f5ee3ef359224ace8c3eea868d883297b058a32613b1bc7b06ff58e12af04da3dc6527dec00a047e2a2281063def91e4bbe5b4a0484d9eb1789db8b231fff5df8ada6a4110ce2f9b4d3884c4b0c65a92a9185cb403463ff80456d1c7e7b1695d7f0d6dbd7b4b544baaeffe700e58ab7e5bf906ce55d8ca650009e65eee9901b6ed8b3378be6dff1c69ab24de71578574c11f218598da209062e89e635640458d9ad59921b995bc368e833c870eabd6d6c43770e95
]
private def ws26_1 : List ℕ := [
0x5c142c4dd353bbc24f7e0558193bbf03a1cf496fa401f53d0dc98212d4ecb73b0afdbfc5f73116099b4428ed198eccbb6d896107ef1fdf80d9e268456ba73d785339d6bac5b5d06fcb44d79e7b02050ca322ca301bd35d072a4473d295e0c5df3b6838d45bfc501c6f57fb50da07752900648b5f662369a65f618ba974337b28afa97184f05a3ae1181b6cbff665432f9c4a5ffcb213d6f20e4f3d6b4fc437c06d92b260756f01e28b336fab21ef537ac0cd7d977373cde,
0x23455f494a65c2c5789a00aa6ea4753c042bab597133c2f724d069136b61568aec1e5f3d6c573c41093a38397049732b8674c76376dce50077eccc3448f5ffd75e0a6df0ff1c4901977f2dc29eb5dfb410add763b0d3d009264533a29ca5cd949dd3d0bcaef8fe6dd7e37ab26a4fb37c5febea77cd26ba560cbdd3778d0cfc640dc3f3fea76e062f682faae0eb9fbcfff019374c9a517e7aaadab501abc9fd3fd4449b6b6e33060a1295e9db2d51acac844ac2e4c4bfc04,
0x2a4e2edcc16f62103ead264bc24d0a5b3c1fb72ead9c99ece82359112ad974d766341e05b33dd82f03e2d04d8f65eaebab9e9940b665a70f06bed26123c20d0024245120542c149f4bc5e742f495fc81a1f0c106cd70bb08735c704c4051f5113123bc69ed13803d2a7ea2ba71a96fe6085fb895fb0a22c3a777eea2b761f86d2a603b4d2c051d2f0d16a95841b4b71fcb140bba4951dede15ae90e6f586250483946bb1f6a03c0af000158698120ca1636b9220b9630cc,
0x2669d879037f8b7f0e7463ad822f5e46017d6195fc62865ac3851a7e827063bbac177a418ba9a7e260577f9bbbac21aa4fdaadc0cab761ef9b7e9373e7eb6c3db562f33add3175e4487c0059b7c4a6184961b986005fd8c3856389963499744eda0e137fd38b9bfedb031b514e2849704b9f3c90949370562e909d27a9e6c06746ec9cd2885d2a3c4f1429260cc3ac1860e94f8fe2eb49a6eda98ad4f6df9c2ba54a73f2d00ce427707e30d70c8dd20eff772442478c231,
0x1588a66e1d775a1e3e1f8db957ff0fe17146e15588ed1eefe0118f272d2afdbae4dce0b249a29892e08c85e6c80994f576474df2a9ab4aa16fe933fe78a3f12c547081620a9a5103fd54ba9dc9af983e15d5942873c025c462e0c43aa3729bdb4ecb79ef9520cc834652cfaed88d0f0190bb42aeb1cbb86bcef01599f08766241c1be1acb51ab03c84914f893a60da9eebe773031a3a0ff0711e719d146e7e3b6cee6ec0d80030567c6d4117914123fcb3579ffee5fa457,
0x3c9c97e465b048524c92ebd67c239c36c0bd4da6ad46297da7989b1c04ad0908fcb243625970dbf83db70034f99bcc2764bfdd30f4e6c041908f6583dff9759b59c710cca9ceec5fa7fed87913632c95b8090d2bfb538d6f2859fde6716f44fe94b086d2de2db91e016777e2db62e552114ed8785b97b5d73452559847fb2e67557f4bfab37078acd95998d19d5112a5008a68af8cd10d1333340a1d35ba87ce212f64f31ec5a8f5eea2dbad3b13c7f05473e33dfb70a88,
0x5790dd50badc5e23892ed1a8573873c1dbd57574f95787c18f1318059683df5a6dea2e2731b0489835f156e48474272f5ae1ba8d6542f759d583c2488473a22cbde43e03bc0cce0583b2ff24b3155f24e4389770ba73ea98a32f8805172000d9ea9bc3e4edd220990cb4b94fbdc5aac785adf640ac05646c44ae6b820218e23c9964f53b60da8abe1b31f990b9ee2fbd4a80bad57886e0278c0fe9b416595615df1b38a9f5c0808d600672fb15910f5ad002b3603942857,
0x559fbdfa470917287ba0f4e8b3c8f883960f84da8519318eac2eb5b5e4899698a62b0f9cb32f38a8776c361539214c9313cb417c6fd4d6ac447701874de67341cae761d86eb9094357d0c024cf3523303b0449bc5ac96520f201fb94ea66ea70e3f2a7b1c7e3aaec47c8f31239421d46a2fae50067ca0988d873f6ff0c45dc2bed064825932323303394cad2cf253f3a406a3f6421012267d6ccd93832cb3a10066733f0a4fec5d23d05807699892ea12c3b896b3072ea3,
0x49a6329383bd83d7fe2ce9cf63d897ed64de51c1041e1a8ea8f22fef656641f53b150d45fe6e1d67d80a44c91f3db8a2efc1911ccaf265b8d32fecc1f601fb43a9e7f0be3bc12c29147986b2ec5fef374a5017f7d263c15f23d3a85ee74174dd05165e12e109c16a8f9b52ccfa38fe72b5a5837a8ec8915a6c339c6627b2bd2d5842451774d409a58d8d83d7749e51d7489a0eb23631cbd8eb633391f436bd024670f71e9c8838f607f9e64a67c76bdfe0ab54217f774e6,
0x56adc15d20391073b0b5667573ada7842c94448180680bc689f4dde8859dfc4b958de8682d0dbd274d9baa8876e6cb73f2757ba60fcb81a3378beecb05a812e048eae3fdb3889419e87732bd316560db6d8bf5f2348690d62806d6458d0b742821b154e4bc5b136b7b52ccd8c554466742345fed5a1208d4f7c8da2e28e79516ba869e1c5d9c98fb97b1096019a23e9933bf88289f4fc5cf3afb07d914029b2ae6c594c2aa8e627a20034aff7776764c1bf31c5ed6ccd1a,
0x23d6029d258bd2adea2432b861ec3a547777ce72fa8f4a26eff83b0a81dec48d8edf499e4693973a86ee45085a29e5359e6d36fc300ba857e57c8796a1f26d95b68479870668784bf518319506252196829ab71c89082fc79d3b29c92b104ec755c39c8de0c59e8c5e22abbba6a15658bea36ee3e667fd90b4166ebbebafc5b8822b76bbe46352789e358ee56bdfb4265420952128387d0f23ca36a50567b5b0a17e2f1ff2524d9e296bc5dc8a30bdd894f94d2c8bde9c9,
0x435760b0e8927cc2f83f6b9fccb50e8596b2f78f88f779233e47666998fdeb2625e969834e09b5ebe7d29151e002653e32a43be335bbdbf6889fed3a30e0c078dce9a9fe5e3fccc344e771949ce88632c4c227b2d3f693154ba826aba7103880e4fa2dab88867b02ec718a2e0fea06c14ed46a5a15be359a33799be382e248027ef539e28e90319804f55376a8ec058c3a06055d9197d150a5b1876cbd3f6006c7b76df4df9456e2f32fdfa4dba6bb98a5027b830d575d8,
0x3f3784ed879f8a02879545d6d57e1a23c879a158a0f1b3baf2d5b15795f52e14e5df40f41b3fa126e249035df0db3a6bafb6222eb9107dccef05ea8cd46c641d7d9d31e56d5cf8ae641e30f78628b18e86e110b7fba51d698ce72a90b7f9749d74c36bd5d27b8d99a4be148f8de630ab2b25af7dd3811be6cbdf374754a43cce6ac0d010becb3b15c805e326290a1bfb09ecf3936e00cb47796f6e4e13886259c2bd5be50cbfc8e67c84deebcf1fdc4acb34d3b7a2f06b2,
0xc9ea6566e47e5c95333cc3eb3e2591e2df17b501f8aff16818000cacae9ac0d09d3ad487576cafa51e475d56b9840be4c0f783f65fbf895720a3d6662de0514ce8756e349cb4e015f7e96266a251d9115fc379e7682ca36717f13cea35ad6d739687175b790c292e3ca39d7521fb09a60c8ea5c9a71803db1b93eb585c0d6e7433b21bb271e4c5c603fb34b4f3f4eb1a12b3be871fd39b1b55b7710e38e2105fc5ce145e8276dee406d2d76b184c311b06c7ea14eceac6,
0x46007f22847a26f0a640eb68037d7f6b45e3c3ed026b696e85b3818a503bfd40aeec68002a4ebc940a1fa04a10f1e713732d08e751827c3547c23fbc385bb294740430a1ca3de77f2ce716799830958e3b7e414ec88acd1690e711d2095d77ed6a96331f584741eca0eda2737a1de8f084b1d9e85321ff0e125928e8f2344a3a0d479499278fe0426bf953a398ec99457e283f635f63e67f08953bf1b4eaf2d61ae9e50f21d5ba206e688e3209b8b688c5f5a82dae4bda,
0x36f53e286fc74f6e9981b8b053b7544fa422cf5a1d183fe1826c9c91de029712257b0173a28549b2a2e6e5f5f9fe465acda379c3998c37d905d875665dbbc4ee0966c75917fddbe7e9afd45e6f635bec88b76c96df6257b201ec8c724314f582c27ce182cd1c4fc863d55d22686cc780cc4ecb918778e7e13d723fe308b6d7943d44555e5ed3224db31dc7d63d69b98ab0c90975736899b84916b82bccc06c8851188ff5b02323742e58b110616cb6a73a59165f368bf19,
0x272b25a2da44aa4651c7b184d0fc74370b621594ddb90750a9e6d8b720f807efacce0756f5036eb5ea27e70c66d5949cdf21bb23b241f93230feb41779f1c1b49234f86cc21dc2d0f1bf049c67a1e7a849dc65bac8e329c890521b2decb070880dfd408960a7f25d93d04a1117b1cff2d3d95dbd81961418fca1abe908af5529795db36045d69514f3b192d9dfa0e60234f87dce9dc8d709a3c81b9829c2c95cf9cd14dc6657bad8d7c045cab08f21b75177dbd739808a8,
0x73248aaece045b589b71a57858328d11976128cc69300b1663213b7441a338d75fc846e87d67019bd454dd7ec3d04e7c4fb37979b177b6e1fff5c1d8c232740f71f200952b5ec0975822a31ba0d50a8b1e21031fc0b7531e62fe13416b7d4228d1f286b28e571b1b0d244c68ac971523bbb62b72db670309e5446d007d80c49a7a1bfffd280be3badb85566d98806f3390866c37e463ca1c490dad63b0e149663eddb720ddce716ae5be68197630c3b5012251230ac52d,
0x4c2d3be6b14d0155dc1b3a455471ca14dba3fc2b8158db11ca502edfe8c352200dbad1791a8aaf85fba05d4aa9bdb19dd9b4c593e865cb9937028ed1fb7bcdcb88c4f1857679fed681c38b9474eb16f28a0a79851660ee8445f322a114c4eedad4c898a501cedb575893df1635c1d65e7426202791d327dc9bded1de3cb95bd48694c2c85292d09440cc3bd807ed41e2ea1426a8b507b095dc714a5a3f33f2065fb6be5a245215f64602e297d9a0a399e47e3f00b915908,
0x3a6413d866b47f6b8a13785320e2c2dc7ffaa9b33d6306dce88d3718306f819e6661b62408e186486bf7b567311e1e7518e6693b2d27c5e6541198ba3de24127a49c18c95c7be84cc6546fdb18f8909fd82b6b624d0515348febf5cf2243703413ca54dce3ef5065a62821a30322e1dc209ef58140f62445bc985694d6d6ad8cd721dfa00cd504cb833ec1b9e6324a3549044f878fc0fb6b92ae136fff62322c2ac1d4d0400b4accb98e2ae0ad97779b08c02c7957f3ac4,
0x2bf662845efeb79bbb4baf4109f18dd5b5b6e499eb79f370f06fccd9b51b8febd5af40661c57302245c3cd31a9690501b062a7af433359fe2fe1a5f7aca82e2ac2b4f1b9093cbd566926dc9fe361506a643897691c1a73539dea8e108d0302c2b50139477bdb546c62e0746ea6640b50ecdb334c62653d24604ac28230fb1fc90f97e73f87d2b16971cbccf7ef21404178f82730b2aeb57c97b12e541c667667952e26d8d83ac4e81447191aa85caaa72f4506f2c3cae33,
0x241b2a0223124e1ce7154fbb25c6512cf30033f5e091372b107ea8763c4602f190a760d3d18b6cd6cf7f1853ab7cb280ee4eb5ed5fd1f205d8d454a848b2520162213dca6b6191ddb6f67ce551ee10f03e8a6e0257682c9f9274bd6c45e905039a420a6960c310b3b0070165c586890698b9a3c1ba3944fa956e3d7f56917e48f5f1ca067653b9d5b64ace38c63fc083bb99c29f428d73e22609a5449be7d672543b0d1a411a09f675e770ecd0a193fd1fab902dd2cd73c,
0x339137b9e485352a30c37b2a97fe94fe7b56c8eee395f7ee6bdb53a0d581775b3217572c9b764a7b9e7ab55ecb79de48370b18229cf73f010ec670e71275cf1c4832fb44008a4e19222e4865a8ad78e230bc6979a441e7a905324ddb70b65026b6f5b3a55cb350fe78766f40b67684a7ec03ec830c8883ec3cb4a2bbf782b10d64a9628a014c9ccca03877ce407c38470d60375482d2126a2ae5bc8e5aab43fcba6f4be8aeb8a7f924197838f4f694c3c16ed6cd0f5d15,
0x267537fe5b9e77a277b2c7acc3d90236cfc59c46e41035e74d236beea9aaf95c434ea4a4490853db2af92fa7fcd955741c1a3f0bbdbde9fafaace9e2eee98f5285a68317290db0da8e7db1871f0439841c931e310fb2df42dd4d0d0901469cbaa276d0ca159622e872c66a005e344af01376c7bcd2731e8a282e610e52ec004f59d7fbf7a2da81f3881928e044271ff3128af37e62df800bcb0f2000fc3096fa435ecdbccfdc21bf7b83d69f18155cdc1c3add4e113e24f,
0x47c541df779e1de4d8f6543b543ff399b44fdab7b27009741e29ff6980251b6826b0d4b9a6fb4de631284f5b3655812351b74ad3e9779996c44d3b6f471a4078024c70b1b28678b3371d75904df1bb7ac350f2b8e06d3c03ad4c9e698f5b027db2c5999eaf358811a9030922898cf0b9a901f0e43f040ff98a2e8086557dc8e426a2ee339c1764c572b74629de1bf4ca6ffc7a728dc259640c36f96766a407f5cea9f5bcc004eaf29f30cd7e0d0768862624f31c254dbf,
0x351245971dec093f62ab6635fa63afe0bd1ada275bd3620dd49f9dcbe57303a9d16eda736969c75e5c98d8c3d347ddf3c33a2c87ae72378e1209b4970d8e36125fbebbfeb0d0aa89cddb58a61f36646883d486cf78d3778a3390f838b8f17791ad49b5f8c0fd8b4fbca976fe1fbdfb10ae67fab54b2ca41224f21996ac2a223ab2fc79107be128eb4aab804ac4dc84ef857fa288b3c5ccc5462031d25913bb208f05c70ef59ae491558461195c81fa2ec9b4eff98b5b720,
0x1d064331a6a6c3862bae1d1d3bf36182d294cc06ed391299b339cee90223fbe7752de751bdf04762e7da512aeb80f8e1c361d498656b529259e7b067612f3d87728015471ac5ffb808ff5dd1da24d524738a800391208f7d547a23b7bc1c2377df513241cc2e321bcfcf311aebfad80bf17ef566c0b713b381ab703b06d84f3577e25c6c40beb9ed9d807b963e06e977aa459e64bdeee247713af6588614cd00d4d18d2d35c654e143e983b8bef5349850ce9a907d0f664,
0x44f7a4a88c164e92d0c351232e52428537705801ce8ce4e6da31929fb36cf3315dbc8a5190cf1dbbd16053ed65058cc0d90aa4aa8209b9e8445de95efcbb1152fc96869733bc8c6dbb26c48ef270b7bdfd23f40a652b51e658da69cc0292e8d6d900557ef9ec403e29d4ec97689d879b0a5fee144e1572c3e9339b627f6dac842fafcee98fc4dbec4e4b92ccccd7961aa8485e49b314cfa6ffb3bdbf23210243ec3bb11891007af6b6877b816bd2408724df831ad48910b,
0x21c97feedd35cd826530cb460ff0b30c301d3d7f40f7afacfa5d7ecfc66129c588d3b650e9b357823f17795632781625892d5dc7757ca85a19d8e469374f3c630f2d6994702d1e2d50bf1b17bdbd9ad6d58b76a15f6c97d01b7b9a9d6d0341da633c29658df9f5df7c6417ed1e5b875884cd9a39634fb889b5eb5a0d3d015740d3a71cffc483851d3da1ba6ccece4d9cd4ec69bb2897631a5e55b97ee457d7555e167bf510f69fbc1f51ae5c189fa06fe8c8d9fa017c74d,
0x1baee344a8115f796bb9a7b324097b7143226b293c509b24cfa66ae3d086561c3c0f8635f5e999e1ec72edebab88fa1b4796a6ef168c9e91b59617ea5227c55ce54d92b33a6f7b580a0acf9f77c76d67b2fd36bd26dd273e7f2899f13863b4bc17c39ec7c95d6717838e4b3fa0e1efa33e8ee7293de5e9ab42abacca1b726c936db3ff0ddda89cf78b99cb0f71f613186f18e24cc6c9638697232fd6a8de6e7cad63e823dc9605e898b2d3ca1253a60b0e6c73662621a2,
0xbcb70385a3abf3d9e6f9c5ef85b68d6c38dc0fe26907d8c11953706f301358c6e4fec8e21c9c389c91a1cc7ad26d3992e47155128f78147473f49c90f3e25cc67a01dba897d67a000751d1bef5b554f9505ac5c38bc871a2fcf82064217a716e3dd29f8565a7a41294d36426e71de1416b7dd829fe6e9911a26f9708b80b6c6de81751d4c604ec668225989dae6fc8d46ec3f93002f0336439748d6d19a8d93a4fcccf13c5f8ea7fb6c9deb1e1c128e47a10b0e118037f,
0x353bb2b62b94233e2bdb7040422a82f2036a6fd4cc4e8d69ad51326f37c43773085e18a7211154746eb8ebc4fbd9ea7988ee5d92eec8b090acf34ad5b28c84a3b0dedba9c58a9ce6f64ad4936b0f43e225630ebe088236d6f3282b9fa7585190a89d37b4c4322ab93136bf206229131bbc81d65b5fceffc389da2b3f1d1f4ce44fcf7ffa768caf4bcee4c5302025edd4c7480d7b1bd96fd045d73ed3c5b0792f2fcdd77f19fa88416f7192a4a6299f717981bbb74d177b8,
0x6d572b17bc03749a4603508e01d61461770c7b6ae01731652dc514108897d4a657818c14bbbe54b9150160aa83b938a3954d143d32b3ec7f49901b460030bf4f6f3dc503c99b366c607fa710c7789b5793b56e4943a9c51798d79800d687071f4c48eef5896669362f39024cbed436d1839475d3b94528e342be41ad01b68a279a4e98b8394b5d9f908c6315c0547db996b372dd7f095267c3ccce80cbab249cf079607d3c4d1c2807593ee845fb6b3d8c06111e3874b9,
0x4919857b1ad6f32af352c2f0befd81e002c1d195225774fc91424b8240b0341a927fc0d8be4db1041072dff0f3ca30231f01ddd61c19c2fcaa8b207cebbb734bf27bb606c322fb03e44393f08f2e57762698726f0ca3ee8bc1fca7d67aee4bc0753210100be1aa50a9a5ac36de0c6bf4b3a6f6f15fd5cb184d0337018a9daab94dd54b6d5bb1c9582bf32b959f6e40240d0f25540c531efa33f89a36685963a44cd8eb6929d7e0275640632ecb4dd5f3fffad6c925360ea,
0x13e84edbb8b6660197986cb05efd429d6fbb16ccba9ac261ba623d683911da4289439dc6a18ff385928b9d0d50756591952d57f70a2edc8d895987ac1e2a81f510106841a8fc32d0fdf22c1f4c7573618b352ff72517842fbb58383d4183a48236488aa94322fa2dc9156b26c1ac313666fcf1fa02af42949bd707ff94f210bed699f80881dcc326195e74cf7d058c9e7c41fdb2bb1e10caf81d35aa0ae85a450cff8245856cc9054676cdc189064146769ffe0a9a01d1b,
0x384dd37003a26336c9f0a85762f8a79c92e6a31c4b606ba27cdfa9c48ad72248154fd15dadc9a3cbc65c6b77b72064fa1a10ce150a56a2dbed307dfdd938c7372a7f05a42052e2648b36bd4392a8a069a23329f6d67490f516076255748f048ec0d4107d2d2e8df4b597ff098f6f1a23f36c84704e759a1d4c81468138122e2a1f38046fc77400b064bc7972ca1ceb2bd673f0187466a58ac5c70fb1612da44b2a26fdac95d5a6b91e5dd9d48423602484e145bf4c634bd,
0x576836d8ae35367e974fd1ecceef9f31db7273fbd95a0b17775c8c35b72494abe7f63a18dab05ca0f9c7e54d5b26bd3ebe24ebbf7a690d8a386c09134ae4112654ba776b31dc8ce9b0c999bdb15b565d89bf074b89cf77d75a16e0edd64a819a21511431f028dc09372658cfa2844640d2045450cf6df5a7757be6d43b58622aa21b4e4112ed43ebeece82c2f76f67d15c1a2bdbf684f1ca211c79fd329de0540730ae73d863f7386634d66b47bf701b43abd242c094d0c,
0x397b0d5430d27ac253e660838eee98c617ea023d0447fea34b6b8930c29f5c623fcb8de9a93f164cc5760b918e29f67f9656d5d963924b9f90d847f8473292bc4afa3053039171e425f73d45bd1ae834a4ff9951d1187d572cd41a8b567c74cf2ac029fe553dafcb307c769e348532fbb0a59727dc0705cca22702ea5d7a0962622bab5f39959907fb8ac295203d6209411cb788672e4cb52851d3d4f5eb14ddb326f2af62c8cc3a9bc26544ad31c6d03f35704eb5d0eac,
0x585f75ee2ebcfb68676da2cf1ce39474cf436549c6514aed4ddff10d43f61b720277cbc801ae7b1d5b4c24852cc58bf0e9879304daf9f3f94df4dbf3d67e57a1380c00a59621f586cd34d7da80595d43162a188f1c0dc20aee2bad5c1c2d0fa20c7790a11da3227b5d828c162d4bfe94179844ceafee182959fd9eee3f4bd040bb30f66dfef27e05b67d84ad619c2b7349adae25ff90d2fef05bdb59bbcace9ce9e278b90d39d9d8b87b2eb703ac6b51329b7ee682a7d0d,
0x14eeebe04c36006116d2265e01aad5991ff3fee02f851d87ffccbec1d0349db844a169888b79107f3a5787aef45e846425d885599f3e35fff4475cffaf51ece3ead839551d5f637dda8acb920e9ddee22b6527f4fc2feed8cc7147fae262c2080236cffe4164300c7e1c140755437b850ca6289dfd28cc91fc5fba18655b7715adc529f3b293a4040ff304e4ffef61e19f40fa56dcdf42f84cc31c51f3a67846e15f78bbc9fcf2e4aad3994e83e8bb341de0d0340b2e34a,
0x43e809ad4f707ba7b395d4d957052056647eedc99c6604bbd031017832b775f0d515622fec372fa337dd15096bdfb6e7bd52285727b06fc94171edbb2604f6e9d4426b4c551e9dbee04874c6e1b322c12eb12aa8776207081f0fa8724f369a98343aa3c27c546d2217fc99325f285ee7abb0bbaa39977d0f3bd4b9540642158c2073e67bf750eb178e425256cc5e5ff873ca85e4be48376f36e1078a9dbe010f6b23fbb79a721b2f2131cf54036b69e7bfd34f70d71234b,
0x3746af175c9ca7779302d01b7992538bb643e3930b322c64e29797026708dca16a64518bcd7f98e97c518c968b180fceafce61a959b25375e21e2d154b6fc9518cd60c57ae5fa4e53bcc5e89fcf65a6880c97572c66790ff83e21723738adbe89f7136fdaa9da7a3915a4cf8647d74fc72ec66ed4c6d27b61d05e6ac924dee83f4b0aa4e6ac23ce16d7ae1222099294d7730546f16b09714116b7c2127366c356f015360e31797e2b210c9de76fa112413409717595cc69,
0x4be37a0db1ef208d20f34a6ab95c950358ec9faed6a56407957f8aeea78b5476c99e665e78b4032fed79555f0bd487af89a64c41fabe7439ab1c290beb808996b0dd8f91b9f02a98022d1b33e48cd653459227f9fd0061e67f37d0be197589892614e50c86daeadb9bb0b1ff8bdb1d5dfaa25235d8d2e875b1d2d2878e08e25eb63853e0516728e806664c866cd38eed971ac7f3878c75d29ad0851b24ecf04e887c1f675ad99f8172b7dbc8ed4d82ac6f8a1fec7d8fa04,
0x19866f2a3991bc16bd4fd1fcecc36b26dfa0f42b6f2bb03323a5335fabc2542cb1c23aacab26156bc10b6e65f334f1336e082d61c88b32669b6e461c965664423f17179247da5cdc15ce45138cc5d3423609ad9c21b44eb7ec6a4d6bec56d911c7ccd60d807a717ddf83bf5fd6f81def160f6c8c48b00e9891d2d09520ebc9347ea6ed655f70968b3722641a7ba24f0f3a03ee049212851a3d5883fc1096ed9862ac9248c44d8538d60c1875adc486746cb868d9f451722,
0x4f132de4b453b2928ce5cfb707d47706f6f15e14392678bb1bddc7492ff9326471176d1791c6d37d650f8412003f8215922acadadb592b232ab3803aceeb8a1b1bb2bf3baf40e6b5b92dd7f916323290a01429400eb596a93cee2d02a47e657c51c89b45f6133e5839247c4d2b6c4e4b460b6d370baed68a3795126630bd14f0808b8c7186b70ee04d202cb87ea85c56d81c8e7f50cac8e3b39ebdf3b054b193a02b3d6f0132bb700051dfd070a2f0662ad0bf3bc237659,
0x36358c7b4c234a657e70abc25cb0e70dc4ffeb697537f80eb627af89eb56b2ae47d07446fdc94ea235c671b8ad8e7c197891b221b321d97e10d6455b6b5816c8a25fec79310005facd7db0078205a9e04731458e81cf26091239fc15d37d2f78585a28b55f91d1fecb1bda2a997a6d3bdeb2841b7bc482e87b2c855a26c7790af6b4e698a5f38ac17aa80e832c23908c5d75c532d682f43eb90a540d5e29322fd2e39fdcab62246467aa9a89db2e36ffc173d4be77bf520,
0x150af9bdc3ddb834933debdcd252948880663ec2a5ce4b603c0de45741822d921780bcd117ca16ee54c2559da14d6ebe2421ff2457f86056fd6dedc6aebf4c5ee3755ec61ad13f72dd0d75a55bb554df8c14909d8e6419eccea943195df03826751abd18034476b8fb6af7908c54ea71c2d18bb7318408c619219aa6a6bb4ec1bbf149bbd3c5a04b700e58af1a95ef645e9976084875d4c5a5b1ffe3de46276f094c946f7dda5cf1a5256ab9cdd0c29e0cf57e79065bb0e,
0x5624afade6f18a27bb44a8341d2a2e17d08e5936eb36a4b1319e56ca6bad9f69eb60141dc8488c2ace7702cf5841f5618cdb714f353126c2bc9d6994eb36d926cc05b0fac82a02f77b3d0cb571a51e688a132fd33f928bd18d96c1a26c48e0f40aa21dcfdb5f0be281f18119878eb720bb0d61ea2240c6eee7e422165dacad2563459dcc2b3526fbb125cf268f9433b61fc7564dfc8f5007b3b1e734ccf18ea663e8b30f5ebfd6ec823d134e852a793e8e1fe80570af49e,
0x5c1cebca77149a81f46b4104e9f5281e47a96039b5de629965cf64a84fb22187158ce4795dc1f0e7629f8d5584997f05e07ead2a4792e756ed09aca374baf5ea8b839bf3054f5a578290eeaabfa01ae2cc72d86b5b19a3f89d226ae8e4a42cf6984b61bacdb5d7c004e12301c788e3f1ab4bc24288933ba0886cde97684dd190f80506807f1f34eb62b01e4c1ed7655ae21a14f3f7c5d6ff58978d17f9a9ffbbac652bf844479d0a2345193d318f7ca71145ac2ba0f97a0,
0x52ed6f51f9d1dd71207c44cee9cdc3716241072a6db2405e63be8cf3ba25da8dcba73267295b3302775598a95bbbc11f7d013de10ee224d8694de2eec8626ead0f9a41a876ceb6d0ce90d0d248081974603653d15f968260de7615b578845b2c390a19c9a3e1593d422fe76cc19e8323a483e082d30bf8877c142029ab4931e9100986f54f5d3f51d078037713454594e4acaa05bc8b5c250489d4e9c9182c1f67427c68e4993073dd007e9aee5229c6e83de674a99613,
0x1eed61295b08f3fb42afef1aab7ebdcbec074ccc46cb8841148f71da74569fddb79404499211f15299cb65e328774ea7ed982d6124704e0af18abad7a58bcf9253afeffed8e714258a45bb8f13e378eaba70f50fe3880ebe8981675fc5f1d56ac0bbbac437599521d1744f42756dcefc5ab3b27fa4db66de56e5454aea60e75961e579a3cb55c2f81311672bc1a7fcd610cb18d91712e001151313edd16edc3cfc319f6028aec4d58e2e3131818b94c2dbb2e01985c6dab,
0x184ff1d76702deb90d5d081da2fab86c50eb2c50a9ff7f08d7c10f2edc7d093a380443795d9791e507e5693c8fb06a1a533035aab3bf97f30e4ca98f8f4733f115b75b892f5b248cec4d1546cce8ebd2e2bffc39a23327acea530d460287f72771c42baab7ccee88e90ba793a650e4344db34286fbcabbccd65719a80d9e9df2c872d88369681514f7df7df2077f1efc23e72bebc6f75d88e4e3a7651fafc0a0ace6230ad334ab3ba7bb8414b3ee89ef15a985c301bd4c3,
0x3119e4ee7cd152c3bce8138fbe1eb71157a132051883a5bd1dfe285a305d1168da05edb9ead99e980a72ade4dbd6f3c706a2180f770f4d2135c3ce2be488ed66f18b36f7c5f382f06ee0fd4cdb90ca7d707bae96876097b15475ee9e0db4dc81bf5fc1233cd1fcdffa00daffe6100ea2a2dfea78ebca82642deb9ab92c2a49f251f2285b83d3480bac42b31a0dcc479929b1da109e2339fea840573427398a4decc9716e2d3952f51a10ec73ad202efaf9268a11ee1fc98,
0x2e90981844b0c6142fc313f53fc2620010e5734cacb9bef7e7c7464935cfca006c1219882d3e6db0602e4fd0b23670181cfce1516e9a0783a7ea78087d3bc8c7d718a25753fd117bdfda11ec4268d81c68866c2da4f98677dfd57f6991627389e9c5629ebdd0ea3d3ccbe52b55ac086a9bc9ebaa5cea104d7212e4b41f75c0c5247242aeec303b1b1006f540e1004442ab59118346f4dbc5380502a31f3d704ca6b22d19276184b6d7d6ff3fb2eac972a6cbf63e8580575,
0x4b8e4797bc6760f6499aba451b95ed63343c91f7deced69f90e712f34e065edbbb8bdf5416f5a7eab5aef4805becedd9b5e3971508a282fbe0b93c6c85968168c6cdeba0f061a22ce24cb70529e22ba5ba7b89ba55ce43805a2f92517b052d132e9833fc52a59e5dec6c9d71964e81304ef29b4edefbdc4061a0adbd70f9bb7659e73422ac043644e7f6c4ada1c81aeb09feef2789579b0bea3487d5587c8ca8130fc7eb81eaa191353f0e2691adbd1d7816a214bd6924d,
0x56f4184738f8a05635d42467e75c43b87bb37ad217cfcf55e01b51dddc24b33e1bc044970733cba37e02328c2c7086ff82d018c6eea958a3b5f90d59c22af45bb50cb300a4403714f82b0e330ff9abc755a3bf44c9a85e4bad945d2b22a848628e8467e5cd8673e17766bdab622fcd1e2e08615f927d48fec4b605f7878b27ca9414e1ff22b7b5483407d28f81e326da74440daa23f225562edceae25658aaa5e8f5927668b23f9f38576a558bd7e4c9fd00f3e5322eedd,
0x58afd9742ec4afb2cf2a732884165508b0dff351347e9eef42fd68760d047cb8111dbff32cd9c7b02d4caf0ff8f866e6263508aa8b4df93bb178f7ae7a40b633a9925de705fbf836dead2465f2bec1288a422ad97d0eeeab982bea4ed29ae6d3adf4fca04c9a1f13b49af318752a398501e5d3a8322021e64eddc00d46d64ef419d322521fc275233e8f21616676798549a7328dbb3cd618072101763abd8e41814bc4175983bf8329e891ac1e6708bb9f752a987a742f9,
0x44f3081227275863eb5b91ce601c4b7f65fb40e5eea89cd4dfb1f728e0920b1b188f684c6ebf523fad1dc49c38b7e36e499963a43b00eac44b8eea8a8d3e856dcdec78bdc9e948464963897042b527acd3da9eb85f18c2ae2b8dffc555de5b5b6d3e45abe14731c91d0fa1c6227fb80b9021b5af70cfedb58f43fc34a5fd2a8a71c74e15936bfc1bec91307e083bbcbedfd6b39e6ff0142c60bbb4869fc5d7b78df3c4ba0cfd2d2f1227788b0503ca5057fd961d831658c,
0x223e6de576f516cf70e88cab99d598183d04216b66781ed941fc6053e89da5a42c0fb6d66f906be5232f3bd72f33415aeae2a019908710837f7096f3a3f41ade70125d7bfa9da91bfd83f91bbef238aebed046006c8128658a68c8c5a998b5e3bb458723051124616ec0778ec8e6bf5c81808ebde27a7f650abc81666691ccfb9a709deae04799e9395ada7b00dc82fbb16dc778bdc58ba38330df63ce78924707e63aede7eea5d4a4964da18fe85b5cd683bc6b77f7aa6,
0x37cf748ac51d95c7dc181da6c86ff57f43301b9483acb30946602a4f086406673f0d301efda29f0414d279d4d3202f50096c6856522ea80ff99d4a2455abb6cf4c1f108dc069f42baabece9863f89e95b4872b582b3c09e5ff93b212f8f5c5eb11befd6239d5d29bfc9aefd4b40ff1064aeb9f8f773781b11cd32c0b7aee42f2e5183bd38c605e25c0b4ab3038966b661c1ad0809e3118bd27c4dfab3b102f4c91484aa80ac5fab78d2a906dcdbc8e2e0f1c438c012c13b,
0x11a1433cffc25483d5b4e9f3cf0babef376f3306b03c285406b7268afa4b868658888f44b00acdaa8e5a58ebf9d4076d62a81e9bf6fbb6c853468fc00c3c9a992842cd5b9215c744865a0b2077aafac545bfa9706c7d8d6a1fbb7c8d82499eb33244a85ef5e3bec00456673c9e4dac2b6606cc9dd41d4fcde5837cb09072b5fd180541bdf467b14b0a895487de7e71a938fe7564920542c34098a10538e09d832dc6f32956ff78341c6f7416bea5896b7f0b08744b5415c,
0x26603f52d0fecef82ee33afeb576ba945eb6055cfb00768357f685cce7ba9551a11ac4d154f18eb80680e6195b1f0292c4558e92c47ae02e93a2d3161e63ac55b28d9529a8100508f4c8d93282a94f18b844beca239556b7bb9f807ccccc670a1cd317c93991649a1ed5581c317641337b8995b2c7709f611106ec130b6a8b5ddcdced32ceceb92364b38dd53fd0954994ce7aa3e306ed797764ba7c3e6a835782c6e2185f594bcd3df642450c28319a621109861766407,
0x3ace7e45f13f770c907bc05c864e0b6b4c73f6809643c2f93c674528bbbf9b547f163ef134d53fc061abb69e1e1606f3faf61ee748033c6fd972c8649ee508eb5f856a590d5e493b7d779db3d5ed138645e2209a392bfe2d7f6ff2e847b919e5ad7facf40ce33526fc0824fb712364e2d2cb1beba6b79c5e2337deafa4712c8be9d7743d6a8c7bc7009235da72893cbddd54ee0b14e02adc74e5cfa3e0e55c0130aefc27c0c09edc5869f0769b891506140af1be8abfdac,
0x1d728b9571a116c42129f2c7ed1c1a25f3262253c22cd9c66968cd8a525c609fa024c1f1b4c0fbe41d47776879f19075cb4c37e5adf486266726c42575f80af7246c316d462f83786a7528705cf34bf31bf69e402bbcb4fa33dfaded1507651e1672d312caa320673eab7fb524e139cf013958887059a3c58c5e7d5d65ca1315cfa22e88b5d7c9b881eb32695fddb27b5626306a08aca8588261bae01559478b9ad7c7d8439b9d28ffc99123733afd2b2aad198c2a2131,
0x2223f8c8473d80ff0e9c249f044de51290ff941fcdbe0a61e1c9a76b3244cf7b0f588214656f9551388f801f293e47b5437b6aa1dc650ceeb7b8a42362e0825a2a512adb4aa29e25da227a9417b2eac7478143e4ac0b64e813e7e58be763047bb5b4e57a75fdc9425083317ca4959232cfda1115d90bd75f22a59a864668a66b942cf1e7adc0684edcac606e94dff3c135b0e860ee97d1cef8030e4e6d6552e74e45d0c69fa41eb84eb6eafc278283df22f70641b57fd37,
0x2fb498fe4950c3143d9901545766dad24a5ab2c9a9c6a28c2e1530c6b1c3920445cd13e0c6d2f4dddb16cbf55753d8074c7acd07c604b41308b67bf453cf059f63073cd2c184fa2258c9edb0114a0b1019d456b5796c9608c36e9baa2c41de67c37d0c3f05bddd0f81fe981765fde4c61e1928d5ba0013f7fedcce8ce3a0a02acae3a5b9f26f243d0b62aacbbfa0b45f80f591efb18106958be2cb6429e1168ce282ef0cca8f865bbe308a5a82c5d15884e9f18873910e1,
0x139d37463fa4749d8c07d0aa8904c789d9e16401ba56d8d91eae3a5063bef0c3fb16edd4aa92f90150d9148b116ce7a231e17d1da61bdcc3e7b50c4a8db7b444c327eb93774de87aeb7727724b6bcfdb145b7d1225f6c2665493d62c51d0e82db1b24e04986262c7c1f253315e76392b964f6475dad3af7aa25da129de62574ec6f47e1a29868ae2b65d4deb465c5051ad401ef83570ff9bd9b2c26c39412e020c07a02824b3a468b55d4419afe25b1f250e9cf3f447b6a,
0xa1b6c3cb4e7c7a044e179f4ff9d5b55ef661db3d054e3f4d3f7a32883efdc82470e8c2b4bf9cda403dd4ea48d21cc380dae882566f958cf71aacd23256cd908855c7be6586068b17c34b4779644ce73bc2d09d0c267d256a184c6d46ede70032159efac7d0180bc96e02f5b5c2921730fc7c298c87960200531cb6edcf875052857cdfcb2249d6b59f72b6e0f27d5e3bafadc03cf43ed34bd679383d9d02fe60b1f46f0f2e5aaf9e17067cb6100006cfea967e79fad824,
0x1a9d18c0b0c461daca0c30fc57ce5dd91e195397573c64e2ab68c34036228678fac79f5acc3e3c36819b680420a408555b79f4dfb2e17eaea9d761e42493c309e59a0d31e548c9f874cb8f4a6e2e1d95ef4dbbc7e8cd5839ffa7eebc1f3da6c500a02f0f78c53e2cbdc8c7ffaa0b7d99d06a1011000d99b227c5359d6683bc29f4b597b4506c5021229d939a4a171f6e178c04865e2be614deb69441c3549ee6e48641fc671365176980559d1ce668bc63447c9a63d7362,
0x24a889b5f03f6748fedfbc25677fe4793bf37220c3c4e48381bca6952f66d9a7e5c91b0d52d952102b962409bca9d8388f0a83ff7c6e6b2cf5f13eb00e9ea8bea5d38c00e7c117ab7944fd905ce791e9608a6769a66255cb0191b12e5bce1b8b0415bfb3abfd7c5a9abe10467eb05851bbcb23854d245dd7798741dc5f129749564e3429cf68dd6b033c592bf887b88ef7ac80c254f2296c27815e214bd6be59566e5fb704006ad81e7dc7adf60ee40d32f8cb9af6c8049,
0xc9bef6b2854e52b0deb256fecde8998694b7eac6782830b0f8551038f9df561b0736a8ba9b67b1af6ee9598a22874b311c653bb5979030a5bed53aa373d0e7a4273dea9cc1761ed14582f9900c1332bccb15d390ec64f252bcdba4653e6ff6c90ce8a32c1270c3fb683792d3714ddc9106810835cb571009ffc634e1660a185a828b7cfee24f2730a4ce04b29280a01db7900df8cf6d77822a2a438ebd54849be8d5a918b2c40264bd2c21af872c8326073df271232e81,
0x21986c6011e25a4429427496d6e1a9246b89ad129564b3b942642debe85802d6d52d66be7d3bce6d7a8fcd3f53191d9a485a6f186097e4d86b12b803addbc4bb5395678b2b158d56e898b6e9fa5da4bdb314336bae8435d34475df5816625d94965b20dd25215d7841f761ff495a8a92c2763170b12039c7b521349d8cbb9e24222c5b60d718cc8482ff149dcdbaab0bda680675f644dd1f5b00366da6941683100f613b08bbaa0905bef790aabc405ece57ef069e4e0f7,
0x42b33d607bcc5dd18cc216ce3038322873224a801ce216d6b10e4a717586d6ef64d91ac6bbcdb6f16c5c678afc0af9c58f3793f07cfcc9672bc3e2125f2054186960ffafdba9ad6372056d0c6baca786daae20be4741147b2b66f406e0bf3d33e245c7a78be1764da7a70a67be79effd8c6f2e71550e448ecbdd40453a6b330667d990203796be4f0139e0217698e142fbd9dcac3d086965ca68f49169c649b983ae437ecab49ac039a40b34d7a4abfc38fa54ce6731791,
0x3909de591604950e2b2a9eb7f5181b5b4c274f8c4013719825059374874ac7272e71e56b9f200f016b77893c09a9fdc94ed2cbf44499b1f8aec0baf4b92143538209942333b1998f966dc7fb0d7f0e3e4a59be2ee897d09e4f03bdc4f6cf1249c64e31d0eb4e40d5fc4058986ed9d37ae63c21bb27751f3d14a56ed355f57f1c0f4dbd95c340a3fe4779d0c3a9d50540322396fc3b6a54c56e5b7411985e003980dfca84eec1eb72c1d7040768abe1283126a550177c962,
0x50aeac3d87ee8fcdc41bc4eb550c165d71bbfbaa58c118d35352f1cb07a502d178f5f8af5e0033367b68069316ed93283416aa1c2ffd2a75362b4d3af22418b605a9f36da1db90b370e9c923a79d57c81d7ad0788d8ba2f90129fa6f30245261fa6e9018d81b3c322295b7abb18e8242ed7c13961808d5d79596dcec012c3e2a3d6e925d80dcad36026775c2cab9102065b63b57076ac531e74a33c6206fb623db5310c7644e3e4349adbce25ed9d2dde2b9b8b41638fd8,
0x57772c85e7be7a63e6905ec42da80653dfd140125a7962aa817bbf910b88f2ee886968840fc429af5ec19704264b6a3080c8218d9d4b5a5bab725199047cada9360df48d58bf3842c24e314df15a462d1083d6897a59d4e09a6080b22f5516b716bc3e145031afefbd23d518a9fa4ebc2cadd8367dd93cc1aaf66290bffd03e8958e5f2772313176fa2b3f0b9fcff6065bfd77e8196539760ff061ce4f51ef4bc87e73aa63a27f5d8a942fbe2a569438f98c1920c2a2c73,
0x35c56748668051db839959dd4168a7a80cc861db59847787a4c82a381adae3ef3600aab26023ea1ccdc18c72426ae7c3630940efe3506464659ccd306809ad5c4d045050c9d29f62176656fc8e264b04ff334e94e2c12b419ca29db2f86656155323761c996b1690db59e5088513c2e51ad2c07f00aec642dae686aeb298fc1ca3b453f331de48bb08c2c2a82d69f850db6c2ca6ce88c760f95bcf3f50aa1889f8926441ce9ebb28770f48d0a3ea8da1b1e836de3189507,
0x3843dfe7c587708c29984ca4b953f1907d7605f5eba1b73eeff162fe891683cf60ba8a84bf9908df8da8cd2990f318b2949c178a15f2fcc9d26f2f2fb06e45e713edfdb7601217657af774090d274014feb66a080c3059d91cad01fcf7074d476a36e31e588307ae953e7602b6e567333850187f46b4c9a8792bb1c82f6bfee2670ee3667c603c0e4bdcca00a6bfe73a1f79742fce34eb4ff194afb64bacd2e55fc355d1d3b0835b5c51bbcfedc02d0a00b17daf7cbbb24,
0x220b3f51277c429cd5c6222abe372152eed1861bfee2c719dbd088161c55392fcc455be18d2677d2721e3126cf5db7566171da87e0631a3618445bcc331efe814c36628cec9f35c5c1861de5e5cc7266ab79c262804e1d41234ba0a6dfd2953a54ac74237fd764ff9547dccd238ac28612a0bee6385d8a8d166d80abe18e92795f7c373ee38456996ed3c09905b20316b5513e6db14d4b36004490201d655e7d3e2f5b928f7bc719950a7af8f011563fcf6ee1b1618f917,
0x105533b9276a425e2756d18d1163d3518f9a952f063f6bc463584aa4285864bda2bc26ffd89db9eb704045fe8f5962482da9a6e0e869a1fa11c9799573e7406bfeed328cafebeb36c0c37a14e5be0eccec1113875669648aaeca88dd611db27c96543bf5e444e14f18ff09c3e03737a0bdcfbe98def9cf823e906f60b8e0ddcd27003d46b97a274f271bc9d13d03a058952b0ab2ad41b2134ca3d8893210c7b3c36fcd1f57c782389a3f91929aa64ca38cdb48e9cbb3395
]
private def ws26_2 : List ℕ := [
0x3aeeb0f1c09f4d240cc67c297b04d67e4fa8048dcf238b90bdea7386cdf1a34d8af417b048b6ab458d7ad56ebbf72afbfb378aa06fe55a5e623231982e39be26fc646c801cad08f7916c0198537468dc657de57285436ba5e6b1d803cbe57728bdd109f5b51c0ce7bcf533563281d61d0906b2f32031fbd95a9f6e7dd645b19b0062a55bb6c175e49e03c4e3b856ec51ec0faedcb8bc3852190990c09ab0864fb17090041b960e703001047670dd5c101a51dfd5c1b082c,
0x52416c91d3af741a37cd9440f492d3a87691302c1fba0e3b5e8ec725457a444ce43a47df2b65e5650ac19adef71e450ed6c9dbec67b740598e8d7205df7fec0866580ecb0fe68c72108af4a4961d5c82eef6fc1a1988da925195f8d5865744e67e18b4649048a220fc6af2d588c57629c884e5bc8b5827b0057e2e74a2f76e2cb3a343be38dfadaf1d57a23253f7d5c25e0e18d5450677c97443dd3542ebc0fdbad6411532da00e099de371a6427d4f7c3a31a1c853eeba,
0x6c753c82fd8efc2af8e2181f0d84fc22fcadfe43d46c5f629c15b1ac812f1dd9afe166ea72813457bf12dbe8bc9b69c8def7e5d0b07155e460c0a5ee7b7146084eb3b54c64a6aa29af2a43841fcf16d9791f583c2381a7c37452fb3b9636b267e132e5091d3449214e43e4ddbced606446ef182f463a0b47b547bd8b52ecaa22c9874e6a4e51654420ce9b609f5dbef391d9b5c3363ded97e4502d337a5e63b523ee8ef1dbacc251d16c10ddc19fbafd9bf04eca17638a,
0x50895e91dee4d05e09f1f1e284e960756edb187380ee0d8c8444b4f21647e76d09dd3be01cfea43a559d496c7728e5cbf6615d9537e8dd147f07ff911b13c21daea2fe11a80d776956237dd0195a61512cbfa0ebdde326b0f87bef45a6c9440dbc393097024aab916b010ea7dbdc8013acf2924490aaf7084d0ea0abab50daac0f4894714319cd7d1c845238d285c3640c0c57e2354f9dd1a1337a518b9521cf557edd2e96760aec84e0b76650b72a7c817fa30c5f7d331,
0x2dddb4a496418cb30538de8741b9ab9b8d9be7c218638082a95551b7198e6a48b1ac6d4bb1bfa57be290830f27c919be7e0b7a30c64d09933d01cb4ad2bf814e67762612211ca7596dfa5b1318c6f598f5167c03a7be3ba7732ae019162287c520edde821cd55f985ff123f629cf7902066abdfe6a4f5ca5b45c643f7a12ed26de57f615a596396ea885961bb54b3b4783db057866a4a788af8e16d7d9b1002df5d3f08dd0ea0f5bc8b4a0f339dad6ffaa620e382217b6c,
0x426d6a2d61dd71293cb863d34847ffc2613ff83a36e2e9cbac880c86656749d3d2457c168a6b417fbe1502d48b4e3b34f9ae27689986dfa08cfd8be0dbf4eb8302b666d3142e3b21d571c98b22f393f8b95d5430e511c677c654f5d81670101846d206d2b71031e63d05e81927416298143c2e56d42fd20071ad6cd9e18fcb8f2ce4525c880bc7e941cad799112eeca3fb7fea7a09e6f4ff8bda4459c585b5d2f557a0cd93c7de66bb23e76f578230eed3d58b4f8b02893,
0x867ff3d4624aa607c0d0d6eea97d3e222adfabf626f9115c98b8b8a0533d6465c4b3a4cada4477e0cdbaedd72be5abbbd1ae18ca2f64264dd12f4c3c4516be9c3037e5cc651927d7c9d7db216d8dc2ae4c5789fbad5e5bb522c54aea68c37b9b7af13e3704744a687a29d1ec3ea3f3cda2c1aa0b510da1a74d1f3fa4c5167d92ae7c0655b00dffba9cdd88d025549a61be004e5585bd4b9581af3019e9bdaa99b7216aa2e4082abaceb0a00044f4ced9f9413a90fb13a7,
0x170574d05689284cc295b66080d0326f5ac8f32f2d0ae6dc205871e4403e42f31b516701788b116b03bc57c5b491e268199203cd28cc77f78f1824f6e79ef0911f4ccca636af12d2dac87f8a3c8327a6e10e74d09821827c889775230a12a1ab06a2b0a1efa64186d7b8b2ea44ba552b392f667c7bc1ef6e0e377e03d5d9bcdfba4d63782f96820b2a3a55c4ceb9e33f38d4379bd0cb8c29e614bdc9ede4cd1fb7f4e3f6fa1b6cc1a51dca8293baacb033f5cb16a7775e4,
0x25165cd2d9d1ad98042c3ebd66d8119ccf8fbde8b218503f8cd1cdeb5383d7bbd9ade9764981cee3f3b822329d8dc7db41ddbf1dbbe04dc55c829a9059650597a45dd4c31760e7b9fb04c7935e291c46cc73c0262c3b76d5c423c34ba76851ef9634d5a6e0deef2137f87900234365b41cc2190f875dea01e0967cfb3beb8fc7c5c71011b3e389511cdb308a2d0c0b28811881586d973c93e1f5f6caa93dd8d0195d2ce799cec703ad2f6b4d46ff9f47237c8ac60189bee,
0x57cb2a2dde364fad801aedaacac738c808030d8195d1c60cf616c1079ee71079a2beef5323c30d1e071f8c660f62cbca815aefff8fb57bc72a2c0a365b71debf6139f44fcae12845dd131123e32dac597bec2be443a7d83e363f6e6c0a7c97ac782c3f961ffa49605bfbc39ebe341bdc43de31e8e369ef23a4493b9533cf51cc6ede00a7cc2dc490804e52ad0c8721ed8f456fcf830f7745b00e4398fafc1ed63afc7b221007e99abe08e775381a022f5db8a3372589b41,
0x2e2fca9d97272c1c6b83652ca0debe6565e82d06a7173e23edebdeafb92e01f8259667e78d20e37f5a7542a9201c59525720c1fbe019135192698cb9afe93a3efdab62ae9b72504592fa705eab61aa9e1b8514c8d84f882def1178ee9f85bbddd0d2990f9df47b6458498ecb074f3b84dcd9881fc875124efd19fdbd1c24adfb014f326dc60d388124aab516013d477589dd434df7321eadcefd04d8d7c034911f1128c2910e8e3cf569f1172d1814eb5c6f693afa4e095,
0x5607d14e5830789f0917a5c09f6921a373903d178f10a1d0ce59cfd2082aa6f0bac282e63eadb1ccb6fc4e979b8f2d38f8fae9b94e7c80993f9ea9f1eed5a4e485e8520aed23fd378d7e8b81959bb5606f1c0b17148671802142a0fc7e79438b740d313d6041c781bd9303a3e162953a90514e0aad130d0d0425a3fa850701aa9ad1c129d2ce191eca8d0c9079c8c26e7dee5116bd62ae2c907396652cd239e340f39403348ea3a63f5a2040b0ba80eaa7ea692299999e1,
0xcff5d65ecaedaeb55fc9690e6cb6b05c285e07b0f54ca995c75c2c07906d06eee1e10642c26245be5fd54975dc1b2a0fdef3e2e3335b146f07c5ff26558f0537023ba20a50c8db743a846624fc6df4e046de040c0ae8fa347738126aada2991ca24ed4f41d94d766cfdf422f311f5421a44472b1ccedde94482ae1c63d212817cacbe2b1fe07cefb6823ae1323a15db0fbac9dd15e26d530827b73322cdd15934c4eb6aa228b3f1ffd582647c8bae028ad2ebf7f424a8d,
0x41393ed809b036665ee91c62fec21f2053feca2d23b6ef83b072f9eaacd301db718f659e3cba22c048cbe725246603beb853496ce708db8e2cc44850a638bc47f11a4e9422138957ccfffa6b1a0ee3e9b4ae21775f39e2af81edbe07c510df2ac8f6f2f4a1ec962fea924154d5dc97bf6c429fb079749f07bcab4e21474087fed8276180ad16372863f4d517238eae17773ff9eaa296b23ebb1c58a314543ab2e55a78ec1d682057098b5275023a50e5c9e8158bc621e57,
0x1819df94e9aba8a6ac33dcdf2e4c82d912be1013038d25ecd5a125995f1315d80507cfc33841aa107e5e2e0a9b40daeb6ae19a95d625453e4bd76e07c74a1962f8c803c8fb97fa8bc67b821b0f0191a4eeb4a250cab8a5c282dc153f1542930d92c83dfdd590557b4da35059b3681ae1aa2f02af675a35d4839a4d02e1cd3e46db22cdd50320cb17900858dec20a07bf3031d78f94ec00192abe41372bdd0200db75f4d5a5db02d5b6bf1d093577e820d2c6dd7c3978b9,
0x132fa20f66f1b6d71835e0259fc94264711e61870a0d5fab0c30ecd56f83b7f6afa20d5faacac310297279d39db025619db6f252f62d3ff67d28306ff3233a8893b89b61d8aad7d5438fd3ecc1e385068d6e1db1001ee296d817c1d6a3cf7c8fbc811cab86728677b008b57d15cb23de20fde336794472e4ef847ea3bf2bf111378a831080aa2afc589e56ab7f7246dcb0b6b2f9c4eeb42e7620eb560322e10aadcdcc7fc61d6d878542beb460256a9ee3143ae729f73ff,
0x5714da005cb4c1de903c32ca7c0308c9139f21802c226d9e7ad56aee4e75d4835b98bab231bb547184e159a74830157f89da4e597c5dc60537f0206453bc515352ee3e76391ab039cbd01f5ed01022166f0e847e28688edee9dd46f483fbba7a137e019a055bf9e2e9fd2a38aa5629d16336c9625c15fcae1f8ec99655d3924cb54f84a11a3568d5232af68b4754bdec38f49b15ac0bec054f2b5b4ac956c5ce2145d63f1dd04e3fb34998fe813c7c295cac5fab8a80d45,
0x38f9f821181ea2afbca36652a67f5cac686a03747f977c0c9896beb62c6e422a6feaeef97a3ab9955bb34f7ec5975ff887f9c0428aa10baa34b27a8878ed9501efd50c269cc8c36365e1c81eb262f54f98460bdd9650cdef034e86350b81b245b009b76d703b0aff2da3fcb3b0caabdf0d86a7e374e5b1dbca8858229ad087ddca1655a5f1bdee4e7e63d3e87eeb0db25a4d674f7d3c758f54697fb3fbdcfae239d147c3738d4cffbf2de999ed7519edefa9f2a0395061b,
0x28910ec7fc05004be42e141a4a96356189648ffe5b17721e3a548caa354a66bf619c3861b15b8df4037e7a239570e0009329b586b06923f82d304a5e2f7f5f2b60087fe0097d372031ed4eac5be9cfcb90dcba4e9a26b83696a50188679b111e4c90f3ee7d03a35876e3f91cd0aefc2b9287f69a6beef0d94abc474476b27551953de0aefa8237c24c50a2128634f3cd826badd6b683161720156c9b3530de87c34a382015b9ef2553d9c4a01c924aaf0d7dc2a3357a788,
0x10917bff49203ce5081890526f5b20fbc8a40c47a9f129cb4a51f70c1803eadbffd492008f911b4c8013ff8a213d6edbea2a3f57a11aa3797e56babaf88531b528e929aa9f30ce35be6147a743f55a78c3efd796562f6eadcd318a2e6ff6edc22c5e2b360bd8e27b855f959ee71525c93be58db4f4d12187b1caabd79f61d78d306db4d6a4bf8521b28f1c4ce04a6787ffe2f04aa1a5a6c486012382a1117a5744845d78418ed04d3e795b93a4ab3a468402ca37fa4f458,
0xaa76ae2521600335c085b5c71e606d1f3982336b179aba51a1656fc1a8d5db89283d2ecab9334f4378de5307596287968faec1dd867f05376d8fc3b5872661d5632fd8f0189de750ac9e7c9d886464659959eaf0a828ef599f1d686639cc01505dfee80409e3075b50272b48401ffae93f8f77d82369d3889e8dffa60fc313ecbff591e61137acd6d45dec1f5f570719a34435aafb2089401b0c64f12cab92ab1c97d15b3418942cd0de092c9ce354f71106d96217b606,
0x4e8312c1386a77753390a6735b2233f84508e1328a2fc6e30901e302f713a223883363a2c74691ff2852c940e8b91aefa08447881ae216d564a8681fa218ffcc6ef2c1e80bf84e3e8a5781fc8a38a9e024a248a5aeddff23ae2ee5de06cb85acf43bc75d9eca2d98dffb22c2f885047a7cc0987cf6ea67ddbb95b51ac4541e08f67ba8ee60835836bb95779af579c56b2e4ca680d4416df85f6b171f1abf8c0d0a77677fce6a1c79af09973e3a8734e4ed76e6bf64ffe2f,
0x5197d9b5ef14d0a025faea8352731a20fff2319228e64d77bf4b6a66caaacd731b73dbf396a7a366ce9291048057f978d6409ae3a82f4f0b40c457d80293912fcb93cd0f4bc8578e7b87b279f6ccf8e1033b937f42f41a5b1ec2d578cd7c730b30cb57c138fa3dff237a07a366f9d4a238d86c641f552e29ce9fcc67dc3a10aada81ad7c26794409e84198dd8a75fd69505da99d58c683d38c70d96b7f96edae3691a024d1f3a8b657362ef8dd28d350e9e8f49d5e2a456,
0x2657e06e3eca14a648d7ae96174758fb92e6edbd771f96b3cdaf9fefd4c65d0f5495f3bfd3d67cf125fde418ace92f8326d2cf4b86eb8fe72043568077cb567386c1793427f701f29ac915f1788fcb01df2478af4c2ca21480454999800df2113b14ac6bb95b532ddef0fa6ecad157995dfdb304233cc76f03daa29a993cace4ead0bed14083a88cc50adca40304db8a69b9913758f6c435d3246cf8cb8e4d299cc0a72b0801fef47d1723e0bd3a9ab2cab9bcf97f425ac,
0x3cd952c4fe1f874f4f9cef62fdcba14c008b927dd0b4098b7ad4a1ab00453858ca6e90c3a8c2b41d4fcb88a3b5613fc16c028f9c16066b85abfd785b2534893bde01c7deed1ac950feec4abfd8da147d9be40307f834e7dce2b1e2a3c11dd2a275afd03a4d0251e5b60783b860cd17f3e98e4e0198973a4161f814dbf15286221fa0b6ed21dec0e05cdadf088726124632b6ff2da990b85bb4f4b28b46840d46108ed518bbf6b532aecbac3b5851455d1a127fccb10b8fe,
0x1d6e8878fb550ce3ad78974a50b5703434955ad78df960d3c16bccbea92047da6990381a7cb0c18835749f797dd8b1a6b649bca2552dcf35faba53a18889886ebb79a5a5fc9983ea1463daf867c507c5296762cc2b8ae1f2250234c9a5946fa623d9918237f7c9e4adcf4bd815ea5a7cbace6e74c3af9b8c9c489cfb51039bfdcb5691159d7317be776936c976e0bc91816469e47e1f667e7496db92f68021372adbed7ce4dc2b91946acd87083b95c37bb00b770794f10,
0x57e5c4fd6c7f303e6ec7f38ad6e462d30c9e9d7b141af03f2b5b9aa1963eb9bca788bffada3fdf8135de1a91b741cae61834b4c71a55dfe20b94e02ef3c99d60b3aaa0e87fa765ba72cbf7e199daf0b468f2a05182d3e0b98c5ebadcee9ea568974bde83758bdb1ad130263de50aba7be073fbf3d146a8c16c986b176c273f1dcd6d3e00620816c5c9597bf6b6ac715986a8d2620e7ac9f9196fe88ce9b83779877d6cb809d7aa46119079be7921927c236a74790d1aa0a,
0x2937cc63872a0aa36aee3503d790c0c1e8cd3a20030c077e13c7be885415bf133b5306a949cc03bd07f03d206707e7b97fa57e3a1854fb8fcc2d3849a212acbd192492d4d8c62a59a579366e8e5318d460f44d8ad79afaec2cb840c4fd941bad90a5d7d743c06319df56f61b811f148a96712a90bda510203bddb368fb389a98ef8d98f9001a91d5fb05104804fecd4dc21e35c6fc26ebad6a7b1396cfe4f594e1acb30be988af39e15d6954afd4461ae57ef4cec9a86a5,
0x5167aec46d35ca61ce6e8aee14b9a647d6899cea26f0240c7100b97de128ea68413b7b17fb9a965af9d9f4c88654a4dcd4e74d781a7fe2af73f3504478a09d66b556c1f863b27e66985f0e733d75275dbcffcdd0bb8b3a40af41981593f3d2578de8ec3fea55304d24085069a422cad465f77598ac1a55f8ba15bac0490ec2f2843294660095b8b7ede4a06956a45f608ffea45fd0b1348888f3b290aad88f39ed785d6b5e0442cefd5d0fd45188d27ae58795a565fd127,
0x18f363ba4484af0f26594200da0a186db0af03b7e461354801d71f1eba2ff8dbae9df15048af4fd08e3629e590bf9fb46cab4dacd94b69ed7fa3ec6394a90d1307bc53a127fd3f5b0737a54a72ed26f1d01ff05da6c4252c37080a4918a44102772d5b8b3e0d56ae644bf6fd476d72baea4c82117c0dd299cd800cbd2bc5ae975a88200b8d63cccc7232286c98a737fb76804dec2c3ae4df88b296a96edd379964a07cfba5301947ad4172dd97cdadb3626270ed454e3d1,
0x53b42ed22bda5cb91561d402f832bb2f2004efe85d0b12e3bae0d140bfb53e0db1145e8ca0815e63b0e9e6053b285024788d327e34601090a75ff2bfedf2f6dce1d295b3aafefe436102761158b4f0616e90ae0cff4188070509268cbdcd1790d2f5eda93fdcba0638dd255a5fd1b3dffefbdd6f18a80b3be0935a6d80b87c77c25dc020d9d43dcae136a4875ae99e712cc9dd7920ef07313735743afddbd06854bbacbac9af61661212aaf88b3bc80c3b977778c826b98,
0x3300234aa8cf16e160e8fb4cf747eb56a4a1c225756ed359baba43e8372f9c4dce9aacfbd46477dd42bfa93c60122a89cf7727c6f2dac68f0fba6b8f0a77a10ff46b6907dc31feacdf99857a515addea3757d0245d55fb03c97343b40a90f6c02859a1a682448652dadd87fb47f4c21cfb81885b0be6135106f0ee5cf2ce81a710e3fef7b2b46ec465550e57724879b2368beac2e0439300b8e8046759429aa3011304d5f44226e118bef49b34edd624dd39368139ee0d3,
0x49d17ac8e9695ab19b4a83bbaf32515e9d13b26c08d574877036ae473fb59d1e3c9241c69fa3a74600cc1fd8e4f927ff709ef15299c8dd15ca50648dd1f5eac65d883d38385ec4d2d553779186642ae4fb56dbef1bda5ae1bc8412ba432056f63c82488b2140579b1e2e83db3032036865314a6dc9e91f3bbef298e8de123707e78a7dadf70562713f65e8292e1cdcbec8bdf5b84f6b4b6a26eee2238d5b2673d1cef7b65580fd51c67ad7931b6384f94d8e81a18deffde,
0x37656dac8ad194cc1c4cd9999eebee38428a3ca962589bf29b68a6f0c84c6d2b666a44891fa7b4dcf284c0811d531fd6c8645b86ef5e2f201c80d00b9e29a959296b9f9f49e2bb7660e9d1bb4b1bdddd58d9429426dd631b7fad5f312fc7fb8b32771e60aa336a9aa5ff85b66a0c200e6df2dbd15f8e6292921e7bf00f18e91592609a0aaf91329d4d830275dcbf1f4ed641ab2576b2b40e7be6e50050815f5e658bdfed7df544de1d2a4e1c001b871f28ab9f434099cbd,
0x6215a4f4629e016c757c512b0ad124ab2eeb80b3b83903077c3764e95a2c390b185771e73b2a4609da343a8fdc9b68010f6c1b968ebb17ed92ebda0e38390c09f7dbf77f8600f5ffa7e09f0bf928158bcb80853bd20c3a4dfdd4c1fe1fb248b89454a820abe9c307f5161c7cb01f1e3e1c836ad262a7ae1b1d24d624bc3f72ee07bfdf409e120f367c19d531524e3253eca32d1680e31b2261c57ce1ff44837cbc3ae9fb0e7b001d1b83d9c92fc0ecebcf33974bfbffa7,
0x2cfc126735e43d176722f5a927e5641070f3b9b89df938f355538e367675e221fef38b33cf0f0a553fd500cd2f0a64685f1ec6591cc0461851f060577e24462610b211a326e76a7a03eb84daa9aa1da648b1c4577343b40a1b70d8271854012d96909a3464d9619fa58d39019457cdd1ece0ed884536b8bb5251b23a2238dc9099da6f3cf1fd493f70667e30ab90d5943126c60da3d7483f028b1303cb1074f2a44656ab5ca68802074cb13b0f73c81f5fd7027e83a0565,
0xd914852b6ea84e4ccd471f7994eb92fc1f5598062a1ce7024c6c3deb4f7b21903393f205f3e0fc45bd06c56e2a03b74aaad626361de1b60c711dbf14bc39f7ee73473c32463e4241f6b9cac42bee81f02fdde97275c946715c626837bc3f5c31b3192bad609683031f569ea41a88bdc29ed60bbdcac9a23b3fa82a6e94ff07f8e62029513ee52e89c81c1df4cdb5bdafc98ec6ce9298b1c203c964502d6196fe1de53435fed9946084a546113d60260d2b4c3a0874cf20,
0x37799307a040d96635b383a7194d1cdd3eaeb2f8ebb25cde475c82e7cf763a7b4ce4b714d35bb74f3fb267e3be2fcd321684983b820a8521c799032f9440cd67d13965b918cc243ee199f5fade9e8e26cde74810ee239cf8556479d690316b9db5e3bd029cf630823c45b6edc31ba541764beb5be7324a952d6812baa3b9593b70014964e5c386434e1e1d2833cb70cf948458b51568e56e8eb4fdcc7c29c706f4b37d824bcace15c05f0d0166f6ee6678af7fc2dcbf554,
0x16c5787065b073fc3e8e624b7e12a9afc91f9c4e157e4f3c17d25e733574e51cbdc13034e0824e5ced452c9f7dabaf25ec45e09f3864d253852511f09cc48061408842c034b44f0d0f54f4f0083b714a6aff5684a73ed9c8d879625217b59c3c3c287a6ede4a51fa130607cf45a31aa93a11312ca947d67b6c961e6382bb0dc880d451a5465873b19e028dafec293e49a15118eb227c373d29395f6b508b977c51989d06225d36de971eb502be3ee3ce1eae6a2db7c8725,
0x41d5f34b6f4077d914d4c03d3a77848548c118617894cc44b221c0aab6ebe2ee48cd41968d79ab4603eae30b18f5aabb0de34362f8f8d12a803f943d0bffaa4f1efdb2778077ddb6fac4ec8eba4a31ad7338e39d4154cd141d3abd4dac14ca8168290b1f00c9bca1621ca242c2779b3d7e19d00fa75c404b909aa310989783a158ec20de1eb9f0ab57302c60a66dffea690ef57fef500a7401afc1d20d23e1c889ce953bd5e9ac666ae4e098969a52fbb905690e51a9cd,
0x478f8c9c1dff55ed6f11bb5c1566a21f036947706edbeff93b45ab5c9fd5f7d2d571d40269d233fbfc9db2f3c5564afa559b6f20a666189faa520e8859a3abe75c1bf020631ac0d8dc8322005771cbc59e03e9e75d5509e4f1adb1d42173708220da3b8f2b0f878f90cac156ae64ff7e641e4dd6f768d8e970aa3c81f1ee9a1a6ccea8fb247d1a0449559d2eadc54e6a6949ce2f7d276e61058f680003938cab0d1c3f9112ad2ce3b3e047c4d81fce72a64caf7d975ae68,
0x38126f872a6e5fb87549f911fa1094d107ef9d40758c4b7d2a3b9caf142552b17d1c563a41c33ae31d452885f4fff60727487a55b92483e2334526aeeac8978dd7da79d8d555c93d86cb2f610d85be7ec85b7508d9d5f2d29298e2598fe3d91b98c797f3984acf7a87766970802d21a8c7f203c259984f5d1e722bf8dd7658ec592204f534e1ef7ded57d071c6a936f585580e106c351958495423ade86300ea147dd4af75248e9b22309393b9cc2423708412519dc7dd6,
0x6d0f023006459f1463e3ab9faa4e1d5d53c350e6dda98e86e77cd49dad934abff76685ca261324b651cf80897e2ff69f029cf1424f77911d3b8c712638667b42007b7cfbc355c4342caf676b79520d67f8e33fe0f470cf22e0a53fdfe86931d293da77171efe012a335b0060a8cbb89617f31fbecd682f2df879ec9531926e2c3a96fb80484ea05e240fb680eb13a75466ff1923b9e7b33ab3783fc206002e11da21a3d84800f6c33d89c09d4645adb9e2f375842c3396,
0x3305f61c9cd42ad813341c04f9533f54b371e257da7eb99a164fb5a8ee351c24d90d9cebc238da6449c0a59bf95d8df078ff1038611648f44ac00f851368831e28c18bacf2f9d7dd06209cc6ce391addf46dac897d8d7a2a3202de50b3cad8634b803a312d5634766b3d368648be2f69e5d6e8e25d9437de62d3f8da055f28d44fbf1d68b131c804865a23c8b1a173b53e41ecdecf6de191ef81a13cf922f11b0a5bbb3e5ddcce4660e04381377a11cf7f86f54c0072dee,
0x56de7f1ad0a5cef6150a2b8c719524f5b3f69974a3961603140c49ab61a3b9813f9ee39f1fec3070215b13f3b377944698083795880b4b422174909bc484cb251a08d4d3bf4a40a8baedc981a2625b9f20b670817af9eaf41b84ddea449a0bf4b96ba93b820a6e3d80963321bfa526e988f23ed5cb22365399c74319692012529b4c13c05fa8c90d7c8b1fe61bf485212be72743452fb274ad37a9776bf40ab78050fd0013a4cad8b6f34103d93cda449b0b89acf473964,
0x1854353b55b06dbb5291e7595584f78a13a26a34678646676109cae21b061f184949fee51efb8259b253519ae7f38cbd16f4377fa93d140028a7f56e0f6325f1f7b9b9832cda3f7cedad0b0430bbe8e219c10cfdbd49a36048c69e25a78a7f979979e5f8debfbe2d66686ea3a354f1b1c2f59c255dba30d66918731739ade124dff6052f063d2193751370712a622b58754e86a3531ef7763fea1f341dd383e17128d11e8ad7d73ad471fef0ef7cb098c7640ed6149f0de,
0x6168c8c77b3972d6f4fcf7810ce18eb543909da4a9e4e3e23c83ed4ec4ab3b70b3d628faeaea59d6fe27e79be967853ac1f23e95ab86cf41774a89a4156af92b75708fc18179379ccdcdbddb4af2923f1f9070362de23d9d6219bba833ff95d5b5749470dc684e63f3bb0b4c22223c0920f82b062367abad014026f9a129a2946892ed9bf1cad23110244c8968f12392f1adef9c148eddbb25549f77555b3d61ae885eb653d99f98821cf02dfa2cdfa377ad109a91890a,
0x27d910d202cae07183f05fb0d1d375bc2271de47488b4cf9a3096d267458e991e661f4c0884ee499ed914ebcfe1de187b71db14d188c0eba3b8481bfa970100e95d8b0d85c2a1af568c77d2733305b7cb9bb7a30eeb252ffcfbd1c058cf303db404e8ccae29d84939fff84e8ce622b7e17ef4923cf105faea0ead56da10c363a2df60bcdf0e9b624e85560d27232e6a7efed16fe5449a34367b504c9fe4dd23669dcbfcde49fe9ca6ffedce638c4229ca5d6df00a894d68,
0x2b9b9758ee622bc495fdf3406610207b2e05214e2c8421869c168fc4d7bd51a5f54c666c047c1fe16c5aeb76cefc09ef443a2f01871056cf14d773658183efa7e18382a0bbf2a38656ff85f1acc4790960c0f8db92beb3e6d52a0d7feabe87b4765466b80685ca29a71905aaeeb891a7525a731917b4f79746162c09747c119efe74d798b6446d8f6be1a1bbab9f8d508e4c70a8c6add2f9315a80c2b9e5de49f2e3c33ebd24dd132dc4536347432fbc757b1f7489a76f7,
0x557e16c41cd9d65f1099aece16d6d63d0115529e65912532932ac38f6875275a0e9c857b8e8251b82adb66eb2911288e892f674c676c9659a13591db2c2d6771df002f468779d889e2afed06e3b6aa3d8c2f2f3af4eeecc0b50b94e0c281627d9f40a443f17d8055357f2c907f3ad0f18093bb58d6914e52f8ecf324027c3aad9748e3a5327dc6b9d1133bdfcf6f2123ce2dfdb2e26a21181aae5427bfc8f160851dfa27581688321bdb5f8fbd8342b5f8396b315387eb6,
0x2e98f4886c08f6faa7a26023d793570d1e50bb76b11c3c4a6fae59aafab1907208b9ba958b12c060f8f9d41b4ea42e22bfcea7072d8371fccad092fa367e07f92070d49b62addb30f58dd2ed9add5f8e2b83cf78bb211693f4a53684e5654a7c8b0fd00c7e07cc31fbcc79029e711fa84c63d2661c212d77c544488568e1a748eb14b418801f2cc5bdef407e3bbf05541eb574afa37a9fccc68a11128383705fccf4526af72e4a833c25beab9944ba683db09b5a41c4ce2,
0xd5ceca8b91c93643f741aa2b93d765f073f32d797537ea41d70e12267dd8ccf09b23dbc05b1bce0f3e32e42b1e32873e06631729964288e314369b93cf67c795af3a86a76a1bc3f5de7c3d9a27500f5279b967c4bbc0b566011c8b17a67c12fc1734d9f3948643ae7c6b6c57baa2a543f4f4f229bc9828902e4382689664bb76e6fc317b6a7dfecc9f01a99580358d6c5548bd313b34039cfdfa0f64ee6e4b9c5752c3aa0c807adf9fb457090533533fd020fc447368e3,
0x43da9a3e69de27593c47a59b053c5b702fb862ebdeb1bdea7910f0c88cb70e4d8416f93f9ebae162b592de7d329cdabe7e49bf1de81c0b880cbd1b0bf779832cdd58b059d0739ca6a9f336a9c1573a4f19881efae409159b6e29a50a3e3cfe81c2106a46b306548b5bb3971133770074e3ea6547ee69b115a7bf56f0b92d3b81db59fb2cb93528d74ae86ef89d9e0240739e5b3e7e9a3506d46520cba20f0c5d5c2fbb00839ea64c1fcfbc38e8c3243a0cb54974135222b,
0x291fe4f92b2dc36ca1855b409d1e9823c275a68383966d9f57955371dbd42a1412a5d057c3f79d07091a4167f6300b58346bcd0bcfd675db181b6d549a11088b5cefcad5cd4848875e80a736567398ff32b46bdeec919c31b2ad2b470a25d13397ecc0e65fc93f8d11bc7c169c73a596fdb54e1b918bcf1b42587d17073c7a9a98680d68a6709199ddfedb6625d4dd9905638f27f0d27a96c97a9571ac537d1fed3d89f3f144cdec7fc02d461764c15173d974f1b728467,
0x5840f7ba14105721951eac40bdb2f764a518d92fa967394d3714b343e644b974cc822b646747e533d65dc2a11049826eb0ee562da6dc68eca6a7d19c3b88f1d2efb9acb521d5108db619e3f606f3c24b4798ac7cde296d2ff90415e9391f9c5cb82c59f55f477a517fb67775a322cbfcd3b73ba0818c2659d46d0c4caf9b6519e447fcf0e5c18aacfcd8c3c5d6d45cdf5a8ddff4300dc14d96bf403c2c8c9a078570d1032c5913087eae2e52b7ad1308e891235e53f7a01,
0x2d9b266a61fd28b6ea800e62e0818a00ff97117c9738966c7a500026982681c9235e47186d237aafef204bf8e9f7fb9618199fd3efeab8d0b01bfc7092f49daef8f81d28c8ab438f29c2799b2dd5236a34663933aed4f21dad3b3ce4c52bbad3a1292a2fab709b644e27ccc6c1a350ea1efd220fb0f854ea71d7df7e5a268bd7c985c2c613855e36b2ff963a5ba2d1d7582c6c2598f21794f6c0c09ded6daa9c76674f85860e96b346a2472c737fa184ed5f836d154338e,
0x32cf4b1641875c5bd04d573656b5f4333c4e1e694c4e7046ab3853fca7619f4e1936711f7e9eb04524dec18904b3ab762ecc331f9cec00690b76c31430f4c66256a58953bc9f04edccc76b8bc05fd053ecbd4cb00d33aabd3af286c361f33c6565d921c5e0135bfff1922b948bebd3ce57652c15d1007f2445350e9e3869f4b73224419d00fc8b33e28575401bd041bb764aafc5b46c692fabe38bf2c2b8d4d00933255ddeb437ca5ebcbbad41407ade3aa02aab6d2856d,
0x40827267f63b5704243f79a73f3ec1e730d2351658da503f9994f758f5d9bd08e5d28bf789467547b592b6efb7cb4fb68fe3b9f10b62a9b3432e2ff79067df6bcbf305fa564d2953431b41732f2cb8c56bdbed79bcd02e1a45b71c40903036312ad254318e6d04fd1defe8f10728ffccc32307f0bb1916a29078cb59e814a56f0efd05c46c224fcba9c20d8594a3ef32a55ca3a9ae4749e91c315ff545713852e84347d3ec4a11cc61514170b0d23048f9a8b3956ab4365,
0x223e4ce9e9e201c7fedb99b1238652b067441516383aeb0d2b6c44eccc0e00262b8f6052899287402f119f223ecebcb5c186714c08cc7df2859e65908b92f1af7b324716bec4f0cd57710193b1352f7e0e4590154dc79d8791707f15b4335cd68f6c1e2f54ebf3072acda1dd85479945d639b72e1802048c04d1dc098643f950ba2059dd72647f2b7be3a94e589e898468be54133a37b30963c79be1e334b9caa863170b1a271743780d5db3bfb0324ccde608afa26b861,
0x2d9bb905024414383635be9b75e18b15aa30a5613efac98035880ab0337507ac069abbaa093a532f6d1cc41e45262308d287ee87484b3655f97cb0e45aba07b2b27f0f079ee4271734743142f49464f0552494b49a4de171c121b82f1ce15f225faf83b38801d673c1f4a61b55b39dfcd48b24574e3ff71855bbf7abfbb3326b75812258d6dce53f2e5401aee61739adae202db57c2387af7b37871b35037714944aef9afd0c9db63cb917a665e749881181a318c6b2f12,
0x144e61e649326a28e58744bd4edd704a0dd291067f7a4805ba818cf5905db66c199e1a68c4a84f059217c7e9d0fa23a0dfb70b7696761c02d9fa3508126339d27b82d8d900ae89acb29e7623c9ab926c513d848fabc6768a89199eef8d1e04816d95fa73ba3ae65062aa86f3f368c32e8027302a0318cba9bfbb9908bec00c08a998ac9cb1098c78bbf98026bc70547d6fc4ece0251bc7f46369a4f84a6f1cb7c3bfec3076ef6a9ab1500b5b11777e59ae03e5e77ed1ac9,
0x2462f6d700e76dec4ac3a6029a994027e2f3710f79792909b54531a4838c72a74f2a848dbe73be310706961ef7ffa79e7f9aad3662075e1a91e60579521bae0bc043252411691861c48a3c7fc27f6beca5300ba254ca92b8831072fff51219e154200779490fcedb8ba493696db43f064a826773470d99823f996744d248a0b2dfbe63795d0e4a906a4ad35cce6398f16c12618d03da14dae56e69884abc9e166258817eed14a6a85b32e845e53106c9d8780ae0adbdf00,
0xc722af9e8172f5af6f523c1191ad86145b97a79a73b0345e84d0759599ceb08a253201a3622e0d29d88c0bd2e02be82bd2b2b1c5f01b9208c75e34ae9adab5663f8e509524e09076eba4c5015cf7447ff7a7a62ae3f30684e52cc54418b179f52e36bb40a75f46098a5685d8d6ae55f1ec5a9a5f49de0fc4f023bde9811dde3d9cf1e4e3cbe53d3b2371f4d8dfbc8baa2dc4dc0a560d22a0b93564047eda608c6f3926b5ba4e745d5e178fe60286dd23b71791ec4e596f,
0x4556e4fe2bfc19aad94defa27c4d038b88e1b51095a99559429653002a7e7f7b3fe28bb3a7c13d35018bc1acb49065d7e402ee544eb58179d720bf5ed83fc79e82fd1ac7f6355d1049d28d5fb1f5620aeb06180237d13191e99aa627184563f5b98a568783f52748a46ba912a60981a75e642d1f3999ae211d6127aba8b3362fdb552cf8f24e870972dda0ecf51df4fe1a01ff1d8d79bd6af2049ecd6d48a749dc8bb3734cc17fb6bbf23885e7812d795ed36d66f26e33e,
0x19a64c0b2190e6a0b3f703edb35511e4bb6c5895ccd9bc1675abcb8017d6ba1c1c270ada0daa10e3de6114833c458324c80fc7041c4992b40e09d269f3a686137e4e9095e7edda03256b9b292f4b7f08f219709f99a157681930341c9b26cfb2e4cae9dc5eb15a7cc789b2c5a066f681aa7e727f8b2e7ff177a269be08b4cffc2d52222c847b7cc96e1cdb92be59b5bb08e9a2a3feaaa32e9bf484c2c62586c0bf6f5dcfdeaa9aef37b0f7624fce7937965cff0af2b8985
]
private def ws26 : List ℕ := ws26_0 ++ ws26_1 ++ ws26_2

set_option maxHeartbeats 0 in
private theorem ok22 (i:Fin 117) :
    verify 22 em22 ((keys 22)[i.1]'(Nat.lt_of_lt_of_eq i.2 (by decide +kernel:(keys 22).length=117).symm))
      (ws22[i.1]'(Nat.lt_of_lt_of_eq i.2 (by decide +kernel:ws22.length=117).symm))=true:=by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem ok24 (i:Fin 120) :
    verify 24 em24 ((keys 24)[i.1]'(Nat.lt_of_lt_of_eq i.2 (by decide +kernel:(keys 24).length=120).symm))
      (ws24[i.1]'(Nat.lt_of_lt_of_eq i.2 (by decide +kernel:ws24.length=120).symm))=true:=by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem ok26a (i:Fin 113) :
    verify 26 em26 ((keys 26)[i.1]'(Nat.lt_of_lt_of_eq (Nat.lt_trans i.2 (by decide:113 < 225)) (by decide +kernel:(keys 26).length=225).symm))
      (ws26[i.1]'(Nat.lt_of_lt_of_eq (Nat.lt_trans i.2 (by decide:113 < 225)) (by decide +kernel:ws26.length=225).symm))=true:=by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem ok26b (i:Fin 112) :
    verify 26 em26 ((keys 26)[i.1+113]'(Nat.lt_of_lt_of_eq (by omega:i.1+113 < 225) (by decide +kernel:(keys 26).length=225).symm))
      (ws26[i.1+113]'(Nat.lt_of_lt_of_eq (by omega:i.1+113 < 225) (by decide +kernel:ws26.length=225).symm))=true:=by
  fin_cases i <;> decide +kernel

private theorem ok26 (i:Fin 225) :
    verify 26 em26 ((keys 26)[i.1]'(Nat.lt_of_lt_of_eq i.2 (by decide +kernel:(keys 26).length=225).symm))
      (ws26[i.1]'(Nat.lt_of_lt_of_eq i.2 (by decide +kernel:ws26.length=225).symm))=true:=by
  by_cases h:i.1 < 113
  · exact ok26a ⟨i.1,h⟩
  · have:=ok26b ⟨i.1-113,by omega⟩
    simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h)] using this

end SmallishVerifier
end BHP

theorem OMA.solution:OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1.H2:=by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1.H2]
  rintro n hn h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ ⟨hh,hs⟩ cut
  have member:=hs.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  obtain rfl | rfl | rfl:n=22∨n=24∨n=26:=by omega
  · obtain ⟨v,hv,rfl⟩:=BHP.SmallishVerifier.smallish_key (by decide) ⟨hb,ht,u,v,w,x,y,z⟩ hh hs
    exact BHP.SmallishVerifier.all_realize 22 _ (by decide +kernel) 117 _ (by decide +kernel) (by decide +kernel) BHP.SmallishVerifier.ok22 hv
  · obtain ⟨v,hv,rfl⟩:=BHP.SmallishVerifier.smallish_key (by decide) ⟨hb,ht,u,v,w,x,y,z⟩ hh hs
    exact BHP.SmallishVerifier.all_realize 24 _ (by decide +kernel) 120 _ (by decide +kernel) (by decide +kernel) BHP.SmallishVerifier.ok24 hv
  · obtain ⟨v,hv,rfl⟩:=BHP.SmallishVerifier.smallish_key (by decide) ⟨hb,ht,u,v,w,x,y,z⟩ hh hs
    exact BHP.SmallishVerifier.all_realize 26 _ (by decide +kernel) 225 _ (by decide +kernel) (by decide +kernel) BHP.SmallishVerifier.ok26 hv
