import OMAStatements.S_oeis_a359736

/-!
# OEIS A359736: recurring distance words and the permutation question

Use the two strings of digits built from the sequence and from the distance
of each entry to the nearest square. At any finite stage the distance
string is a prefix of the input string. A spare first digit d can always
be emitted by selecting a fresh integer k²+d. If the two streams agree
exactly at a boundary, a sufficiently large power of 100 plus one works.
Iterating gives an infinite continuation. Consequently the lexicographically
least sequence exists, is injective, and has the advertised digit equality.

We prove that a(0)=0, a(1)=10, and a(n)≤(n+10)²+9 for every n. Moreover
every positive decimal word is the leading block of arbitrarily late
input terms. At each decimal length there is a positive distance d such
that every integer whose distance to the nearest square is d occurs.
This covers infinitely many entire infinite classes unconditionally.

For a fixed d, exhausting its whole class is equivalent to the word for d
starting at arbitrarily late distance-word boundaries while the word is
already visible in the input. If such boundaries occur, any unused member
of the class bounds the greedy choice there; injectivity precludes this
happening infinitely often. Conversely, the class has arbitrarily large
members, and the number of spare input digits tends to infinity. This gives
the zero and positive boundary recurrence obligations H1 and H2 below.

Source: OEIS A359736, by Eric Angelini and M. F. Hasler. Registered Lean
statement by Sudharsan Rajendiran. The earlier #129600 split by josephabickel
separates injectivity from surjectivity. This file gives direct proofs of
injectivity and of the additional coverage and growth theorems above.
-/

namespace SquareDigitStream
open OMA.S_oeis_a359736

/-- Every fixed distance occurs arbitrarily far out; k²+d has nearest square k² for d≤k. -/
theorem square_distance (k d : ℕ) (room : d≤k) : dsq (k^2+d)=d := by
  let S : Set ℕ := {t : ℕ | ∃ j : ℕ, (t : ℤ) = |((k^2+d : ℕ) : ℤ) - (j : ℤ)^2|}
  have attained : d ∈ S := by
    refine ⟨k,?_⟩
    push_cast
    simp
  have lower (t : ℕ) (ht : t∈S) : d≤t := by
    obtain ⟨j,hj⟩ := ht
    push_cast at hj
    by_cases h : j≤k
    · have sq := Nat.pow_le_pow_left h 2
      have bound : (j : ℤ)^2 ≤ (k : ℤ)^2 := by exact_mod_cast sq
      rw [abs_of_nonneg (by omega)] at hj
      omega
    · have h' : k+1≤j := by omega
      have sq := Nat.pow_le_pow_left h' 2
      have bound : ((k : ℤ)+1)^2 ≤ (j : ℤ)^2 := by exact_mod_cast sq
      have neg : (k : ℤ)^2+(d : ℤ)-(j : ℤ)^2 ≤ 0 := by
        have dk : (d : ℤ) ≤ k := by exact_mod_cast room
        nlinarith
      rw [abs_of_nonpos neg] at hj
      have dk : (d : ℤ) ≤ k := by exact_mod_cast room
      exact_mod_cast (show (d : ℤ) ≤ (t : ℤ) by nlinarith)
  change sInf S=d
  exact le_antisymm (Nat.sInf_le attained) (lower _ (Nat.sInf_mem ⟨d,attained⟩))

theorem arbitrarily_far (d N : ℕ) : ∃ m>N, dsq m=d := by
  let k := N+d+1
  refine ⟨k^2+d,?_,square_distance k d (by dsimp [k]; omega)⟩
  dsimp [k]
  nlinarith

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

theorem terms_length (n : ℕ) : (terms n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

theorem terms_agree {i n : ℕ} (inside : i<n) : (terms n).getD i 0=a i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i=n
    · subst i
      rfl
    · have small : i<n := by omega
      rw [terms,List.getD_append _ _ _ _ (by rwa [terms_length]),ih small]

theorem extend_one (l : List ℕ) (good : Extendable l) :
    ∃ m : ℕ, Extendable (l++[m]) := by
  obtain ⟨f,valid,agree⟩ := good
  refine ⟨f l.length,f,valid,?_⟩
  intro i inside
  by_cases small : i<l.length
  · rw [List.getD_append _ _ _ _ small]
    exact agree _ small
  · have eq : i=l.length := by
      simp only [List.length_append,List.length_singleton] at inside
      omega
    subst i
    rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl

theorem canonical_viable (root : Extendable []) (n : ℕ) : Extendable (terms n) := by
  induction n with
  | zero => exact root
  | succ n ih =>
    exact Nat.sInf_mem (extend_one (terms n) ih)

theorem canonical_overlap (root : Extendable []) (n : ℕ) :
    ∃ f : ℕ → ℕ, Valid f ∧ ∀ i<n, f i=a i := by
  obtain ⟨f,hf,agr⟩ := canonical_viable root n
  exact ⟨f,hf,fun i hi => (agr _ (by rwa [terms_length])).trans (terms_agree hi)⟩

theorem canonical_valid (root : Extendable []) : Valid a := by
  constructor
  · intro i j hij
    obtain ⟨f,hf,agree⟩ := canonical_overlap root (max i j+1)
    apply hf.1
    rwa [agree i (by omega),agree j (by omega)]
  · intro N
    obtain ⟨f,hf,agree⟩ := canonical_overlap root N
    have cat_eq (g : ℕ→ℕ) :
        cat (fun i => g (f i)) N = cat (fun i => g (a i)) N := by
      have onList (l : List ℕ) (small : ∀ i∈l, i<N) :
          l.flatMap (fun i => dstr (g (f i))) = l.flatMap (fun i => dstr (g (a i))) := by
        induction l with
        | nil => rfl
        | cons i xs ih =>
          simp only [List.flatMap_cons]
          rw [agree i (small i (by simp)),ih (fun j hj => small j (List.mem_cons_of_mem i hj))]
      exact onList (List.range N) (fun _ hi => List.mem_range.mp hi)
    have left := cat_eq id
    change cat f N = cat a N at left
    have right := cat_eq dsq
    simpa only [left,right] using hf.2 N

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

theorem small_word {d : ℕ} (h : d<10) : dstr d=[d] := by
  by_cases z : d=0
  · simp [z,dstr]
  · simp [dstr,z,Nat.digits_of_lt 10 d z h]

theorem digit_bound {n d : ℕ} (h : d∈dstr n) : d<10 := by
  by_cases z : n=0
  · simp [dstr,z] at h
    omega
  · simp only [dstr,if_neg z,List.mem_reverse] at h
    exact Nat.digits_lt_base (by decide) h

theorem marker (k : ℕ) : ∃ suffix : List ℕ, dstr ((10^(k+1))^2+1)=1::suffix := by
  have one : Nat.digits 10 1 = [1] := by decide
  have h := Nat.digits_append_zeroes_append_digits (b:=10) (n:=1) (m:=1) (k:=2*k+1)
    (by decide) (by decide)
  rw [one] at h
  simp only [List.length_singleton,Nat.mul_one] at h
  have ex : 1+(2*k+1)=(k+1)*2 := by omega
  rw [ex,pow_mul,add_comm 1] at h
  rw [dstr,if_neg (by positivity),←h]
  simp

theorem element_le_sum {n : ℕ} {l : List ℕ} (hn : n∈l) : n≤l.sum := by
  induction l with
  | nil => simp at hn
  | cons a l ih =>
    rcases List.mem_cons.mp hn with rfl|hm
    · simp
    · simp only [List.sum_cons]
      have h:=ih hm
      omega

/-- Every injective, digit-compatible finite path has another digit-compatible
step. If the two streams meet exactly, a large square plus one starts with
the digit one and has distance one. Otherwise pay the first outstanding
digit d by using a fresh number at distance d from a square. -/
theorem compatible_step (l : List ℕ) (nd : l.Nodup)
    (ok : l.flatMap (fun z => dstr (dsq z)) <+: l.flatMap dstr) :
    ∃ m : ℕ, (l++[m]).Nodup ∧
      (l++[m]).flatMap (fun z => dstr (dsq z)) <+: (l++[m]).flatMap dstr := by
  obtain ⟨rest,eq⟩ := ok
  have append (m : ℕ) (fresh : l.sum < m)
      (align : dstr (dsq m) <+: rest++dstr m) : (l++[m]).Nodup ∧
      (l++[m]).flatMap (fun z => dstr (dsq z)) <+: (l++[m]).flatMap dstr := by
    have nonmem : m∉l := fun hm => (Nat.not_le_of_gt fresh) (element_le_sum hm)
    constructor
    · rw [List.nodup_append_comm]
      simpa using And.intro nonmem nd
    · obtain ⟨tail,ht⟩ := align
      refine ⟨tail,?_⟩
      simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [←eq,List.append_assoc,ht,List.append_assoc]
  cases rest with
  | nil =>
    let k := l.sum
    let q := 10^(k+1)
    have qp : 0<q := by dsimp [q]; positivity
    have big : l.sum<q := by
      change k<10^(k+1)
      have := Nat.lt_pow_self (n:=k+1) (by decide : 1<(10:ℕ))
      omega
    obtain ⟨suffix,h⟩ := marker k
    refine ⟨q^2+1,append _ (by nlinarith) ?_⟩
    change dstr (dsq (q^2+1)) <+: dstr (q^2+1)
    rw [square_distance q 1 qp,small_word (by decide),h]
    exact ⟨suffix,rfl⟩
  | cons d ds =>
    have mem : d∈l.flatMap dstr := by rw [←eq]; simp
    obtain ⟨x,_,dx⟩ := List.mem_flatMap.mp mem
    obtain ⟨m,large,dist⟩ := arbitrarily_far d l.sum
    refine ⟨m,append m large ?_⟩
    rw [dist,small_word (digit_bound dx)]
    exact ⟨ds++dstr m,rfl⟩

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

theorem flatten_prefix {l m : List ℕ} (hpref : l <+: m) (g : ℕ→List ℕ) :
    l.flatMap g <+: m.flatMap g := by
  obtain ⟨t,rfl⟩ := hpref
  exact ⟨t.flatMap g,by simp⟩

/-- A finite list of distinct numbers has an infinite continuation whenever
the distance digits form a prefix of its own digits. -/
theorem infinite_extension (l : List ℕ) (nd : l.Nodup)
    (ok : l.flatMap (fun z => dstr (dsq z)) <+: l.flatMap dstr) : Extendable l := by
  classical
  let P (s : List ℕ) := s.Nodup ∧ (s.flatMap (fun z => dstr (dsq z)) <+: s.flatMap dstr)
  have step (s : Subtype P) : ∃ m : ℕ, P (s.val++[m]) := compatible_step s.val s.property.1 s.property.2
  let next (s : Subtype P) : Subtype P := ⟨s.val++[(step s).choose],(step s).choose_spec⟩
  let A (i : ℕ) : Subtype P := next^[i] ⟨l,nd,ok⟩
  have edge (i : ℕ) : (A (i+1)).val=(A i).val++[(step (A i)).choose] := by
    unfold A
    rw [Function.iterate_succ_apply']
  have len (i : ℕ) : (A i).val.length=l.length+i := by
    induction i with
    | zero => simp [A]
    | succ i ih => rw [edge,List.length_append,ih]; simp [Nat.add_assoc]
  have chain {i j : ℕ} (h : i≤j) : (A i).val <+: (A j).val := by
    induction j,h using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ j hj ih =>
      rw [edge]
      exact ih.trans ((A j).val.prefix_append _)
  let f (i : ℕ) := (A (i+1)).val.getD i 0
  have agree {i N : ℕ} (h : i<N) : f i=(A N).val.getD i 0 := by
    obtain ⟨t,eq⟩ := chain h
    rw [←eq,List.getD_append _ _ _ _ (by rw [len]; omega)]
  have first (N : ℕ) : (List.range N).map f=(A N).val.take N := by
    apply List.ext_getElem
    · simp [len]
    · intro i hi hj
      have small : i<N := by simpa using hi
      have valid : i<(A N).val.length := by rw [len]; omega
      simp only [List.getElem_map,List.getElem_range,List.getElem_take]
      exact (agree small).trans (List.getD_eq_getElem _ _ valid)
  have prefixN (N : ℕ) : (List.range N).map f <+: (A N).val := by
    rw [first]; exact List.take_prefix _ _
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i j eq
    let N:=max i j+1
    have si : i<N := by dsimp [N]; omega
    have sj : j<N := by dsimp [N]; omega
    have vi : i<(A N).val.length := by rw [len]; omega
    have vj : j<(A N).val.length := by rw [len]; omega
    rw [agree si,agree sj,List.getD_eq_getElem _ _ vi,List.getD_eq_getElem _ _ vj] at eq
    exact (List.Nodup.getElem_inj_iff (A N).property.1).mp eq
  · intro N
    have left := flatten_prefix (prefixN N) dstr
    have right := (flatten_prefix (prefixN N) (fun z => dstr (dsq z))).trans (A N).property.2
    have comp := List.prefix_or_prefix_of_prefix left right
    simpa only [cat,List.flatMap_map,Function.comp_def] using comp
  · intro i hi
    obtain ⟨t,eq⟩ := chain (Nat.zero_le (i+1))
    change l++t=(A (i+1)).val at eq
    change (A (i+1)).val.getD i 0=l.getD i 0
    rw [←eq,List.getD_append _ _ _ _ hi]

theorem root_viable : Extendable [] := infinite_extension [] (by simp) (by simp)

theorem digit_stream_valid : Valid a := canonical_valid root_viable

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

theorem distance_le (n : ℕ) : dsq n ≤ n := by
  apply Nat.sInf_le
  exact ⟨0,by simp⟩

theorem word_length (n : ℕ) : (dstr n).length=Nat.log 10 n+1 := by
  by_cases h : n=0
  · simp [h,dstr]
  · simp [dstr,h,Nat.length_digits 10 n (by decide) h]

theorem length_mono {x y : ℕ} (h : x ≤ y) : (dstr x).length ≤ (dstr y).length := by
  rw [word_length,word_length]
  exact Nat.add_le_add_right (Nat.log_mono_right h) _

theorem wide_gap (n : ℕ) (large : 400 ≤ n) : (dstr (dsq n)).length < (dstr n).length := by
  let s:=Nat.sqrt n
  have lo : s^2 ≤ n := Nat.sqrt_le' n
  have sqbig : 20 ≤ s := (Nat.le_sqrt).mpr (by omega)
  have hi := Nat.sqrt_le_add n
  have candidate : dsq n ≤ n-s^2 := by
    apply Nat.sInf_le
    refine ⟨s,?_⟩
    have hiZ : (s : ℤ)^2 ≤ (n : ℤ) := by exact_mod_cast lo
    rw [Nat.cast_sub lo,Nat.cast_pow,abs_of_nonneg (by omega)]
  have bound : n ≤ s^2+s+s := by simpa only [s,pow_two] using hi
  have small : dsq n ≤ 2*s := by omega
  have scl := Nat.mul_le_mul_left 10 small
  have scale : 10*dsq n ≤ n := by nlinarith [Nat.mul_le_mul_right s sqbig]
  by_cases z : dsq n=0
  · rw [z]
    have a := length_mono (show 10 ≤ n by omega)
    exact lt_of_lt_of_le (by decide : (dstr 0).length < (dstr 10).length) a
  · have len := length_mono scale
    rw [word_length,word_length, Nat.mul_comm 10, Nat.log_mul_base (by decide : 1<(10:ℕ)) z] at len
    rw [word_length,word_length]
    omega

theorem escapes {f : ℕ→ℕ} (inj : Function.Injective f) (K : ℕ) :
    ∃ N, ∀ n≥N, K ≤ f n := by
  induction K with
  | zero => exact ⟨0,by simp⟩
  | succ K ih =>
    obtain ⟨N,bound⟩ := ih
    by_cases hit : ∃ i, f i=K
    · obtain ⟨i,eq⟩ := hit
      refine ⟨max N (i+1),?_⟩
      intro n hn
      have h:=bound n (by omega)
      by_contra! bad
      have same := inj (show f n=f i by omega)
      omega
    · refine ⟨N,?_⟩
      intro n hn
      have := bound n hn
      by_contra! bad
      exact hit ⟨n,by omega⟩

theorem cat_succ (f : ℕ→ℕ) (n : ℕ) : cat f (n+1)=cat f n++dstr (f n) := by
  simp [cat,List.range_succ]

theorem global_length (f : ℕ→ℕ) (n : ℕ) :
    (cat (fun i => dsq (f i)) n).length ≤ (cat f n).length := by
  induction n with
  | zero => simp [cat]
  | succ n ih =>
    simp only [cat_succ,List.length_append]
    have := length_mono (distance_le (f n))
    omega

/-- On any injective stream the spare input digits grow without bound. -/
theorem growing_lag {f : ℕ→ℕ} (inj : Function.Injective f) (k : ℕ) :
    ∃ N, ∀ n≥N, (cat (fun i => dsq (f i)) n).length+k ≤ (cat f n).length := by
  obtain ⟨B,ready⟩ := escapes inj 400
  have margins (t : ℕ) : (cat (fun i => dsq (f i)) (B+t)).length+t ≤ (cat f (B+t)).length := by
    induction t with
    | zero => simpa using global_length f B
    | succ t ih =>
      rw [show B+(t+1)=(B+t)+1 by omega,cat_succ,cat_succ,List.length_append,List.length_append]
      have := wide_gap (f (B+t)) (ready _ (by omega))
      omega
  refine ⟨B+k,?_⟩
  intro n hn
  have h := margins (n-B)
  rw [show B+(n-B)=n by omega] at h
  omega

theorem terms_map (n : ℕ) : (List.range n).map a=terms n := by
  apply List.ext_getElem
  · simp [terms_length]
  · intro i hi hj
    have small : i < n := by simpa using hi
    simp only [List.getElem_map,List.getElem_range]
    rw [←terms_agree small,List.getD_eq_getElem _ _ hj]

theorem term_word (g : ℕ→ℕ) (n : ℕ) :
    (terms n).flatMap (fun m => dstr (g m)) = cat (fun i => g (a i)) n := by
  rw [←terms_map]
  simp [cat,List.flatMap_map]

theorem terms_nodup (n : ℕ) : (terms n).Nodup := by
  rw [←terms_map]
  exact List.Nodup.map digit_stream_valid.1 List.nodup_range

theorem terms_mem {x n : ℕ} : x∈terms n ↔ ∃ j < n, a j=x := by
  simp [←terms_map,List.mem_map]

theorem local_minimal {n m : ℕ} (eligible : Extendable (terms n++[m])) : a n ≤ m := by
  unfold a
  rw [terms,List.getD_append_right _ _ _ _ (by rw [terms_length]),terms_length,Nat.sub_self]
  exact Nat.sInf_le eligible

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

/-- The output stream is always the shorter of the two comparable prefixes. -/
theorem emitted (n : ℕ) : cat (fun i => dsq (a i)) n <+: cat a n := by
  rcases digit_stream_valid.2 n with rev|direct
  · exact List.prefix_of_prefix_length_le List.prefix_rfl rev (global_length a n)
  · exact direct

/-- A distance word already visible at the next unread digit makes each unused
number with that distance an eligible next term. -/
theorem opportunity {m n : ℕ} (fresh : m∉terms n)
    (look : cat (fun i => dsq (a i)) n++dstr (dsq m) <+: cat a n) : a n ≤ m := by
  apply local_minimal
  apply infinite_extension
  · rw [List.nodup_append_comm]
    simpa using And.intro fresh (terms_nodup n)
  · simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [term_word dsq,←show (terms n).flatMap (fun z => dstr (id z))=(terms n).flatMap dstr by rfl,term_word id]
    exact look.trans ((cat a n).prefix_append _)

/-- A distance word recurs at arbitrarily late digit boundaries exactly when
every number at that distance from a square occurs in the canonical stream. -/
theorem recurring_iff_covered (d : ℕ) :
    (∀ N : ℕ, ∃ n≥N, cat (fun i => dsq (a i)) n++dstr d <+: cat a n) ↔
    (∀ m : ℕ, dsq m=d → ∃ j : ℕ, a j=m) := by
  constructor
  · intro recurrent m dist
    by_contra absent
    obtain ⟨B,late⟩ := escapes digit_stream_valid.1 (m+1)
    obtain ⟨n,nb,look⟩ := recurrent B
    have fresh : m∉terms n := by
      intro h
      obtain ⟨j,_,jm⟩ := terms_mem.mp h
      exact absent ⟨j,jm⟩
    rw [←dist] at look
    have bound := opportunity fresh look
    have := late n nb
    omega
  · intro full N
    obtain ⟨B,lag⟩ := growing_lag digit_stream_valid.1 (dstr d).length
    let start:=max N B
    obtain ⟨m,large,dist⟩ := arbitrarily_far d (terms start).sum
    obtain ⟨j,hit⟩ := full m dist
    have late : start≤j := by
      by_contra! early
      have mem := terms_mem.mpr (show ∃ i<start, a i=m from ⟨j,early,hit⟩)
      have le:=element_le_sum mem
      omega
    have jb : B≤j := (Nat.le_max_right _ _).trans late
    have jn : N≤j := (Nat.le_max_left _ _).trans late
    refine ⟨j,jn,?_⟩
    have h := emitted (j+1)
    rw [cat_succ,cat_succ,hit,dist] at h
    exact (List.isPrefix_append_of_length (by simpa using lag j jb)).mp h

/-- If any one distance occurs arbitrarily late as an actual output, the
greedy sequence exhausts the entire infinite set of numbers with that distance. -/
theorem distance_fiber (d : ℕ) :
    (∀ N : ℕ, ∃ j≥N, dsq (a j)=d) ↔ (∀ m : ℕ, dsq m=d → ∃ j, a j=m) := by
  constructor
  · intro hits
    apply (recurring_iff_covered d).mp
    intro N
    obtain ⟨B,lag⟩ := growing_lag digit_stream_valid.1 (dstr d).length
    obtain ⟨j,late,eq⟩ := hits (max N B)
    refine ⟨j,(Nat.le_max_left _ _).trans late,?_⟩
    have h := emitted (j+1)
    rw [cat_succ,cat_succ,eq] at h
    apply (List.isPrefix_append_of_length _).mp h
    simpa using lag j ((Nat.le_max_right _ _).trans late)
  · intro all N
    obtain ⟨m,large,dist⟩ := arbitrarily_far d (terms N).sum
    obtain ⟨j,hit⟩ := all m dist
    refine ⟨j,?_,by rwa [hit]⟩
    by_contra! early
    have := element_le_sum (terms_mem.mpr (show ∃ i<N, a i=m from ⟨j,early,hit⟩))
    omega

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

theorem word_nonempty (m : ℕ) : dstr m≠[] := by
  have := word_length m
  intro eq
  rw [eq] at this
  simp at this

/-- When at least one input digit is outstanding, the next unread digit is
available to every unused integer at that one-digit distance. -/
theorem seen_digit (n : ℕ) (lag : (cat (fun i => dsq (a i)) n).length+1 ≤ (cat a n).length) :
    ∃ d : ℕ, d < 10 ∧ cat (fun i => dsq (a i)) n++[d] <+: cat a n := by
  obtain ⟨d,t,head⟩ : ∃ d t, dstr (dsq (a n))=d::t := by
    cases h : dstr (dsq (a n)) with
    | nil => exact (word_nonempty _ h).elim
    | cons d t => exact ⟨d,t,rfl⟩
  have inside : d∈dstr (dsq (a n)) := by simp [head]
  refine ⟨d,digit_bound inside,?_⟩
  have h := emitted (n+1)
  rw [cat_succ,cat_succ,head] at h
  have trunc : cat (fun i => dsq (a i)) n++[d] <+: cat (fun i => dsq (a i)) n++(d::t) :=
    ⟨t,by simp⟩
  exact (List.isPrefix_append_of_length (by simpa using lag)).mp (trunc.trans h)

/-- Some entire nearest-square-distance class among 0,...,9 is exhausted. -/
theorem covered_digit : ∃ d : ℕ, d < 10 ∧ ∀ m, dsq m=d → ∃ j, a j=m := by
  classical
  by_contra! excluded
  have excluded' (d : Fin 10) : ∃ m : ℕ, dsq m=d.val ∧ ∀ j : ℕ, a j≠m :=
    excluded d d.isLt
  choose absent dist never using excluded'
  let bound := ∑ d : Fin 10, absent d
  obtain ⟨B,large⟩ := escapes digit_stream_valid.1 (bound+1)
  obtain ⟨T,lag⟩ := growing_lag digit_stream_valid.1 1
  let n:=max B T
  obtain ⟨d,dl,look⟩ := seen_digit n (lag _ (Nat.le_max_right _ _))
  let e : Fin 10 := ⟨d,dl⟩
  have lower := large n (Nat.le_max_left _ _)
  have upper : a n ≤ absent e := by
    apply opportunity
    · intro mem
      obtain ⟨i,_,eq⟩ := terms_mem.mp mem
      exact never e i eq
    · rw [dist e,small_word e.isLt]
      exact look
  have le : absent e ≤ bound := Finset.single_le_sum (fun i _ => Nat.zero_le (absent i)) (Finset.mem_univ e)
  omega

theorem spare_square (l : List ℕ) (d : ℕ) :
    ∃ i : ℕ, i ≤ l.length ∧ (i+10)^2+d∉l := by
  classical
  by_contra! contrary
  let g (i : ℕ) := (i+10)^2+d
  have injective : Function.Injective g := by
    intro i j eq
    change (i+10)^2+d=(j+10)^2+d at eq
    rcases lt_trichotomy i j with lt|same|gt
    · nlinarith [Nat.mul_self_lt_mul_self (show i+10 < j+10 by omega)]
    · exact same
    · nlinarith [Nat.mul_self_lt_mul_self (show j+10 < i+10 by omega)]
  have sub : (Finset.range (l.length+1)).image g ⊆ l.toFinset := by
    intro y mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
    exact List.mem_toFinset.mpr (contrary i (by have := Finset.mem_range.mp hi; omega))
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ injective,Finset.card_range] at card
  have := List.toFinset_card_le l
  omega

/-- After the first spare digit appears, the greedy choices have quadratic growth. -/
theorem growth_at {n : ℕ} (lag : (cat (fun i => dsq (a i)) n).length+1 ≤ (cat a n).length) :
    a n ≤ (n+10)^2+9 := by
  obtain ⟨d,dl,look⟩ := seen_digit n lag
  obtain ⟨i,il,fresh⟩ := spare_square (terms n) d
  rw [terms_length] at il
  have upper : a n ≤ (i+10)^2+d := by
    apply opportunity fresh
    rw [square_distance _ _ (by omega),small_word dl]
    exact look
  have sq := Nat.pow_le_pow_left (show i+10 ≤ n+10 by omega) 2
  omega

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

theorem zero_distance : dsq 0=0 := Nat.eq_zero_of_le_zero (distance_le 0)

theorem ten_distance : dsq 10=1 := square_distance 3 1 (by decide)

theorem first_zero : a 0=0 := by
  apply Nat.eq_zero_of_le_zero
  apply local_minimal
  apply infinite_extension
  · change [0].Nodup
    simp
  · simp [terms,zero_distance]

theorem distance_lt {m : ℕ} (pos : 0 < m) : dsq m < m := by
  have u : dsq m ≤ m-1 := by
    apply Nat.sInf_le
    refine ⟨1,?_⟩
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    simp [abs_of_nonneg (show 0 ≤ (m : ℤ)-1 by omega)]
  omega

theorem second_ten : a 1=10 := by
  have terms1 : terms 1=[0] := by rw [←terms_map]; simp [first_zero,List.range_succ]
  have upper : a 1 ≤ 10 := by
    apply local_minimal
    rw [terms1]
    apply infinite_extension
    · decide
    · simp only [List.cons_append,List.nil_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,zero_distance,ten_distance]
      change [0,1] <+: [0,1,0]
      exact ⟨[0],rfl⟩
  have positive : 0 < a 1 := by
    by_contra! hz
    have same : a 1=a 0 := by rw [first_zero]; omega
    have := digit_stream_valid.1 same
    omega
  by_contra diff
  have small : a 1 < 10 := by omega
  have ds := distance_lt positive
  have h := emitted (1+1)
  rw [cat_succ,cat_succ,show (1:ℕ)=0+1 by decide,cat_succ,cat_succ] at h
  simp only [cat,List.range_zero,List.flatMap_nil,List.nil_append,first_zero,zero_distance,
    small_word (by decide : (0:ℕ) < 10),small_word small,small_word (ds.trans small)] at h
  obtain ⟨t,ht⟩ := h
  simp at ht
  omega

theorem spare_after_two (n : ℕ) (hn : 2 ≤ n) :
    (cat (fun i => dsq (a i)) n).length+1 ≤ (cat a n).length := by
  induction n,hn using Nat.le_induction with
  | base =>
    change (cat (fun i => dsq (a i)) ((0+1)+1)).length+1 ≤ (cat a ((0+1)+1)).length
    simp only [cat_succ,first_zero,second_ten,zero_distance,ten_distance]
    decide
  | succ n hn ih =>
    simp only [cat_succ,List.length_append]
    have := length_mono (distance_le (a n))
    omega

theorem quadratic_growth (n : ℕ) : a n ≤ (n+10)^2+9 := by
  by_cases hn : 2 ≤ n
  · exact growth_at (spare_after_two n hn)
  · interval_cases n <;> simp [first_zero,second_ten]

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

theorem positive_head {m h : ℕ} {t : List ℕ} (pos : 0 < m) (head : dstr m=h::t) : 0 < h := by
  have nz : m≠0 := by omega
  have rev := congrArg List.reverse head
  simp [dstr,nz] at rev
  have nonzero := Nat.getLast_digit_ne_zero 10 nz
  have dig : (Nat.digits 10 m).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr nz)=h := by
    simp [rev]
  omega

theorem positive_word_sum {m : ℕ} (pos : 0 < m) : 0 < (dstr m).sum := by
  cases eq : dstr m with
  | nil => exact (word_nonempty _ eq).elim
  | cons h t =>
    have := positive_head pos eq
    simp only [List.sum_cons]
    omega

theorem word_count (f : ℕ→ℕ) (n : ℕ) : n ≤ (cat f n).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cat_succ,List.length_append,word_length]
    omega

theorem cat_prefix (f : ℕ→ℕ) {n m : ℕ} (h : n ≤ m) : cat f n <+: cat f m := by
  induction m,h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m hm ih => rw [cat_succ]; exact ih.trans ((cat f m).prefix_append _)

/-- Each value-side prefix can be read in a sufficiently long distance-side prefix. -/
theorem read_input (n : ℕ) : cat a n <+: cat (fun i => dsq (a i)) ((cat a n).length+n) := by
  let m := (cat a n).length+n
  have h : n ≤ m := by dsimp [m]; omega
  have len := word_count (fun i => dsq (a i)) m
  exact List.prefix_of_prefix_length_le (cat_prefix a h) (emitted m) (by dsimp [m] at *; omega)

/-- Positive distance words occur arbitrarily late. Otherwise the digit sum of
the output stream would become constant while the input sum grows indefinitely. -/
theorem positive_emissions (N : ℕ) : ∃ n≥N, 0 < dsq (a n) := by
  by_contra! stopped
  have flat (t : ℕ) : (cat (fun i => dsq (a i)) (N+t)).sum=(cat (fun i => dsq (a i)) N).sum := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show N+(t+1)=(N+t)+1 by omega,cat_succ,List.sum_append,ih]
      have z : dsq (a (N+t))=0 := by have := stopped (N+t) (by omega); omega
      rw [z,small_word (by decide : (0:ℕ) < 10)]
      simp
  have bound (n : ℕ) : n ≤ (cat a (n+1)).sum := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [cat_succ,List.sum_append]
      have pos : 0 < a (n+1) := by
        by_contra! z
        have eq : a (n+1)=a 0 := by rw [first_zero]; omega
        have := digit_stream_valid.1 eq
        omega
      have := positive_word_sum pos
      omega
  let n := N+(cat (fun i => dsq (a i)) N).sum+1
  obtain ⟨t,eq⟩ := read_input (n+1)
  have sums := congrArg List.sum eq
  rw [List.sum_append] at sums
  let m := (cat a (n+1)).length+(n+1)
  have mn : N ≤ m := by dsimp [m,n]; omega
  have once := flat (m-N)
  rw [show N+(m-N)=m by omega] at once
  change (cat a (n+1)).sum+t.sum=(cat (fun i => dsq (a i)) m).sum at sums
  have := bound n
  have big : (cat (fun i => dsq (a i)) N).sum < n := by dsimp [n]; omega
  omega

/-- A finite decimal word with nonzero leading digit spells a natural number. -/
theorem read_word {h : ℕ} {t : List ℕ} (pos : 0 < h) (digits : ∀ d∈h::t,d < 10) :
    ∃ m, dstr m=h::t := by
  let L := (h::t).reverse
  have ne : L≠[] := by simp [L]
  have last (nz : L≠[]) : L.getLast nz≠0 := by simpa [L] using (Nat.ne_of_gt pos)
  have decode := Nat.digits_ofDigits 10 (by decide) L (fun d hd => digits d (by simpa only [L,List.mem_reverse] using hd)) last
  have nz : Nat.ofDigits 10 L≠0 := by
    intro z
    rw [z,Nat.digits_zero] at decode
    exact ne decode.symm
  refine ⟨Nat.ofDigits 10 L,?_⟩
  rw [dstr,if_neg nz,decode]
  exact List.reverse_reverse _

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

/-- At arbitrarily late boundaries the next k+1 visible digits form a positive
decimal number of that length. -/
theorem visible_words (k N : ℕ) : ∃ n≥N, ∃ d : ℕ, 0 < d ∧ (dstr d).length=k+1 ∧
    cat (fun i => dsq (a i)) n++dstr d <+: cat a n := by
  obtain ⟨B,lag⟩ := growing_lag digit_stream_valid.1 (k+1)
  obtain ⟨n,nb,pos⟩ := positive_emissions (max B N)
  have free := lag n ((Nat.le_max_left _ _).trans nb)
  obtain ⟨h,t,hd⟩ : ∃ h t, dstr (dsq (a n))=h::t := by
    cases eq : dstr (dsq (a n)) with
    | nil => exact (word_nonempty _ eq).elim
    | cons h t => exact ⟨h,t,rfl⟩
  have hp := positive_head pos hd
  have step := emitted (n+1)
  rw [cat_succ,cat_succ,hd] at step
  have first : cat (fun i => dsq (a i)) n++[h] <+: cat (fun i => dsq (a i)) n++(h::t) :=
    ⟨t,by simp⟩
  have inside : cat (fun i => dsq (a i)) n++[h] <+: cat a n :=
    (List.isPrefix_append_of_length (by simp; omega)).mp (first.trans step)
  obtain ⟨u,shape⟩ := inside
  have total := congrArg List.length shape
  simp only [List.length_append,List.length_singleton] at total
  have long : k ≤ u.length := by omega
  have segment : cat (fun i => dsq (a i)) n++(h::u.take k) <+: cat a n := by
    refine ⟨u.drop k,?_⟩
    rw [←shape,List.append_assoc,List.append_assoc]
    simp
  have digits (z : ℕ) (hz : z∈h::u.take k) : z < 10 := by
    obtain ⟨rest,eq⟩ := segment
    have mem : z∈cat a n := by
      rw [←eq]
      exact List.mem_append_left rest (List.mem_append_right _ hz)
    obtain ⟨i,_,inWord⟩ := List.mem_flatMap.mp mem
    exact digit_bound inWord
  obtain ⟨d,dd⟩ := read_word hp digits
  have dp : 0 < d := by
    by_contra! nonpos
    obtain dz : d=0 := by omega
    rw [dz,small_word (by decide : (0:ℕ) < 10)] at dd
    have heq:=List.cons.inj dd
    omega
  refine ⟨n,(Nat.le_max_right _ _).trans nb,d,dp,?_,?_⟩
  · rw [dd,List.length_cons,List.length_take,min_eq_left long]
  · rwa [dd]

/-- Some positive distance of each prescribed decimal length is completely
exhausted by the canonical sequence. Thus infinitely many entire infinite
distance classes occur, even without assuming the permutation conjecture. -/
theorem full_fiber_every_length (k : ℕ) : ∃ d : ℕ, 0 < d ∧ (dstr d).length=k+1 ∧
    ∀ m : ℕ, dsq m=d → ∃ j, a j=m := by
  classical
  by_contra! excluded
  let C := {d : Fin (10^(k+1)) // 0 < d.val ∧ (dstr d.val).length=k+1}
  have absent (c : C) : ∃ m : ℕ, dsq m=c.val.val ∧ ∀ j, a j≠m :=
    excluded _ c.property.1 c.property.2
  choose skip dist never using absent
  let S := ∑ c : C, skip c
  obtain ⟨B,large⟩ := escapes digit_stream_valid.1 (S+1)
  obtain ⟨n,nb,d,dp,len,look⟩ := visible_words k B
  have cap := Nat.lt_pow_succ_log_self (by decide : 1 < (10:ℕ)) d
  rw [word_length] at len
  let c : C := ⟨⟨d,by simpa only [Nat.succ_eq_add_one,len] using cap⟩,dp,by rwa [word_length]⟩
  have u : a n ≤ skip c := by
    apply opportunity
    · intro mem
      obtain ⟨j,_,eq⟩ := terms_mem.mp mem
      exact never c j eq
    · rw [dist c]
      exact look
  have bound : skip c ≤ S := Finset.single_le_sum (fun i _ => Nat.zero_le (skip i)) (Finset.mem_univ c)
  have := large n nb
  omega

end SquareDigitStream

namespace SquareDigitStream
open OMA.S_oeis_a359736

/-- Every distance class has arbitrarily large representatives in each
positive leading decimal block. The gap between successive large squares
is smaller than the width of a sufficiently long decimal field. -/
theorem square_prefix (w d N : ℕ) (wp : 0 < w) :
    ∃ m k : ℕ, N < m ∧ dsq m=d ∧ m/10^k=w := by
  let e := N+2*w+d+3
  let q := 10^e
  let s := Nat.sqrt (w*q^2)
  have large : e < q := Nat.lt_pow_self (by decide)
  have qp : 0 < q := by omega
  have lo : s^2 ≤ w*q^2 := Nat.sqrt_le' _
  have hi : w*q^2 < (s+1)^2 := Nat.lt_succ_sqrt' _
  have qs : q ≤ s := (Nat.le_sqrt).mpr (by nlinarith [Nat.le_mul_of_pos_left (q^2) wp])
  have sqbound : s ≤ w*q := by
    by_contra! bad
    have gt := Nat.pow_lt_pow_left bad (by decide : 2≠0)
    nlinarith [Nat.mul_le_mul_right (q^2) (Nat.le_mul_self w)]
  have de : 2*w+d+3 ≤ e := by dsimp [e]; omega
  have dsmall : d ≤ s+1 := by omega
  have medium : (2*w+d+3)*q ≤ q^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right q (show 2*w+d+3 ≤ q by omega)
  have dq : d ≤ d*q := Nat.le_mul_of_pos_right _ qp
  have cap : (s+1)^2+d < (w+1)*q^2 := by nlinarith
  have factor : 10^(e*2)=q^2 := pow_mul _ _ _
  refine ⟨(s+1)^2+d,e*2,?_,square_distance _ _ dsmall,?_⟩
  · have ne : N ≤ e := by dsimp [e]; omega
    nlinarith
  · rw [factor]
    exact Nat.div_eq_of_lt_le (by omega) cap

theorem quotient_prefix {m w k : ℕ} (wp : 0 < w) (quot : m/10^k=w) : dstr w <+: dstr m := by
  let r := m%10^k
  let L := (Nat.digits 10 r).length
  have rp : r < 10^k := Nat.mod_lt _ (by positivity)
  have len : L ≤ k := (Nat.digits_length_le_iff (by decide) r).mpr rp
  have join := Nat.digits_append_zeroes_append_digits (b:=10) (n:=r) (m:=w) (k:=k-L) (by decide) wp
  change Nat.digits 10 r++List.replicate (k-L) 0++Nat.digits 10 w=Nat.digits 10 (r+10^(L+(k-L))*w) at join
  rw [show L+(k-L)=k by omega,←quot,show r+10^k*(m/10^k)=m from Nat.mod_add_div _ _] at join
  have mp : m≠0 := by intro z; subst m; simp at quot; omega
  simp only [dstr,if_neg (Nat.ne_of_gt wp),if_neg mp]
  rw [←join,List.reverse_append,quot]
  exact List.prefix_append _ _

/-- Every positive decimal word occurs at the beginning of arbitrarily late
input terms. This establishes unrestricted occurrence in their common digit
stream, while the conjecture asks for occurrence at distance-word boundaries. -/
theorem all_input_prefixes (w N : ℕ) (wp : 0 < w) :
    ∃ n≥N, dstr w <+: dstr (a n) := by
  obtain ⟨d,_,full⟩ := covered_digit
  obtain ⟨m,k,large,dist,quot⟩ := square_prefix w d (terms N).sum wp
  obtain ⟨n,hit⟩ := full m dist
  refine ⟨n,?_,by rw [hit]; exact quotient_prefix wp quot⟩
  by_contra! small
  have inside : m∈terms N := terms_mem.mpr ⟨n,small,hit⟩
  have := element_le_sum inside
  omega

end SquareDigitStream

namespace OMA.R_oeis_a359736_R2
open OMA.S_oeis_a359736 SquareDigitStream

/-- A zero is the next unread digit at arbitrarily late boundaries. -/
def H1 : Prop := ∀ N : ℕ, ∃ n≥N,
  cat (fun i => dsq (a i)) n ++ [0] <+: cat a n

/-- Each positive decimal word starts at arbitrarily late distance-word boundaries,
with its entire length already present among the input digits. -/
def H2 : Prop := ∀ d : ℕ, 0 < d → ∀ N : ℕ, ∃ n≥N,
  cat (fun i => dsq (a i)) n ++ dstr d <+: cat a n

theorem necessary (full : type_of% @OMA.S_oeis_a359736.main) : H1 ∧ H2 := by
  have all (d : ℕ) := (recurring_iff_covered d).mpr (fun m _ => full.2 m)
  exact ⟨by simpa only [H1,small_word (by decide : (0:ℕ)<10)] using all 0,fun d _ => all d⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359736.main := by
  intro zero positive
  refine ⟨digit_stream_valid.1,?_⟩
  intro m
  apply (recurring_iff_covered (dsq m)).mp _ m rfl
  by_cases eq : dsq m=0
  · rw [eq,small_word (by decide : (0:ℕ)<10)]
    exact zero
  · exact positive (dsq m) (Nat.pos_of_ne_zero eq)

end OMA.R_oeis_a359736_R2
