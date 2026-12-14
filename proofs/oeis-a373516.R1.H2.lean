import OMAReductions.R_oeis_a373516_R1
/- Conjecture: Bryle Morga, OEIS A373516. Statement: MasonEAX1337, PR 59455.
   Proof developed by Hermes (gpt-6.2-astra). -/
namespace A373516Check
abbrev kids : ℕ ≃ Finset ℕ := Finset.equivBitIndices
lemma kid_lt {x i : ℕ} (h : i ∈ kids x) : i < x := by
  have hi : i ∈ x.bitIndices := by simpa [kids, Finset.equivBitIndices] using h
  exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.two_pow_le_of_mem_bitIndices hi)
noncomputable def decode (x : ℕ) : ZFSet.{0} := ZFSet.range fun i : kids x => decode i.val
termination_by x
decreasing_by exact kid_lt i.property
lemma mem_decode {x : ℕ} {s : ZFSet.{0}} : s ∈ decode x ↔ ∃ i ∈ kids x, decode i = s := by
  rw [decode, ZFSet.mem_range]; simp
lemma decode_inj : Function.Injective decode := by
  intro x; induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y eq
    apply kids.injective; ext i; constructor
    · intro hi
      have hmem : decode i ∈ decode x := mem_decode.mpr ⟨i,hi,rfl⟩
      rw [eq] at hmem
      obtain ⟨j,hj,e⟩ := mem_decode.mp hmem
      rwa [ih i (kid_lt hi) e.symm]
    · intro hi
      have hmem : decode i ∈ decode y := mem_decode.mpr ⟨i,hi,rfl⟩
      rw [← eq] at hmem
      obtain ⟨j,hj,e⟩ := mem_decode.mp hmem
      rwa [← ih j (kid_lt hj) e]
def wt (x : ℕ) : ℕ := if x = 0 then 3 else 2 + ∑ i ∈ (kids x).attach, wt i.val
termination_by x
decreasing_by exact kid_lt i.property

open OMA.S_oeis_a373516
def encode : Contents → ℕ
  | .empty => kids.symm ∅
  | .cons e r => kids.symm (insert (encode e) (kids (encode r)))
lemma decode_encode (c : Contents) : decode (encode c) = value c := by
  induction c with
  | empty =>
    apply ZFSet.ext; intro z
    simp [mem_decode,encode,value]
  | cons e r he hr =>
    apply ZFSet.ext; intro z
    rw [value,ZFSet.mem_insert_iff,← he,← hr,mem_decode,mem_decode]
    simp only [encode, Equiv.apply_symm_apply, Finset.mem_insert] 
    constructor
    · rintro ⟨i,hi,hz⟩
      rcases hi with rfl | hi
      · exact Or.inl hz.symm
      · exact Or.inr ⟨_,hi,hz⟩
    · rintro (h|⟨i,hi,hz⟩)
      · exact ⟨_,Or.inl rfl,h.symm⟩
      · exact ⟨_,Or.inr hi,hz⟩
lemma count_codes (n : ℕ) : a n = {i : ℕ | ∃ c, contentsLength c + 2 = n ∧ encode c = i}.ncard := by
  let A := {i : ℕ | ∃ c, contentsLength c + 2 = n ∧ encode c = i}
  have h : {s : ZFSet.{0} | ∃ c, contentsLength c + 2 = n ∧ value c = s} = decode '' A := by
    ext s; constructor
    · rintro ⟨c,hc,rfl⟩; exact ⟨_,⟨c,hc,rfl⟩,decode_encode c⟩
    · rintro ⟨_,⟨c,hc,rfl⟩,rfl⟩; exact ⟨c,hc,(decode_encode c).symm⟩
  exact (congrArg Set.ncard h).trans (Set.ncard_image_of_injective _ decode_inj)
end A373516Check

namespace A373516Check
open OMA.S_oeis_a373516
@[simp] lemma kids_zero : kids 0 = ∅ := by decide
@[simp] lemma code_nil : encode .empty = 0 := kids.injective (by simp [encode])
@[simp] lemma kids_cons (e r : Contents) : kids (encode (.cons e r)) = insert (encode e) (kids (encode r)) := by simp [encode]
@[simp] lemma code_cons_ne (e r : Contents) : encode (.cons e r) ≠ 0 := by
  intro h; have H := congrArg kids h; rw [kids_cons,kids_zero] at H; exact Finset.insert_ne_empty _ _ H
lemma wt_eq (x : ℕ) : wt x = if x = 0 then 3 else 2 + ∑ i ∈ kids x, wt i := by
  rw [wt]; simp [Finset.sum_attach]
lemma wt_cons_none (e : Contents) : wt (encode (.cons e .empty)) = 2 + wt (encode e) := by
  rw [wt_eq,if_neg (code_cons_ne _ _),kids_cons,code_nil,kids_zero]; simp
lemma wt_cons_some (e f s : Contents) : wt (encode (.cons e (.cons f s))) =
    wt (encode (.cons f s)) + if encode e ∈ kids (encode (.cons f s)) then 0 else wt (encode e) := by
  let r := Contents.cons f s
  change wt (encode (.cons e r)) = wt (encode r) + _
  rw [wt_eq,wt_eq (encode r),if_neg (code_cons_ne e r),if_neg (code_cons_ne f s),kids_cons]
  by_cases h : encode e ∈ kids (encode r)
  · rw [Finset.insert_eq_of_mem h,if_pos h]; omega
  · rw [Finset.sum_insert h,if_neg h]; omega

def duplicates : Contents → List ℕ
  | .empty => []
  | .cons e r => (if encode e ∈ kids (encode r) then [encode e] else []) ++ duplicates e ++ duplicates r
lemma exact_excess (c : Contents) : contentsLength c + 3 = wt (encode c) + ((duplicates c).map wt).sum := by
  induction c with
  | empty => rw [code_nil,wt_eq]; rfl
  | cons e r he hr =>
    rw [duplicates,List.map_append,List.map_append,List.sum_append,List.sum_append]
    cases r with
    | empty => rw [wt_cons_none]; simp [contentsLength,duplicates] at *; omega
    | cons f s =>
      rw [wt_cons_some]
      change 2 + contentsLength e + contentsLength (.cons f s) + 1 + 3 = _
      by_cases h : encode e ∈ kids (encode (.cons f s)) <;> simp only [h, if_true,if_false,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> omega
end A373516Check

namespace A373516Check
open OMA.S_oeis_a373516
inductive Below (i : ℕ) : ℕ → Prop
  | direct {x} : i ∈ kids x → Below i x
  | via {j x} : j ∈ kids x → Below i j → Below i x
lemma Below.monoKids {i x y} (h : Below i x) (hs : kids x ⊆ kids y) : Below i y := by
  cases h with
  | direct h => exact .direct (hs h)
  | via h hi => exact .via (hs h) hi
lemma duplicate_below {i : ℕ} (c : Contents) (h : i ∈ duplicates c) : Below i (encode c) := by
  induction c with
  | empty => simp [duplicates] at h
  | cons e r he hr =>
    have hm : encode e ∈ kids (encode (.cons e r)) := by rw [kids_cons]; exact Finset.mem_insert_self _ _
    have hs : kids (encode r) ⊆ kids (encode (.cons e r)) := by rw [kids_cons]; exact Finset.subset_insert _ _
    simp only [duplicates,List.mem_append] at h
    rcases h with (h|h)|h
    · split at h
      · simp only [List.mem_singleton] at h; exact h ▸ Below.direct hm
      · simp at h
    · exact .via hm (he h)
    · exact (hr h).monoKids hs
lemma canonical_exists (x : ℕ) : ∃ c : Contents, encode c = x ∧ duplicates c = [] := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    suffices H : ∀ s : Finset ℕ, s ⊆ kids x → ∃ c : Contents, kids (encode c) = s ∧ duplicates c = [] by
      obtain ⟨c,hc,hd⟩ := H _ (by rfl); exact ⟨c,kids.injective hc,hd⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨.empty,by rw [code_nil,kids_zero],rfl⟩
    | @insert i s hi hs =>
      intro sub
      obtain ⟨e,he,de⟩ := ih i (kid_lt (sub (Finset.mem_insert_self _ _)))
      obtain ⟨r,hr,dr⟩ := hs ((Finset.subset_insert _ _).trans sub)
      exact ⟨.cons e r,by rw [kids_cons,he,hr],by simp only [duplicates,he,hr,hi,if_false,de,dr,List.append_nil]⟩
lemma minimum_exists (x : ℕ) : ∃ c, encode c = x ∧ contentsLength c + 3 = wt x := by
  obtain ⟨c,h,d⟩ := canonical_exists x
  exact ⟨c,h,by simpa [d,h] using exact_excess c⟩
end A373516Check

namespace A373516Check
open OMA.S_oeis_a373516
def separator : Contents → ℕ
  | .empty => 0
  | .cons _ _ => 1
lemma sep_eq {r s : Contents} (h : encode r = encode s) :
    separator r = separator s := by
  cases r <;> cases s <;> try rfl
  · exact False.elim (code_cons_ne _ _ (h.symm.trans code_nil))
  · exact False.elim (code_cons_ne _ _ (h.trans code_nil))
lemma pad_once (c : Contents) (i : ℕ) (hi : Below i (encode c)) :
    ∃ d, encode d = encode c ∧ contentsLength d = contentsLength c + wt i := by
  induction c with
  | empty => cases hi <;> simp_all only [code_nil,kids_zero,Finset.notMem_empty]
  | cons e r he hr =>
    cases hi with
    | direct h =>
      obtain ⟨b,hb,lb⟩ := minimum_exists i
      refine ⟨.cons b (.cons e r),kids.injective ?_,?_⟩
      · rw [kids_cons,hb,Finset.insert_eq_of_mem h]
      · change 2 + contentsLength b + contentsLength (.cons e r) + 1 = _; omega
    | @via j _ hj hij =>
      rw [kids_cons,Finset.mem_insert] at hj
      rcases hj with rfl|hj
      · obtain ⟨d,hd,ld⟩ := he hij
        exact ⟨.cons d r,by simp only [encode,hd],by simp only [contentsLength,ld]; omega⟩
      · obtain ⟨d,hd,ld⟩ := hr (.via hj hij)
        exact ⟨.cons e d,by simp only [encode,hd],by change 2 + contentsLength e + contentsLength d + separator d = 2 + contentsLength e + contentsLength r + separator r + wt i; rw [ld,sep_eq hd]; omega⟩
lemma pad_list (x : ℕ) (L : List ℕ) (h : ∀ i ∈ L, Below i x) :
    ∃ c, encode c = x ∧ contentsLength c + 3 = wt x + (L.map wt).sum := by
  induction L with
  | nil => simpa using minimum_exists x
  | cons i L ih =>
    obtain ⟨c,hc,lc⟩ := ih fun j hj => h _ (List.mem_cons_of_mem _ hj)
    obtain ⟨d,hd,ld⟩ := pad_once c i (hc ▸ h i List.mem_cons_self)
    exact ⟨d,hd.trans hc,by simp only [ld,List.map_cons,List.sum_cons]; omega⟩
lemma attainable_iff (x n : ℕ) : (∃ c, encode c = x ∧ contentsLength c + 3 = n) ↔
    ∃ L : List ℕ, (∀ i ∈ L, Below i x) ∧ wt x + (L.map wt).sum = n := by
  constructor
  · rintro ⟨c,rfl,h⟩; exact ⟨duplicates c,fun _ hi => duplicate_below c hi,(exact_excess c).symm.trans h⟩
  · rintro ⟨L,h,rfl⟩; exact pad_list x L h
end A373516Check

namespace A373516Check
lemma wt_kid_lt {x i : ℕ} (hi : i ∈ kids x) : wt i < wt x := by
  have hx : x ≠ 0 := by rintro rfl; rw [kids_zero] at hi; exact Finset.notMem_empty i hi
  have H := Finset.single_le_sum (s := kids x) (f := wt) (fun _ _ => Nat.zero_le _) hi
  rw [wt_eq x,if_neg hx]; omega
lemma finite_lt_wt (n : ℕ) : {x | wt x < n}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    classical
    let T := ih.toFinset.powerset.image kids.symm
    apply T.finite_toSet.subset
    intro x hx
    refine Finset.mem_image.mpr ⟨kids x,Finset.mem_powerset.mpr ?_,kids.symm_apply_apply x⟩
    intro i hi; apply ih.mem_toFinset.mpr
    change wt i < n; change wt x < n+1 at hx; have := wt_kid_lt hi; omega
noncomputable def pool (n : ℕ) : Finset ℕ := (finite_lt_wt n).toFinset
@[simp] lemma mem_pool {i n} : i ∈ pool n ↔ wt i < n := Set.Finite.mem_toFinset _
lemma finite_attainable (n : ℕ) : {i : ℕ | ∃ c, OMA.S_oeis_a373516.contentsLength c + 2 = n ∧ encode c = i}.Finite := by
  apply (finite_lt_wt (n+2)).subset
  rintro _ ⟨c,hn,rfl⟩; change wt (encode c) < n+2; have := exact_excess c; omega
end A373516Check

namespace A373516Check
section
variable {α : Type*} [DecidableEq α]
def packFin (w : α → ℕ) (B : ℕ) (s : Finset α) := ∏ i ∈ s, (1 + B^(w i))
lemma packFin_eq (w : α → ℕ) (B : ℕ) (s : Finset α) :
    packFin w B s = ∑ t ∈ s.powerset, B^(∑ i ∈ t, w i) := by
  simp only [packFin,Finset.prod_one_add,Finset.prod_pow_eq_pow_sum]
lemma digit_count (w : α → ℕ) (B : ℕ) (s : Finset α) (hB : s.card < B) (v : ℕ) :
    (∑ i ∈ s, B^(w i)) / B^v % B = (s.filter fun i => w i = v).card := by
  have pos : 0 < B := by omega
  let L := s.filter fun i => w i < v
  let M := s.filter fun i => w i = v
  let U := s.filter fun i => v < w i
  have splitSum : (∑ i ∈ s, B^w i) = (∑ i ∈ L, B^w i) + M.card * B^v + ∑ i ∈ U, B^w i := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => w i < v)]
    rw [← Finset.sum_filter_add_sum_filter_not (s.filter fun i => ¬ w i < v) (fun i => w i = v)]
    have e1 : ((s.filter fun i => ¬ w i < v).filter fun i => w i = v) = M := by ext; simp [M]; omega
    have e2 : ((s.filter fun i => ¬ w i < v).filter fun i => ¬ w i = v) = U := by ext i; simp only [U,Finset.mem_filter]; grind
    rw [e1,e2,add_assoc]; congr 2
    calc
      _ = ∑ _i ∈ M, B^v := Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by simp
  have low : (∑ i ∈ L, B^w i) < B^v := by
    cases v with
    | zero => simp [L]
    | succ v =>
      calc
        _ ≤ ∑ _i ∈ L, B^v := Finset.sum_le_sum fun i hi => Nat.pow_le_pow_right pos (by have := (Finset.mem_filter.mp hi).2; omega)
        _ = L.card * B^v := by simp
        _ < B^(v+1) := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (Finset.card_filter_le _ _) hB) (pow_pos pos _)
  have high : B^(v+1) ∣ ∑ i ∈ U, B^w i := by
    apply Finset.dvd_sum; intro i hi; exact pow_dvd_pow B (Finset.mem_filter.mp hi).2
  obtain ⟨t,ht⟩ := high
  rw [splitSum,ht,pow_succ, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos pos _),Nat.add_mul_div_right _ _ (pow_pos pos _),Nat.div_eq_of_lt low,zero_add,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Finset.card_filter_le _ _) hB)
end
end A373516Check

namespace A373516Check
noncomputable section
open Classical
def eligible (u : Bool) (x : ℕ) := u = false ∨ (x ≠ 2 ∧ ¬ Below 2 x)
def inputs (u : Bool) (k : ℕ) : Finset ℕ := (pool k).filter (eligible u)
lemma wt0 : wt 0 = 3 := by rw [wt_eq,if_pos rfl]
lemma kids1 : kids 1 = {0} := by decide
lemma kids2 : kids 2 = {1} := by decide
lemma wt1 : wt 1 = 5 := by rw [wt_eq,if_neg (by decide),kids1]; simp [wt0]
lemma wt2 : wt 2 = 7 := by rw [wt_eq,if_neg (by decide),kids2]; simp [wt1]
lemma positive_wt (x : ℕ) : 0 < wt x := by rw [wt_eq]; split <;> omega
lemma wt_ge_three (x : ℕ) : 3 ≤ wt x := by
  by_cases hx : x = 0
  · simp [hx,wt0]
  have hn : (kids x).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; exact fun h => hx (kids.injective (h.trans kids_zero.symm))
  obtain ⟨i,hi⟩ := hn; have := wt_kid_lt hi
  rw [wt_eq x,if_neg hx]; have := Finset.single_le_sum (s:=kids x) (f:=wt) (fun _ _ => Nat.zero_le _) hi; have := positive_wt i; omega
lemma eligible_node {u x} (hx : x ≠ 2) : eligible u x ↔ ∀ i ∈ kids x, eligible u i := by
  cases u
  · simp [eligible]
  change (true = false ∨ (x ≠ 2 ∧ ¬ Below 2 x)) ↔ _
  simp only [eligible,Bool.true_eq_false,false_or, ne_eq] at *
  rw [and_iff_right hx]
  constructor
  · intro h i hi; exact ⟨fun eq => h (eq ▸ Below.direct hi), fun hb => h (.via hi hb)⟩
  · intro h hb; cases hb with
    | direct hi => exact (h _ hi).1 rfl
    | via hi hb => exact (h _ hi).2 hb

def forms (s : Finset ℕ) (v : ℕ) := (s.powerset.filter (fun t => ∑ i ∈ t, wt i = v)).image kids.symm
lemma mem_forms {s v x} : x ∈ forms s v ↔ kids x ⊆ s ∧ ∑ i ∈ kids x, wt i = v := by
  simp only [forms,Finset.mem_image,Finset.mem_filter,Finset.mem_powerset]; constructor
  · rintro ⟨t,⟨hs,hv⟩,rfl⟩; simpa only [Equiv.apply_symm_apply] using And.intro hs hv
  · rintro h; exact ⟨kids x,h,kids.symm_apply_apply _⟩
lemma forms_card (s : Finset ℕ) (v B : ℕ) (hb : 2^s.card < B) :
    (forms s v).card = packFin wt B s / B^v % B := by
  rw [packFin_eq,digit_count _ _ _ (by simpa using hb),forms,Finset.card_image_of_injective _ kids.symm.injective]
lemma mem_inputs {u k x} : x ∈ inputs u k ↔ wt x < k ∧ eligible u x := by simp [inputs]
lemma inputs_step (u : Bool) (k : ℕ) (hk : 3 < k) (h7 : k ≠ 7) :
    inputs u (k+1) = inputs u k ∪ forms (inputs u k) (k-2) := by
  ext x; rw [mem_inputs,Finset.mem_union,mem_inputs,mem_forms]; constructor
  · rintro ⟨hw,he⟩; by_cases h : wt x < k
    · exact Or.inl ⟨h,he⟩
    right; have h0 : x ≠ 0 := by rintro rfl; rw [wt0] at h; omega
    have h2 : x ≠ 2 := by rintro rfl; rw [wt2] at h hw; omega
    exact ⟨fun i hi => mem_inputs.mpr ⟨by have := wt_kid_lt hi; omega,(eligible_node h2).mp he i hi⟩,by rw [wt_eq x,if_neg h0] at h hw; omega⟩
  · rintro (⟨h,e⟩|⟨hs,hv⟩)
    · exact ⟨by omega,e⟩
    have h0 : x ≠ 0 := by rintro rfl; rw [kids_zero,Finset.sum_empty] at hv; omega
    have hw : wt x = k := by rw [wt_eq,if_neg h0,hv]; omega
    have h2 : x ≠ 2 := by rintro rfl; rw [wt2] at hw; omega
    exact ⟨by omega,(eligible_node h2).mpr fun i hi => (mem_inputs.mp (hs hi)).2⟩
end
end A373516Check

namespace A373516Check
noncomputable section
open Classical
lemma forms_weight {s k x} (hk : 3 < k) (hx : x ∈ forms s (k-2)) : wt x = k := by
  obtain ⟨_,hv⟩ := mem_forms.mp hx
  have h0 : x ≠ 0 := by rintro rfl; rw [kids_zero,Finset.sum_empty] at hv; omega
  rw [wt_eq,if_neg h0,hv]; omega
lemma pack_step (u : Bool) (k B : ℕ) (hk : 3 < k) (h7 : k ≠ 7) (hb : 2^(inputs u k).card < B) :
    let d := packFin wt B (inputs u k) / B^(k-2) % B
    (inputs u (k+1)).card = (inputs u k).card + d ∧
      packFin wt B (inputs u (k+1)) = packFin wt B (inputs u k) * (1+B^k)^d := by
  dsimp only
  rw [← forms_card _ _ B hb,inputs_step _ _ hk h7]
  have hd : Disjoint (inputs u k) (forms (inputs u k) (k-2)) := by
    rw [Finset.disjoint_left]; intro x hx hf
    exact (Nat.ne_of_lt (mem_inputs.mp hx).1) (forms_weight hk hf)
  refine ⟨Finset.card_union_of_disjoint hd,?_⟩
  rw [packFin,Finset.prod_union hd]; congr 1
  calc
    _ = ∏ _i ∈ forms (inputs u k) (k-2), (1+B^k) := Finset.prod_congr rfl fun i hi => by rw [forms_weight hk hi]
    _ = _ := by simp
end
end A373516Check

namespace A373516Check
noncomputable section
open Classical
lemma nonzero_wt {x} (hx : x ≠ 0) : 5 ≤ wt x := by
  have hn : (kids x).Nonempty := by rw [Finset.nonempty_iff_ne_empty]; exact fun h => hx (kids.injective (h.trans kids_zero.symm))
  obtain ⟨i,hi⟩ := hn
  have h := Finset.single_le_sum (s:=kids x) (f:=wt) (fun _ _ => Nat.zero_le _) hi
  have := wt_ge_three i; rw [wt_eq,if_neg hx]; omega
lemma child_plus_two {i x} (hi : i ∈ kids x) : wt i + 2 ≤ wt x := by
  have h0 : x ≠ 0 := by rintro rfl; rw [kids_zero] at hi; exact Finset.notMem_empty i hi
  have := Finset.single_le_sum (s:=kids x) (f:=wt) (fun _ _ => Nat.zero_le _) hi
  rw [wt_eq x,if_neg h0]; omega
lemma small6 {x} (hw : wt x < 7) : x = 0 ∨ x = 1 := by
  have hs : kids x ⊆ {0} := by
    intro i hi; rw [Finset.mem_singleton]; by_contra h; have := nonzero_wt h; have := child_plus_two hi; omega
  have H : kids x ∈ ({0} : Finset ℕ).powerset := Finset.mem_powerset.mpr hs
  have he : ({0} : Finset ℕ).powerset = {kids 0,kids 1} := by decide
  simpa only [he,Finset.mem_insert,Finset.mem_singleton,Equiv.apply_eq_iff_eq] using H
lemma small8 {x} (hw : wt x ≤ 8) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have hs : kids x ⊆ {0,1} := by
    intro i hi; rw [Finset.mem_insert,Finset.mem_singleton]; apply small6; have := child_plus_two hi; omega
  have H : kids x ∈ ({0,1} : Finset ℕ).powerset := Finset.mem_powerset.mpr hs
  have he : ({0,1} : Finset ℕ).powerset = {kids 0,kids 1,kids 2,kids 3} := by decide
  simp only [he,Finset.mem_insert,Finset.mem_singleton,Equiv.apply_eq_iff_eq] at H
  rcases H with h|h|h|rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · have k3 : kids 3 = {0,1} := by decide
    rw [wt_eq,if_neg (by decide),k3] at hw; simp [wt0,wt1] at hw
lemma below_lt {i x} (h : Below i x) : i < x := by
  induction h with
  | direct h => exact kid_lt h
  | via h _ ih => exact ih.trans (kid_lt h)
lemma inputs8 (u : Bool) : inputs u 8 = if u then {0,1} else {0,1,2} := by
  ext x; rw [mem_inputs]; constructor
  · rintro ⟨hw,he⟩; rcases small8 (by omega : wt x ≤ 8) with rfl|rfl|rfl <;> cases u <;> simp_all [eligible]
  · cases u <;> simp only [Bool.false_eq_true,if_false,if_true,Finset.mem_insert,Finset.mem_singleton,eligible,false_or,true_or]
    · rintro (rfl|rfl|rfl) <;> simp [wt0,wt1,wt2]
    · rintro (rfl|rfl) <;> simp [wt0,wt1] <;> intro h <;> have := below_lt h <;> omega
end
end A373516Check

namespace A373516Check
noncomputable section
open Classical
def B : ℕ := 2^640
def start (u : Bool) : ℕ × ℕ :=
  if u then (2,(1+B^5)*(1+B^3)) else (3,(1+B^7)*(1+B^5)*(1+B^3))
def states (u : Bool) : ℕ → ℕ × ℕ
  | 0 => start u
  | n+1 => let (c,p) := states u n
           let d := p / B^(n+6) % B
           (c+d,p*(1+B^(n+8))^d)
lemma start_ok (u : Bool) : ((inputs u 8).card,packFin wt B (inputs u 8)) = start u := by
  cases u <;> rw [inputs8] <;> simp [start,packFin,wt0,wt1,wt2, Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
lemma state_ok (u : Bool) (n : ℕ) (hb : ∀ j < n, (states u j).1 < 640) :
    ((inputs u (n+8)).card,packFin wt B (inputs u (n+8))) = states u n := by
  induction n with
  | zero => exact start_ok _
  | succ n ih =>
    have prior := ih fun j hj => hb j (by omega)
    have hc := congrArg Prod.fst prior
    have hp := congrArg Prod.snd prior
    simp only [Prod.fst,Prod.snd] at hc hp
    have hb' : 2^(inputs u (n+8)).card < B := by rw [hc]; exact Nat.pow_lt_pow_right (by decide) (hb n (by omega))
    have H := pack_step u (n+8) B (by omega) (by omega) hb'
    dsimp only at H; rw [hp,hc] at H
    have e : n+8-2 = n+6 := by omega
    rw [e] at H
    rw [states]; apply Prod.ext <;> simp only [Prod.fst,Prod.snd] <;> first | exact H.1 | exact H.2
end
end A373516Check

namespace A373516Check
lemma state_mono (u) : Monotone (fun n => (states u n).1) := by
  apply monotone_nat_of_le_succ; intro n; simp only [states]; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cutoff_cert : (states false 19).1 = 463 ∧ (states false 20).1 = 636 ∧ (states true 20).1 < 640 := by decide +kernel
lemma capped (u : Bool) : (states u 20).1 < 640 := by cases u <;> have := cutoff_cert <;> omega
lemma input_ok (u n) (hn : n ≤ 20) : ((inputs u (n+8)).card,packFin wt B (inputs u (n+8))) = states u n :=
  state_ok u n fun j hj => lt_of_le_of_lt (state_mono u (by omega : j ≤ 20)) (capped u)
end A373516Check

namespace A373516Check
def dig (a k : ℕ) := a / B^k % B
lemma dig_high (a l k : ℕ) : dig (a / B^l) k = dig a (l+k) := by simp [dig,Nat.div_div_eq_div_mul,pow_add]
lemma dig_low (a l k : ℕ) (hk : k < l) : dig (a % B^l) k = dig a k := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (by omega : k+1 ≤ l)
  rw [ht,show k+1+t = k+(1+t) by omega,pow_add]; simp only [dig,Nat.mod_mul_right_div_self]
  rw [pow_add,pow_one,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

def inferior (a b c d : ℕ) := a ≤ b ∧ a-c ≤ b-d
instance (a b c d : ℕ) : Decidable (inferior a b c d) := inferInstanceAs (Decidable (_ ∧ _))
def compareTree : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,a,b,c,d => decide (a < B ∧ b < B ∧ c < B ∧ d < B ∧ inferior a b c d)
  | h+1,a,b,c,d =>
      let p := B^(2^h)
      compareTree h (a%p) (b%p) (c%p) (d%p) && compareTree h (a/p) (b/p) (c/p) (d/p)
lemma compare_sound (h a b c d k : ℕ) (ht : compareTree h a b c d = true) : inferior (dig a k) (dig b k) (dig c k) (dig d k) := by
  induction h generalizing a b c d k with
  | zero =>
    obtain ⟨ha,hb,hc,hd,H⟩ := of_decide_eq_true ht
    cases k with
    | zero => simpa [dig,Nat.mod_eq_of_lt,ha,hb,hc,hd] using H
    | succ k =>
      have hB : B ≤ B^(k+1) := by exact le_self_pow₀ (Nat.one_le_two_pow : 1 ≤ 2^640) (by omega)
      simp [dig,Nat.div_eq_of_lt (ha.trans_le hB),Nat.div_eq_of_lt (hb.trans_le hB),Nat.div_eq_of_lt (hc.trans_le hB),Nat.div_eq_of_lt (hd.trans_le hB),inferior]
  | succ h ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
    by_cases hk : k < 2^h
    · simpa only [dig_low _ _ _ hk] using ih _ _ _ _ k hl
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2^h ≤ k)
      simpa only [dig_high] using ih _ _ _ _ j hr
end A373516Check

namespace A373516Check
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma tree_cert : compareTree 14 ((states false 19).2 / B^25) ((states false 20).2 / B^26)
    ((states true 19).2 / B^25) ((states true 20).2 / B^26) = true := by decide +kernel
lemma form_sem (u n v) (hn : n ≤ 20) : (forms (inputs u (n+8)) v).card = dig (states u n).2 v := by
  have H := input_ok u n hn
  have hc : (inputs u (n+8)).card = (states u n).1 := congrArg Prod.fst H
  have hp : packFin wt B (inputs u (n+8)) = (states u n).2 := congrArg Prod.snd H
  rw [forms_card _ _ B,hp]; rfl
  rw [hc]; exact Nat.pow_lt_pow_right (by decide) ((state_mono u hn).trans_lt (capped u))
lemma boundary_sem (j : ℕ) : inferior ((forms (inputs false 27) (25+j)).card) ((forms (inputs false 28) (26+j)).card)
    ((forms (inputs true 27) (25+j)).card) ((forms (inputs true 28) (26+j)).card) := by
  rw [form_sem false 19 _ (by decide),form_sem false 20 _ (by decide),form_sem true 19 _ (by decide),form_sem true 20 _ (by decide)]
  simpa only [dig_high] using compare_sound _ _ _ _ _ j tree_cert
end A373516Check

namespace A373516Check
noncomputable section
open Classical
lemma markedMatch {s t a b : Finset ℕ} (ha : a ⊆ s) (hb : b ⊆ t) (h : s.card ≤ t.card) (hm : a.card ≤ b.card) :
    ∃ f : ℕ → ℕ, Set.InjOn f s ∧ (∀ x ∈ s, f x ∈ t) ∧ ∀ x ∈ a, f x ∈ b := by
  obtain ⟨r,hr,cr⟩ := Finset.exists_subset_card_eq hm
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α:=a) (β:=r) (by simpa using cr.ge)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α:=↥(s \ a)) (β:=↥(t \ r)) (by simp only [Fintype.card_coe,Finset.card_sdiff_of_subset ha,Finset.card_sdiff_of_subset (hr.trans hb),cr]; omega)
  let f (x : ℕ) := if h : x ∈ a then (g ⟨x,h⟩).val else if z : x ∈ s \ a then (j ⟨x,z⟩).val else 0
  have f1 {x} (h : x ∈ a) : f x = (g ⟨x,h⟩).val := dif_pos h
  have f2 {x} (h : x ∈ s \ a) : f x = (j ⟨x,h⟩).val := by simp only [f,dif_neg (Finset.mem_sdiff.mp h).2,dif_pos h]
  have label {x} (hx : x ∈ s) : f x ∈ r ↔ x ∈ a := by
    by_cases aa : x ∈ a
    · rw [f1 aa]; exact iff_of_true (g ⟨x,aa⟩).property aa
    · have hs := Finset.mem_sdiff.mpr ⟨hx,aa⟩; rw [f2 hs]; exact iff_of_false (Finset.mem_sdiff.mp (j ⟨x,hs⟩).property).2 aa
  refine ⟨f,?_,?_,fun x hx => hr ((label (ha hx)).mpr hx)⟩
  · intro x hx y hy eq; have H : x ∈ a ↔ y ∈ a := (label hx).symm.trans (eq ▸ label hy)
    by_cases xa : x ∈ a
    · rw [f1 xa,f1 (H.mp xa)] at eq; exact congrArg Subtype.val (g.injective (Subtype.ext eq))
    · have xs := Finset.mem_sdiff.mpr ⟨hx,xa⟩; have ys := Finset.mem_sdiff.mpr ⟨hy,fun z => xa (H.mpr z)⟩
      rw [f2 xs,f2 ys] at eq; exact congrArg Subtype.val (j.injective (Subtype.ext eq))
  · intro x hx; by_cases h : x ∈ a
    · exact hb (hr ((label hx).mpr h))
    · have hs := Finset.mem_sdiff.mpr ⟨hx,h⟩; rw [f2 hs]; exact (Finset.mem_sdiff.mp (j ⟨x,hs⟩).property).1
end
end A373516Check

namespace A373516Check
noncomputable section
open Classical
def base (w : ℕ) := forms (inputs false 27) (w-2)
def dest (w : ℕ) := forms (inputs false 28) (w-1)
lemma tower_free_forms (k v : ℕ) (hv : 7 ≤ v) : forms (inputs true k) v = (forms (inputs false k) v).filter (fun x => ¬ Below 2 x) := by
  ext x; rw [Finset.mem_filter,mem_forms,mem_forms]
  have h2 (h : ∑ i ∈ kids x, wt i = v) : x ≠ 2 := by rintro rfl; rw [kids2,Finset.sum_singleton,wt1] at h; omega
  constructor
  · rintro ⟨hs,hv'⟩; have E := (eligible_node (u:=true) (h2 hv')).mpr fun i hi => (mem_inputs.mp (hs hi)).2
    exact ⟨⟨fun i hi => mem_inputs.mpr ⟨(mem_inputs.mp (hs hi)).1,Or.inl rfl⟩,hv'⟩,(E.resolve_left (by decide)).2⟩
  · rintro ⟨⟨hs,hv'⟩,he⟩; exact ⟨fun i hi => mem_inputs.mpr ⟨(mem_inputs.mp (hs hi)).1,(eligible_node (h2 hv')).mp (Or.inr ⟨h2 hv',he⟩) i hi⟩,hv'⟩
lemma boundary_match (w) (hw : 27 ≤ w) : ∃ f : ℕ → ℕ, Set.InjOn f (base w) ∧ (∀ x ∈ base w, f x ∈ dest w) ∧ ∀ x ∈ base w, Below 2 x → Below 2 (f x) := by
  let a := (base w).filter (Below 2)
  let b := (dest w).filter (Below 2)
  have H := boundary_sem (w-27)
  rw [show 25+(w-27) = w-2 by omega,show 26+(w-27) = w-1 by omega,tower_free_forms _ _ (by omega),tower_free_forms _ _ (by omega)] at H
  change inferior (base w).card (dest w).card ((base w).filter _).card ((dest w).filter _).card at H
  have eq1 := Finset.card_filter_add_card_filter_not (s:=base w) (Below 2)
  have eq2 := Finset.card_filter_add_card_filter_not (s:=dest w) (Below 2)
  have hm : a.card ≤ b.card := by have := H.2; dsimp [a,b]; omega
  obtain ⟨f,inj,mem,mark⟩ := markedMatch (Finset.filter_subset _ _) (Finset.filter_subset _ _) H.1 hm
  exact ⟨f,inj,mem,fun x hx h => (Finset.mem_filter.mp (mark x (Finset.mem_filter.mpr ⟨hx,h⟩))).2⟩
end
end A373516Check

namespace A373516Check
noncomputable section
open Classical
def pick (x : ℕ) := if h : (kids x).Nonempty then (Finset.exists_max_image (kids x) wt h).choose else 0
lemma pick_spec {x} (hx : x ≠ 0) : pick x ∈ kids x ∧ ∀ i ∈ kids x, wt i ≤ wt (pick x) := by
  have hn : (kids x).Nonempty := by rw [Finset.nonempty_iff_ne_empty]; exact fun h => hx (kids.injective (h.trans kids_zero.symm))
  simpa only [pick,dif_pos hn] using (Finset.exists_max_image (kids x) wt hn).choose_spec

def replaceKid (x a b : ℕ) := kids.symm (insert b ((kids x).erase a))
lemma replace_wt {x a b} (ha : a ∈ kids x) (hm : ∀ i ∈ kids x, wt i ≤ wt a) (hb : wt b = wt a+1) : wt (replaceKid x a b) = wt x + 1 := by
  have hx : x ≠ 0 := by rintro rfl; simpa only [kids_zero, Finset.notMem_empty] using ha
  have hy : replaceKid x a b ≠ 0 := by
    intro h; have H := congrArg kids h; rw [replaceKid,Equiv.apply_symm_apply,kids_zero] at H; exact Finset.insert_ne_empty _ _ H
  have hn : b ∉ (kids x).erase a := by intro hi; have := hm b (Finset.mem_of_mem_erase hi); omega
  have H := Finset.add_sum_erase (kids x) wt ha
  rw [wt_eq (replaceKid ..),if_neg hy,replaceKid,Equiv.apply_symm_apply,Finset.sum_insert hn,wt_eq x,if_neg hx]; omega
lemma replace_mark {x a b} (ha : a ≠ 2) (hm : Below 2 a → Below 2 b) (h : Below 2 x) : Below 2 (replaceKid x a b) := by
  have top : b ∈ kids (replaceKid x a b) := by rw [replaceKid,Equiv.apply_symm_apply]; exact Finset.mem_insert_self _ _
  have side {i} (hi : i ∈ kids x) (hn : i ≠ a) : i ∈ kids (replaceKid x a b) := by rw [replaceKid,Equiv.apply_symm_apply]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn,hi⟩)
  cases h with
  | direct hi => exact .direct (side hi ha.symm)
  | @via j _ hj h =>
    by_cases e : j = a
    · subst j; exact .via top (hm h)
    · exact .via (side hj e) h
end
end A373516Check
namespace A373516Check
section
variable {α : Type*} [DecidableEq α] (w : α → ℕ)
/-- Uniqueness of the grown child, together with the unaffected remainder. -/
theorem recover {s t : Finset α} {a b : α}
    (hs : ∀ i ∈ s, w i < w a) (ht : ∀ i ∈ t, w i < w b)
    (h : insert a s = insert b t) : a = b ∧ s = t := by
  have ha : a = b ∨ a ∈ t := Finset.mem_insert.mp (h ▸ Finset.mem_insert_self a s)
  have hb : b = a ∨ b ∈ s := Finset.mem_insert.mp (h.symm ▸ Finset.mem_insert_self b t)
  have hab : a = b := by
    rcases ha with ha|ha
    · exact ha
    rcases hb with hb|hb
    · exact hb.symm
    exact (lt_asymm (ht a ha) (hs b hb)).elim
  subst b
  have h1 : a ∉ s := fun z => (Nat.lt_irrefl _) (hs a z)
  have h2 : a ∉ t := fun z => (Nat.lt_irrefl _) (ht a z)
  exact ⟨rfl, by simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun u : Finset α => u.erase a) h⟩
end
end A373516Check
namespace A373516Check
noncomputable section
open Classical
def Stage (w : ℕ) (f : ℕ → ℕ) := Set.InjOn f {x | wt x = w} ∧ ∀ x, wt x = w → wt (f x) = w+1 ∧ (Below 2 x → Below 2 (f x))
lemma big_stages (w : ℕ) (hw : 27 ≤ w) : ∃ f, Stage w f := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    choose G hG using fun j (hj : j < w) (hj' : 27 ≤ j) => ih j hj hj'
    let g (x : ℕ) := if h : wt x < w ∧ 27 ≤ wt x then G (wt x) h.1 h.2 x else 0
    have gs {x} (h : wt x < w ∧ 27 ≤ wt x) : wt (g x) = wt x + 1 ∧ (Below 2 x → Below 2 (g x)) := by
      rw [show g x = _ from dif_pos h]; exact (hG _ h.1 h.2).2 _ rfl
    have gi {x y} (hx : wt x < w ∧ 27 ≤ wt x) (hy : wt y < w ∧ 27 ≤ wt y) (eq : g x = g y) : x = y := by
      have H := congrArg wt eq; rw [(gs hx).1,(gs hy).1] at H; have e : wt x = wt y := by omega
      simp only [g,dif_pos hx,dif_pos hy] at eq
      exact (hG (wt x) hx.1 hx.2).1 rfl e.symm (by convert! eq using 2)
    obtain ⟨f,fi,ft,fm⟩ := boundary_match w hw
    let grow (x : ℕ) := replaceKid x (pick x) (g (pick x))
    let useBig (x : ℕ) := 27 ≤ wt (pick x)
    have ps {x} (hx : wt x = w) := pick_spec (x:=x) (by rintro rfl; rw [wt0] at hx; omega)
    have adm {x} (hx : wt x = w) (h : useBig x) : wt (pick x) < w ∧ 27 ≤ wt (pick x) := ⟨hx ▸ wt_kid_lt (ps hx).1,h⟩
    have small {x} (hx : wt x = w) (h : ¬ useBig x) : x ∈ base w := by
      apply mem_forms.mpr; constructor
      · intro i hi; exact mem_inputs.mpr ⟨lt_of_le_of_lt ((ps hx).2 i hi) (Nat.lt_of_not_ge h),Or.inl rfl⟩
      · have h0 : x ≠ 0 := by rintro rfl; rw [wt0] at hx; omega
        rw [wt_eq x,if_neg h0] at hx; omega
    have out {x} (hx : wt x = w) (h : useBig x) : grow x ∉ dest w := by
      intro hd
      have hi : g (pick x) ∈ kids (grow x) := by simp only [grow,replaceKid,Equiv.apply_symm_apply]; exact Finset.mem_insert_self _ _
      have := (mem_inputs.mp ((mem_forms.mp hd).1 hi)).1
      have := (gs (adm hx h)).1; dsimp [useBig] at h; omega
    refine ⟨fun x => if useBig x then grow x else f x,?_,?_⟩
    · intro x hx y hy eq
      change wt x = w at hx; change wt y = w at hy
      by_cases h : useBig x <;> by_cases k : useBig y <;> simp only [h,k,if_true,if_false] at eq
      · have maxlt {z} (hz : wt z = w) (h : useBig z) : ∀ i ∈ (kids z).erase (pick z), wt i < wt (g (pick z)) := by
          intro i hi; have := (ps hz).2 i (Finset.mem_of_mem_erase hi); rw [(gs (adm hz h)).1]; omega
        have E := congrArg kids eq; simp only [grow,replaceKid,Equiv.apply_symm_apply] at E
        obtain ⟨e,s⟩ := recover wt (maxlt hx h) (maxlt hy k) E
        have A := gi (adm hx h) (adm hy k) e
        apply kids.injective; calc
          kids x = insert (pick x) ((kids x).erase (pick x)) := (Finset.insert_erase (ps hx).1).symm
          _ = insert (pick y) ((kids y).erase (pick y)) := by rw [s,A]
          _ = kids y := Finset.insert_erase (ps hy).1
      · exact False.elim (out hx h (eq ▸ ft y (small hy k)))
      · exact False.elim (out hy k (eq ▸ ft x (small hx h)))
      · exact fi (small hx h) (small hy k) eq
    · intro x hx; by_cases h : useBig x
      · simp only [if_pos h]; have hs := gs (adm hx h)
        exact ⟨(replace_wt (ps hx).1 (ps hx).2 hs.1).trans (congrArg (· + 1) hx), replace_mark (by intro e; have := (adm hx h).2; rw [e,wt2] at this; omega) hs.2⟩
      · simp only [if_neg h]; have mem := small hx h
        have H := ft x mem
        change f x ∈ forms (inputs false 28) (w-1) at H
        rw [show w-1 = w+1-2 by omega] at H
        exact ⟨forms_weight (k:=w+1) (by omega) H,fm x mem⟩
end
end A373516Check

namespace A373516Check
open OMA.S_oeis_a373516
lemma below01 {x : ℕ} (hx : x ≠ 0) : Below 0 x ∧ (x ≠ 1 → Below 1 x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have ne : (kids x).Nonempty := by rw [Finset.nonempty_iff_ne_empty]; exact fun h => hx (kids.injective (h.trans kids_zero.symm))
    obtain ⟨i,hi⟩ := ne
    constructor
    · by_cases h : i = 0
      · exact .direct (h ▸ hi)
      · exact .via hi (ih _ (kid_lt hi) h).1
    · intro h1
      obtain ⟨j,hj,hj0⟩ : ∃ j ∈ kids x, j ≠ 0 := by
        by_contra! h
        apply h1; apply kids.injective; rw [kids1]; apply Finset.Subset.antisymm
        · intro j hj; exact Finset.mem_singleton.mpr (h j hj)
        · exact Finset.singleton_subset_iff.mpr (h i hi ▸ hi)
      by_cases h : j = 1
      · exact .direct (h ▸ hj)
      · exact .via hj ((ih _ (kid_lt hj) hj0).2 h)
def regular (d : ℕ) := d = 0 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ 8 ≤ d
lemma regular_repr {d} (h : regular d) : ∃ m n : ℕ, d = 3*m+5*n := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases h with h|h|h|h|h
    · exact ⟨0,0,by omega⟩
    · exact ⟨1,0,by omega⟩
    · exact ⟨0,1,by omega⟩
    · exact ⟨2,0,by omega⟩
    · by_cases hd : d < 11
      · interval_cases d <;> first | exact ⟨1,1,rfl⟩ | exact ⟨3,0,rfl⟩ | exact ⟨0,2,rfl⟩
      · obtain ⟨m,n,hm⟩ := ih (d-3) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
        exact ⟨m+1,n,by omega⟩
lemma sums_class {x : ℕ} (L : List ℕ) (h : ∀ i ∈ L, Below i x) :
    regular (L.map wt).sum ∨ ((L.map wt).sum = 7 ∧ Below 2 x) := by
  induction L with
  | nil => exact Or.inl (Or.inl rfl)
  | cons i L ih =>
    have H := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons,List.sum_cons]; by_cases hi : wt i ≤ 7
    · rcases small8 (by omega : wt i ≤ 8) with rfl|rfl|rfl <;> simp only [wt0,wt1,wt2,regular] at * <;> have := h _ List.mem_cons_self <;> grind
    · left; unfold regular; omega

def Att (x n : ℕ) := ∃ c, encode c = x ∧ contentsLength c + 3 = n
lemma att_high {x d} (h0 : x ≠ 0) (h1 : x ≠ 1) : Att x (wt x+d) ↔ regular d ∨ (d=7 ∧ Below 2 x) := by
  rw [Att,attainable_iff]; constructor
  · rintro ⟨L,hL,he⟩; have := sums_class L hL; simpa only [Nat.add_left_cancel he] using this
  · rintro (h|⟨rfl,h⟩)
    · obtain ⟨m,n,eq⟩ := regular_repr h
      refine ⟨List.replicate m 0 ++ List.replicate n 1,?_,?_⟩
      · intro i hi; rw [List.mem_append] at hi; rcases hi with hi|hi
        · exact (List.eq_of_mem_replicate hi) ▸ (below01 h0).1
        · exact (List.eq_of_mem_replicate hi) ▸ (below01 h0).2 h1
      · simp [wt0,wt1,eq,Nat.mul_comm]
    · exact ⟨[2],by simpa using h,by simp [wt2]⟩
lemma att_zero (n) : Att 0 n ↔ n = 3 := by
  rw [Att,attainable_iff]; constructor
  · rintro ⟨L,hL,eq⟩; cases L with
    | nil => simpa [wt0] using eq.symm
    | cons i L => exact False.elim (Nat.not_lt_zero _ (below_lt (hL _ List.mem_cons_self)))
  · rintro rfl; exact ⟨[],by simp,by simp [wt0]⟩
lemma att_one (n) : Att 1 n ↔ ∃ m, n = 5+3*m := by
  rw [Att,attainable_iff]; constructor
  · rintro ⟨L,hL,eq⟩; have all0 (i) (hi : i ∈ L) : i = 0 := by have := below_lt (hL i hi); omega
    have H : L.map wt = List.replicate L.length 3 := by
      rw [← List.length_map (f:=wt) (as:=L)]; apply List.eq_replicate_of_mem; intro j hj; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj; rw [all0 _ hi,wt0]
    exact ⟨L.length,by simpa [wt1,H,Nat.mul_comm] using eq.symm⟩
  · rintro ⟨m,rfl⟩; refine ⟨List.replicate m 0,?_,by simp [wt0,wt1,Nat.mul_comm]⟩
    intro i hi; have e := List.eq_of_mem_replicate hi; subst i; exact (below01 (by decide : 1 ≠ 0)).1
end A373516Check

namespace A373516Check
open OMA.S_oeis_a373516
lemma count_Att (n) : a n = {x | Att x (n+1)}.ncard := by
  rw [count_codes]; congr 1; ext x; constructor
  · rintro ⟨c,hc,he⟩; exact ⟨c,he,by omega⟩
  · rintro ⟨c,he,hc⟩; exact ⟨c,by omega,he⟩
lemma att_le {x n} (h : Att x n) : wt x ≤ n := by obtain ⟨c,rfl,hc⟩ := h; have := exact_excess c; omega
lemma reserve : ∃ r, wt r = 27 := by
  by_contra! h
  have e : inputs false 27 = inputs false 28 := by ext x; rw [mem_inputs,mem_inputs]; have := h x; exact and_congr_left fun _ => by omega
  have H := congrArg Finset.card e
  have a := congrArg Prod.fst (input_ok false 19 (by decide)); have b := congrArg Prod.fst (input_ok false 20 (by decide))
  change (inputs false 27).card = _ at a; change (inputs false 28).card = _ at b
  rw [a,b,cutoff_cert.1,cutoff_cert.2.1] at H; omega
lemma att_regular {x n} (hw : wt x+8 ≤ n) (h0 : x ≠ 0) (h1 : x ≠ 1) : Att x n := by
  have H := (att_high (d:=n-wt x) h0 h1).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
  convert! H using 2 <;> omega
lemma large_n (n : ℕ) (hn : 34 ≤ n) : a n ≤ a (n+1) := by
  classical
  choose G spec using big_stages
  obtain ⟨r,hr⟩ := reserve
  let f (x : ℕ) := if hw : 27 ≤ wt x then G (wt x) hw x else if x=1 then r else x
  have large {x} (h : 27 ≤ wt x) : wt (f x) = wt x + 1 ∧ (Below 2 x → Below 2 (f x)) := by simp only [f,dif_pos h]; exact (spec _ h).2 _ rfl
  have sm {x} (h : ¬ 27 ≤ wt x) : wt (f x) ≤ 27 := by simp only [f,dif_neg h]; split <;> omega
  rw [count_Att,count_Att]
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ ?_
  · intro x hx; change Att x (n+1) at hx; change Att (f x) (n+1+1)
    by_cases h : 27 ≤ wt x
    · obtain ⟨hw,hm⟩ := large h; have hxw := att_le hx
      let d := n+1-wt x
      have e : n+1 = wt x+d := by dsimp [d]; omega
      have e' : n+1+1 = wt (f x)+d := by omega
      rw [e] at hx; rw [e']; apply (att_high (by rintro H; rw [H,wt0] at hw; omega) (by rintro H; rw [H,wt1] at hw; omega)).mpr
      have old := (att_high (by rintro H; rw [H,wt0] at h; omega) (by rintro H; rw [H,wt1] at h; omega)).mp hx
      exact old.imp_right (fun H => ⟨H.1,hm H.2⟩)
    · have h0 : x ≠ 0 := by rintro rfl; have := (att_zero _).mp hx; omega
      by_cases h1 : x = 1
      · rw [show f x = r by simp only [f,dif_neg h,if_pos h1]]; apply att_regular (by omega) <;> rintro rfl <;> simp [wt0,wt1] at hr
      · rw [show f x = x by simp only [f,dif_neg h,if_neg h1]]; exact att_regular (by omega) h0 h1
  · intro x _ y _ eq
    by_cases h : 27 ≤ wt x <;> by_cases k : 27 ≤ wt y
    · have hh := congrArg wt eq; rw [(large h).1,(large k).1] at hh; have e : wt x = wt y := by omega
      simp only [f,dif_pos h,dif_pos k] at eq
      exact (spec (wt x) h).1 rfl e.symm (by convert! eq using 2)
    · have := large h; have := sm k; rw [eq] at *; omega
    · have := large k; have := sm h; rw [eq] at *; omega
    · simp only [f,dif_neg h,dif_neg k] at eq; split at eq <;> split at eq <;> grind
  · exact (finite_lt_wt (n+3)).subset fun x hx => by have := att_le hx; change wt x < n+3; omega
end A373516Check

namespace A373516Check
noncomputable section
open Classical OMA.S_oeis_a373516
instance (d : ℕ) : Decidable (regular d) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))
def fresh (u : Bool) (k : ℕ) := inputs u (k+1) \ inputs u k
lemma mem_fresh {u k x} : x ∈ fresh u k ↔ wt x = k ∧ eligible u x := by
  simp only [fresh,Finset.mem_sdiff,mem_inputs]; grind
lemma fresh_card (u k) : (fresh u k).card = (inputs u (k+1)).card - (inputs u k).card := by
  apply Finset.card_sdiff_of_subset; intro x hx; rw [mem_inputs] at *; exact ⟨by omega,hx.2⟩
lemma fresh_special (k n : ℕ) (hk : 8 ≤ k) :
    ((fresh false k).filter (fun x => Att x n)).card = if k ≤ n ∧ regular (n-k) then (fresh false k).card else if n=k+7 then (fresh false k).card - (fresh true k).card else 0 := by
  have E {x} (hx : x ∈ fresh false k) : Att x n ↔ k ≤ n ∧ (regular (n-k) ∨ n=k+7 ∧ Below 2 x) := by
    have h := (mem_fresh.mp hx).1
    have H := att_high (x:=x) (d:=n-k) (by rintro rfl; rw [wt0] at h; omega) (by rintro rfl; rw [wt1] at h; omega)
    rw [h] at H
    by_cases hc : k ≤ n
    · rw [Nat.add_sub_of_le hc] at H; grind
    · constructor
      · intro z; have := att_le z; omega
      · grind
  have es {x} (h : x ∈ fresh false k) : x ∈ fresh true k ↔ ¬ Below 2 x := by
    have H := (mem_fresh.mp h).1; have e : x ≠ 2 := by rintro rfl; rw [wt2] at H; omega
    rw [mem_fresh]; simp [H,eligible,e]
  have sub : fresh true k ⊆ fresh false k := fun x hx => mem_fresh.mpr ⟨(mem_fresh.mp hx).1,Or.inl rfl⟩
  split <;> rename_i h
  · congr 1; ext x; rw [Finset.mem_filter]; exact and_iff_left_of_imp fun hx => (E hx).mpr ⟨h.1,Or.inl h.2⟩
  split <;> rename_i hh
  · rw [← Finset.card_sdiff_of_subset sub]; congr 1; ext x; rw [Finset.mem_filter,Finset.mem_sdiff]; apply and_congr_right; intro hx; rw [E hx,es hx]; grind
  · apply Finset.card_eq_zero.mpr; ext x; simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]; rintro ⟨hx,hz⟩; have := (E hx).mp hz; grind

def tally (k n : ℕ) := ((inputs false k).filter fun x => Att x n).card
lemma tally_succ (k n : ℕ) : tally (k+1) n = tally k n + ((fresh false k).filter fun x => Att x n).card := by
  have hs : inputs false k ⊆ inputs false (k+1) := by intro x hx; rw [mem_inputs] at *; exact ⟨by omega,hx.2⟩
  have H : inputs false (k+1) = inputs false k ∪ fresh false k := (Finset.union_sdiff_of_subset hs).symm
  rw [tally,H,Finset.filter_union,Finset.card_union_of_disjoint]; rfl
  apply Finset.disjoint_left.mpr; intro x hx hy; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_filter.mp hx).1
end
end A373516Check

namespace A373516Check
-- Small-degree prefix computations use a different radix and retain only the low 36 digits.
def R : ℕ := 2^16384
def modN : ℕ := R^36
def powerM (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => let s := powerM a ((n+1)/2)
           (s*s*(if (n+1)%2=0 then 1 else a)) % modN
termination_by n => n
lemma powM_ok (a n : ℕ) : powerM a n ≡ a^n [MOD modN] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [powerM,Nat.ModEq]
    | succ n =>
      rw [powerM]; apply Nat.ModEq.trans (Nat.mod_modEq _ _)
      have hh := ih ((n+1)/2) (by omega)
      apply Nat.ModEq.trans ((hh.mul hh).mul (Nat.ModEq.refl _))
      apply congrArg (· % modN)
      rw [← pow_add]; split <;> rename_i h <;> first | rw [mul_one]; congr 1 <;> omega | rw [← pow_succ]; congr 1 <;> omega

def startR (u : Bool) : ℕ × ℕ :=
  if u then (2,(1+R^5)*(1+R^3)) else (3,(1+R^7)*(1+R^5)*(1+R^3))
def prefixState (u : Bool) : ℕ → ℕ × ℕ
  | 0 => startR u
  | n+1 => let (c,p) := prefixState u n
           let d := p / R^(n+6) % R
           (c+d,(p*powerM (1+R^(n+8)) d)%modN)
lemma lowDigit {p q k : ℕ} (h : p ≡ q [MOD modN]) (hk : k < 36) : p / R^k % R = q / R^k % R := by
  have hd : R^(k+1) ∣ modN := pow_dvd_pow R (by omega : k+1 ≤ 36)
  have H := h.of_dvd hd
  change p % R^(k+1) = q % R^(k+1) at H
  rw [pow_succ] at H; simpa only [Nat.mod_mul_right_div_self] using congrArg (· / R^k) H
lemma prefixState_ok (u : Bool) (n : ℕ) (hn : n ≤ 28) (hb : ∀ j < n, (prefixState u j).1 < 16384) :
    (inputs u (n+8)).card = (prefixState u n).1 ∧ packFin wt R (inputs u (n+8)) ≡ (prefixState u n).2 [MOD modN] := by
  induction n with
  | zero => cases u <;> rw [inputs8] <;> simp [prefixState,startR,packFin,wt0,wt1,wt2,Nat.mul_comm,Nat.mul_assoc,Nat.ModEq]
  | succ n ih =>
    obtain ⟨hc,hp⟩ := ih (by omega) (fun j hj => hb j (by omega))
    have H := pack_step u (n+8) R (by omega) (by omega) (by rw [hc]; exact Nat.pow_lt_pow_right (by decide) (hb n (by omega)))
    dsimp only at H; rw [show n+8-2 = n+6 by omega,lowDigit hp (by omega : n+6 < 36),hc] at H
    rw [prefixState]; exact ⟨H.1, by rw [H.2]; exact (hp.mul (powM_ok ..).symm).trans (Nat.mod_modEq ..).symm⟩
lemma prefixMono (u) : Monotone fun n => (prefixState u n).1 := by apply monotone_nat_of_le_succ; intro n; simp only [prefixState]; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma prefixCap : (prefixState true 28).1 < 16384 ∧ (prefixState false 28).1 < 16384 := by decide +kernel
lemma prefixCount (u n) (hn : n ≤ 28) : (inputs u (n+8)).card = (prefixState u n).1 := by
  apply (prefixState_ok u n hn ?_).1
  intro j hj; apply lt_of_le_of_lt (prefixMono u (by omega : j ≤ 28)); cases u
  · exact prefixCap.2
  · exact prefixCap.1
end A373516Check

namespace A373516Check
open OMA.S_oeis_a373516
def initialT (n : ℕ) := (if n = 3 then 1 else 0) + (if 5 ≤ n ∧ (n-5)%3=0 then 1 else 0) + (if 7 ≤ n ∧ regular (n-7) then 1 else 0)
lemma initialT_ok (n) : tally 8 n = initialT n := by
  classical
  have h1 : Att 1 n ↔ 5 ≤ n ∧ (n-5)%3=0 := by
    rw [att_one]; constructor
    · rintro ⟨m,rfl⟩; omega
    · intro h; exact ⟨(n-5)/3,by omega⟩
  have h2 : Att 2 n ↔ 7 ≤ n ∧ regular (n-7) := by
    have h := att_high (d:=n-7) (by decide : 2 ≠ 0) (by decide : 2 ≠ 1)
    have hn : ¬ Below 2 2 := fun z => (Nat.lt_irrefl _) (below_lt z)
    simp only [wt2,hn,and_false,or_false] at h
    by_cases hn' : 7 ≤ n
    · simpa only [Nat.add_sub_of_le hn',hn',true_and] using h
    · simp only [hn',false_and,iff_false]; intro z; have := att_le z; rw [wt2] at this; omega
  rw [tally,inputs8]; simp only [Bool.false_eq_true,if_false]
  have hz : (n=3) ↔ Att 0 n := (att_zero n).symm
  unfold initialT; simp only [hz,h1.symm,h2.symm]
  by_cases a : Att 0 n <;> by_cases b : Att 1 n <;> by_cases c : Att 2 n <;> simp [Finset.filter_insert,Finset.filter_singleton,a,b,c]

def numT (n : ℕ) : ℕ → ℕ
  | 0 => initialT n
  | j+1 => let k := j+8
           let d (u : Bool) := (prefixState u (j+1)).1 - (prefixState u j).1
           numT n j + if k ≤ n ∧ regular (n-k) then d false else if n=k+7 then d false - d true else 0
lemma numT_ok (n j : ℕ) (hj : j ≤ 28) : tally (j+8) n = numT n j := by
  induction j with
  | zero => exact initialT_ok n
  | succ j ih =>
    have H (u) : (fresh u (j+8)).card = (prefixState u (j+1)).1 - (prefixState u j).1 := by
      rw [fresh_card,prefixCount u (j+1) hj,prefixCount u j (by omega)]
    rw [show j+1+8 = (j+8)+1 by omega,tally_succ,ih (by omega),fresh_special _ _ (by omega),H,H,numT]
lemma prefA (n) (hn : n ≤ 34) : a n = numT (n+1) 28 := by
  classical
  rw [count_Att,← numT_ok _ _ (by decide)]
  let s := (inputs false 36).filter (fun x => Att x (n+1))
  have eq : {x | Att x (n+1)} = (s : Set ℕ) := by
    ext x; change Att x (n+1) ↔ x ∈ s; simp only [s,Finset.mem_filter,mem_inputs]; constructor
    · intro h; have := att_le h; exact ⟨⟨by omega,Or.inl rfl⟩,h⟩
    · exact fun h => h.2
  rw [eq,Set.ncard_coe_finset]; rfl
end A373516Check

namespace A373516Check
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finite_indices : numT 13 28 < numT 12 28 ∧ ∀ j : Fin 22, numT (j.val+13) 28 ≤ numT (j.val+14) 28 := by decide +kernel
end A373516Check
namespace OMA.S_oeis_a373516
open A373516Check
private theorem proved : a 12 < a 11 ∧ ∀ n : ℕ, 11 < n → a n ≤ a (n + 1) := by
  constructor
  · rw [prefA 12 (by decide),prefA 11 (by decide)]; exact finite_indices.1
  · intro n hn; by_cases h : 34 ≤ n
    · exact large_n n h
    · rw [prefA n (by omega),prefA (n+1) (by omega)]
      have H := finite_indices.2 ⟨n-12,by omega⟩
      change numT (n-12+13) 28 ≤ numT (n-12+14) 28 at H
      rwa [show n-12+13 = n+1 by omega,show n-12+14 = n+1+1 by omega] at H
end OMA.S_oeis_a373516

theorem OMA.rootMain : type_of% @OMA.S_oeis_a373516.main := OMA.S_oeis_a373516.proved

-- The step oeis-a373516.R1.H2 is a component of the statement proved above. The proof above is the merged
-- proofs/oeis-a373516.lean from lefttosolve2/open-math-agents main, reused verbatim (credit to its authors);
-- only its final theorem is renamed to OMA.rootMain.
theorem OMA.solution : OMA.R_oeis_a373516_R1.H2 := OMA.rootMain.2
