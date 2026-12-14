import OMAStatements.S_oeis_a384728
-- Credit: @vick33, with the original statement by Sudharsan Rajendiran.
namespace OMA.ShuffleFIFOLower
open OMA.S_oeis_a384728
abbrev Bit := Fin 2
abbrev Queue := List Bit
abbrev State := Finset Queue
def alternatingBit (p : ℕ) : Bit := ⟨p % 2, Nat.mod_lt _ (by decide)⟩
def alternating {n : ℕ} (i : Fin (2*n)) : Bit := alternatingBit i.val
def popTargets : Queue → State
  | [] => {[]}
  | b::q => insert (b::q)
      (if b = alternatingBit (q.length+1) then popTargets q else ∅)
def advance (K : ℕ) (S : State) (b : Bit) : State :=
  S.biUnion fun q => if q.length < K ∧ b = alternatingBit q.length then
    popTargets (q++[b]) else ∅
def initial : State := {[]}
def acceptsFrom (K : ℕ) (S : State) (u : List Bit) : Prop :=
  [] ∈ u.foldl (advance K) S
instance (K : ℕ) (S : State) (u : List Bit) : Decidable (acceptsFrom K S u) :=
  inferInstanceAs (Decidable ([] ∈ u.foldl (advance K) S))
private structure History (u v : List Bit) : Prop where
  trace : ∃ xs ys : List ℕ,
    xs.Pairwise (· < ·) ∧ ys.Pairwise (· < ·) ∧ xs.Disjoint ys ∧
    xs.map alternatingBit = u ∧ ys.map alternatingBit = v ∧
    (∀ x∈xs, x < u.length+v.length) ∧ (∀ y∈ys, y < u.length+v.length)
private theorem History.empty : History [] [] :=
  ⟨[],[],by simp⟩
private theorem History.swap {u v : List Bit} (h : History u v) : History v u := by
  obtain ⟨xs,ys,hx,hy,hdis,hux,hvy,hlx,hly⟩ := h.trace
  exact ⟨ys,xs,hy,hx,hdis.symm,hvy,hux,
    fun y hm => by simpa [add_comm] using hly y hm,
    fun x hm => by simpa [add_comm] using hlx x hm⟩
private theorem History.pushLeft {u v : List Bit} (h : History u v) :
    History (u++[alternatingBit (u.length+v.length)]) v := by
  obtain ⟨xs,ys,hx,hy,hdis,hux,hvy,hlx,hly⟩ := h.trace
  let t := u.length+v.length
  have sx : (xs++[t]).Pairwise (· < ·) := List.pairwise_append.mpr
    ⟨hx,by simp,fun x hm b hb => by simpa [List.mem_singleton.mp hb,t] using hlx x hm⟩
  have sd : (xs++[t]).Disjoint ys := by
    refine List.disjoint_left.mpr fun x hm hy => ?_
    rcases List.mem_append.mp hm with hm|hm
    · exact (List.disjoint_left.mp hdis hm) hy
    · have he := List.mem_singleton.mp hm
      have hh := hly x hy
      dsimp [t] at he
      omega
  refine ⟨xs++[t],ys,sx,hy,sd,by simp [hux,t],hvy,?_,?_⟩
  · intro x hx
    simp only [List.length_append,List.length_singleton]
    rcases List.mem_append.mp hx with hx|hx
    · have := hlx x hx
      omega
    · have he := List.mem_singleton.mp hx
      dsimp [t] at he
      omega
  · intro y hy
    simp only [List.length_append,List.length_singleton]
    have := hly y hy
    omega
private theorem History.pushRight {u v : List Bit} (h : History u v) :
    History u (v++[alternatingBit (u.length+v.length)]) := by
  simpa [add_comm] using h.swap.pushLeft.swap
private def Compatible (u q : List Bit) : Prop :=
  ∃ v, v++q=u ∧ History u v
private theorem bit_time {u v q : List Bit} (h : v++q=u) :
    alternatingBit (u.length+v.length) = alternatingBit q.length := by
  apply Fin.ext
  change (u.length+v.length)%2=q.length%2
  rw [← h,List.length_append]
  omega
private theorem compatible_push {u q : List Bit} {b : Bit}
    (h : Compatible u q) (hb : b = alternatingBit q.length) :
    Compatible (u++[b]) (q++[b]) := by
  obtain ⟨v,hv,hh⟩ := h
  refine ⟨v,by rw [← List.append_assoc,hv],?_⟩
  simpa only [bit_time hv,← hb] using hh.pushLeft
private theorem compatible_pop {u : List Bit} {q : Queue} {b : Bit}
    (h : Compatible u (b::q)) (hb : b = alternatingBit (q.length+1)) :
    Compatible u q := by
  obtain ⟨v,hv,hh⟩ := h
  refine ⟨v++[b],by simpa [List.append_assoc] using hv,?_⟩
  simpa only [bit_time hv,List.length_cons,← hb] using hh.pushRight
private theorem compatible_popTargets {u q r : List Bit} (h : Compatible u q)
    (hr : r∈popTargets q) : Compatible u r := by
  induction q with
  | nil =>
    have : r=[] := by simpa [popTargets] using hr
    exact this ▸ h
  | cons b q ih =>
    rw [popTargets,Finset.mem_insert] at hr
    rcases hr with rfl|hr
    · exact h
    · split at hr
      next hb => exact ih (compatible_pop h hb) hr
      next => exact (Finset.notMem_empty _ hr).elim
private theorem compatible_of_mem {K : ℕ} (u : List Bit) (q : Queue)
    (hq : q∈u.foldl (advance K) initial) : Compatible u q := by
  induction u using List.reverseRecOn generalizing q with
  | nil =>
    have : q=[] := by simpa [initial] using hq
    subst q
    exact ⟨[],rfl,History.empty⟩
  | append_singleton u b ih =>
    rw [List.foldl_append] at hq
    change q ∈ advance K (u.foldl (advance K) initial) b at hq
    obtain ⟨r,hr,hq⟩ := Finset.mem_biUnion.mp hq
    split at hq
    next hc => exact compatible_popTargets (compatible_push (ih _ hr) hc.2) hq
    next => exact (Finset.notMem_empty _ hq).elim
private theorem trace_embedding {n : ℕ} {u : Fin n → Bit} {xs : List ℕ}
    (hs : xs.Pairwise (· < ·)) (hu : xs.map alternatingBit = List.ofFn u)
    (hb : ∀ x∈xs, x < 2*n) :
    ∃ f : Fin n → Fin (2*n), StrictMono f ∧ (∀ i, (f i).val ∈ xs) ∧
      ∀ i, alternating (f i)=u i := by
  have hn : xs.length=n := by
    simpa using congrArg List.length hu
  let f (i : Fin n) : Fin (2*n) :=
    ⟨xs.get (Fin.cast hn.symm i), hb _ (List.get_mem _ _)⟩
  have fm (i : Fin n) : (f i).val ∈ xs := List.get_mem _ _
  refine ⟨f,?_,fm,?_⟩
  · intro i j hij
    exact (List.pairwise_iff_get.mp hs) _ _ hij
  · intro i
    have hi : i.val < (xs.map alternatingBit).length := by simp [hn]
    have h := List.getElem_of_eq hu hi
    simpa [f,alternating,List.get_eq_getElem] using h
theorem accepted_isRoot {K n : ℕ} {u : Fin n → Bit}
    (hu : acceptsFrom K initial (List.ofFn u)) : IsRoot alternating u := by
  obtain ⟨v,hv,hh⟩ := compatible_of_mem (List.ofFn u) [] hu
  rw [List.append_nil] at hv
  obtain ⟨xs,ys,hpx,hpy,hd,hx,hy,hbx,hby⟩ := (hv ▸ hh).trace
  have hbound : (List.ofFn u).length+(List.ofFn u).length=2*n := by simp; omega
  obtain ⟨f,hf,hfx,hfu⟩ := trace_embedding hpx hx (by simpa only [hbound] using hbx)
  obtain ⟨g,hg,hgy,hgu⟩ := trace_embedding hpy hy (by simpa only [hbound] using hby)
  let S := Finset.univ.image f
  let T := Finset.univ.image g
  have hS : S.card=n := by simp [S,Finset.card_image_of_injective _ hf.injective]
  have hT : T.card=n := by simp [T,Finset.card_image_of_injective _ hg.injective]
  have fm (i : Fin n) : f i∈S := Finset.mem_image_of_mem f (Finset.mem_univ _)
  have gm (i : Fin n) : g i∈T := Finset.mem_image_of_mem g (Finset.mem_univ _)
  refine ⟨S,T,hS,hT,Finset.disjoint_left.mpr ?_,?_,?_⟩
  · intro y hy₁ hy₂
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hy₂
    exact (List.disjoint_left.mp hd (hfx i)) (he ▸ hgy j)
  · rw [← Finset.orderEmbOfFin_unique hS fm hf]
    exact hfu
  · rw [← Finset.orderEmbOfFin_unique hT gm hg]
    exact hgu
def language (K n : ℕ) (S : State) : Finset (Fin n → Bit) :=
  Finset.univ.filter fun u => acceptsFrom K S (List.ofFn u)
def acceptedCount (K n : ℕ) : ℕ := (language K n initial).card
theorem acceptedCount_le_numRoots (K n : ℕ) :
    acceptedCount K n ≤ numRoots (alternating (n:=n)) := by
  rw [acceptedCount,←Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  intro u hu
  exact accepted_isRoot (Finset.mem_filter.mp hu).2
def countFrom (K : ℕ) : ℕ → State → ℕ
  | 0,S => if []∈S then 1 else 0
  | n+1,S => countFrom K n (advance K S 0) + countFrom K n (advance K S 1)
private def consEmbedding (n : ℕ) (b : Bit) :
    (Fin n → Bit) ↪ (Fin (n+1) → Bit) where
  toFun := fun u => Fin.cons (α:=fun _ => Bit) b u
  inj' := fun _ _ h => funext fun i => by simpa using congrFun h i.succ
private theorem cons_mem_language (K n : ℕ) (S : State) (b : Bit) (u : Fin n → Bit) :
    consEmbedding n b u ∈ language K (n+1) S ↔
      u ∈ language K n (advance K S b) := by
  unfold language
  rw [Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  change acceptsFrom K S (List.ofFn (Fin.cons (α:=fun _ => Bit) b u)) ↔
    acceptsFrom K (advance K S b) (List.ofFn u)
  simp only [acceptsFrom,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.foldl_cons]
private theorem language_succ (K n : ℕ) (S : State) :
    language K (n+1) S =
      (language K n (advance K S 0)).map (consEmbedding n 0) ∪
      (language K n (advance K S 1)).map (consEmbedding n 1) := by
  ext u
  rw [Finset.mem_union,Finset.mem_map,Finset.mem_map]
  constructor
  · intro hu
    let tail := fun i : Fin n => u i.succ
    have hc : consEmbedding n (u 0) tail = u := by
      exact Fin.cons_self_tail u
    rcases (by decide : ∀ b : Bit, b=0 ∨ b=1) (u 0) with h|h
    · rw [h] at hc
      exact Or.inl ⟨tail,(cons_mem_language ..).mp (hc ▸ hu),hc⟩
    · rw [h] at hc
      exact Or.inr ⟨tail,(cons_mem_language ..).mp (hc ▸ hu),hc⟩
  · rintro (⟨tail,h,he⟩|⟨tail,h,he⟩)
    · exact he ▸ (cons_mem_language ..).mpr h
    · exact he ▸ (cons_mem_language ..).mpr h
private theorem language_disjoint (K n : ℕ) (S : State) :
    Disjoint ((language K n (advance K S 0)).map (consEmbedding n 0))
      ((language K n (advance K S 1)).map (consEmbedding n 1)) := by
  refine Finset.disjoint_left.mpr fun w h₀ h₁ => ?_
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp h₀
  obtain ⟨v,_,he⟩ := Finset.mem_map.mp h₁
  have hh := congrFun he 0
  change Fin.cons (α:=fun _ => Bit) 1 v 0 = Fin.cons (α:=fun _ => Bit) 0 u 0 at hh
  rw [Fin.cons_zero,Fin.cons_zero] at hh
  exact (by decide : (1:Bit)≠0) hh
theorem countFrom_eq_card (K n : ℕ) (S : State) :
    countFrom K n S = (language K n S).card := by
  induction n generalizing S with
  | zero =>
    by_cases h : []∈S <;> simp [countFrom,language,acceptsFrom,h]
  | succ n ih =>
    rw [countFrom,language_succ,Finset.card_union_of_disjoint (language_disjoint K n S),
      Finset.card_map,Finset.card_map,ih,ih]
theorem countFrom_initial_le_numRoots (K n : ℕ) :
    countFrom K n initial ≤ numRoots (alternating (n:=n)) := by
  rw [countFrom_eq_card]
  exact acceptedCount_le_numRoots K n
private theorem advance_mono (K : ℕ) {S T : State} (h : S⊆T) (b : Bit) :
    advance K S b ⊆ advance K T b := by
  intro q hq
  obtain ⟨r,hr,hq⟩ := Finset.mem_biUnion.mp hq
  exact Finset.mem_biUnion.mpr ⟨r,h hr,hq⟩
private theorem countFrom_mono (K n : ℕ) {S T : State} (h : S⊆T) :
    countFrom K n S ≤ countFrom K n T := by
  induction n generalizing S T with
  | zero =>
    by_cases hS : []∈S
    · simp [countFrom,hS,h hS]
    · simp [countFrom,hS]
  | succ n ih =>
    simp only [countFrom]
    exact Nat.add_le_add (ih (advance_mono K h 0)) (ih (advance_mono K h 1))
def graphCount {α : Type} (edge : α → Bit → Option α) (final : α → Bool) : ℕ → α → ℕ
  | 0,i => if final i then 1 else 0
  | n+1,i => ((edge i 0).elim 0 (graphCount edge final n)) +
    ((edge i 1).elim 0 (graphCount edge final n))
theorem graphCount_le_countFrom {α : Type} (K n : ℕ)
    (edge : α → Bit → Option α) (final : α → Bool) (queues : α → State)
    (edge_sound : ∀ i b j, edge i b=some j → queues j ⊆ advance K (queues i) b)
    (final_sound : ∀ i, final i=true → []∈queues i) (i : α) :
    graphCount edge final n i ≤ countFrom K n (queues i) := by
  induction n generalizing i with
  | zero =>
    by_cases h : final i=true
    · simp [graphCount,countFrom,h,final_sound i h]
    · simp [graphCount,h]
  | succ n ih =>
    have step (b : Bit) :
        (edge i b).elim 0 (graphCount edge final n) ≤ countFrom K n (advance K (queues i) b) := by
      cases h : edge i b with
      | none => exact Nat.zero_le _
      | some j => exact (ih j).trans (countFrom_mono K n (edge_sound i b j h))
    exact Nat.add_le_add (step 0) (step 1)
theorem graphCount_le_numRoots {α : Type} (K n : ℕ)
    (edge : α → Bit → Option α) (final : α → Bool) (queues : α → State)
    (edge_sound : ∀ i b j, edge i b=some j → queues j ⊆ advance K (queues i) b)
    (final_sound : ∀ i, final i=true → []∈queues i) (start : α)
    (initial_sound : queues start ⊆ initial) :
    graphCount edge final n start ≤ numRoots (alternating (n:=n)) :=
  (graphCount_le_countFrom K n edge final queues edge_sound final_sound start).trans
    ((countFrom_mono K n initial_sound).trans (countFrom_initial_le_numRoots K n))
def successorWeight {α : Type} (edge : α → Bit → Option α)
    (weight : α → ℕ) (i : α) : ℕ :=
  (edge i 0).elim 0 weight + (edge i 1).elim 0 weight
theorem scaled_graph_count_lower {α : Type} (edge : α → Bit → Option α)
    (final : α → Bool) (p q unit : ℕ) (weights : ℕ → α → ℕ)
    (base : ∀ i, weights 0 i ≤ if final i then unit else 0)
    (step : ∀ n i, p * weights (n+1) i ≤ q * successorWeight edge (weights n) i)
    (n : ℕ) (i : α) :
    p^n * weights n i ≤ unit * q^n * graphCount edge final n i := by
  induction n generalizing i with
  | zero =>
    have h := base i
    by_cases hfin : final i=true <;> simpa [graphCount,hfin] using h
  | succ n ih =>
    have edge_bound (b : Bit) :
        p^n * (edge i b).elim 0 (weights n) ≤
          unit*q^n * (edge i b).elim 0 (graphCount edge final n) := by
      cases h : edge i b with
      | none => simp
      | some j => exact ih j
    have sum_bound : p^n * successorWeight edge (weights n) i ≤
        unit*q^n * graphCount edge final (n+1) i := by
      simpa only [successorWeight,graphCount,mul_add] using
        Nat.add_le_add (edge_bound 0) (edge_bound 1)
    calc
      _ = p^n * (p * weights (n+1) i) := by rw [pow_succ,mul_assoc]
      _ ≤ p^n * (q * successorWeight edge (weights n) i) := Nat.mul_le_mul_left _ (step n i)
      _ = q * (p^n * successorWeight edge (weights n) i) := by ac_rfl
      _ ≤ q * (unit*q^n * graphCount edge final (n+1) i) :=
        Nat.mul_le_mul_left _ sum_bound
      _ = _ := by rw [pow_succ]; ac_rfl
theorem weighted_graph_le_numRoots {α : Type} (K n : ℕ)
    (edge : α → Bit → Option α) (final : α → Bool) (queues : α → State)
    (edge_sound : ∀ i b j, edge i b=some j → queues j ⊆ advance K (queues i) b)
    (final_sound : ∀ i, final i=true → []∈queues i) (start : α)
    (initial_sound : queues start ⊆ initial)
    (p q unit : ℕ) (hu : 0 < unit) (weights : ℕ → α → ℕ)
    (base : ∀ i, weights 0 i ≤ if final i then unit else 0)
    (step : ∀ m i, p * weights (m+1) i ≤ q * successorWeight edge (weights m) i)
    (enough : unit ≤ weights n start) :
    p^n ≤ q^n * numRoots (alternating (n:=n)) := by
  have h := scaled_graph_count_lower edge final p q unit weights base step n start
  have h' := (Nat.mul_le_mul_left (p^n) enough).trans h
  rw [mul_comm (p^n), mul_assoc unit] at h'
  exact (Nat.le_of_mul_le_mul_left h' hu).trans (Nat.mul_le_mul_left _
    (graphCount_le_numRoots K n edge final queues edge_sound final_sound start initial_sound))
def suffix (u : List Bit) (l : ℕ) : List Bit := u.drop (u.length-l)
def decodeWidths (u : List Bit) (M : Finset ℕ) : State :=
  M.image (suffix u)
private theorem suffix_zero (u : List Bit) : suffix u 0=[] := by simp [suffix]
private theorem suffix_length {u : List Bit} {l : ℕ} (h : l≤u.length) :
    (suffix u l).length=l := by
  simp only [suffix,List.length_drop]
  omega
private theorem suffix_push {u : List Bit} {l : ℕ} (h : l≤u.length) (b : Bit) :
    suffix (u++[b]) (l+1)=suffix u l++[b] := by
  unfold suffix
  simp only [List.length_append,List.length_singleton]
  rw [show u.length+1-(l+1)=u.length-l by omega,List.drop_append,
    show u.length-l-u.length=0 by omega,List.drop_zero]
private theorem suffix_pop {u : List Bit} {l : ℕ} (h : l+1≤u.length) :
    (suffix u (l+1)).tail=suffix u l := by
  simp only [suffix,List.tail_drop]
  congr 1
  omega
private theorem suffix_suffix {u : List Bit} {K l : ℕ} (h : l≤K) :
    suffix (suffix u K) l=suffix u l := by
  simp only [suffix,List.length_drop,List.drop_drop]
  congr 1
  omega
def popWidths (u : List Bit) : ℕ → Finset ℕ
  | 0 => {0}
  | l+1 => insert (l+1) (if (suffix u (l+1)).head?=some (alternatingBit (l+1))
      then popWidths u l else ∅)
private theorem popWidths_le (u : List Bit) {l r : ℕ} (h : r∈popWidths u l) : r≤l := by
  induction l with
  | zero =>
    have : r=0 := by simpa [popWidths] using h
    omega
  | succ l ih =>
    rw [popWidths,Finset.mem_insert] at h
    rcases h with rfl|h
    · exact le_rfl
    · split at h
      · exact (ih h).trans (Nat.le_succ _)
      · exact (Finset.notMem_empty _ h).elim
theorem decode_popWidths (u : List Bit) {l : ℕ} (hl : l≤u.length) :
    decodeWidths u (popWidths u l)=popTargets (suffix u l) := by
  induction l with
  | zero => simp [decodeWidths,popWidths,suffix_zero,popTargets]
  | succ l ih =>
    have hlen := suffix_length hl
    have hh := suffix_pop hl
    cases he : suffix u (l+1) with
    | nil => simp [he] at hlen
    | cons b q =>
      have hq : q.length=l := by simpa [he] using hlen
      have hs : suffix u l=q := by simpa [he] using hh.symm
      unfold decodeWidths at *
      rw [popWidths,Finset.image_insert,he,popTargets,hq]
      have hrec : Finset.image (suffix u) (popWidths u l)=popTargets q :=
        (ih (by omega)).trans (congrArg popTargets hs)
      by_cases hg : b=alternatingBit (l+1) <;> simp [hg,hrec]
def advanceWidths (K : ℕ) (u : List Bit) (M : Finset ℕ) (b : Bit) : Finset ℕ :=
  M.biUnion fun l => if l < K ∧ b=alternatingBit l then popWidths (u++[b]) (l+1) else ∅
theorem decode_advanceWidths (K : ℕ) (u : List Bit) (M : Finset ℕ) (b : Bit)
    (bounds : ∀ l∈M, l≤u.length) :
    decodeWidths (u++[b]) (advanceWidths K u M b) =
      advance K (decodeWidths u M) b := by
  unfold decodeWidths advanceWidths advance
  rw [Finset.biUnion_image,Finset.image_biUnion]
  apply Finset.biUnion_congr rfl
  intro l hl
  have hb := bounds l hl
  rw [suffix_length hb,←suffix_push hb b]
  split
  · exact decode_popWidths (u++[b]) (by simp; omega)
  · simp
theorem decode_compact_advance (K : ℕ) (u : List Bit) (M : Finset ℕ) (b : Bit)
    (bounds : ∀ l∈M, l≤u.length) :
    decodeWidths (suffix (u++[b]) K) (advanceWidths K u M b) =
      advance K (decodeWidths u M) b := by
  rw [←decode_advanceWidths K u M b bounds]
  unfold decodeWidths
  apply Finset.image_congr
  intro l hl
  obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hl
  split at hr
  next hc => exact suffix_suffix ((popWidths_le _ hr).trans (by omega))
  next => exact (Finset.notMem_empty _ hr).elim
theorem decode_accepted_iff_zero_width (u : List Bit) (M : Finset ℕ)
    (bounds : ∀ l∈M, l≤u.length) : []∈decodeWidths u M ↔ 0∈M := by
  constructor
  · intro hm
    obtain ⟨l,hl,he⟩ := Finset.mem_image.mp hm
    have hz := congrArg List.length he
    rw [suffix_length (bounds l hl),List.length_nil] at hz
    exact hz ▸ hl
  · intro hm
    exact Finset.mem_image.mpr ⟨0,hm,suffix_zero u⟩
def popMask (u : List Bit) : ℕ → Finset ℕ → Finset ℕ
  | 0,M => M
  | l+1,M => popMask u l
      (if l+1∈M ∧ (suffix u (l+1)).head?=some (alternatingBit (l+1))
        then insert l M else M)
private theorem active_mem_popWidths (u : List Bit) (l : ℕ) : l∈popWidths u l := by
  cases l <;> simp [popWidths]
theorem mem_popMask (u : List Bit) (K : ℕ) (M : Finset ℕ) (r : ℕ) :
    r∈popMask u K M ↔ r∈M ∨ ∃ l∈M, l≤K ∧ r∈popWidths u l := by
  induction K generalizing M with
  | zero =>
    simp only [popMask,nonpos_iff_eq_zero]
    constructor
    · exact Or.inl
    · rintro (hr|⟨l,hl,rfl,hr⟩)
      · exact hr
      · have : r=0 := by simpa [popWidths] using hr
        exact this ▸ hl
  | succ k ih =>
    by_cases h : k+1∈M ∧ (suffix u (k+1)).head?=some (alternatingBit (k+1))
    · have hpop : popWidths u (k+1)=insert (k+1) (popWidths u k) := by
        simp only [popWidths,if_pos h.2]
      simp only [popMask,if_pos h,ih,Finset.mem_insert]
      constructor
      · rintro ((he|hr)|⟨l,(he|hl),hle,hr⟩)
        · subst r
          exact Or.inr ⟨k+1,h.1,le_rfl,by
            rw [hpop]
            exact Finset.mem_insert_of_mem (active_mem_popWidths u k)⟩
        · exact Or.inl hr
        · subst l
          exact Or.inr ⟨k+1,h.1,le_rfl,by rw [hpop]; exact Finset.mem_insert_of_mem hr⟩
        · exact Or.inr ⟨l,hl,by omega,hr⟩
      · rintro (hr|⟨l,hl,hle,hr⟩)
        · exact Or.inl (Or.inr hr)
        · by_cases he : l=k+1
          · subst l
            rw [hpop,Finset.mem_insert] at hr
            rcases hr with rfl|hr
            · exact Or.inl (Or.inr h.1)
            · exact Or.inr ⟨k,Or.inl rfl,le_rfl,hr⟩
          · exact Or.inr ⟨l,Or.inr hl,by omega,hr⟩
    · simp only [popMask,if_neg h,ih]
      constructor
      · rintro (hr|⟨l,hl,hle,hr⟩)
        · exact Or.inl hr
        · exact Or.inr ⟨l,hl,by omega,hr⟩
      · rintro (hr|⟨l,hl,hle,hr⟩)
        · exact Or.inl hr
        · by_cases he : l=k+1
          · subst l
            have hn : ¬((suffix u (k+1)).head?=some (alternatingBit (k+1))) := fun hc => h ⟨hl,hc⟩
            have : r=k+1 := by simpa [popWidths,hn] using hr
            exact Or.inl (this ▸ hl)
          · exact Or.inr ⟨l,hl,by omega,hr⟩
private def pushedMask (K : ℕ) (M : Finset ℕ) (b : Bit) : Finset ℕ :=
  (M.filter fun l => l<K ∧ b=alternatingBit l).image (·+1)
theorem descending_advanceWidths (K : ℕ) (u : List Bit) (M : Finset ℕ) (b : Bit) :
    popMask (u++[b]) K (pushedMask K M b) = advanceWidths K u M b := by
  have pushes (r : ℕ) : r∈pushedMask K M b ↔
      ∃ l∈M, l<K ∧ b=alternatingBit l ∧ l+1=r := by
    simp [pushedMask,and_assoc]
  ext r
  constructor
  · intro hm
    rw [mem_popMask] at hm
    rcases hm with he|⟨d,hd,_,hr⟩
    · obtain ⟨l,hl,hk,hb,rfl⟩ := (pushes r).mp he
      apply Finset.mem_biUnion.mpr
      exact ⟨l,hl,by simpa only [if_pos (show l<K ∧ b=alternatingBit l from ⟨hk,hb⟩)] using active_mem_popWidths (u++[b]) (l+1)⟩
    · obtain ⟨l,hl,hk,hb,rfl⟩ := (pushes d).mp hd
      exact Finset.mem_biUnion.mpr ⟨l,hl,by simpa only [if_pos (show l<K ∧ b=alternatingBit l from ⟨hk,hb⟩)] using hr⟩
  · intro hr
    obtain ⟨l,hl,hh⟩ := Finset.mem_biUnion.mp hr
    split at hh
    next hc => exact (mem_popMask _ _ _ _).mpr (Or.inr
      ⟨l+1,(pushes _).mpr ⟨l,hl,hc.1,hc.2,rfl⟩,by omega,hh⟩)
    next => exact (Finset.notMem_empty _ hh).elim
structure WidthState where
  word : List Bit
  mask : Finset ℕ
namespace WidthState
def valid (S : WidthState) : Prop := ∀ l∈S.mask, l≤S.word.length
def initial : WidthState := ⟨[],{0}⟩
def advance (K : ℕ) (S : WidthState) (b : Bit) : WidthState :=
  let word := S.word++[b]
  let M := popMask word K (pushedMask K S.mask b)
  ⟨suffix word (M.sup id),M⟩
def decode (S : WidthState) : State := decodeWidths S.word S.mask
theorem initial_valid : initial.valid := by simp [initial,valid]
theorem decode_initial : initial.decode = OMA.ShuffleFIFOLower.initial := by
  simp [decode,decodeWidths,initial,OMA.ShuffleFIFOLower.initial,suffix_zero]
private theorem advance_bound (K : ℕ) {S : WidthState} (hv : S.valid) (b : Bit) :
    ∀ l∈(S.advance K b).mask, l ≤ (S.word++[b]).length := by
  intro l hl
  change l ∈ popMask (S.word++[b]) K (pushedMask K S.mask b) at hl
  rw [descending_advanceWidths] at hl
  obtain ⟨q,hq,hb⟩ := Finset.mem_biUnion.mp hl
  split at hb
  · have := hv q hq
    have := popWidths_le _ hb
    simp
    omega
  · exact (Finset.notMem_empty _ hb).elim
theorem advance_valid (K : ℕ) {S : WidthState} (hv : S.valid) (b : Bit) :
    (S.advance K b).valid := by
  let M := (S.advance K b).mask
  have hb : M.sup id ≤ (S.word++[b]).length := Finset.sup_le (advance_bound K hv b)
  intro l hl
  change l≤(suffix (S.word++[b]) (M.sup id)).length
  rw [suffix_length hb]
  exact Finset.le_sup (f:=id) hl
theorem decode_advance (K : ℕ) {S : WidthState} (hv : S.valid) (b : Bit) :
    (S.advance K b).decode = OMA.ShuffleFIFOLower.advance K S.decode b := by
  let M := (S.advance K b).mask
  change decodeWidths (suffix (S.word++[b]) (M.sup id)) M =
    OMA.ShuffleFIFOLower.advance K S.decode b
  have htrim : decodeWidths (suffix (S.word++[b]) (M.sup id)) M =
      decodeWidths (S.word++[b]) M := by
    unfold decodeWidths
    apply Finset.image_congr
    intro l hl
    exact suffix_suffix (Finset.le_sup (f:=id) hl)
  rw [htrim]
  change decodeWidths (S.word++[b]) (popMask (S.word++[b]) K (pushedMask K S.mask b)) =
    OMA.ShuffleFIFOLower.advance K S.decode b
  rw [descending_advanceWidths,decode_advanceWidths K S.word S.mask b hv]
  rfl
def countFrom (K : ℕ) : ℕ → WidthState → ℕ
  | 0,S => if 0∈S.mask then 1 else 0
  | n+1,S => countFrom K n (S.advance K 0) + countFrom K n (S.advance K 1)
theorem countFrom_eq (K n : ℕ) {S : WidthState} (hv : S.valid) :
    countFrom K n S = OMA.ShuffleFIFOLower.countFrom K n S.decode := by
  induction n generalizing S with
  | zero =>
    simp only [countFrom,OMA.ShuffleFIFOLower.countFrom,
      decode,decode_accepted_iff_zero_width _ _ hv]
  | succ n ih =>
    rw [countFrom,OMA.ShuffleFIFOLower.countFrom,ih (advance_valid K hv 0),
      ih (advance_valid K hv 1),decode_advance K hv 0,decode_advance K hv 1]
theorem initialCount_le_numRoots (K n : ℕ) :
    countFrom K n initial ≤ numRoots (alternating (n:=n)) := by
  rw [countFrom_eq K n initial_valid,decode_initial]
  exact countFrom_initial_le_numRoots K n
end WidthState
theorem reachable_final_of_rank {α : Type} (edge : α → Bit → Option α)
    (final live : α → Bool) (rank : α → ℕ)
    (progress : ∀ i, live i=true → final i=true ∨
      ∃ b j, edge i b=some j ∧ live j=true ∧ rank j<rank i)
    (i : α) (hi : live i=true) :
    ∃ d≤rank i, 0<graphCount edge final d i := by
  rcases progress i hi with hf|⟨b,j,he,hj,hlt⟩
  · exact ⟨0,Nat.zero_le _,by simp [graphCount,hf]⟩
  · obtain ⟨d,hd,hpos⟩ := reachable_final_of_rank edge final live rank progress j hj
    refine ⟨d+1,by omega,?_⟩
    rcases (by decide : ∀ b : Bit, b=0 ∨ b=1) b with rfl|rfl <;>
      simp only [graphCount,he,Option.elim_some] <;> omega
termination_by rank i
def windowCount {α : Type} (edge : α → Bit → Option α) (final : α → Bool)
    (M n : ℕ) (i : α) : ℕ :=
  ∑ d ∈ Finset.range (M+1), graphCount edge final (n+d) i
private theorem windowCount_succ {α : Type} (edge : α → Bit → Option α)
    (final : α → Bool) (M n : ℕ) (i : α) :
    windowCount edge final M (n+1) i = successorWeight edge (windowCount edge final M n) i := by
  have he (d : ℕ) : graphCount edge final (n+1+d) i =
      successorWeight edge (graphCount edge final (n+d)) i := by
    rw [show n+1+d=n+d+1 by omega]
    rfl
  simp only [windowCount,he,successorWeight,Finset.sum_add_distrib]
  cases edge i 0 <;> cases edge i 1 <;> simp [windowCount]
theorem stationary_graph_growth {α : Type}
    (edge : α → Bit → Option α) (final : α → Bool) (weight : α → ℕ)
    (p q U M : ℕ) (bounded : ∀ i, weight i≤U)
    (local_bound : ∀ i, p*weight i ≤ q*successorWeight edge weight i)
    (reach : ∀ i, 0<weight i → ∃ d≤M, 0<graphCount edge final d i)
    (n : ℕ) (i : α) :
    p^n * weight i ≤ U * q^n * windowCount edge final M n i := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero,one_mul,mul_one]
    by_cases h : weight i=0
    · simp [h]
    · obtain ⟨d,hd,hpos⟩ := reach i (by omega)
      have hd' : d ∈ Finset.range (M+1) := Finset.mem_range.mpr (by omega)
      have hsum : graphCount edge final d i ≤ windowCount edge final M 0 i := by
        simpa [windowCount] using
          (Finset.single_le_sum (f:=fun d => graphCount edge final d i) (fun _ _ => Nat.zero_le _) hd')
      exact (bounded i).trans (Nat.le_mul_of_pos_right _ (hpos.trans_le hsum))
  | succ n ih =>
    have edge_bound (b : Bit) :
        p^n * (edge i b).elim 0 weight ≤
          U*q^n * (edge i b).elim 0 (windowCount edge final M n) := by
      cases h : edge i b with
      | none => simp
      | some j => exact ih j
    have sum_bound : p^n * successorWeight edge weight i ≤
        U*q^n * windowCount edge final M (n+1) i := by
      simpa only [windowCount_succ,successorWeight,mul_add] using
        Nat.add_le_add (edge_bound 0) (edge_bound 1)
    calc
      _ = p^n*(p*weight i) := by rw [pow_succ,mul_assoc]
      _ ≤ p^n*(q*successorWeight edge weight i) := Nat.mul_le_mul_left _ (local_bound i)
      _ = q*(p^n*successorWeight edge weight i) := by ac_rfl
      _ ≤ q*(U*q^n*windowCount edge final M (n+1) i) := Nat.mul_le_mul_left _ sum_bound
      _ = _ := by rw [pow_succ]; ac_rfl
theorem stationary_root_growth {α : Type} (K : ℕ)
    (edge : α → Bit → Option α) (final live : α → Bool) (rank : α → ℕ)
    (queues : α → State)
    (edge_sound : ∀ i b j, edge i b=some j → queues j ⊆ advance K (queues i) b)
    (final_sound : ∀ i, final i=true → []∈queues i)
    (start : α) (initial_sound : queues start ⊆ initial)
    (weight : α → ℕ) (p q U M : ℕ) (bounded : ∀ i, weight i≤U)
    (local_bound : ∀ i, p*weight i ≤ q*successorWeight edge weight i)
    (rank_bound : ∀ i, 0<weight i → live i=true ∧ rank i≤M)
    (progress : ∀ i, live i=true → final i=true ∨
      ∃ b j, edge i b=some j ∧ live j=true ∧ rank j<rank i)
    (n : ℕ) :
    p^n * weight start ≤ U*q^n *
      ∑ d ∈ Finset.range (M+1), numRoots (alternating (n:=n+d)) := by
  have reach (i : α) (hi : 0<weight i) : ∃ d≤M, 0<graphCount edge final d i := by
    obtain ⟨hd,hM⟩ := rank_bound i hi
    obtain ⟨d,hdr,hpos⟩ := reachable_final_of_rank edge final live rank progress i hd
    exact ⟨d,hdr.trans hM,hpos⟩
  apply (stationary_graph_growth edge final weight p q U M bounded local_bound reach n start).trans
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum fun d _ =>
    graphCount_le_numRoots K (n+d) edge final queues edge_sound final_sound start initial_sound
end OMA.ShuffleFIFOLower
namespace OMA.ShuffleFIFOLower.Table
open OMA.S_oeis_a384728
structure Row where
  code : ℕ
  zero : ℕ
  one : ℕ
  weight : ℕ
  rankCode : ℕ
  deriving Inhabited
def unpack (K c : ℕ) : WidthState :=
  let M := (Finset.range (K+1)).filter (fun i => c.testBit i)
  let L := M.sup id
  ⟨(List.range L).map fun i => if c.testBit (K+1+(L-1-i)) then 1 else 0,M⟩
theorem unpack_valid (K c : ℕ) : (unpack K c).valid := by
  intro l hl
  simp only [unpack,List.length_map,List.length_range]
  exact Finset.le_sup (f:=id) hl
abbrev Rows (N : ℕ) := Fin N → Row
variable {N : ℕ} (T : Rows N)
def target (i : Fin N) (b : Bit) : Option (Fin N) :=
  let j := if b=0 then (T i).zero else (T i).one
  if h : j<N then some ⟨j,h⟩ else none
def width (K : ℕ) (i : Fin N) : WidthState := unpack K (T i).code
def weight (i : Fin N) : ℕ := (T i).weight
def final (K : ℕ) (i : Fin N) : Bool := decide (0∈(width T K i).mask)
def live (i : Fin N) : Bool := decide (0<(T i).rankCode)
def rank (i : Fin N) : ℕ := (T i).rankCode-1
def transitionOK (K : ℕ) (i : Fin N) (b : Bit) : Bool :=
  match target T i b with
  | none => true
  | some j =>
    let S := (width T K i).advance K b
    let V := width T K j
    decide (S.word=V.word ∧ S.mask=V.mask)
def lowerRankOK (i : Fin N) (b : Bit) : Bool :=
  match target T i b with
  | none => false
  | some j => live T j && decide (rank T j<rank T i)
def checkRow (K p q U M : ℕ) (i : Fin N) : Bool :=
  transitionOK T K i 0 && transitionOK T K i 1 &&
  decide (weight T i≤U) &&
  decide (p*weight T i ≤ q*successorWeight (target T) (weight T) i) &&
  decide (0<weight T i → live T i=true ∧ rank T i≤M) &&
  (!live T i || final T K i || lowerRankOK T i 0 || lowerRankOK T i 1)
private theorem before_decode {S V : WidthState}
    (hw : S.word=V.word) (hm : S.mask=V.mask) : S=V := by
  cases S
  cases V
  simp_all
private theorem target_ok {K : ℕ} {i j : Fin N} {b : Bit}
    (check : transitionOK T K i b=true) (ht : target T i b=some j) :
    (width T K j).decode ⊆ advance K (width T K i).decode b := by
  have check' : ((width T K i).advance K b).word=(width T K j).word ∧
      ((width T K i).advance K b).mask=(width T K j).mask := by
    simpa [transitionOK,ht] using check
  have hv : (width T K i).valid := unpack_valid K (T i).code
  rw [← WidthState.decode_advance K hv b,before_decode check'.1 check'.2]
private theorem lowerRank_ok {i : Fin N} {b : Bit}
    (h : lowerRankOK T i b=true) :
    ∃ j, target T i b=some j ∧ live T j=true ∧ rank T j<rank T i := by
  unfold lowerRankOK at h
  split at h
  next => contradiction
  next j htarget =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨j,htarget,h.1,h.2⟩
theorem checked_stationary_root_growth (K p q U M : ℕ) (start : Fin N)
    (initial_check : width T K start=WidthState.initial)
    (checks : ∀ i, checkRow T K p q U M i=true) (n : ℕ) :
    p^n * weight T start ≤ U*q^n *
      ∑ d ∈ Finset.range (M+1), numRoots (alternating (n:=n+d)) := by
  have checks' (i : Fin N) :
      transitionOK T K i 0=true ∧ transitionOK T K i 1=true ∧
      weight T i≤U ∧ p*weight T i≤q*successorWeight (target T) (weight T) i ∧
      (0<weight T i → live T i=true ∧ rank T i≤M) ∧
      (!live T i || final T K i || lowerRankOK T i 0 || lowerRankOK T i 1)=true := by
    have h := checks i
    simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at h
    tauto
  have edge_sound (i : Fin N) (b : Bit) (j : Fin N) (he : target T i b=some j) :
      (width T K j).decode ⊆ advance K (width T K i).decode b := by
    rcases (by decide : ∀ b : Bit, b=0 ∨ b=1) b with rfl|rfl
    · exact target_ok T (checks' i).1 he
    · exact target_ok T (checks' i).2.1 he
  have final_sound (i : Fin N) (hf : final T K i=true) : []∈(width T K i).decode :=
    (decode_accepted_iff_zero_width _ _ (unpack_valid K (T i).code)).mpr (of_decide_eq_true hf)
  have initial_sound : (width T K start).decode ⊆ initial := by
    rw [initial_check,WidthState.decode_initial]
  have progress (i : Fin N) (hl : live T i=true) : final T K i=true ∨
      ∃ b j, target T i b=some j ∧ live T j=true ∧ rank T j<rank T i := by
    have hp := (checks' i).2.2.2.2.2
    rw [hl,Bool.not_true,Bool.false_or] at hp
    simp only [Bool.or_eq_true] at hp
    rcases hp with (hf|h₀)|h₁
    · exact Or.inl hf
    · obtain ⟨j,hj,hjl,hjr⟩ := lowerRank_ok T h₀
      exact Or.inr ⟨0,j,hj,hjl,hjr⟩
    · obtain ⟨j,hj,hjl,hjr⟩ := lowerRank_ok T h₁
      exact Or.inr ⟨1,j,hj,hjl,hjr⟩
  exact stationary_root_growth K (target T) (final T K) (live T) (rank T)
    (fun i => (width T K i).decode) edge_sound final_sound start initial_sound
    (weight T) p q U M (fun i => (checks' i).2.2.1) (fun i => (checks' i).2.2.2.1)
    (fun i => (checks' i).2.2.2.2.1) progress n
end OMA.ShuffleFIFOLower.Table
namespace OMA.ShuffleStationaryCompare
private theorem powers_dominate {A D : ℕ} (hD : 0<D) (hAD : D<A) (C R : ℕ) :
    ∃ t≥R, C*D^t < A^t := by
  have lower (t : ℕ) : D^t*(D+t)≤D*A^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep : D*(D+(t+1)) ≤ A*(D+t) := calc
        _ = D*(D+t)+D := by ring
        _ ≤ D*(D+t)+(D+t) := Nat.add_le_add_left (Nat.le_add_right D t) _
        _ = (D+1)*(D+t) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      calc
        _ = D^t*(D*(D+(t+1))) := by rw [pow_succ,mul_assoc]
        _ ≤ D^t*(A*(D+t)) := Nat.mul_le_mul_left _ hstep
        _ = A*(D^t*(D+t)) := by ac_rfl
        _ ≤ A*(D*A^t) := Nat.mul_le_mul_left _ ih
        _ = D*(A^t*A) := by ac_rfl
        _ = _ := by rw [pow_succ]
  let t := C*D+R
  have h := lower t
  have hscale : D*(D^t*(C+1)) ≤ D*A^t := calc
    _ = D^t*(D+C*D) := by ring
    _ ≤ D^t*(D+t) := Nat.mul_le_mul_left _ (by dsimp [t]; omega)
    _ ≤ _ := h
  have hpos : 0<D^t := pow_pos hD _
  refine ⟨t,by dsimp [t]; omega,?_⟩
  apply lt_of_lt_of_le _ (Nat.le_of_mul_le_mul_left hscale hD)
  rw [Nat.mul_add,mul_one,mul_comm (D^t) C]
  omega
theorem exists_block_from_window_growth (f : ℕ → ℕ) {p q U M w L B : ℕ}
    (hq : 0<q) (hw : 0<w) (hL : 0<L) (hB : 0<B)
    (rate : q^L * B < p^L)
    (growth : ∀ n : ℕ, p^n*w ≤ U*q^n * ∑ d ∈ Finset.range (M+1), f (n+d))
    (N : ℕ) :
    ∃ n ≥ N, B^((n+L-1)/L) < f n := by
  by_contra hnot
  have hcap (n : ℕ) (hn : N≤n) : f n ≤ B^((n+L-1)/L) := by
    exact Nat.le_of_not_gt (fun h => hnot ⟨n,hn,h⟩)
  let A := p^L
  let D := q^L*B
  let C := U*(M+1)*B^(M+1)
  have hD : 0<D := Nat.mul_pos (pow_pos hq _) hB
  obtain ⟨t,ht,hextra⟩ := powers_dominate hD rate C N
  have hsum : (∑ d ∈ Finset.range (M+1), f (L*t+d)) ≤ (M+1)*B^(t+M+1) := by
    calc
      _ ≤ ∑ _d ∈ Finset.range (M+1), B^(t+M+1) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd' : d≤M := by have := Finset.mem_range.mp hd; omega
        have hx : N ≤ L*t+d := ht.trans ((Nat.le_mul_of_pos_left t hL).trans (Nat.le_add_right _ _))
        apply (hcap _ hx).trans
        apply Nat.pow_le_pow_right hB
        have hnum : L*t+d+L-1 ≤ L*(t+M+1) := calc
          _ ≤ L*t+M+L := by omega
          _ ≤ L*t+L*M+L := Nat.add_le_add_right
            (Nat.add_le_add_left (Nat.le_mul_of_pos_left M hL) _) _
          _ = _ := by ring
        exact (Nat.div_le_div_right hnum).trans_eq (Nat.mul_div_cancel_left _ hL)
      _ = _ := by simp
  have hmul : A^t*w≤C*D^t := calc
    _ = p^(L*t)*w := by rw [pow_mul]
    _ ≤ U*q^(L*t)*(∑ d ∈ Finset.range (M+1), f (L*t+d)) := growth _
    _ ≤ U*q^(L*t)*((M+1)*B^(t+M+1)) := Nat.mul_le_mul_left _ hsum
    _ = _ := by
      dsimp [C,D]
      rw [pow_mul,show t+M+1=t+(M+1) by omega,pow_add,mul_pow]
      ring
  exact (not_lt_of_ge ((Nat.le_mul_of_pos_right (A^t) hw).trans hmul)) hextra
theorem exists_power_gap_from_window_growth (f : ℕ → ℕ) {p q U M w L B : ℕ}
    (hq : 0<q) (hw : 0<w) (hL : 0<L) (hB : 0<B)
    (rate : q^L * B < p^L)
    (growth : ∀ n : ℕ, p^n*w ≤ U*q^n * ∑ d ∈ Finset.range (M+1), f (n+d))
    (N : ℕ) :
    ∃ n ≥ N, B^n < (f n)^L := by
  obtain ⟨n,hn,hh⟩ := exists_block_from_window_growth f hq hw hL hB rate growth N
  refine ⟨n,hn,?_⟩
  have hdiv := Nat.div_add_mod (n+L-1) L
  have hmod := Nat.mod_lt (n+L-1) hL
  have hm : n ≤ L*((n+L-1)/L) := by omega
  calc
    B^n ≤ B^(L*((n+L-1)/L)) := Nat.pow_le_pow_right hB hm
    _ = (B^((n+L-1)/L))^L := by rw [←pow_mul,mul_comm L]
    _ < (f n)^L := Nat.pow_lt_pow_left hh hL.ne'
end OMA.ShuffleStationaryCompare
namespace OMA.FastLower
open OMA.ShuffleFIFOLower OMA.ShuffleFIFOLower.Table
abbrev Bit2 := Fin 2
def digit (v k : ℕ) : Bit2 := if v.testBit k then 1 else 0
def pushNat (K c pm : ℕ) : ℕ := ((c % 2^K) &&& pm) <<< 1
def pushes (K : ℕ) (M : Finset ℕ) (b : Bit2) : Finset ℕ :=
  (M.filter fun l => l<K ∧ b=alternatingBit l).image (·+1)
def popNat (tail : ℕ) : ℕ → ℕ → ℕ
  | 0,m => m
  | l+1,m => popNat tail l (if m.testBit (l+1)=true ∧ digit tail l=alternatingBit (l+1)
                              then m ||| 2^l else m)
def peak : ℕ → ℕ → ℕ
  | 0,_ => 0
  | l+1,m => if m.testBit l then l else peak l m
def lowSet (n c : ℕ) := (Finset.range n).filter (fun i => c.testBit i)
theorem mem_low {n c i : ℕ} : i∈lowSet n c ↔ i<n ∧ c.testBit i=true := by simp [lowSet]
theorem peak_eq (n c : ℕ) : peak n c = (lowSet n c).sup id := by
  induction n with
  | zero => simp [peak,lowSet]
  | succ n ih =>
    by_cases h : c.testBit n=true
    · have eq : lowSet (n+1) c = insert n (lowSet n c) := by
        ext i
        simp only [mem_low,Finset.mem_insert]
        by_cases e : i=n <;> simp_all <;> omega
      rw [peak,if_pos h,eq,Finset.sup_insert]
      change n=max n ((lowSet n c).sup id)
      symm
      apply max_eq_left
      exact Finset.sup_le fun i hi => (mem_low.mp hi).1.le
    · have eq : lowSet (n+1) c = lowSet n c := by
        ext i
        simp only [mem_low]
        by_cases e : i=n <;> simp_all <;> omega
      simpa only [peak,if_neg h,eq] using ih
theorem push_test {K c pm : ℕ} {b : Bit2}
    (phase : ∀ l<K, pm.testBit l=true ↔ b=alternatingBit l) (r : ℕ) :
    r∈pushes K (lowSet (K+1) c) b ↔ (pushNat K c pm).testBit r=true := by
  simp only [pushes,Finset.mem_image,Finset.mem_filter,mem_low,pushNat]
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.succ.injEq,exists_eq_right,Nat.testBit_shiftLeft,Nat.succ_sub_one,
      Nat.testBit_and,Nat.testBit_mod_two_pow]
    by_cases h : r<K
    · have h' : r<K+1 := by omega
      simp [h,h',phase r h,and_left_comm,and_assoc]
    · simp [h]
theorem set_bit (m k i : ℕ) : (m ||| 2^k).testBit i = true ↔ i=k ∨ m.testBit i=true := by
  by_cases h : i=k
  · subst i
    simp [Nat.testBit_or,Nat.testBit_two_pow]
  · have h' : k≠i := Ne.symm h
    simp [Nat.testBit_or,Nat.testBit_two_pow,h,h']
theorem pop_correct (w : List Bit2) (tail K : ℕ) (T : Finset ℕ) (m : ℕ)
    (bits : ∀ i, i∈T ↔ m.testBit i=true)
    (bound : ∀ i∈T, i≤w.length)
    (heads : ∀ l, 0<l → l≤w.length → (suffix w l).head?=some (digit tail (l-1))) :
    (∀ i, i∈popMask w K T ↔ (popNat tail K m).testBit i=true) ∧
      ∀ i∈popMask w K T, i≤w.length := by
  induction K generalizing T m with
  | zero => exact ⟨bits,bound⟩
  | succ l ih =>
    have gate : (l+1∈T ∧ (suffix w (l+1)).head?=some (alternatingBit (l+1))) ↔
        (m.testBit (l+1)=true ∧ digit tail l=alternatingBit (l+1)) := by
      by_cases h : l+1∈T
      · have hb := (bits _).mp h
        have head := heads (l+1) (by omega) (bound _ h)
        simpa [h,hb,head]
      · constructor
        · intro z; exact (h z.1).elim
        · intro z; exact (h ((bits _).mpr z.1)).elim
    simp only [popMask,popNat]
    by_cases h : l+1∈T ∧ (suffix w (l+1)).head?=some (alternatingBit (l+1))
    · rw [if_pos h,if_pos (gate.mp h)]
      apply ih
      · intro i
        simpa only [Finset.mem_insert,set_bit,bits]
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact Nat.le_trans (by omega) (bound _ h.1)
        · exact bound _ hi
    · rw [if_neg h,if_neg (fun z => h (gate.mpr z))]
      exact ih T m bits bound
end OMA.FastLower
namespace OMA.ShuffleFIFOLower.Table.Packed
open OMA.ShuffleFIFOLower
def packedBits (L x : ℕ) : List Bit :=
  (List.range L).map fun i => if x.testBit (L-1-i) then 1 else 0
@[simp] theorem packedBits_length (L x : ℕ) : (packedBits L x).length = L := by
  simp [packedBits]
private theorem get_packedBits {L x i : ℕ} (hi : i < L) :
    (packedBits L x)[i]? = some (if x.testBit (L-1-i) then 1 else 0) := by
  rw [packedBits,List.getElem?_map,List.getElem?_range hi]
  rfl
theorem packedBits_mod (L x : ℕ) : packedBits L (x % 2^L) = packedBits L x := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < L
  · rw [get_packedBits hi,get_packedBits hi,Nat.testBit_mod_two_pow]
    simp [show L-1-i < L by omega]
  · have h := not_lt.mp hi
    rw [List.getElem?_eq_none (by simpa using h), List.getElem?_eq_none (by simpa using h)]
theorem packedBits_eq_of_mod {L x y : ℕ} (h : x % 2^L = y % 2^L) :
    packedBits L x = packedBits L y := by
  rw [← packedBits_mod L x, ← packedBits_mod L y, h]
theorem unpack_word_eq (K c : ℕ) :
    (unpack K c).word = packedBits (unpack K c).word.length (c >>> (K+1)) := by
  simp [unpack, packedBits, Nat.testBit_shiftRight]
private theorem appended_bit_zero (x : ℕ) (b : Bit) :
    (if (2*x+b.val).testBit 0 then 1 else 0 : Bit) = b := by
  have hb : b.val < 2 := b.isLt
  have h : (2*x+b.val)%2 = b.val := by omega
  rw [Nat.testBit_zero,h]
  fin_cases b <;> decide
theorem packedBits_append (L x : ℕ) (b : Bit) :
    packedBits (L+1) (2*x+b.val) = packedBits L x ++ [b] := by
  have d : (2*x+b.val)/2 = x := by
    have := b.isLt
    omega
  apply List.ext_getElem?
  intro i
  by_cases hi : i < L
  · rw [get_packedBits (by omega),List.getElem?_append_left (by simpa using hi),get_packedBits hi]
    rw [show L+1-1-i = (L-1-i)+1 by omega,Nat.testBit_add_one,d]
  · by_cases eq : i = L
    · subst i
      rw [get_packedBits (by omega),List.getElem?_append_right (by simp)]
      rw [show L+1-1-L=0 by omega, show L-(packedBits L x).length=0 by simp,
        appended_bit_zero]
      rfl
    · have hlarge : L+1 ≤ i := by omega
      rw [List.getElem?_eq_none (by simpa using hlarge),
        List.getElem?_eq_none (by simpa using hlarge)]
theorem suffix_packedBits {L l x : ℕ} (hl : l ≤ L) :
    suffix (packedBits L x) l = packedBits l x := by
  apply List.ext_getElem?
  intro i
  have hlen : (suffix (packedBits L x) l).length = l := by
    simp [suffix]
    omega
  by_cases hi : i < l
  · rw [suffix,List.getElem?_drop,packedBits_length,
      get_packedBits (show L-l+i < L by omega),get_packedBits hi]
    rw [show L-1-(L-l+i)=l-1-i by omega]
  · have h := not_lt.mp hi
    rw [List.getElem?_eq_none (by rwa [hlen]), List.getElem?_eq_none (by simpa using h)]
theorem suffix_unpacked_append (K c : ℕ) (b : Bit) {l : ℕ}
    (hl : l ≤ (unpack K c).word.length+1) :
    suffix ((unpack K c).word++[b]) l = packedBits l (2*(c >>> (K+1))+b.val) := by
  conv_lhs => rw [unpack_word_eq K c, ← packedBits_append]
  exact suffix_packedBits hl
theorem unpacked_append_head_bit (K c : ℕ) (b : Bit) {l : ℕ}
    (hpos : 0 < l) (hl : l ≤ (unpack K c).word.length+1) :
    (suffix ((unpack K c).word++[b]) l).head? =
      some (if (2*(c >>> (K+1))+b.val).testBit (l-1) then 1 else 0 : Bit) := by
  rw [suffix_unpacked_append K c b hl,List.head?_eq_getElem?,get_packedBits hpos]
  simp
theorem suffix_eq_unpack_of_mod {K c d L : ℕ} (b : Bit)
    (hlen : (unpack K d).word.length = L)
    (hl : L ≤ (unpack K c).word.length+1)
    (he : (2*(c >>> (K+1))+b.val) % 2^L = (d >>> (K+1)) % 2^L) :
    suffix ((unpack K c).word++[b]) L = (unpack K d).word := by
  calc
    _ = packedBits L (2*(c >>> (K+1))+b.val) := suffix_unpacked_append K c b hl
    _ = packedBits L (d >>> (K+1)) := packedBits_eq_of_mod he
    _ = _ := by conv_rhs => rw [unpack_word_eq K d,hlen]
end OMA.ShuffleFIFOLower.Table.Packed

namespace OMA.ShuffleRedirect
open OMA.S_oeis_a384728 OMA.ShuffleFIFOLower OMA.ShuffleFIFOLower.Table
open OMA.ShuffleFIFOLower.Table.Packed OMA.FastLower

def PhaseCorrect (K p₀ p₁ : ℕ) : Prop :=
  ∀ (i : Fin K) (b : Bit), (if b=0 then p₀ else p₁).testBit i = true ↔ b=alternatingBit i

def subStep (K zeroPhase onePhase c d : ℕ) (b : Bit) : Bool :=
  let tail := 2*(c >>> (K+1))+b.val
  let L := peak (K+1) d
  let m := d % 2^(K+1)
  let made := popNat tail K (pushNat K c (if b=0 then zeroPhase else onePhase))
  (m &&& made == m) && (tail % 2^L == (d >>> (K+1)) % 2^L)

theorem subStep_sound {K p₀ p₁ c d : ℕ} {b : Bit} (phase : PhaseCorrect K p₀ p₁)
    (checked : subStep K p₀ p₁ c d b=true) :
    (unpack K d).decode ⊆ advance K (unpack K c).decode b := by
  let tail := 2*(c >>> (K+1))+b.val
  let w := (unpack K c).word++[b]
  let T := pushes K (lowSet (K+1) c) b
  let M := popMask w K T
  let made := popNat tail K (pushNat K c (if b=0 then p₀ else p₁))
  have ok : d%2^(K+1) &&& made = d%2^(K+1) ∧
      tail % 2^(peak (K+1) d) = (d >>> (K+1)) % 2^(peak (K+1) d) := by
    simpa only [subStep,Bool.and_eq_true,beq_iff_eq] using checked
  have hb (i : ℕ) (hi : i ∈ T) : i ≤ w.length := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have hj' : j∈(unpack K c).mask := (Finset.mem_filter.mp hj).1
    have hlen := unpack_valid K c j hj'
    simpa only [w,List.length_append,List.length_singleton] using Nat.succ_le_succ hlen
  have heads (l : ℕ) (hl : 0 < l) (hu : l ≤ w.length) :
      (suffix w l).head? = some (digit tail (l-1)) := by
    exact unpacked_append_head_bit K c b hl (by simpa only [w,List.length_append,List.length_singleton] using hu)
  have hw := pop_correct w tail K T (pushNat K c (if b=0 then p₀ else p₁))
    (push_test (fun i hi => phase ⟨i,hi⟩ b)) hb heads
  have incl : lowSet (K+1) d ⊆ M := by
    intro i hi
    have h := mem_low.mp hi
    have hd : (d%2^(K+1)).testBit i = true := by simp [Nat.testBit_mod_two_pow,h.1,h.2]
    have eq := congrArg (fun z : ℕ => z.testBit i) ok.1
    have hm : made.testBit i=true := by simpa only [Nat.testBit_and,hd,Bool.true_and] using eq
    exact (hw.1 i).mpr hm
  have hu : peak (K+1) d ≤ w.length := by
    rw [peak_eq]
    exact Finset.sup_le fun i hi => hw.2 i (incl hi)
  have hlen : (unpack K d).word.length = peak (K+1) d := by
    rw [peak_eq]
    simp [unpack,lowSet]
  have hs : suffix w (peak (K+1) d) = (unpack K d).word :=
    suffix_eq_unpack_of_mod b hlen (by simpa [w] using hu) ok.2
  have full : decodeWidths w M = advance K (unpack K c).decode b := by
    have eq : M = advanceWidths K (unpack K c).word (unpack K c).mask b :=
      descending_advanceWidths K _ _ b
    rw [eq]
    exact decode_advanceWidths K _ _ b (unpack_valid K c)
  rw [← full]
  intro q hq
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
  refine Finset.mem_image.mpr ⟨i,incl hi,?_⟩
  have le : i≤peak (K+1) d := by rw [peak_eq]; exact Finset.le_sup (f:=id) hi
  rw [← hs]
  simp only [suffix,List.length_drop,List.drop_drop]
  congr 1
  omega

end OMA.ShuffleRedirect

namespace OMA.ShuffleRedirect
open OMA.S_oeis_a384728 OMA.ShuffleFIFOLower OMA.ShuffleFIFOLower.Table
open OMA.ShuffleFIFOLower.Table.Packed

variable {N : ℕ} (T : Rows N)

def subTransition (K z o : ℕ) (i : Fin N) (b : Bit) : Bool :=
  match target T i b with
  | none => true
  | some j => subStep K z o (T i).code (T j).code b

def subRow (K z o p q U M : ℕ) (i : Fin N) : Bool :=
  subTransition T K z o i 0 && subTransition T K z o i 1 &&
  decide (weight T i≤U) &&
  decide (p*weight T i ≤ q*successorWeight (target T) (weight T) i) &&
  decide (0<weight T i → live T i=true ∧ rank T i≤M) &&
  (!live T i || (T i).code.testBit 0 || lowerRankOK T i 0 || lowerRankOK T i 1)

theorem sub_stationary (K z o p q U M : ℕ) (start : Fin N) (phase : PhaseCorrect K z o)
    (initial_check : width T K start=WidthState.initial)
    (checks : ∀ i, subRow T K z o p q U M i=true) (n : ℕ) :
    p^n * weight T start ≤ U*q^n *
      ∑ d ∈ Finset.range (M+1), numRoots (alternating (n:=n+d)) := by
  have H (i : Fin N) :
      subTransition T K z o i 0=true ∧ subTransition T K z o i 1=true ∧
      weight T i≤U ∧ p*weight T i≤q*successorWeight (target T) (weight T) i ∧
      (0<weight T i → live T i=true ∧ rank T i≤M) ∧
      (!live T i || (T i).code.testBit 0 || lowerRankOK T i 0 || lowerRankOK T i 1)=true := by
    have h := checks i
    simp only [subRow,Bool.and_eq_true,decide_eq_true_eq] at h
    tauto
  have edge_sound (i : Fin N) (b : Bit) (j : Fin N) (he : target T i b=some j) :
      (width T K j).decode ⊆ advance K (width T K i).decode b := by
    have h : subTransition T K z o i b=true := by
      rcases (by decide : ∀ b : Bit, b=0 ∨ b=1) b with rfl|rfl
      · exact (H i).1
      · exact (H i).2.1
    have h' : subStep K z o (T i).code (T j).code b=true := by
      simpa only [subTransition,he] using h
    exact subStep_sound phase h'
  have final_sound (i : Fin N) (hf : (T i).code.testBit 0=true) : []∈(width T K i).decode := by
    apply (decode_accepted_iff_zero_width _ _ (unpack_valid K (T i).code)).mpr
    simpa [width,unpack] using hf
  have initial_sound : (width T K start).decode ⊆ initial := by
    rw [initial_check,WidthState.decode_initial]
  have low {i : Fin N} {b : Bit} (h : lowerRankOK T i b=true) :
      ∃ j, target T i b=some j ∧ live T j=true ∧ rank T j<rank T i := by
    unfold lowerRankOK at h
    split at h
    next => contradiction
    next j ht =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨j,ht,h.1,h.2⟩
  have progress (i : Fin N) (hl : live T i=true) : (T i).code.testBit 0=true ∨
      ∃ b j, target T i b=some j ∧ live T j=true ∧ rank T j<rank T i := by
    have hp := (H i).2.2.2.2.2
    rw [hl,Bool.not_true,Bool.false_or] at hp
    simp only [Bool.or_eq_true] at hp
    rcases hp with (hf|h₀)|h₁
    · exact Or.inl hf
    · obtain ⟨j,hj,hjl,hjr⟩ := low h₀
      exact Or.inr ⟨0,j,hj,hjl,hjr⟩
    · obtain ⟨j,hj,hjl,hjr⟩ := low h₁
      exact Or.inr ⟨1,j,hj,hjl,hjr⟩
  exact stationary_root_growth K (target T) (fun i=>(T i).code.testBit 0) (live T) (rank T)
    (fun i => (width T K i).decode) edge_sound final_sound start initial_sound
    (weight T) p q U M (fun i => (H i).2.2.1) (fun i => (H i).2.2.2.1)
    (fun i => (H i).2.2.2.2.1) progress n

end OMA.ShuffleRedirect

namespace OMA.ShuffleRedirect.Small
open OMA.S_oeis_a384728 OMA.ShuffleFIFOLower OMA.ShuffleFIFOLower.Table
def blocks : Array ℕ := #[
0x15b2a02e004800b000ae1de0802d016001a800c00dcc6003015800a400573c2a802a88c8002000280d83000501480094005f3bb0202888c8001000202df460270130000c00183b90c02588c8000800201e14c0240118016800f00dcfc0220108006400771dbb602000f8015800fc0b63600d0060015401ff2395111900f000d400401612e01d00e00050003e159b801b00d00048003a35cd801900c00004001823b4f11900b800b4005015b2a01600480030002e237e711900a800ac00541210a01488c800a800aa1de2a0130090006800300d7940030088002400173b89601088c8000000081dbb600f00700058003c23965119005800340010157de00a00480010000e237e71190040002c00141d88a00700300018000c235f91190020000c00040b45600300080004000711fe600288c80000000209371119000800000001,
0x3c4c605d88c8009000a02f13402702e0008c00583c23605b88c8008800a00d6e200d02d00254017f3bac805988c8005000802e39405802b8004c00783bb4205688c8004800805abbd11902a8003c00101f38e05400300038002c2e1280530290003400602e1740510280002c00603b81c04f88c8002800801e10a04e026805a803c00e23004c025801a401d71e31804a0248019800cc0dc2c0480238019401df1e14c0460228056803f00dcfc0440218016401f72390f1190210035401001613601d0208015000fe1623e04001f8014800fa36d5c03e01e800440078158ca03c01d8012800ea360d003a01c8002400602611803801b8001c001c33b3803688c80018002035d9a03501a00014006023b27119019802d401401647a03200e000d000be23c67119018800cc004415c2603000d000c800ba23b4f119017802b40150,
0x36d7608a01e8014401f815fb60890440052803ea370d60870430012401e0358a00850420011800e036ca20830410011401e0156a4081040004a803aa3607207f03f000a40180266c203803e8009c005c33c9c07c88c8009800a03613807b03d000940180547c007903c000780030265b607703b0007400702655607503a0006c007033a1007388c800680080263e60720388005c007c33bfc07088c80058008035c0e06f03700054018023ab911903680b5405001647c06c0208035002fe23c691190358034c0104164ae06a01f8034802fa23c41119034803340110166520680338013000ee23c571190330032c011415ae206501d8032802ea23b2711903200ad405401647a06300e002d002be23c67119031002cc014415c2606100d002c802ba1dd9c060016006a803003c2b805f88c800a000a80dc6800502f00294015f,
0x2e3940ba02b8014c01f83baa80b988c8014802001fcda0b805b8013800ec2e3720b605a8013401e02e5ba0b40598012c01e03b9c60b288c8012802005aaf7119058800f400404cac20b00578007000305aecf119057000ec00401f8120ad009000e800b05aebf119056000dc00401f7820ab007000d800bc2df440aa054800d401805af3d119054000bc00501f4aa0a7003000b800ac2e26a0a6052800b401802e112051052000ac01803b5f40a388c800a802001e0580a2050816a80f000e2220a004f806a407571e31a09e04e80698030c0e06809c04d80694075f1e2d809a04c8066803300e25a02263e0026401773c58409888c8006000881e2fe09704b00658033c0da5409504a00654077f1e10a093049015a80fc00e230091048005a407d71e31808f0470059803cc0dc2c08d0460059407df2385f11904580d540400,
0x1649e0df01f80d480bfa23c3d11906f00d3404101665c06806e8053003ee23c5b11906e00d2c0414161d00db04400d280bea23bdf11906d00cd404401664c0d906c004d003be3720c0d506a000c4019823c4111906980cb40450166280d2068804b003ae23c0911906800cac04541582a0cf04000ca80baa23ab911906702b5415001647c0cd02080b500afe23c6911906600b4c0504164ae0cb01f80b480afa23c4111906500b340510166520c90338033002ee23c5711906400b2c051415ae20c701d80b280aea1dc7c0c601601aa80c002f15e0270628028c01580d9a400d06200a54057f3c3620c388c8025002802f5860580610024c01783c39a0c188c8024802802f0aa0530600023401604a0bc0bf88c8003000802f29c05105f0022c01603bf9e0bd88c8022802800d40a00d05e0095405ff3ba1c0bb88c801500200,
0x435b61100878006401803582210e0868045803803686010c085804540780151fa10a084812a80eaa35f5807f084002a40600266c20380838029c015c3603c106082802940600269fc077082002740170162d810300480070008e268380750810026c017033af010188c802680280269840720800025c017c33d620ff88c80258028035eca0fe07e8025406005467e0fc07d801e800c052fc911907d000e4004044ade0f907c00060003054cca0f707b001d800c0263ce0f507a001d401c054cb00f3079001b800c0268e60f1078001b401d0264b40ef077001ac01c0337980ed88c801a8020054d800ec0758017800f0267880ea0748017401f0267700e80738016c01f033a060e688c80168020033b5c0e588c801580200358840e4071801540600239b311907102d5414001645e0e102080d500bfe23c6311907000d4c0404,
0xe04c1410a001a941d5f1e2d213f09f01a680c303c59613d88c8026002881e30413c09d81a580c3c0dd1813a09c81a541d7f1e23a13809b819a80cc00e25c04c7a2809a405d73c57a13688c801a002280e07c04809a8099405df3c52613488c8019002202f6481330990018c01d83c4d213188c8018802201e2d8130097819680cf00e2200447a00096405f73c57a12e88c8016002081e27e12d096019580cfc0d68a12b095019541dff1e0580a2094856a83f000e224128093816a41f571e31c126092816980f0c0e068124091816941f5f1e2d8122090816680f300e25c12079d8066407771e2fe11f08f016580f3c0da5411d04a016541f7f2368511908e035541000358e608508d8051803e015b2c11a08c814a80faa36e8c11808b804a4078035a0e11608a8049803a036ee811408980494078035380112088804680380,
0x2e4b416c0b5804b407802e53416a0b4804ac07803b64e16888c804a808005a95f1190b3803d401004ca481660b2801d000c04ce641640b1801c800c04ad351190b1000c400403cda01610b00004000385ad791190af803b401004d08415e0ae801b000c05ae2d1190ae003ac01001f59215b016003a802c05acdd1190ad0037401004d0f41590ac0017000f05b0e91190ab8036c01001fb301560118036802f05ae9b1190aa8035c01001f69e15400f8035802fc2db361530a90035406005ad1b1190a8802f401404d20c150057800f000b05b15f1190a7802ec01401f87c14e009002e802b05b1a91190a6802dc01401f80c14c007002d802bc2df3214b0a5002d406002e1640a60a4802b406002dff60510a4002ac06003b14214788c802a808001dea81460a285aa83c000e1f21440a181aa41d571e31214204e81a980c0c,
0x23c411190c902cb414501662a19106880cb00bae23c091190c802cac14541d97018f01606aa830004a12e18e88c8023002800d52a00d0c68295415ff3c06a18c88c809500a002f47e0ba0c58094c05f83c0de18a88c809480a002f2f40b60c48093405e04a0cc18888c8013002002f6440b40c38092c05e03bfb018688c809280a002ea9a0aa0c2808d4058049e6418488c800d002003bae61830c1000cc018049d3818188c800c802002f0f60a60c0008b4058049fa217f88c800b002002f0600510bf008ac05803badc17d88c808a80a000ce4600d0be0255417ff3b83817b88c8055008003b8da17a88c8054808001fcda1790bc0053803ec2e5ba1770598052c07e03b82a17688c8052808001ff121750ba004e803b00e9941730b9000e401971fc3e1710b8004d803bc2e0b416f054804d407801fde016e0b6804b803ac,
0x23bd51190e0034d410401664c0d90df814d00fbe3722a1be0de804c4079823c411190de034b41050166320d20dd814b00fae23c091190dd034ac105415cb21b908c834a82faa23b1b1190dc0335411001660c1b70db013500efe371fc1b30d9003440678161f61b10d8013280eea371721af0d7003240660267b60380d68031c011c35a581ac0420031802e0370e81ab0d500314066023bdf1190d4832d411401664c1a80d3812d00ebe371fc1a40d1802c4061823c151190d1032b41150165821a10d0012b00eae23b471190cf832ac1154152b419e084832a82eaa1645e19d02082d502bfe23c651190ce02d4c14041649e19b01f82d482bfa23c3d1190cd02d3414101665e19906e80d300bee23c5b1190cc02d2c1414161d019704402d282bea23bdf1190cb02cd414401664c19506c00cd00bbe23c6b1190ca00ccc0444,
0x54a9a1ee0f680768030052fcd1190f60036401004544c1eb0f50016000f054bc21e90f400758030025fae1e70f30075407005499a1e50f2006e803005324f1190f1802e40140452821e207c000e000b05503e1e10f0006d80300265a01df0ef006d4074054c761dd079006b80300267721dc0ed806b40750263201da0ec806ac0700332861d888c806a80800549fe1d70eb005e803c053bbe1d50ea001e401c0550fe1d30e9005d803c02647e1d107a005d407c0551781d00e7805b803c0269ca1ce078005b407d0265a61cd077005ac07c0336881cc88c805a80800338581cb88c8056808003398a1ca88c805580800350d01c90e4005541800237431190e38b55450001640a1c6020835502ffe23c4f1190e28354c1004164641c401f835482ffa23c2f1190e183534101023c551190e10352c1014161aa1c1044035282fea,
0x433e621810b8016406003547821610a811580e0036092214109811541e001488621210884aa83aaa35c3e07f10800aa4180035d4610610780a941800269fc07710700a740570162d820d00480270028e2698407210600a5c057c35c2620b10500a5418002669a0f5104809d405c0169e020800e001d0023e24c36207103001cc01c41610220500d001c8023a26a760f1102009b405d016160203004801b0022e2670e0ef101009ac05c026bae0ea1008097405f0162d420000480170020e26a540e80ff8096c05f033ae41fe88c809680a00269620720fe8095c05fc33ca61fc88c809580a00359181fb0fd009541800543e01f90fc007a8030052f011190fb803a4010044ade1f607c001a000c052d311190fa8039401004536e1f40f98019000c044a2a1f20f88018800c0368a80190f8000840058816b21ef88c800000020,
0x1e14024b1250655833fc0cf762490be0655477ff0e1f22480a185aa47d571e31424712305a983c0c0e04c2450a005a947d5f1e2d224412185a683c300e25c24288401a641d771e30424112005a583c3c0dd1823f09c85a547d7f1e23a23e11e859a83cc00e25c23c84b019a41dd71e31e23b11d019980ccc0e07e23911c019941ddf1e2d813011b859683cf00e224236849819641df71e27e12d11a859583cfc2318711911a0d554400043670233087804640780153d210a119052a83eaa369b0231118012a41e003585e22f117012980ea036a6e22d116012941e003546022b115012680e80435d022911400264060035882227113012580e803687c225112012541e0034a32223111011a80e00431dc221110001a406003403a21f10f0019c01c04206821d88c80198020042ff021c10d801940600351e221a10c811680e00,
0x3c57a27088c809a00a282f6781331378098c05d83c4d426e88c809880a201e2d826d0978696830f03c58a26c88c809600a081e27e26b0960695830fc0d7aa26a1348695475ff1e0f6268133866a833000e23c0a084f826a417573c52e26688c806a008a80e07e09c13282694175f3c52626488c8069008a02f6722631310068c07583c48e26188c8068808a00dd1809513002654177f3c39e25f88c8065008802f64e25e73f0064c07783c3d225d88c8064808801fe6a25c12d80638032c2f37c25a12c8063407602f78825812b8062c07603c1b625688c8062808801e23a25512a065a833c00e25c09184d825a417d73c57a25388c805a008280e00608d1290259417df3c50225188c8059008202f6482500990058c07d83c4b824f88c8058808201e29024e1268656833f00e15804484c0256417f73c53224c88c805600808,
0x5aed911914a00dac04001f7e229302680da80bc05ac7f11914900d7404005b07b11914880d6c04001f93e29002280d680bf05ae2711914780d5c04001f47c28e00f80d580bfc2d2e428d14600d5418005aa2d11914580bd405004cf3a28a0b2803d002c068ed7119144803cc01004d32e2880b1803c802c05ae8711914380bb405004d65c2860ae803b002c05af4f11914280bac05005ae2d11914200b7405004d77e2830ac0037002f05b26111914100b6c05005b02711914080b5c05002d97815314000b5418002dc7214b13f80ad418002de660a613f00ab418002dcdc05113e80aac18003a7b827c88c80aa820001daa818f13d96aa8f0000e16a27a13c86aa475571e2f227804e86a98300c0dfee27713b06a94755f1e2bc27509f06a6830301e2fc27409d86a58303c0dcda27313906a54757f1e22827109b869a830c0,
0x1fcca2c6162812d80ebc2e0a02c40a5012d41e001fdaa2c3161012b80eac2e3802c1160012b41e002e3582bf15f012ac1e003aed42bd88c812a820005a5e911915e00f5404004c9742bb15d0075003004cd1c2b915c0074803004ad3511915b8034401004ca242b615a8072803004b15511915a0032401003d78e2b31590012000e04aa671191588031401003cf462b01578011000e03cc6c2ae1568010800e07a53c2ac1558000400605aaa511915500ed404004cfc22a9154006d003004ce6c2a7153006c803004b267119152802c401403d7e82a40b0000c000b85ac0111915180eb404004d04c2a2150806b003005ac9311915000eac04001f06829f01600ea80b005aa1311914f00dd404004ceb029d14e005d003c04d28a29b14d005c803c04b9be29914c001c401c05ae1d11914b80db404004d58a29614a805b003c0,
0x6961b1191798033c01002d3462f21788033802e03b52c2f01778033406003b7ea2ee1768032c0600496bc2ec88c8032808002e97614b175822d4160049ce22ea88c802d008003ba80183174802cc060049aa62e888c802c808002ec760a6173822b4160049e202e688c802b008002eb2c051172822ac16003b3422e488c822a828000c3f400d171895545fff3b3082e288c8155020003b3c22e188c8154820003b34e2e088c8152820001ff122df16f014e80fb00e9942dd16e004e407971fde02db16d014b80fac2e5342d90b4814ac1f803b1fc2d888c814a820001fa2a2d716b013a80ec00eb0c2d516a003a40657693351191698039c01001e9d42d20248039802cc0e4242d116800394065f1fdc02cf167013680ef00e72a2cd1660036406771fa782cb165013580efc1ff4a2c9164012e80eb00e98e173163802e40617,
0x23c0911918b0b4ac505423b1b11918a8b35451001660c3140db033502efe23c691191898334c110423c411191888333411101665e0c9188013300eee23c5b1191878332c1114161f630e0d8033282eea1664c30d0d3832d02ebe23c6b119186032cc11441658430a0d0032b02eae1d1423090161aaa8c0003bc1a183184008cc05803bb4030788c8255028002f18a0ba1830254c17f83bbdc30588c8254828002f0d00b61820253417e04a02c30388c8053008002f3821771810252c17e03bb1a30188c8252828002ec0a16f180024d4178049e642ff88c804d008003bb062fe0c1004cc078049d442fd88c804c808002f18616c17e024b4178049fae2fb88c804b008002f26816a17d024ac17803b9042f988c824a828002df6615317c02354160049a542f788c8035008003b9622f617a8034c06004986c2f488c803480800,
0x36ef03461a280ca41980267b60381a200c9c045c36f443421a080c94198026a8c0771a000c740470164d833f19f00470038e268f807519e80c6c04703548033c08880c680b8026a5007219d80c5c047c359cc33a08680c580b8036bd033919c00c54198023b1b11919b8cb5445001660c33619a84b503afe371fc33219880b4418781613433019784b283aea371381af19700b241860267b603819680b1c051c370be32c19580b14186023b911191950cad445401662432919404ad03abe371861a419280ac4181823bbf1191920cab44550163d032319104ab03aae239d91191908caac455423c4f1191900b54c500423c2f11918f8b53450101665e31e06e835302fee23c5511918e8b52c501423bd511918e0b4d450401664c31b0df834d02fbe23c6b11918d034cc104423c4111918c0b4b45050166343170dd834b02fae,
0x3320436c88c815a820003337036b88c8156820003347436a88c8155820003412c3691b4015546000163363670208d550bffe23c0f1191b30d54c4004163c436501f8d548bffa23bf91191b20d534401023c411191b18d52c4014161243620440d528bfea23bb11191b08d4d4404023c331191b00d4b4405023bfb1191af8d4ac405415c5c35e08c8d4a8bfaa23aff1191ae8d3544100371fe35c0d9013441e7835aa61ac1ad813180ee0370ec35a0d5013141e6023bdf1191ac8d2d44140372183580d1812c41e1823c151191ab8d2b4415023b471191ab0d2ac41541548c3551190d2a8beaa239b31191aa0cd544400165620e11a984d503bfe371803511a800d4419f8161f60db1a784d283bea3717234e1a680d2419e0267b60381a600d1c041c35a9e34b08d80d180be03707a34a1a480d1419e015cb23481a384ca83baa,
0x257343991cc01d541c00545083971cb01ba80c00530171191ca80ba405004510239407c003a002c052e471191c980b940500459263920f98039002c060f9b1191c88038c010044f223900f88038802c054ba638f1c701b680c00531271191c680b64050045b3038c0f50036002f054cda38b1c501b580c00260343891c401b541d00549003870f201ae80c0054f8a3860f001ad80c002626e3851c201ad41d4054bb638307901ab80c00263f23821c081ab41d5025f923801bf81aac1c003286c37e88c81aa82000545301f91be817a80f005371c37c1bd807a407006185a37a1bc8079803005350a3781bb80794070054c541ee1bb017680f00539643751ba00764070054d9e1e91b9817580f0054bc01e51b9016e80f0053d0a3711b8006e40740552a61e11b7816d80f0054f001dd1b7016b80f0032fa836d88c816a82000,
0x268be0721e28255c17fc33a403c488c82558280034cd63c31e102554600053e323c11e001ea80c0052ddf1191df80ea4040044aa63be07c006a0030052b4d1191de80e940400453363bc0f980690030044a2a3bb0f88068803005286f1191dd00e540400451363b91dc006500300450ee3b71db006480300378b003e1da802440178816f43b488c800400080445903b31d900628030036b7403a1d88022401608169a3b088c800200080367180351d7802140160816483ae88c800100080729363ad1d60000c0060813e23ab88c800080080545f63aa1d481da80c0052f051191d400da40400453d83a71d3005a003c052d311191d280d940400453781f41d20059003c0452b03a31d10058803c0379863a11d00018401d85483239f1cf01d680c0052f671191ce80d640400454561eb1ce0056003f05492039b1cd01d580c00,
0x2669a0f51f5029d415c0169e03e900e009d00a3e24c362071f4009cc05c4161023e700d009c80a3a26bae0ea1f30297415f0162d43e5004809700a0e269620721f20295c15fc352021fb1f1829546000261181e71f1027541700167543e10208075008fe248d43e01ef8074c0704166ca3de01f8074808fa61f843dd1ee0073803002474e3db1ed0073407102479c3d91ec0072c071415cb03d701d8072808ea266b41df1eb026d417401679a3d500e006d008be24a483d41e9806cc074415efa3d200d006c808ba2689a1dc1e8826b41750160523d0004806b008ae267041d11e7825d417c0169d03ce00e005d0083e160f83cd00d005c8083a26b5a1ce1e6025b417d0161603cb004805b0082e267fe1cd1e5025ac17c026b660ea1e48257417f0162c43c800480570080e26a2e0e81e38256c17f0339103c688c825682800,
0x431dc22120e009a418003406e21f20d8099c05c04300441a20c80994180034fea41820b849683a00433fa41620a80964180035250414209849583a0035d8a4120fd049547800339621d8208846a8380042b32410207806a4180033f7e40e2068069c070041ea840c88c8069808004281240b2050069418006244440920400678030026d6040720300674077041b3e40588c80070008033c6e4042018066c070041ace40288c80668080033e004012000065c070041dbe3ff88c8065808004254e3fe1fe8065418003475e3fc1fd845a8380042f643fa1fc805a4180041fc03f888c80598080042bba3f71fb00594180034a803f51fa0456838004316e3f31f900564180034bee3f11f80455838003541a3ef0e4045547800137960141f712aa8eaaa353ba07f1f682aa46000354ec1061f602a9460003542e20b1f582a546000,
0x1e2bc27522216a68f0300e25c44388686a6475771e2fc27422116a58f03c1e228271220969a8f0c00e25c440886069a475d71e31e43f11d0699830cc0e07e43e21e8699475df1e2d826d21e16968f0f00e22443b8878696475f71e27e26b21d16958f0fc1e0f626821c966a8f3000e23c43887a866a477571e31c43721b06698330c0e07e43521a06694775f1e2d84332190666833303c59643188c8066008881e30443021786658333c0dd1842e13006654777f0e25c42d84d865a477d71e31e42c8890659833cc0e00842b1290659477df0e15b11184c0656477f72241d1192153555500004226221d214811980e003613642810804aa478003538442721304a983aa03623642510784a947800350de42421184a683a80434c822921100a641800353fe42121004a583a80360f841f10504a54780034a3241e20e849a83a00,
0xe9c0173233008e405973bbb246588c800e002081fd78464231818d80cbc2ec3e4620c2818d41d801ff30461230018b80cac2f3b045f22f018b41d802f4c245d22e018ac1d803bc1e45b88c818a822001e0f60a222d196a8cf000e23c12887c896a45f573c52e45988c816a020a80e07e12422c096945f5f3c52645788c8169020a02f6724561310168c1f583c48e45588c8168820a00dc4211d22a096545f7f3c33645388c8165020803c37245288c8164820801fe6a451228016380f2c2f78844f12b8162c1f603c17044e88c8162820801e1ba093226995a8cfc00e24c09187b895a45fd73c54644c88c815a020280de9808d225895945fdf3c45444a88c8159020203c3f844988c8158820201e20404622419568cff00df9204487b095645ff73c43044788c8156020081dee602022319558cffc1e2f227822296a98f00c,
0x1e26648c0961a958c0fc0d71e48b0c69a955d5ff1e0ca48a1339a6a8c3002f6762632448268c17584a13e48888c8063008802f78c2582438262c17601e23a48612a1a5a8c3c02f6782502428258c17d81e2904841269a568c3f01e1404831251a558c3fc0cf764820be1a555d7ff1dea84810a299aa8cc003c46248088c81aa022a83c50c47f88c81a9022a02f66047e23e81a8c1d583c3d647c88c81a8822a03c39e47b88c81a5022802f64e47a81381a4c1d783c3d247988c81a4822801fe6a47812d81a380c2c2f37c47723b01a341d602f77247523a01a2c1d603c11647388c81a2822800d7aa12b239099545dff3c06a47188c8195022002f5224708130194c1df83c0de46f88c8194822001fe6a46e236819380cec2f37c46c235819341de02f6da46a8120192c1de03bfb046988c8192822001fffe468233818e80cb0,
0x1effe4ae00f835582ffc2c2524ad2560355460004cb9a4ab15d00f500b0068b5511925500f4c04004cf164a915c00f480b00689d311925400f34040059e224a725300730030068ae511925280f2c04004cc204a415a80f280b004d2964a315400ed00b0068d1311925100ecc04004d1164a115300ec80b004d3564a015080eb00b004d23449f14e00dd00bc068e3f11924f00dcc04004d5e649d14d00dc80bc04d97c49c14a80db00bc04d51e49b0ac00d700bf02ce3028d24d02d5460002d20e15324c82b5460002d46614b24c02ad460002d6100a624b82ab460002d45005124b02aac60003969e49588c82aa880000e00e4940159aaa5d5571e28849304e9aa98c00c0dee849202f1aa95d55f1e26249109f1aa68c0301e2d849009d9aa58c03c0dbfc48f0621aa55d57f1e1ec48e09b9a9a8c0c01e2c248d0979a968c0f0,
0x5a76911926983ad410004cf0a4d215401ad00c004cdc44d115301ac80c003d7f84d00b0002c002b85a87711926783ab410004cf824ce15081ab00c005a8e311926683aac10001e62e4cc01603aa82c005a5e91192658375410004cb5a2bb265017500f004cee42b9264817480f004b7484c82638074407004cbec2b6263017280f004bab64c52620072407005999a4c32610071803004b28e4c12600071407005a9e311925f836d410004d23c2a925f016d00f004d0a22a725e816c80f004bdb24bc25d806c407405ab2d11925d036b410004d2ea2a225c816b00f005aba911925c036ac10001f22e4b7050836a82f005a91711925b035d410005acf711925a835b410005ad9511925a035ac10001f3e84b3049035a82fc05ab431192590357410005af1b1192588356c10001f4de4b0022835682ff05accd1192578355c1000,
0x4cb4250328101d480c004acd911928080d4404004c70850027f81d280c004b0f711927f00d2404004aa6711927e80d1404004c2564fc27d81ca80c004aef111927d00ca404003d64c4f927c004a003804acc911927b80c9404003d7fe4f627a8049003803d4ce4f42798048803a07a5a84f22788008401804a5a111927800c5404003cc804ef2770045003803ccb64ed2760044803807a5164eb2750004401803c7ae4e92740042803807a4904e72730002401806abd84e52720001c0060797c44e388c8001800807a0a04e22708001401805a53511927003b5410004cd944df26f01b500c004cd224dd26e01b480c004b1e111926d80b4405003d7ae4da0b00034002f84ca244d915a81b280c003d79e4d81590032002e04ae9f11926b80b1405003d90a4d61578031002e02f1cc02726a8030c01183d5944d41568030802e0,
0x1e69e53004e80e980b0c0e3de52f29700e94195f68e7d11929680e7404005a53a52c29580670030068f3311929500e6c04001e5ca52904c80e680b3068f5511929400e5c04001e62852704b00e580b3c0dd4a52629280e54197f1f9a852429184da83bc00e75252229080da419d76923911929000d9c04001e7a851f04700d980bcc0e0d051e28e80d9419df1fb2429028e04d683bf00e57251b02180d6419f71f9b451a28c84ba83ac00eaf02d528c00ba418570e4162d128b80b94185f1fdc051628a84b683af00e72a2cd28a00b6418771fa7851328904b583afc1fed451128804ae83ab00e97417328780ae418171fc8c50e28684ad83abc2dd9e50c13f84ad478001fc9c50b28504ab83aac2df9250913f04ab478002debc50813e84aac780039f5250788c84aa8800059f3311928303d5410004c6d850528201d500c00,
0x3b0cc5582ab80cb418003b0fa5562aa80cac180048c3a55488c80ca820002dda61532a988b5458004977055288c80b5020003b83a2f62a880b4c18004958855088c80b4820003b4182f02a780b3418003b6c22ee2a700b2c1800490fc54d88c80b2820002e1c814b2a608ad458004987454b88c80ad020003b9561832a500acc1800497c454988c80ac820002e3be0a62a408ab45800498d654788c80ab020002e2440512a308aac58003a4fe54588c8555080003a5ca54488c8554880003a59854388c8552880003a4e854288c854a880001fa2a2d72a0853a83ec00eb0c54029f813a41e571e9d453e29e813980ecc0e42453c29d813941e5f1ff4a2c929d052e83eb00e98e53929c012e41e171fdaa2c329b852b83eac3a33253688c852a880001f2b853529a04ea83b000e6ce53329900ea41957690df11929880e9c0400,
0x2ed1c2d92c1094ac5f802df661532c0893545e0049a5458088c8135020004986c57f88c8134820002d39c57e2be813380ee03b80a57c1768132c1e00496bc57b88c8132820002e7c42c42bd092d45e0049b5857988c812d020003baa0578174812cc1e0049aa657788c812c820002eaba2c12bb092b45e0049c5257588c812b020002eaa42bf2ba092ac5e0048b4057388c80d5020003b79a5722b880d4c180048f4657088c80d482000694911192b780d3c04002d39c56e2b680d380be03b24e56c2b580d3418003b2a056a2b480d2c180048f1e56888c80d282000692071192b380cf404005a97a5662b2804f003805b3951192b200cec04401ffdc5630ba00ce80bb03acb45622b0800e40180693a91192b000cdc04002cf7e55f2af00cd80b803abfa55d2ae00cd41800693df1192ad80cbc04002d1da55a2ac80cb80b80,
0x23c411192d28d334411023c5b1192d20d32c4114161f65a30d80d328beea1664c5a20d38d2d0bebe23c6b1192d08d2cc41441658459f0d00d2b0beae1656259e1a98cd50bbfe23c651192ce8cd4c440423c3d1192cd8cd3444101665e1992cd04d303bee23c5b1192cc8cd2c4414161f65981a78cd28bbea23bdf1192cb8ccd444401664c1952cb04cd03bbe3722a5952ca00cc4199823c411192c98ccb44450166341912c904cb03bae23c091192c88ccac445423c691192c80cb4c450423c411192c78cb34451023c5b1192c68cb2c45141bb411190166aaab00005833e58c88c8033008002ebba0ba2c58954c5ff82eb5e0b62c5095345fe049da858988c8153020002edd21772c40952c5fe02e86016f2c3894d45f8049c4e58688c814d0200049b9258588c814c820002ec7816c2c2094b45f8049d5458388c814b02000,
0x26b0e0e82e58316c11f0352c05ca10c831682e00269cc0722e48315c11fc355c25c810a831582e00362a25c72e30315466001656219d2e292d50ebfe371803512e182d4461f8161f61972e112d28ebea3717234e2e082d2461e0267b60382e002d1c141c3707a34a2df82d1461e015b560cf2df12ca8ebaa36e463462de82ca4618036ea63422de02c94618026a8c0772dd82c741470164d85ba19f00c700b8e26a500722dc82c5c147c36b5c3392dc02c5461801659e0cd2db92b50eafe371a63322da82b44607815edc0c72da12b28eaea3701a1af2d982b24606036f8432c2d902b146060165aa0632d892ad0eabe36fde1a42d782ac460181606202e2d712ab0eaae1665e5ad06e8d530bfee1664c5ac0df8d4d0bfbe23c6b1192d58d4cc4044166345a90dd8d4b0bfae1660c5a80db0d350befe23c691192d38d34c4104,
0x371485f50430352467e0267b60382fa0351c101c35a805f308d835182fe036f4a5f20410351467e036ef05f108b834a46780267b60382f80349c105c36f445ee08983494678026a8c0772f6834741070268f80752f60346c1070354805eb088834682f8026a460722f50345c107c359b05e9086834582f8036ac85e80858345467801548c19e2f3932a8eeaa369b02312f3032a466002679c0382f28329c115c36a6e22d2f183294660026a8c0772f1032741170164d85e12f0012700e8e268f80752ef8326c1170354805de115032682e8026a500722ee8325c117c3687c5db2ed032546600267020f52ec831d411c016b985d82eb811d00e3e1614a5d62ea811c80e3a361f25d42e9801c4061826acc0f12e9031b411d01630c5d12e8011b00e2e267640ef2e7831ac11c026c1a0ea2e70317411f0164905cd2e6011700e0e,
0x535dc6161ca81ba41d00617606151bc81b980c00533c66141c981b941d005379e6131c681b641d00539226120f181ae41d40320b461188c85aa880003238061088c856a88000324d260f88c855a88000325c260e88c8556880003266e60d88c8555880003251c60c88c85555800023b5b119305b554d000423b4d11930535535001023c01119304b552d001423b1d119304354d5004023bfb119303b54b5005023bbf119303354ad005423a9b119302b5355010023bbb119302352d5014023bed119301b52b5015023b1d119301352ad01542396b119300b4d55040035aa434b30004d183be04368c5ff2ff00c641980359d233a2fe84c583b8023b1b1192fe34b55050035aa61ac2fd84b183ae023b911192fd34ad5054023bbf1192fcb4ab50550239d91192fc34aad0554237431192fbb35551000370305f601e8354467f8,
0x544b86401d486da83000457e863f1d300da00bc04571a63e1d200d900bc060efd11931e80d8c04004563e63c1d100d880bc0546d463b1cf06d683000458a263a1ce00d600bf0547a06391cd06d583000256f663831b86d547400543686361cb06ba83000549c46351c706b68300054ac86341c506b583000259ac63331906b547500546fa6310f206ae8300054d486300f006ad8300025b4262f31706ad475405498062d07906ab8300025c9262c31586ab475502580c62a31486aac7000314c462888c86aa88000531646271df81ea41c006129862631281e980c0052e8a6241de81e941c006101e62331101e680c0060d5111931080e6404005242062030f806600300611de61e30e81e580c0052bae61c1dd01e541c00533a861b1d401da41c006157461a30c81d980c00531906181d281d941c00534626171ce81d641c00,
0x52d01119335836a410004524666a334816a00f0052b4d119334036941000453403bc333816900f00451d4666332816880f00379286643318068407585286f119331036541000378ca6611da80644077844c7c66032f816280f0037b7a65e32e8062407603599a65c32d8061803203762065a32c806140760540a665832b875a8300052dd511932b035a4100052c1f11932a835941000379a06541d00058407d85426465332907568300052e1d119328835641000543146503278755830002466e64e08e07554700053e3264d1e006ea8300044dc264c07c00ea00b004562264b0f980e900b0060db311932500e8c040044d006490f880e880b00454206481dc00e500b0060c8f11932380e4c0400453c66461db00e480b0060aeb11932280e34040051f1864432180630030060b7b11932100e2c0400447786411d900e280b00,
0x450846951dc01a500c00450566941db01a480c00445906931d901a280c00520e911934903954100044bec691348019500c0044d0268f347019480c003771208a3468094405f88168268c88c8014002004497868b345019280c0037a1e0873448092405e08163e68888c801200200375220833438091405e08160068688c801100200729e66851d60010c01e0813e268488c80108020043dbc683341018a80c003686407f340808a405808151e68088c800a00200368ba07b33f8089405808152267e88c8009002007299c67d33e0008c01808133e67b88c8008802003623806f33d0085405808136267988c8005002007299267833b8004c01808126c67688c80048020062dc067533a0003c006071a2e67388c80038008072700672338800340180726326703378002c018080f5466e88c80028020053d0a66d336076a83000,
0x243be6b606501b341d10243f46b506401b2c1d1415ae26b401d81b2822ea1679a6b300e01ad022be24a486b235881acc1d442608e1e7358097545f001671e6af0208175020fe1669e6ae01f8174820fa15c986ad01d8172820ea266b41df356096d45f401679a6ab00e016d020be15efa6aa00d016c820ba2689a1dc354896b45f50160526a8004816b020ae266781d1353895d45fc01699a6a600e015d0203e160cc6a500d015c8203a26af41ce352095b45fd0161606a3004815b0202e267921cd351095ac5fc026a220ea350895745ff01624e6a000481570200e2695c0e834f8956c5ff0266f807234f0955c5ffc3336436988c8955580005333069d34e07aa8300052a4f11934d83aa41000449ec69a07c01aa00c00528f711934c83a941000452846980f981a900c00449926970f881a880c005240511934b03a541000,
0x166ca6da01f8274828fa2474e3db36c827341710166526d80338073008ee2479c3d936b8272c171415cb06d601d8272828ea169d06d500e025d0283e24c3620736a025cc17c4160f86d300d025c8283a162c46d200482570280e339be3c388c8a55580002580a39936889d545c001642c6d002081d5023fe244366cf07001d4c1c04164746ce01f81d4823fa61bac6cd36601d380c00242006cb06f01d341c10242226ca06e01d2c1c14161b66c904401d2823ea617c46c836381ce80c00612ad11936300ce4040052a686c5362004e00380618ee6c336101cd80c00240b26c106d01cd41c40619286c035f81cb80c00241706be06981cb41c50240e26bd06801cac1c541582a6bc04001ca823aa2603438935d89b545d00167646ba02081b5022fe244d66b906601b4c1d04164ae6b801f81b4822fa61de46b71ee01b380c00,
0x26b5a6ff102019b41dc0417106fe88c801b00200335a06fd37e019ac1c00412886fb88c819a82000620986fa37c819780c0026c726f8100819741df0419d86f788c801700200339f46f637a8196c1c004161c6f488c819682000339be6f33790195c1c004169e6f188c819582000414126f088c8195460003368436d377916a8e000426746ee376816a4600041cc26ec88c816982000423566eb3750169460004190a6e988c81668200041bd66e888c81658200041be06e788c81654600033ac636c373115a8e0004281e6e5372015a4600041dd86e388c815982000426fe6e237081594600033c3436b37011568e000428c06df36f01564600033d5236a36e91558e00033cb207f88c8aaa5800033e0010688c8aa95800033db020b88c8aa55800033c8e1fb88c8a9558000167546dc0208275028fe248d63e036d8274c1704,
0x4281240b39302694600026d6040739282674177041bcc72488c80670088033e344013918265c17004254e3fe391026546000342401cc390925a8e80042cdc3fa390025a460003406e21f38f8259c17c042bba3f738f025946000344ec3c638e92568e80042e783f338e025646000346363c438d92558e8004127671a88c81aa4600033f7e71938c01a9c1c0041bbc71788c81a9820004191071688c81a946000621bc71520401a780c0026d6071438981a741d7041bcc71288c80270028033c6e71138801a6c1c004161c70f88c81a68200033b6070e38681a5c1c00417ae70c88c81a582000418d070b88c81a54600061d9270a384819e80c0053e441d5384009e405c0705ca70788c801e002005549e706382819d80cc0267e4704104819d41dc0334e4207381801cc01c04147470288c801c8020062042701380019b80c00,
0xe15a74184c1a565d7f70e1f27400a199aa5dd571e31473f12319a98cc0c0e04c73e0a019a95dd5f1e2d273d12199a68cc303c59673c88c81a6022881e30473b12019a58cc3c0dd1873a09c99a55dd7f1e23a73911e999a8ccc03c57a73888c819a022282f6787371378198c1dd83c4d473688c8198822201e2d813011b99968ccf03c58a73588c8196022081e27e12d11a99958ccfc1e31c12688b19698cf0c1e2d812288a99668cf303c59673488c8166020881e30411f88c19658cf3c5055273388c806641800349fa07c39912a98eaa0347ee10139892a68ea80430a822939802a64600034aa80ff39792a58ea80344300ed397129a8ea0042e70221396829a4600042d3e41a396029946000347a01fe39592968ea0043020416395029646000349a01fc39492958ea00339621d8394126a8e80042b32410393826a46000,
0x3c11676288c85a2882803bf4e76188c8595082003bfc876088c8594882003beae75f88c8592882001fffe4683af058e83cb00e9c075d3ae018e41d971ff304613ad858b83cac3bb6075a88c858a882003c49475988c856a080a83c51075888c8569080a03c40275788c8568880a03c14e75688c8565080803c19e75588c8564880803bf6c75488c8562880803c49a75388c855a080283c1f875288c8559080203c14075188c8558880203c12475088c8556080080e25c74f63e1aa65d5770e25c74e7a29a9a5d5d71e31e74d11d1a998c0cc0e07e74c09a9a995d5df0e22474b7a01a965d5f70e23c74a84f9a6a5d7571e31c74921b1a698c30c0e07e7481329a695d75f1e2d87472191a668c3301e3047462179a658c33c0dd187451301a655d77f0e25c74484d9a5a5d7d71e31e7438891a598c3cc0e0087421291a595d7df,
0x1fd7878d3c6064d833bc2ec3e78b180064d477801ff3078a3c4864b833ac2f1d078817e064b477802f26878717d064ac77803b90478688c864a888001fad47853c2063a832c00eb262d53c1823a416573c55e78288c803a008280e43c2d13c082394165f3bb6278088c8039008202e53c77f3bf0038c06183bb7677d88c8038808201fe4e77c3bd8636832f00e73e2cd3bd0236416773bb4277988c8036008081fb067783bb8635832fc1fffe7763ba862e832b00e9a41733ba022e416173bb5877388c802e008081fdfc7723b8862d832bc2eae2770175862d476001fe5876f3b7062b832ac2ee9276d3b6062b476002ee9076b3b5062ac76003b34276988c862a888003c46276888c85aa082a83c50c76788c85a9082a03c3d676688c85a8882a03c39e76588c85a5082803c3d276488c85a4882801fe6a4783b185a383c2c,
0x3bc3a7b0184018cc1d8049d447af88c818c8220049fae7ae88c818b022001e0f60a222d696ab0f004a13e7ad88c8163020801e1ba093226e95ab0fc01e2040462246956b0ff01dee60202236955b0ffc1daa818f13de6aab30002f5d87ac3d586a8c75582f6407aa86b86a4c75781fe6a7a912d86a38302c2f34c7a83d386a3475602f6f87a63d286a2c75602f5227a486b0694c75f81fe6a7a32368693830ec2f37c7a23d08693475e02f6da7a086a8692c75e01fffe79f233868e830b01fd7879e231868d830bc2ec3e79d0c2868d475801ff2079c230068b830ac2f38279b3cd068b475802f4547993cc068ac75803bb4079788c8655088003bbdc79688c8654888001fe407953ca0653833ec2f11c7931820653477e03bb1a79288c8652888001fffe7913c8064e833b00e9c02dd3c7824e417973bbb278e88c804e00808,
0x4a9de7c23e0804c00380685031193e003cb41000598507bf3df01cb00c00685551193de83cac10006879f1193de03b4c10006869d1193dd83b34100059c987ba3dc81b300c006872f1193dc03b2c10006882f1193db83acc10006897b1193db0374c10006883b1193da837341000689071193da0372c100068a9f1193d9836cc100068b331193d9035cc10002b5aa4ad88c8b55580002ba4028d88c8ad5580002bc6a15388c8ab5580002bdf414b88c8aad580002bf0c0a688c8aab580002bce405188c8aaad80001e16000704eeaa9b000c1e14a01309f6aa6b00301e27000f09deaa5b003c1e0fa02d09bea9ab00c01e268024097ea96b00f01e2040200966a95b00fc1e026060133ea6ab03001e1fe04e12a6a5ab03c01e250046126ea56b03f01e0fc0201256a55b03fc1de340c60a2e9aab0c004a13a7b188c81a302280,
0x4b88a7e626d81b441d004b74a7e515a01b241d00598967e43f181b180c004b4747e226b81b141d005a52b1193f08dad440004b9727e015281ac41d405a6011193ef8dab440005a6511193ef0daac40001e85c7dd0a28daa8bc005a33f1193ee0d75440005a6cb1193ed8d6d440005a7c71193ed0d6b440005a8211193ec8d6ac40001eafe7d80948d6a8bf005a5c51193eb8d5d440005a9431193eb0d5b440005a9b71193ea8d5ac40001ec047d40490d5a8bfc05a7a31193e98d57440005ab211193e90d56c40001ecbe7d10228d568bff05a8f11193e80d55c40001e7847cf00f8d558bffc2a2127ce88c8d5558000685c71193e683d4c1000685031193e603d341000599827cb3e501d300c00685551193e483d2c10006844b1193e403cd41000596287c73e301cd00c00595d87c53e201cc80c00591691193e180cc40400,
0x3d51880a27700c500b802f58605840480c4c04783d50e80827600c480b802f0aa05340380c3404604a2580bf4030043003802f29c05140280c2c04603cf3080427400c280b8059ea11194018eb5440004cb7280226f06b5030004cb3080126e06b4830004c86280015a86b2830002f1f60273ff80b0c05185a0351193ff0ead440004ccba7fd15406ad030004cba67fc15306ac830005a0e91193fd8eab440004cd247fa15086ab0300059a1f1193fc8eaac400059f331193fc0dd5440004b1f27f728081d441c004b5c27f627f01d241c005967a7f53fa01d180c004af0e7f327e81d141c004b3ba7f227d01ca41c005949a7f13f801c980c004b1727ef27b81c941c00591e87ee3f681c680c0058e011193f600c6404004a506c7b3f5804600380592d67ea3f481c580c004a8c27e827801c541c005a32b1193f38db544000,
0x3c61683841b811280e007a2ac83641a8012406006acd48342720011c01e07977083388c80118020079f928324188011406003c012830417810a80e0079fce82e416800a406006adcc82c4158009c01807966a82a88c80098020079e3c8294140009406005af268274130007c007069bea82588c8007800806aaf68244118007401806ac128224108006c0180793ea82088c8006802006aa4681f40f0005c01807946481d88c8005802007992681c40d80054060059be511940d0ed5440004c84281940c06d5030004c9d681740b06d4830004b05311940a82d4414003d6aa8140b000d400bf84c70881327f86d2830003d79e81215900d200be04adb711940882d1414003d88a81015780d100be02f19402740780d0c04183d53280e15680d080be04c25680d27d86ca830002f15e02740600c8c04584a86511940582c541400,
0x1fb3214c43312ad8eabc1f9b40a743292ab8eaac593451194320f55440004c0b88634310755030004c56a8614300754830004aba711942f8354410004c33685e42e8752830004afd511942e0352410004a96f11942d8351410004bb1685a42c874a830004adcf11942c034a410004abd111942b8349410004a5a111942b0345410004b5fe85542a072a830004a9a7119429832a410003d2e8852428812a00e004a98d1194280329410003d4ca84f427012900e003d1fa84d426012880ea07a4ee4f24258028406004a5db1194250325410003d2b0849424012500e003d2d2847423012480e807a47e4eb4228024406003cd8e844421812280e807a41a4e74210022406006acfa4e54208021c01607a0a04e242000214060049e3911941f8315410003c71283e41e811500e003c7b083c41d811480e007a2a883a41c801440600,
0x5a1a8886442819700c00688851194420396c1000687f71194418395c10000d68a12b4410395465ff1f22e4b7440936a8ef000e6e888043f836a4675768dd511943f0369c10000e06812443e83694675f68bd111943e03674100068c4d11943d8366c100068c8111943d0365c10000da5411d04a03654677f0e752879048035a467d76923911943c0359c10001e7a8877047035982fcc1f1d829f43b12ea8eb000e67653343a82ea461570e39652f43a02e94615f0dd2052643982e54617f1f9a829343912da8ebc00e75252243882da461d70e0d051e43802d9461df1fb2429043792d68ebf00e57251b02182d6461f71f8ce15b43712ba8eac00ea982d543682ba460570e3cc2d143602b94605f1fd1815643592b68eaf00e72a2cd43502b6460771f9c415443492b58eafc1fcc214e43412ae8eab00e8b217343382ae46017,
0x3b4d418345602acc600048e088ab88c82ac8800048e8a8aa88c82ab080000e6ce8a929904ea479571e6a08a845384e983b0c0e3de8a629704e94795f1e5ca8a545204e683b300e25c1207a680e6419771e6288a345104e583b3c0dd4a8a129284e54797f0eaf28a028c04ba478571e9d489f44f04b983acc0e41689d28b84b94785f0e97489c28784ae478171e7904cc44d93aa8ec000e1a014444d03aa4655768cd711944c83a9c10000e00814144c03a94655f6882f11944b83a7410005a53a89629581a700c006897711944a83a6c10006897d11944a03a5c10000dcec13a44983a54657f68733119449039d4100059fce891448019d00c0059ea488f447019c80c004bec8299446809c405c0686ca88c88c801c00200687cd119445839b410005a11c88a444819b00c00687ed119444039ac10006879f119443839741000,
0x5b26111946a0336c11003a5d88d346900364060068cef1194688335c10002cb0e8d0467833582e0039e6a8ce46683354600068c7b119466032f410005a9008cb465012f00e005b2a1119464832ec11403aa66562464002e406006925b119463832dc10002ccba8c6462832d82e003a4488c4461832d4600068d87119461032bc10002d1362c3460832b82e003a51c8c045f832b460003a0ee8be45e832ac600048b408bc88c82d5080003b3c257245d82d4c600048b568ba88c82d4880003af3056c45c82d3460003aec656a45c02d2c600048b348b788c82d2880003a91655d45b02cd460003adac55845a82cb460003adbe55645a02cac600048e608b388c82b5080003b4622f645902b4c600048d708b188c82b4880003b0f82f045802b3460003b2e82ee45782b2c600048d128ae88c82b28800048e608ad88c82ad08000,
0x2d39c90148004b383ae0490fc8ff88c84b288000493768fe88c84ad08000492e88fd88c84ac880004939e8fc88c84ab0800039e4a8fb88c8354c60006949111947d0353c10002d39c8f92b6835382fe03ad808f847b8353460003a91e8f647a8352c600068ddf11947a034f410005b395119479834ec10401ffdc8f216f034e82fb03ad9c8f1478004e40780693a9119477834dc10002cf7e8ee2af034d82f803a4488ed476034d4600068f3b119475834bc10002d2308ea474834b82f803a6da8e8473834b460003a8b88e6472834ac600068b2f119472033d410005a5588e3471013d00e004d7528e1470013c80ec06898229988c803c406005af7111946f833b411004db628de46e813b00ec05b04911946e033ac11002c3948db46d0039802c03a1908d946c00394060068c3311946b8337410005a8bc8d646a813700e00,
0x23c2f11949333535101023c55119492b352d101423bd5119492334d510403722a9230de834c4679823c41119491334b5105023c09119490b34ad105423b1b119490333551100371fe91f0d9033446678267b603848f0331c111c370ec91d0d5033146660372183580d1832c466183722a59548d02cc46198488bc91788c80ccc1800495ec91688c8553080004955091588c854d08000494d091488c854c88000495c891388c854b08000494a891288c853508000492ce91188c8534880004923291088c853288000494e290f88c852d080004945690e88c852c880004954c90d88c852b0800048b4090c88c84d50800048f4690b88c84d48800048f1e90a88c84d2880001ffdc90948404ce83bb03ad9c8f148380ce419802d23090648284cb83b8048c3a90488c84ca880004933a90388c84b5080004916090288c84b488000,
0x366d65db07e8b255860016b9893a2eb831d02e3e24c3620749c831cc11c41614a9382ea831c82e3a164909372e6031702e0e3616a5c70718b15586003708235101e8ad4581f83715034e0430ad2581e036f9434a0410ad1581e036b2634603f0aca5818036ba834203d0ac9581803680e3390370ac5581803708e33201e8ab45807836c3a1af01c8ab25806036b0e32c01a0ab15806036ade1a400c0aac5801823c6b11949b354cd004423c6911949ab534d010423c4111949a35335011023c5b119499b532d011423c6b119499352cd014423c65119498b4d4d040423c3d11949834d35041023c5b119497b4d2d041423bdf11949734cd5044023c41119496b4cb5045023c0911949634cad045423c69119495b4b4d050423c4111949534b35051023c5b119494b4b2d051423c6b11949434acd054423c4f119493b354d1004,
0x269269554aa0071c071c33cf095388c8071808203618e9524a8807141860266b41df4a80c6d44740168843d54a7846d038be15f1a3d24a7046c838ba3613a94d4a6006c418182689a1dc4a58c6b447501613c3d04a5046b038ae267041d14a48c5d447c016b043ce4a4045d0383e1611a3cd4a3845c8383a3615c9464a2805c4181826bb01ce4a20c5b447d0163003cb4a1845b0382e267fe1cd4a10c5ac47c026b660ea4a08c57447f0163e23c84a004570380e26a2e0e849f8c56c47f034b3893e1fa0c568b800268be07249e8c55c47fc34ca693c1f80c558b8003541a3ef0e40c5559800370305f601e8b54587f8371485f50430b52587e036f4a5f20410b51587e036ef05f108b8b4a5878036f445ee0898b4958780164d893b19f034702f8e36ac85e80858b4558780367dc2310840b2a58600368a422d0828b2958600,
0x266e60f54bc8d1d441c026acc0f14bc0d1b441d0267640ef4bb8d1ac41c026c000ea4bb0d17441f026ae80e84ba8d16c41f03529897410c8d168be00269860724b98d15c41fc3555497210a8d158be00361364281080caa59800362364251078ca95980026a720774b88ca744570164ae9704b784a703a8e268b40754b70ca6c4570360f841f1050ca559800267020f54b68c9d445c016b9896c4b5849d03a3e1614a96a4b4849c83a3a361f29684b3809c4181826acc0f14b30c9b445d01630c9654b2049b03a2e267640ef4b18c9ac45c026c1a0ea4b10c97445f0164909614b0049703a0e26ad00e84af8c96c45f0269620724af0c95c45fc35d8a4120fd0c9559800261181e74ae8c75447001686c3e14ae0475038fe166f63de4ad8474838fa371d095a4ac80744187815cd63d74ac0472838ea3616c9574ab007241860,
0x6082b1194cb83964100051fbc9964ca819600c00608bf1194ca07958300060c831194c987698300060adb1194c907668300060ac11194c88366410005242a6204c8016600f0060bc91194c787658300060d6f1194c707598300060f8d11931286e98300060d8111931106e68300060ed111930e86e5830006116d11930c86d9830006125f1191bc86b983000436851170878346467803406e21f4c68319c11c04300498c10d831946600433fa98b10b8316466004368c5ff4c502c6461802675a0384c48d51c401c359fc98808d8d518bfe0267b60384c38d49c405c26a8c0774c28d4744070268d20754c20d46c4070354589830888d468bf80269fa0724c10d45c407c359369810868d458bf802679c0384c00d29c415c26a8c0774bf0d2744170268f80754be8d26c41703548097c1150d268be8026a500724bd8d25c417c,
0x53e5a9b93291b568c00053edc9b83279b558c0002472c9b70e39b555d000539d49b61e01aea8c00053fa69b51d49ada8c000541429b41cf1ad68c000541d69b31cd1ad58c00024b2a9b20711ad55d40053df89b11cb1aba8c000543b09b01c71ab68c0005446e9af1c51ab58c00024cba9ae0671ab55d500541069ad0f21aae8c000546c29ac0f01aad8c00024dec9ab0321aad5d5405432a9aa0791aab8c00024eac9a90179aab5d550237e711900a9aaadc0006097b1194d407a9830006083b1194d387a6830006082b1194d303a641000521b29a530f81a600c00608bf1194d207a5830006070d1194d1879a83000607211194d1039a4100051d3c9a14d0019a00c00606e51194cf83994100051cf499e4ce819900c0051c9099c4cd819880c0043f5099a1d00098405c09056099988c8018002006083b1194cc079683000,
0x359de65c4ef016180f20534d69dd4ee1d5a8c00052a0b1194ed8d5a44000528a71194ed0d5944000535fe9d94ec1d568c00052a391194eb8d564400052adb1194eb1d558c000533309d534e1baa8c000608611194ea03a8c1000607dd1194e983a4c1000607791194e903a34100051d6a9d132181a300c00607a51194e803a2c1000607dd1194e78394c1000607791194e703934100051a569cd4e6019300c00607a91194e58392c1000604a31194e5038d41000518c09c970e818d00c00516fa9c84e3818c80c00903dc9c588c800c00200605291194e2038b41000519c29c370c018b00c00605251194e1038ac1000539b29c13361b6a8c00060af11194e00368c1000609c91194df8364c1000609331194df03634100051f246444de816300f00609951194de0362c100053cfa9bb32b9b5a8c00060b911194dd0358c1000,
0x62d46675505800bc018071816a0a88c800b8020072174a09504000b40600720a4a07503000ac0600808a0a0588c800a8080052dc2a045019daa8c000527bd1195010daa4400044ed0a0150005aa03c00526951194ff8da9440004528e6984ff05a903c0044f469fd4fe05a883c003777e9fb4fd01a841d58524051194fc8da544000378ca9f81da81a441d7844b009f74fb05a283c0037aaa9f54fa01a241d60359409f332d81a180c203757e9f24f881a141d60520e91194f80d9544000358e608508d819180ce0442449ef4f7058a83c003767c9ed4f6018a41d8035a0e9eb08a818980ca0376689ea4f4818941d80353809e8088818680c80902a29e788c800600200358229e6086818580c8036e8a9e54f2018541d805323e9e34f11d6a8c000529811194f08d6a440005281d1194f00d69440005258d1194ef8d6544000,
0x43196a34519862a830003633207f519022a4160081168a3188c802a00800363fe1065180229416008119ea2f88c802900800728a267d5170028c06008103aa2d88c802880800362360fe516022541600810c6a2b88c802500800728d26785150024c060081012a2988c80248080062f5e6755140023c016072674672513802340600725a46705130022c060080e2aa2588c80228080035b000e451202154160080e1ea2388c80150080072684a225108014c060080daca2088c80148080063090a1f50f0013c01e071a94a1d88c801380200724c8a1c50d80134060072504a1a50c8012c060080c96a1888c801280800b048911950b800fc0040548d2a1603c000f800b062dcea1550a000f4018062f38a13509000ec018071744a1188c800e8020062fcca10507800dc018071882a0e88c800d80200720aea0d506000d40600,
0x4479ea580f886a88300051fc311952b8ea54400044e82a561dc06a50300044e7aa551db06a483000443f8a541d906a283000517091195298e9544000449e8a5234806950300044b28a51347069483000447e2a5034506928300043dbca4f341068a83000514e51195270e5544000443b0a4d52606550300044456a4b5250654830003733208a5248254417f8814d4a4888c8054008004442ca47523065283000376780875228252417e0814a4a4488c805200800371f20835218251417e08148ca4288c805100800812b0a4188c80508080043e1ca4051f864a83000373c011851f024a41780813eaa3d88c804a00800373e611451e024941780813faa3b88c80490080081244a3a88c80488080036cb610c51c82454178081286a3888c804500800811aaa3788c80448080071c0a67351b00438038080f54a3588c804280800,
0x1649ea7401f86d488bfa616b111936606d383000161d0a7304406d288bea6136311936386ce830006142f11936106cd830006148311935f86cb83000244d6a7206606b4c750461de4a711ee06b383000243bea7006506b34751016392a6f02085d5083fe163e4a6e01f85d4883fa16140a6d04405d2883ea157e6a6c04005ca883aa16764a6b02085b5082fe164aea6a01f85b4882fa15ae2a6901d85b2882ea1679aa6800e05ad082be16682a670208575080fe1660ca6601f8574880fa15c20a6501d8572880ea1679aa6400e056d080be15efaa6300d056c880ba16052a62004856b080ae16830a6100e055d0803e15f8ea6000d055c8803a16052a5f004855b0802e16024a5e00485570800e51f9d11952e9eaa8c0005227d11952e0eaa44000447b2a5b07c06aa03000521a511952d0ea94400045040a590f986a903000,
0x2474e3db54b097345f1016652a950338173020ee2479c3d954a0972c5f1424c36207549895cc5fc41637aa92020875508ffe163dca9101f875488ffa615131195480753830001613aa8f044075288fea60d6f119547074e83000612ad119546834e4100060f89119546074d8300060f93119545874b8300015c6ca8a08c874a88faa60bd1119544873a8300061005119544033a410005242aa8788c813a00e0060bb511954303394100052692392542813900e0045766a84541813880ec060b2699a88c80384060060ccd11954107368300060c83119540833641000529d2a8053f813600e0060d0111953f07358300060c8311953e872e8300060d4b11953e032e41000529eea7b53d012e00e0060dfb11953c872d8300060d1311953c072b83000152b4a77084872a88eaa1645ea7602086d508bfe24436a750ce06d4c7404,
0x40e46ab788c8656880003276f11955b0655c700040e98ab588c86558800041276ab488c85aa580004156cab388c85a9880004129cab288c85a958000410fcab188c85a6880004115eab088c85a58800041264aaf88c85a55800040dcaaae88c859a88000410fcaad88c85968800041150aac88c85958800041796aab88c856a5800041672aaa88c8569880004160eaa988c856958000413eaaa888c85668800041586aa788c85658800041574aa688c85655800041796aa588c855a5800041672aa488c85598800041708aa388c855958000417dcaa288c855658000244366cf55089d4c5c04242006cb55009d345c101665ea9f06e81d3023ee242226ca54f09d2c5c14240b26c154e89cd45c401664ca9c06c01cd023be241706be54d09cb45c501662aa9906881cb023ae240e26bd54c09cac5c54248d63e054b8974c5f04,
0x54dd61ee56a86768330053abc37556a02764170045b30ad30f50076008f054f361e956906758330032ad83db56880734070024408ad05678013000e032ce43d95670072c070040a2cacd88c80728080061403119566066e8300053d0a3711b8026e41700705caacb88c806e00800552a61e11b7866d83300331e43d4565006cc070040c32ac988c806c8080061539119564066b830002689a1dc1e8866b4770041288ac788c806b0080032521119563066ac700040cc6ac588c866a8800061479119562065e8300053d7a1d5561825e417c0705caac288c805e00800553101d3560865d833c0410acac088c805c8080061e1cabf55f065b8300026b5a1ce1e6065b477c041288abd88c805b0080032dbf11955e065ac700040dcaabb88c865a880006163311955d065783000419d8ab988c80570080032e9f11955c0656c7000,
0x41be06e788c89655800041fee6e588c895a5800041f066e288c895958000420326df88c895658000331b311957886a9c7000621bcaf020406a78300026d60aef57706a747570339acaed57606a6c7000410fcaeb88c86a6880003321911957506a5c70004115eae988c86a588000616c3119384869e830005549eae8382869d830c0267e4ae71f5069d475c033662207573009cc05c041474ae588c809c80a0062042ae4380069b8300026b5aae3102069b475c032dbf119571069ac700040dcaae188c869a88000618fd11937c86978300026c72ae01f30697475f041a64adf88c809700a0032ec511956f0696c7000410fcadd88c8696880003318111956e0695c700041150adb88c8695880006125911956d067a830005383237c56c827a4170070514ad888c807a008005361e37856b82794170045926ad60f98079008c0,
0x2f676b012448668c77581fe6ab0022806638332c2f78caff2438662c77603c596afe88c85a6082883c57aafd88c859a082283c4d4afc88c8598882203c58aafb88c8596082083c594afa88c85660808840e5711957c8199c1c00423fa22988c8aa658000422fa22188c8a9a580004222841a88c8a9958000423bc41688c8a9658000421e441088c8a6a5800041eda40b88c8a695800041dda3fe88c8a6558000422443fa88c8a5a58000421603f788c8a5958000422f23f388c8a56580004127671a88c89aa580004191071688c89a958000418d070b88c89a558000267e470457c099d45dc0169e0af700e019d0223e41474af688c819c8220026c726f857a899745df041a64af488c819702200414126f088c89955800041f8c6ee88c896a5800041c826eb88c89695800026d60407579896745f7041bccaf288c816702080,
0x1fc8cb0c28698ad8cabc2e2f4b0b2a618ad5d8001fc9cb0a28518ab8caac2e4eab092a418ab5d8000e9c0b08233068e475970eb28b073c1863a476571e9d4b065828639832cc0e43cb043c086394765f0e9a4b033ba062e476171e31e04a11d6a99b00cc1e31c09e21b6a69b030c1e2d809a2196a66b03301e304097217ea65b033c1e31e08f8896a59b03cc1e31414212369a9b0c0c1e2d213f121e9a6b0c301e30413c12069a5b0c3c1e23a13811ee99ab0cc01e2d813011be996b0cf01e27e12d11ae995b0cfc1e31c12688b6969b0f0c1e2d812288ae966b0f301e30411f88c6965b0f3c1e31e08f88a6959b0fcc1e2f2278222e6a9b300c1e2bc27522266a6b30301e2fc27422166a5b303c1e228271220e69ab30c02f678b021378698c75d81e2d826d21e6696b30f01e27e26b21d6695b30fc1e0f626821ce66ab3300,
0x1fd942c6596992d8cebc1fdaa2c329b992b8ceac1f2b8b2c29a18ea8cb003c482b2b88c80ea020a83c50eb2a88c80e9020a02f6c4b2959400e8c18583c3f4b2788c80e8820a03bb06b2688c80e5020802e45c25e59280e4c18783bb7ab2488c80e4820805ad8711959180e3c04101fefcb2212d80e380b2c2e3fc25a59080e3418602e66025859000e2c18603b9acb1f88c80e2820801f9a8b1e29198da8cbc03c426b1d88c80da020283bb38b1c88c80d9020202e502b1b58d00d8c18183ba80b1988c80d8820201fb2429028e18d68cbf03ba16b1888c80d6020081f9b4b1728c98ba8cac03c4a4b1688c80ba020283bb38b1588c80b9020202e53c77f58a00b8c18183ba80b1388c80b8820201fe4eb1258898b68caf03bb42b1088c80b6020081fa78b0f28918b58cafc1fed4b0e28818ae8cab03ba6ab0d88c80ae02008,
0x2f11cb4d1821a535d7e01fffeb4c3c81a4e8c3b01fd78b4b3c61a4d8c3bc2ec3eb4a1801a4d5d7801ff30b493c49a4b8c3ac2f1d0b4817e1a4b5d7801faa4b473c21a3a8c2c01fe4eb463bd9a368c2f01fb06b453bb9a358c2fc1ffd2b443ba9a2e8c2b01fdbeb433b89a2d8c2bc2eaa0b421759a2d5d6001fde4b413b71a2b8c2ac2eddeb401739a2b5d6001ffd62df59f994e8cfb00e9b02dd59f094e45f973bb7cb3d88c814e020081fd0817159e194d8cfbc1fad42d759d993a8cec00eb2854059d093a45e573c55eb3988c813a020280e43c53c59c093945e5f3bb62b3788c8139020202e53cb363bf0138c1e183bb76b3588c8138820201fe4e2cf59a19368cef00e73e2cd599893645e773bb42b3288c8136020081fb062cb59899358cefc1fffe2c9598192e8ceb00e9a4539597892e45e173bb58b2e88c812e02008,
0x58b511195b487328300058b6d1195b40332410004a414b6788c813200e0058abf1195b30331410004a420b6588c813100e005924d1195b20030c0100888d4b6388c80304060058d831195b1072d0300058d671195b0872c8300058d6b1195b0032c410004a6a6b5f88c812c00e0058e5b1195af072b03000594891193e506d303000591d11193e306cd03000591a51193e206cc830004a9eeb5d3e080cc00b80593571193df06cb030005960b1193dc86b3030002d39cb5b2be8633832e03b80ab5a1768632c76003baa0b59174862cc760049d44b5888c858c882001fdd2b5712d9aa38c02c2f272b560601aa35d5601fe6ab552369a938c0ec2f356b540c49a935d5e01fffeb532339a8e8c0b01fd3ab522319a8d8c0bc2ebfcb510c29a8d5d5801fea2b502301a8b8c0ac2f2bcb4f0c01a8b5d5801fe40b4e3ca1a538c3ec,
0x5900d1193f806c98300058f171195c386c6830004a518b863f580c600b8058fb91195c286c583000598991195c236b550000592fb1193f186b183000599931195c1b6ad50000599fd1195c136ab5000059a1f1195c0b6aad00005980b1195c035d55000059ad91195bfb5b55000059c071195bf35ad5000059c811195beb5ab5000059ca91195be35aad000059a511195bdb5755000059cd11195bd356d5000059d5d1195bcb56b5000059d8b1195bc356ad000059bff1195bbb55d5000059e8d1195bb355b5000059ecf1195bab55ad000059d3d1195ba35575000059fc71195b9b556d000058f8d1195b907530300058d831195b8874d0300058d671195b8074c8300058d6b1195b7834c4100058e5b1195b7074b0300058b911195b687350300058bb31195b607348300058b951195b58334410004a462b6a88c813400e00,
0x4bd9aba627d9aca8c0004a2c8ba540300c300b80591d91195d23ab5500004c4d8ba326f1ab50c0004c4faba226e1ab48c0004c2b0ba115a9ab28c000592a11195d03aad500004c5f4b9f1541aad0c0004c544b9e1531aac8c0004c64eb9d1509aab0c000593451195ce37555000058dc11195cd87518300058ce71195cd07498300058c431195cc87468300058b3d1195cc03464100058c8d1195cb87458300058ce71195cb07298300058c451195ca872683000588791195ca0326410004a2bf0fc88c812600e0058c931195c98725830005879d1195c9071a83000587991195c8831a41000587731195c803194100049e42b8f88c811900e003bd3cb8e0990018c01c088658b8d88c801840600588791195c6071683000588791195c5831641000588731195c5071583000596671195c4b6d550000591f31195c406d183000,
0x4bf4cbc642e9b528c0003d79ebc5159035202fe04ab151195e20b51450003d6fcbc3157835102fe02f03a0275e10350c10183d3d0bc1156835082fe04bb16bc042c9b4a8c0002f15e0275df8348c10584a7271195df0b45450003d3e6bbd277034502f802f5500585de0344c10783d3f0bbb276034482f802f0160535dd0343410602f2660515dc8342c10603ce5ebb8274034282f804b5febb742a1b2a8c00049f591195db0b15450003cd60bb541e831502e002f47e0ba5da0314c11f83cde4bb341d831482e002f2f40b65d90313411e02f6440b45d88312c11e03cbfebb041b831282e002ea9a0aa5d7830d4118088452bae88c800c406002f0f60a65d6830b411802f0600515d6030ac11803c4fabab417830a82e005903b1195d53ad5500004c236ba940c1ad50c0004c418ba840b1ad48c0004c1ceba727f9ad28c000,
0x5b2a68275f98027c017069d06bf288c8027802806ab9cbf15f80027406006ab328225f78026c060079128bee88c8026808006ab1abed5f60025c0600791a0beb88c802580800794a8bea5f4802541800a8770be85f3801f800c05acb8be6058801f401c05b134be5057001ec01c0699f4be488c801e802005b1e4be35f1001dc01c069b96be188c801d802006a62cbe05ef801d406005b262bde5ee801bc01c069c0abdc88c801b802006a838bdb5ed001b406006a79cbd95ec001ac060078e02bd788c801a8080069b22bd688c8017802006a784bd55ea0017406006a888bd35e90016c060078e5abd188c8016808006a6babd05e78015c060078ed4bce88c80158080078e28bcd88c80154180058ec71195e63b55500004bc4cbcb4311b550c0004c130bca5e49b548c0004ad551195e40b54450003d3fabc70b0035402ff8,
0x3c8dc18c60d8495038003c96818a60d049483a007a0ac83a60c8094418003c7e018660c049283a007a0c683660b80924180079dfa83260b0091418003c1fa17d60a848a83a0079e6682e60a008a4180079cfc8296098089418008830cc1288c8007002007992681c608808541800492f51196080c55440003be6817b6078455038003bf2a17a60704548380079c90c0d6060054418003be5217660584528380079ceac0a604805241800795d6c0888c80518080079aa2c076030051418003bbee168602844a8380079b86c04601804a418007952cc0288c80498080079a5ec0160000494180069e908255ff80478038079304bfe88c8046808007937cbfd88c8045808007973ebfc5fd8045418003b5561475fd042a838007972abf95fc002a418006ac9682c5fb8029c06007929cbf688c80298080079670bf55fa002941800,
0xe5722cd0108ab6580770e5241730088aae580174b3dcc3e61e9d550c0004b894c3c61d9d548c0004a80311961d0d54440004b732c3961c1d528c0004ac1b11961b8d52440004a63b11961b0d51440004b41ac3561a1d4a8c0004aa811196198d4a440004a8c51196190d49440004a3051196188d45440004a5cd1196181d2a8c0004a6591196178d2a440004a6851196170d29440004a33f1196168d254400049e391196160d15440004a2471196159caa8c0004a2d91196150caa440003cc3405f61484aa038004a1eb1196140ca9440003ce3205d61384a9038003cba005b61304a883aa07a22e4f261280a8418004a01b1196120ca5440003cfc0c2361104a5038003ccd60c161084a483a807a1e04eb61000a4418003c8560bd60f84a283a807a1b84e760f00a24180079eaa4e260e80a14180049d0d11960e0c9544000,
0x686dac4a88c806c0080059557119624866b0300059489119624065d03000595cf119623865c830004be00299623025c417c0686cac4588c805c00800596f1119622065b03000595751196218657030000cf762490be0e55597ff0e1f22480a18daa59d5768cd71196210da9c40000e04c2450a00da959d5f0dd1823f09c8da559d7f68dd51196208d69c400068bd11196200d674400068c4d11961f8d66c40000e0a41440158baa585570df1c14102f0ba95855f0dc2a13a0620ba55857f0d61812b05e0b95585ff0e6e888004f8b6a587570e06812404d8b695875f0da5411d04a0b655877f0e7528790480b5a587d70e5765330158aea581570e2a652f02f0ae95815f0dc5c52602d0ae55817f0e7525220258ada581d70e0d051e0238ad9581df0e57251b0218ad6581f70e8462d50158aba580570e1c42d10148ab95805f,
0xe25c24288583a6465771e30413c63013a58ec3c1e23a13862f939a8ecc00e25c23c851039a465d70e07e23962f0399465df1e2d813062e93968ecf00e2242368508396465f71e27e12d62e13958ecfc1e6a053062d92e98eb0c1e5ca52962d12e68eb300e25c12085002e6461771e62852762c92e58eb3c1e9d42d262c12b98eacc0e07c27a0158eaa595570df1027702f0ea95955f5a294c5729586a7030000dc202730620ea55957f5960b119448069d0300059ea4c56447069c830005997d119444869b030005998f1194428697030000d73826a0c68e95595ff5936511962a86750300059a48c546298674830004bb564c86290274417005933711962886728300068492c5088c8072008004b6524c16278271417003d910c4e1578071008e059501119626866d0300059489119626066c830004bdc24bc625826c41700,
0x68c331196360cb7440005a534c6b88c84b70380039e688d388c80b6418002cb0ec6a6348cb58b800396a0c6888c8cb5580005a46a15088c84af038003aa6656263380ae418002cc7cc666328cad8b8003976cc6488c8cad580002c0b050b88c8cab8b800397f4c6388c8cab5800039e4a8fb88c8b54d80003a3268f888c8b535800039e888f688c8b52d800039be08ed88c8b4d5800039c808e888c8b4b5800039e2c8e688c8b4ad8000396a08ce88c8b355800039be08c488c8b2d5800039c6a8c088c8b2b580003a6b257288c8ad4d80003a4d456c88c8ad3580003a43056a88c8ad2d80003a0ae55d88c8acd580003a35255888c8acb580003a33255688c8acad80003a6b22f688c8ab4d80003a4d42f088c8ab3580003a5ca2ee88c8ab2d80003a72618388c8aacd80001e31414263113a98ec0c1e2d213f63093a68ec30,
0x3ab4ec8a464012e41e002ccbac894628d2d8be0039be0c8888c8d2d580002d1362c34608d2b8be0039c6ac8788c8d2b5800059e1a4ab88c84f5038004d0de4a964304f483b00688584c888c80f4418004cde64a464284f283b004bab64c564200f2419004d5104a364184ed03b004d34c4a164104ec83b004bdb24bc64080ec419404d5f44a064004eb03b002b718c7f63f00e680b001ccf0c7d63e0026401704a2acc7b88c8006000802ba52c7a63c80e580b00390b2c7888c80e5418005a0d4c7788c84dd0380068982c7688c80dc418002bfa4c7563a00d980bc039404c7388c80d9418005a2d2c7288c84d70380039e68c7188c80d6418002bceac7088c8cd58b800394f6c6f88c8cd5580005a19628a88c84bd038004d60628863704bc83ac06898229988c80bc418004d9c228663684bb03ac039b5c8d988c80b941800,
0x26a500726510cc5c447c3722a9230de8b4c58798371fe91f0d90b3458678370ec91d0d50b3158660372183580d18b2c586183722859506a0acc5819839786ca188c833382e001fa2a2d7650133a8eec00eb0c54064f833a466573a190c9046c0339466001ff4a2c964f132e8eeb03ab4ec8a464032e466001ffdc56364e92ce8ebb03ad9c8f12b082ce461802d18a1792b68d538bfe068ddf11964e0d4f440005b39511964d8d4ec40401ffdcc9a16f0d4e8bfb068f2311964c8d4dc40002cf7ec982af0d4d8bf8039be0c9788c8d4d580002d230c964748d4b8bf8039c80c9588c8d4b580005af7111964a0d3b441005b0491196498d3ac41002c604c92648813980ec03a190c9046c013941e0068c331196478d37440005b2611196470d36c41002cb0ec8d4678d358be00396a0c8c88c8d35580005b2a11196458d2ec4140,
0x35ea0cc403701c54618026034389661b1b551d0036fd0cc201e81b4460783612acc101c81b24606026926cc065f81b1c1c1c33c92cbe88c81b18202035ffccbd01a01b14606035f4ecbc00c01ac460182608e1e765db17551f003709ccba01e8174460783612acb901c81724606033cf0cb888c81718202035ffccb701a017146060266b41df65b316d51f40168846ab65a916d0e0be3613acb4659816c460182689a1dc659316b51f50266781d1658b15d51fc035fd6cb000c015c4601826af41ce657b15b51fd0267921cd657315ad1fc026a220ea656b15751ff02695c0e86563156d1ff024c362076558d1cc41c4248d63e06550c74c47042474e3db6548c7344710166526d86540473038ee2479c3d96538c72c471424c362076530c5cc47c4267b60386528d31c411c267b60386520cd1c441c26a8c0776518cc744470,
0x16b223e9672129d0ea3e1612e3e7671929c8ea3a36198968671029c46018162ac203670929b0ea2e1686c6dc67012750e8fe166f66da66f92748e8fa371d095a66f02744607815cd66d666e92728e8ea3616c95766e0272460602692695566d8271c171c3618e95266d027146060168843d566c926d0e8be15f1a3d266c126c8e8ba3613a94d66b826c460181613c3d066b126b0e8ae16b066d566a925d0e83e1611a6d366a125c8e83a3615c946669825c46018162ac3cb669125b0e82e2580a399668b1d551c0037066cd001e81d4461f83714cccf04301d2461e026882cce1a601d1c1c1c35a58ccd04201d1820e036f7cccc04101d1461e0360d6ccb03f01ca4618033cf0cca88c81c9820a036194cc903d01c94618054ab207966401c780c3026b7ecc71a001c741c7033b10cc688c81c68208033da6cc588c81c582080,
0x43f6ad031d00258417c05178f11968106560300043f6ad011d0019841dc03406e21f6800d19c41c026d6040767f8c674477033e3440167f0c65c47003406e21f67e8c59c47c04300498c10d8b19586002699407767e3547500702684407567db546d007026a8c07767d352750170268d807567cb526d01702667c0f567c351d501c026a660f167bb51b501d0266f60ef67b351ad01c026b300ea67ab517501f026a5a0e867a3516d01f026a72077679b4a750570268b407567934a6d0570267020f5678b49d505c026acc0f1678349b505d0267640ef677b49ad05c026c1a0ea6773497505f026ad00e8676b496d05f0260c81e7676347550700266b41df675b46d507402689a1dc675346b50750266b01d1674b45d507c026b4a1ce674345b507d0267921cd673b45ad07c026aa80ea6733457507f0269c00e8672b456d07f0,
0x52c0b1193366b6ab000052dfd11932beb5ab000052ec51193296b56b000052f05119327eb55b000052b2f1191e06aeab000052f491191d4eadab00005302d1191cf6ad6b0000530771191cd6ad5b000052def1191cb6abab0000532211191c76ab6b00005328b1191c56ab5b000052ff71190f26aaeb0000534231190f06aadb00005198511930f86a6030005162d1194d0069a03000515fd1194ce869903000516051194cd8698830005178f1194ca869603000512fb119688866a03000513331196880669030005130111968786688300043bb2d0e33182684170051291119686866503000512c111968606648300043b32d0b685026441700511a311968486628300043b44d0832e82624170051e06d0732d80618030080e7d1191d60060c07005162d119683065a03000515fd11968286590300051605119682065883000,
0x51eef119693b55a5000051e2d11969335595000051f03119692b5565000051f9d11952eeeaab00005169111932186a3030005152d1194e60693030005141f11970e868d03000512711194e3868c830005149911970c068b030005152d11969206530300051421119691864d0300050de7119691064c83000514a3119690064b0300050c7d11980c86350300050c7911968f86348300050c3911968e863283000431a6d1c68d82324160050a1f11968d0031c010080a6ad1888c8030c060050de711980a062d0300050de711968b862c8300050ddd119808062b03000524c1119501edaab000051d749d168b05a303c00518c29c968a858d03c0043902d14689818c41d80519ca9c3689058b03c005285b1194f16d6ab0000529f71194ee6d5ab000052aa31194ec6d56b000052adb1194eb6d55b00005277311934e6baab0000,
0x358e608508d8691830e04403ca4f6a6968a8f00037488d4c6a5868a47580359b4d4a08a8689830a037494d496a40689475803528ed47088868683080357c8d4608686858308036d30d456a2068547580514e51196a1b655500004336ea346a1162a8f00036d8ad416a0062a476003585ed3f1170629832a036e2ed3e69e86294760035460d3c11506268328035882d3b11306258328036be8d3a69c86254760034a32d38111061a8320080718d3788c8018c0600351e2d3610c86168320035478d3510a8615832003630ed3469986154760051aa311969975aab000051dd3119698b5aa5000051d2b11969835a95000051b75119697b5a5500005192711969735955000043670d2d087818641d8051d49119696756ab000051ead119695b56a5000051deb11969535695000051c35119694b5655000051e91119694755ab0000,
0x7122cd7788c803a80800b041b1196bb0037c010054e90d750758037802f062e02d746b980374060062f22d726b88036c0600712dad7088c80368080062d78d6f6b70035c060071386d6d88c803580800716fcd6c6b580354180062c86a156b5002f4060062ddca136b4802ec0600712f8d6888c802e8080062e68a106b3802dc060071418d6688c802d808007178ed656b2002d4180062be26756b1802bc0600713a8d6288c802b8080071854d616b0002b418007173cd5f6af002ac18005183f1196aef6aab000051b3b1196ae36aa5000051aad1196adb6a95000045048a596ad16a90f00044a60a586ac96a88f00037316d586ab86a847558519591196ab36a550000378cad551da86a447578446aea546aa16a28f0003781cd536a906a24756035708d5132d86a18302037338d506a786a147560517091196a7369550000,
0x80458da588c800f0020071f34a0d6d2008d4180071ffaa096d1808b4180071f16a076d1008ac18008070eda188c808a82000806b2da088c80550200071f70d9f6cf0054c180080692d9d88c80548200071896d9c88c80538080071e88d9b6cd00534180071e96d996cc0052c18008063ad9788c80528200054e90d966ca804f803b062fa0d946c9804f4078063154d926c8804ec078071638d9088c804e8080071712d8f88c804d8080071c26d8e6c6804d4180062fa0d8c6c5804bc078071716d8a88c804b8080071cecd896c4004b4180071c66d876c3004ac180080580d8588c804a82000b01291196c2003f40100a0b0ed836c1001f000c0b02e31196c0803ec0100b03f11196c0003dc010062a94d7f6bf003d40600b041b1196be803bc010054dc2d7c079003b802c062d44d7b6bd003b4060062c76d796bc003ac0600,
0x80e4edc588c81450200080dc0dc488c81448200080c1edc388c81428200042faadc26e0992a8c00080ddadc088c812a0200080e00dbf88c81290200080cfadbe88c81288200080d70dbd88c81250200080cf4dbc88c81248200080b8cdbb88c81228200080bacdba88c81150200080b5cdb988c81148200080a8cdb888c81128200080500db788c800e40600808a0db688c810a8200041f1b11910898aa8c00080a24db588c80aa0200080a5cdb488c80a9020007254c67d6d980a8c180080992db288c80a88200080a18db188c80a502000725b26786d800a4c1800809c0daf88c80a482000723d46726d700a341800722f06706d680a2c1800808c4dac88c80a2820008093adab88c8095020007242ea226d50094c1800808fada988c809482000722bca1c6d4009341800722e2a1a6d38092c180080860da688c809282000,
0x6142f1193611acd8c000513d31196f43aaa5000044144de707c1aaa0c0005138b1196f33aa9500004494ade50f99aa90c000441a4de40f89aa88c000512c51196f1baa550000447ccde21dc1aa50c0004485cde11db1aa48c00043eb8de01d91aa28c000511411196efba95500004443cdde3481a950c000445bcddd3471a948c000442e4ddc3451a928c00043972ddb3411a8a8c00043e04dda5261a550c00043eeadd95251a548c00043f30dd85231a528c000439d2dd751f9a4a8c00043196dd65199a2a8c0004383cdd56ea19550c0004392cdd36e919548c00080f90dd188c815402000437a6dd06e799528c00080f74dce88c81520200080f70dcd88c81510200080e30dcc88c815082000434acdcb6e5194a8c000373c01186e4894a45f8080f18dc888c814a0200080f28dc788c81490200080dfadc688c814882000,
0x1660ce050db073508efe161f6e030d8073288eea1664ce020d3872d08ebe16584e000d0072b08eae1665edff06e85d3083ee1664cdfe06c05cd083be1662adfc06885cb083ae16652dfb0338573080ee60e551196fd0d4e4400060bb51196fc8d394400051fd2df888c84ea0380060a5d1196fb8ce944000520c464b88c84e903800453a8df66fa84e883b0051f8664888c84e50380060782d0b88c80e44180044da4df46f984e283b0037b86df26f880e24196052276df088c84da03800521b2def88c84d9038004565863c6f704d883bc060b40ded88c80d84180052304dec88c84d603800521b239488c84ba03800523c839288c84b9038004561edeb6f504b883ac060b2699a88c80b841800525a4de988c84b603800523321e288c84ae03800615131195481b538c000616b11193661ad38c000613631193639ace8c000,
0x317606c170f81cd41c0024304e1e70e804d003803194511970e000cc0040164f60d706b004c803b8438e49c670d800c4018031bc66be70d01cb41c00243e8e1970c004b0038031b666bd70b81cac1c00535dc6161ca89ba45c0060f9b1191c881b8c1c00320646b686901b341d0024806e165678033002e0320d86b570a81b2c1c00539226120f189ae45c00331e46b270a01acc1c00263f23821c099ab5dc003226511970999aadc00045818e120f98179020c0459dee110f50176020f061403119708196e8c00053d0a3711b8096e45f002689a1dc354996b5df0041288e0f88c816b0200032521119707196adc000410ace0d88c815c8200026af41ce352195b5dfc041288e0c88c815b020003266f119705995adc0003274d1197051956dc0001665ee0906e875308fee1664ce080df874d08fbe16634e060dd874b08fae,
0x166cae3601f8674888fa169d0e3500e065d0883e169e0e3400e059d0823e616c31193849a9e8c0005549ee333829a9d8c0c0267e4e321f51a9d5d5c0618d51193801a9b8c00026b5ae311021a9b5d5c032dbf1197181a9adc00026c72e2f1f31a975d5f032ec51197171a96dc00054dd61ee56a9a768c30054f361e95691a758c30032ad83db71682734170024806e2c5678073008e032ce43d97158272c1700614031195661a6e8c000552a61e11b79a6d8c3002689a1dc1e89a6b5d700325211197151a6adc000553101d35609a5d8c3c033662207714825cc17c026b5a1ce1e61a5b5d7c032dbf1197141a5adc00032e9f1197139a56dc00045622e260f981e90230045420e251dc01e502300453c6e241db01e482300457e8e231d301da023c04571ae221d201d9023c04563ee211d101d8823c0458a2e201ce01d6023f0,
0x1fefce42228036382f2c2e360e410290363460602e55ce400280362c60602e350e3f0130358c60181f1d829f43b62eab2b002f68ab2971f02e8c60582e42825e02b82e4c60782e3fc25a71e82e3460602e55c25802802e2c60601f9a829343962dab2bc03c426e3c88c82da080282e502b1b71d82d8c60183ba80e3a88c82d8880201fb24290437e2d6b2bf01f8ce15b43762bab2ac02e43077f01302b8c60181fd18156435e2b6b2af01f9c4154434e2b5b2afc1fcc214e43462aeb2ab01fb3214c43362adb2abc1e9d42d25829a398c2cc1e6a053045398e98cb0c1e5ca52945218e68cb303c584e3988c80e6020881e62852745118e58cb3c1e9d42d244f18b98cacc1fe6a25c2281a638c32c1fe6a4783b199a38cc2c1fffe4683af198e8ccb01ff304613ad998b8ccac3269911971c06674770016754e370208675088fe,
0x3c50ee6088c84e9080a03c3f4e5f88c84e8880a03bb06e5e88c84e5080803bb7ae5d88c84e4880801fefcb2272e04e383b2c3b9ace5b88c84e2880803c426e5a88c84da080283bb38e5988c84d9080203ba80e5888c84d8880203ba16e5788c84d6080083c4a4e5688c84ba080283bb38e5588c84b9080203ba80e5488c84b8880203bab8e5388c84b6080081e7904cc44de3aab2c002f63047e72903a8c61582f64647a72883a4c61785ad0d11972803a3c10102f37c47772783a3461602f74847572703a2c61602e4364707268394c61f82e3fc46c7260393461e02e65246a7258392c61e04cf96e4a724818f00c305b05d119724038ec10402e0e8462054838d461802e52645f723838b461802e54a45d723038ac61801f22e4b7440e36ab2f002f53ce4502e0368c60582e428e4402b8364c60785ad871197218363c1010,
0x1ffdc56348418ce8cbb02d23055a48298cb8cb802d39c2f248018b38cae01fe6a0ad233ea8eb00b01fc500ab231ea8db00bc1fffe1753c86a4eb03b01fd441713c66a4db03bc1f9f815b3c26a3ab02c01fda61563bdea36b02f01fa521543bbea35b02fc1fe7c14e3baea2eb02b01fcd414c3b8ea2db02bc1ffd62df59fe94eb0fb01fd0817159e694db0fbc1fad42d759de93ab0ec01fe4e2cf59a6936b0ef01fb062cb598e935b0efc1fffe2c9598692eb0eb01fd942c6596e92db0ebc1f23629f29a68eab0b001f9a8293291e8dab0bc01fb2429028e68d6b0bf01f92c15b28ce8bab0ac01fda6156588e8b6b0af01f9c415428968b5b0afc1fd9e14e28868aeb0ab01fbd614c286e8adb0abc3c4b8e6588c853a080283bb4ce6488c8539080203bae2e6388c8538880203bab8e6288c8536080083c482e6188c84ea080a8,
0x49476e8288c8469038003bd66e811310068c07004940ce8088c8465038003bd62e7f73f0064c070049412e7d88c8464838004909b1191788063803003bc94e7c12b8062c0700791171194208061c0700496cee7b88c8459038004a518e7a3f5834602f804a106e7988c831a02e003bd6ab8e73c0318c11c04a01ee7788c831882e004a1dae7688c831602e0049f22e7588c84d40380049f80e7488c84d20380049f2ee7388c84d10380058cc111973900d0c040049e74e7188c84ca0380049ec4e7088c84c90380058c5311973780c8c04003d4ce4f427984c883b8049cf0e6e88c84c50380058c2f11973680c4c040058eed11973600c3404004a462e6b88c84b4038004a414e6a88c84b2038004a420e6988c84b1038005927711973400b0c05004a6a6e6788c84ac03800592771197330330c11002d39c2f22be9a338c2e0,
0x2f0d00b67480c53447e02f3821777478c52c47e03c142e8e6058c528b8002ec0a16f7468c4d447802f18616c7460c4b447802f26816a7458c4ac47803bea2e8a6028c4a8b8002df661537448c354460078ba6e8888c8031c06002e97614b7438c2d446002ec760a67430c2b446002eb2c0517428c2ac46003b758e845fd0c2a8b8004abb31194316b55300004b0ef1195e4eb54b00004afdb11942eeb52b00004ad0d11942ceb4ab00004a94311942a6b2ab00003bc1a183741830cc11804b00b11940c6ad5300004b25311940b6ad4b00004b11511927fead2b00004ae4711927deacab00004b22711926f6ab5300004b2bf11926e6ab4b00004b18111915aeab2b00004b2e11191536aacb00004a2bf0fc88c84a6038004a10710a88c849a03800496cf11088c8499038003bd6ab8e1378098c05c04a1db10e88c849603800,
0x69f2eeab7550055c1800786f2ea988c8055820004a7c911961eed55300004acad11961ded54b00004abc311961c6d52b00003d79eea81590d520bfe03d3ccea71578d510bfe02ec080277530d50c40183d0c8ea51568d508bfe04a99711961a6d4ab00002f15e0277520d48c40583d0f2ea32770d450bf802f3f60587510d44c40783d116ea12760d448bf802ec720537500d43440602f13005174f8d42c40603cbd8e9e2740d428bf804a5cd1196186d2ab00003cb2ae9d41e8d150be002f3720ba74e0d14c41f83cbbce9b41d8d148be002f2600b674d0d13441e02f5460b474c8d12c41e03c9fee9841b8d128be002e90c0aa74b8d0d441802f0620a674b0d0b441802efa405174a8d0ac41803c380e944178d0a8be004a247119615ecaab00003c16ee936078c550b8002f18a0ba7490c54c47f83c22ce916070c548b800,
0x5afaaed30ae007ac070069632ed288c807a80800a86bd1197688077803005ae9eed00ad0077407005b2daecf0ab8076c07006976cece88c8076808005b0a6ecd0aa8075c07006984cecc88c80758080069dd2ecb765007541800a86bd1195f3806f803005aedaec90a8806f407405b3c4ec80a7806ec0700697b8ec788c806e808005b428ec60a6806dc07006992cec588c806d8080069ef0ec4761806d418005b1bcec2054006bc0700698deec188c806b808006a00aec075f806b4180069f34ebe75e806ac180078684ebc88c806a82000697daebb88c805e808006995aeba88c805d8080069f20eb975c005d41800699c2eb788c805b808006a0f8eb675a805b418006a022eb4759805ac180078684eb288c805a82000698daeb188c8057808006a042eb07578057418006a10eeae7568056c1800786dceac88c805682000,
0x6a8c482c77b80a9c180078ad2ef688c80a98200078ac8ef588c80a9460006a858bf177a00a7418006a7ce82277980a6c180078a4aef288c80a6820006a7aebed77880a5c180078a80ef088c80a58200078a38eef88c80a5460005aedabe6777009f405c04d20ceed057801f002305b3c4be5776009ec05c069a5eeeb88c809e80a005b4cebe3775009dc05c069c22ee988c809d80a006a474ee8773809d418006a5dabdb773009b418006a526bd9772809ac18007890aee488c809a820005b2568277718097c05f069bceee288c809780a006a5e0ee17700097418006a610bd376f8096c180078964ede88c8096820006a500edd76e0095c18007899aedb88c80958200078906eda88c809546000a81e711976c807e80300a834f11976c003e4010098ed6ed776b001e000c0a84bf11976a807d80300a867911976a007b80300,
0x796fac0a88c8252460007954ac0788c8251460007960cc0488c824a4600079542c0188c824946000792f2bfc88c82454600079328bf988c822a46000792a4bf588c8229460007914ebea88c82254600078834f0e88c801cc060078e28bcd88c821546000790a6f0d88c81544600079102f0c88c8152460007905ef0b88c81518200078fb4f0a88c81514600079090f0988c814a460007900cf0888c81498200079002f0788c81494600078eb6f0688c81468200078f0ef0588c81458200078e62f0488c81454600078f24f0388c812a4600078ec8f0288c81298200078ebcf0188c81294600078dccf0088c81268200078e22eff88c81258200078dbeefe88c81254600078722efd88c801e4060078b96efc88c811a8200078bf0efb88c81168200078c46efa88c81158200078b94ef988c81154600078afcef888c80aa46000,
0x49c4f11978f752ab000049d0d11978eb52a5000049da111978e35295000049b1111978db525500004972f11978d3515500004998d11978cb4aa500004990911978c34a950000497ed11978bb4a5500004960311978b349550000492f511978ab455500004998d11978a32aa500003c2b805f88c92aa0e00049909119789b2a9500003c4c605d88c92a90e0007998a4f288c82a846000497ed11978932a5500003c3620c388c92a50e0007995c4eb88c82a446000799564e788c82a246000797484e288c82a14600049603119788b295500003c06a18c88c92950e0003c96818a78812948ea00798c483a88c829446000798e083688c829246000796f083288c8291460007977a82e88c828a460007969082988c828946000793e481c88c828546000492f5119787b255500003bb4030788c92550e000796bac0d88c825446000,
0xe25c24263e0ba6585770e25c23c7a28b9a585d70e07e23909a8b99585df0e2242367a00b96585f70e25c12063e0ae658177597831194471a9c8c000593371196289a728c0004b4367f779989d445c005910311979919d28c0004b13e7f379889d145c003d802f3015781d1023e04aab07e879789c545c003d4b0f2e27701c5023802f5f8f2d40481c4c1c783d4aef2c27601c4823804b88a7e626d89b445c004b74a7e515a09b245c003d934f2b15781b1022e05927711973401b0c1c004b9727e015289ac45c004b4e44c1795097145f003d864f291578171020e04bdc24bc794096c45f004a087119793f554b000049d751197933554500004a011119792f552b00004a0b111979235525000049c6b119791b5515000049ecd119791754ab000049f81119790b54a5000049eb911979035495000049a6711978fb54550000,
0x29e6f1197a3839a82c001ccf0f467a2809a405c04a104f4488c801a002002a97711946d0019800c04a01cf4388c8018802002a50f1197a1039682c001cda0f417a00096405f04a1caf3f88c8016002002a4ff11979f039582c001d37ef3c79d8066407702a96511979d036582f002bfa4f3963a035982fc02b86cf3888cb355ae0004b8fa4c515a02f2461004bb884bc15282ec461405a0d4f3788c92dd0e00039e68c7188c82d6460002bceaf3688cb2d5ae00039b5c8d988c82b94600039e688d388c82b6460002bf0ef3588cb2b5ae0002c07af3488cb2adae0000e25c44363e0ea6595770e25c4407a28e9a595d70e07e43e09a8e99595df0e22443b7a00e96595f70e23c43884f8e6a597570e07e4351328e695975f0dd1842e1300e655977f0e25c42d84d8e5a597d70e00842b1290e59597df0e15b11184c0e56597f7,
0x267b603819686b1c701c359f8f5a04205d1880e033b10f5988c85c68808036fd0f5801e85b45807833c92f5788c85b18802035ffcf5601a05b1580603720cf5506a01cc461982bf5290988c8cce8bb800e6ce8a92990cea599570e3de8a62970ce95995f0eaf28a028c0cba598570eb0c54016a0b3a586575af711197aa353b501005b0491197a9b53ad01005b2611197a93536d01002cb0ef51467b535afe005b2a11197a8352ed01402ccbaf4f462b52dafe002b718c7f7a704e683b001d37ef3c7a680e6419702ba52c7a7a604e583b002bceaf4b88cb4d5af8002c6048db7a504b983ac02cb0ef49634b4b5af8002cc7cf48632b4adaf8004b5c27f627f03d2464004b3ba7f227d03ca464004b1727ef27b83c9464004b88a7e626d83b4465004b74a7e515a03b2465004b4747e226b83b1465004b9727e015283ac46540,
0x36f7cccc04109d1581e0360d6ccb03f09ca5818036194cc903d09c958180164d8f6919f01c70238e35ea0cc403709c55818036fd0cc201e89b4580783612acc101c89b25806035ffccbd01a09b15806035f4ecbc00c09ac580183709ccba01e8974580783612acb901c89725806035ffccb701a09715806036056cb400c096c5801835a30f6808d8751883e035a56f6708a8749883a0549e80797b307478303035480f650888746883803596cf6408687458838033cccf6388c8729882a033b10f6288c87268828033d90f6188c872588280531e91197b0031e41040450aaf5f07c011e00e3054f580f77af071d830c033ae4f5d88c87168820033c62f5c88c871588200267b60382e006d1c701c267b60381a206c9c705c54ab207966406c78303026b7ef5b2dd86c747470268f807519e86c6c707026a500722dc86c5c707c,
0x50a531197bb80c9c040035a6234308a80c980b80420f0f7688c88c945800509991197ba80c5c04004256ad1c88c88b24580043900f7370d868c475804362ef7280b86344760035aa61ac1ad8631832e0434b2f7180b0631476004378cf70809062c47600433171194fd09a845c00433b11197b789a445c00433291194fa09a245c00514ef11932d81a180c00431f71197b7099445c004327b1197b6899245c00514391197b6019180c0042f7b1194f6098a45c00513fd11908a818980c005187cf6b088818680c0043bb2d0e331896845f0043b32d0b7b5096445f0043b44d0832e896245f0051e4ad074ef016180f0043f6ad031d0095845fc051e4ad074ef066183300370c095a01e8a74580783614a95701c8a72580603609a95201a0a71580603605694d00c0a6c5801837066cd001e89d4581f83714cccf04309d2581e0,
0x355cef990869a858c0803690cf9833d1a855d580369e8f975191a2a5d600356a4f961171a298c2a036aa2f955181a295d6003536ef941151a268c280356e2f931131a258c280368a0f925161a255d600347a40ed1111a1a8c200350f0f9110c9a168c20035342f9010a9a158c200360a0f8f5121a155d60036136f8e10818aa5d80035384f8d21318a98caa036236f8c10798a95d800350def8b21198a68ca80353fef8a21018a58ca80360f8f8910518a55d80034a32f8820e989a8ca0034feaf8720b98968ca0035250f8620998958ca0035d8af850fd18955d800339621d8208986a8c8007131f1197c20063c07003475ef831fd985a8c80034a80f821fa18568c80034beef811f818558c8003541af800e418555d8004226221d21486198320042192f7b88c88d24580050a1f1197bd00d1c0400420e6f7888c88ca45800,
0x70ae6fb788c80d682000627f6fb67da80d5c180070b3efb488c80d58200070ab2fb388c80d54600062724d7f7d900bd418006299ad7b7d880bb41800628a0d797d800bac180070a72faf88c80ba8200062a42d747d700b74180062b32d727d680b6c180070ae6fac88c80b6820006297cd6f7d580b5c180070b3efaa88c80b58200070ab2fa988c80b546000628c8a157d400af41800629eca137d380aec180070b02fa688c80ae8200062a6ea107d280adc180070bcefa488c80ad8200070b42fa388c80ad46000627e06757d100abc180070b4afa188c80ab8200070b66fa088c80ab46000378caf9f1da9aa45d578372e2f9e1d89aa25d5603502603632d9aa18c02036e40f9d1d79aa15d560358e608508d9a918c0e036faef9c3409a8a5d5803577ef9b08a9a898c0a036fe6f9a33f9a895d58034c960730889a868c080,
0x7100cfde88c812d8200070f68fdd88c812d4600062d22fdc6b1812bc1e0070f92fdb88c812b8200070fc2fda88c812b4600070ed0fd988c812ac6000a03211197ec007d00300a056d1197eb807c80300a06951197eb003c40100911c6fd57ea001c000c0a07cb1197e9807b00300a0aa0fd27e8807700300b02731197e800f5c04006246a1e77e780f541800a0b0efce6c1006f00300b02e31197e680eec0400b03331197e600edc0400626701df7e580ed41800b035b1197e500ebc0400627de1dc7e480eb41800626ca1da7e400eac180070a24fc788c80ea82000b02e31197e300dec0400b03f11197e280ddc0400626ecfc47e180dd41800b041b1197e100dbc04006294efc17e000db4180062852fbf7df00dac180070a72fbd88c80da82000b041b1197de00d7c0400628ccfbb7dd00d741800629acfb97dc00d6c1800,
0x71732d8988c824b460007168cd8788c824ac600070bb420788c803cc060071304d6c88c82354600071396d6588c822d4600071424d6188c822b4600071300d5f88c822ac600071208ffb88c8154c600071252ffa88c815382000711c2ff988c815346000711b0ff888c8152c6000710deff788c814e8200071182ff688c814d82000710e4ff588c814d460007117aff488c814b820007113cff388c814b46000710c4ff288c814ac6000549feff17f8013e80ec053bbe1d57f7803e40640550fefee7f6813d80ec062b44fec6bf013d41e005528afeb7f5013b80ec062e2afe96bd013b41e0062d68fe86bc013ac1e0070e68fe788c813a8200070efafe688c81368200070f7afe588c81358200070ed6fe488c81354600054e0efe37f1012f80eb062da0fe16b5012f41e0062f10fe06b4812ec1e0070f16fdf88c812e82000,
0x42b531193416a8ab000042e731195266a553000042fa91195256a54b00004309d1195236a52b000042c6911951fea4ab00004260b119519ea2ab0000429eb1196e96954b0000429131196e7e952b0000427431196e5694ab00004241d1196e0e92ab000041f1b119108e8aab0000429eb119800e554b0000429131198006552b0000427431197ffe54ab00004241d1197ff652ab000080e00ffd88c85290800041f1b1197fe64aab000070d7821f88c8039c060071b5267d88c82a8c600071bea67888c82a4c600071adc67288c82a346000719c467088c82a2c600071b2ca2288c8294c600071a54a1c88c82934600071a44a1a88c8292c600071824a0d88c828d46000718b4a0988c828b460007179aa0788c828ac6000718d8d9f88c8254c600071842d9b88c8253460007182ed9988c8252c6000716a4d8e88c824d46000,
0x437709c6809002c4060023cb3011808012b00e002430500f70e80cd00b803240511980700ccc0440164f619306b00cc80bb8243e900d70c00cb00b8032064a7086906b34750025c9262c315a6ab57000535dc6161caa5ba57c00263f23821c0a5ab57c00267721dc0eda56b57f00269ca1ce078255b57fc044d4869780613a88ec0051bea69588c93a50e0004492869380593a28ec00379ca9f580503a246560440e6683804938a8ec00375d29ed804038a465802677e0388038389c105c375cc9ea80303894658037bc100532e83624676044b4c64180212e28eb0037a6adf280182e2461604565863c80112d88ebc04355f1190f9eaa930000430531190f8eaa8b00004349b1191dc6aa530000435a31191db6aa4b000042ea11191d96aa2b0000432891193486a9530000433af1193476a94b0000432671193456a92b0000,
0x4b6b62990b1023c416404d4b615e46e863b030c02e0a07700a50e2d586002e31076d0a48e2b586005b05d11980f0d8ec40402f2e04770600ba3581602e0e84620548b8d581802f53ce4502e0b68d80582e360e410290b63580602e55ce400280b62d80602f6487370990398c61d854dd61ee56aea76b030054f361e95696a75b0300552a61e11b7ea6db03002689a1dc1e8aa6b55700553101d3560ea5db03c026b5a1ce1e62a5b557c02430501d70e81cd02380164f6a9b06b01cc823b8243e901c70c01cb02380263f23821c0a9ab55c002480701b5678173020e02689a1dc354a96b55f0026af41ce352295b55fc0231ef01a80c813500e003194511980c0034c0100164f61b50da013480ef84362cd1e80b803440600434b0d1980b00314060023ccd01580a012d00e0031ac3119809802cc0140164981a60d2812c80eb8,
0x3bd6ae812448268c17003bc98e7c2438262c17003bd6ab8e2428258c17c03b72b11923e81a8c1c003b71711981381a4c1c004909b11917881a380c003b6ab11923a01a2c1c003b5fb1198130194c1c00490f1119812819380c003b60d1198120192c1c0048fc11192ac818b80c003b44711922e018ac1c003bd6ab8e8118d18c41c03bd6ae818110c68c47003bc98e7c8108c62c47003bd6ab8e8100c58c47c03d4ce4f427993488ef803d1fa84d42613288ee003d2d284742313248ee004a12e18e88c812300e00589c911980f830d410003d4ce4f427992c88eb800e9c075d233038e465972f2ca7a80600ea3585602f36a7a20c48e93585e04ce4a0b0724868f030302ec3e79d0c28e8d585802f31279b0c00e8b585802e3be79305a8e53587e02e0e878b0548e4d587802e5007880b58e4b587804d1e2164470063c830c0,
0x2f15e027823b548d00582efc40588233544d00782ed34051822b542d00602ef880ba8223514d01f82eebe0b6821b513501e02f17e0b48213512d01e02ed240a6820b50b501802ec44051820350ad01802ee980ba81fb454d07f82edf80b681f3453507e02f0a017781eb452d07e02ea7c16f81e344d507802eede16c81db44b507802efb816a81d344ad07802e7e814b81cb42d506002ea7a0a681c342b506002e93005181bb42ad06002ebba0ba81b3154d1ff82eb5e0b681ab15351fe02edd217781a3152d1fe02e86016f819b14d51f802ec7816c819314b51f802ed1c2d9818b14ad1f802df66153818313551e002e7c42c4817b12d51e002eaba2c1817312b51e002eaa42bf816b12ad1e0069f6102c5ff80c780b802dda6153815b0b5518002e1c814b81530ad518002e3be0a6814b0ab518002e24405181430aad1800,
0x5b02711914081b5c1c006920306288c81b5820006912506188c81b546000a86bd1195f381af80c005b15f1190a781aec1c006919306088c81ae820005b1a91190a681adc1c00692b705f88c81ad82000691e305e88c81ad460005af3d11905401abc1c006925705d88c81ab820006927305c88c81ab460006918d05b88c81aac60006908f05a88c817a820006916705988c8176820006920305888c8175820006912505788c8175460006919305688c816e82000692b705588c816d82000691e305488c816d460006925705388c816b820006927305288c816b460006918d05188c816ac6000691b505088c815e82000692e504f88c815d820006921304e88c815d460006933b04d88c815b820006936104c88c815b460006927b04b88c815ac60006924704a88c8157820006928904988c815746000692b704888c8156c6000,
0x698c2eb988c825d4600069a54eb688c825b4600069948eb488c825ac60005b13282783c8257c17f06998ceb088c825746000699dceae88c8256c60006984eeab88c8255c60009852311983c007a00300988e911983b80790030098acd07683a807880300988ab11983a003840100894810730b00018000c098ccb072838807600300a834f11983800ee4040098e2306f76b006e00300a840511983701eb80c0068f2f06d88c81ea82000a834f11983600de40400a84bf11983581dd80c00a853f11983501db80c006903906988c81da82000a858311983401d780c00690ef06788c81d6820006917f06688c81d582000690a506588c81d546000a84bf11976a81bd80c00a867911976a01bb80c005af4f11914281bac1c006908f06488c81ba82000a86bd11976881b780c005b26111914101b6c1c006916706388c81b682000,
0x3c06a18c88cca95380003bb4030788cca5538000796fac0a88c8a52580003b3082e288cc9553800069d9882c88c82a9c600069e10bf188c82a74600069d2282288c82a6c600069d06bed88c82a5c600069bacee888c829d4600069cbabdb88c829b4600069bb6bd988c829ac600069caeee188c82974600069c48bd388c8296c600069b82edd88c8295c60005aa2d119843827d417004cf3b0860b2807d008c04d32f0850b1807c808c05ae87119842027b417004d65d0830ae807b008c05b0cced3841027ac17005afeeed08408277417004d77f0800ac0077008f05b452ecf83f8276c17005b232ecd83f0275c1700697a4ecb88c82754600069892ec488c826d4600069966ec088c826b460006985aebe88c826ac60005ae48be683e825f417c04d1c707c057805f008305b302be583d825ec17c05b3dcbe383d025dc17c0,
0x5100d119111061a8300054f580f77af1b1d8c0c01ccf0f46851039a465c01cda0f418508396465f01d37ef3c85002e6461701bd6f11984f826a417004947f09e88c806a008002a97711946d00698030049b7b09d88c806880800499df09c88c8062808001ccf0f4684d825a417c0496cf09a88c805a008002abe711963a0059803c049db909988c8058808001ccd6f4184c0256417f0496bf09788c8056008001ccf0f4684b019a41dc02bb1909584a019980cc01cda0f41849819641df03d55d092157875108fe03d267091277074508f803d27f090276074488f803cc4308f41e871508e003cccf08e41d871488e001fe0e0b88468713830ec3caff08c41b871288e002f5f908b40486c4c74783d2c908a27705c5083803d2dd08927605c4883803d93508815785b1082e03c4c605d88ccaa9380003c3620c388ccaa538000,
0x34eb007c21368a9b0aa034c32101211e8a6b0a8034f420ff21068a5b0a80347a40ed20ee89ab0a0034b901fe20be896b0a0034de81fc209e895b0a00344d21cc1fde85ab0800347401cb1fa6856b0800348ac1ca1f86855b0800349fa07c39962a9b2aa0347ee101398e2a6b2a8034aa80ff397e2a5b2a80344300ed397629ab2a00347a01fe395e296b2a00349a01fc394e295b2a00339621d8394626ab2800342401cc390e25ab2800344ec3c638ee256b2800346363c438de255b280062f230a550a018f41d803368436d377e16ab200033ac636c373615ab200033c3436b3706156b200033d5236a36ee155b200035a625ef08a834982f803588e5e4117032982e0041bcc71288c812700e00358ae5dc113032582e0035aa61ac1ad9a318c2e035aa434b30018d18cbe0359d233a2fe98c58cb8035aa61ac2fd98b18cae0,
0x61eb50aa88c835b4600061d590a988c835ac600061e170a888c83574600061e450a788c8356c600061ccb0a688c8355c600061b2a1e788c82f54600061c8c1df88c82ed4600061d8c1dc88c82eb4600061c201da88c82eac600061cd4fc488c82dd4600061eb4fc188c82db4600061d58fbf88c82dac600061e16fbb88c82d74600061e44fb988c82d6c600061ccafb688c82d5c600061d0cd7f88c82bd4600061efed7b88c82bb4600061da6d7988c82bac600061f8cd7488c82b74600061fcad7288c82b6c600061e50d6f88c82b5c600061dfca1588c82af4600061e68a1388c82aec600061eb4a1088c82adc6000358e608508dea91b00e03509a07c08aea89b00a034f44070086ea85b00803503a07c1176a29b02a034d781011156a26b0280350b00ff1136a25b028034ba00e610cea16b020034dba0e510aea15b0200,
0x552a61e186204ed83b0054f001dd86184eb83b005490e0fc86104be83ac053b4c1d586080be4184054fc00f786004bd83ac0550fcd7c85f84bb83ac054c2ea1685f04af83ab09086d11985e80740030090e9f0bc85d807200300a031b11985d00f14040090e9f0b985c00710030090e390b785b00708030090af311985a803040100a044b11985a00ec40400910b30b37ea006c00300a056d11985901dc80c00a056d11985880dc40400a069911985801d700c00618ea39988c83d546000a056d1197eb81bc80c00a07cb1197e981bb00c00a089d1197e881b700c0061a9c38988c83b546000a090b1196c101af00c0061bc838588c83ad4600061cb438288c83ab4600061b4e38088c83aac600061b2b0af88c83754600061c8d0ae88c836d4600061d8d0ad88c836b4600061c210ac88c836ac600061cd50ab88c835d46000,
0x164c80df1a904d483bf8421a0f7c88c80d44180042d16f7986a00d14180042a70f7486980c541800164f633419984b483af84256cd1e88c80b441800430c2d1986880b1418001634e32719304ac83ab8425529c688c80ac41800164f63120da033482ef8318e511986803334110024810e16867813300ee01649830b0d2832c82eb837570d531d88ea25956037210d4c3408e8a5958037234d4933f8e895958036bb4d415190e2a5960036c64d3e5180e2959600164d30ce2f006270308e36a44d3a5160e25596002677e0388668d89c405c372b49ed3408b8a58580372ce9ea33f8b895858037bc100532e8b6258760545301f986604fa83b005371c37c86580fa419005350a37886500f94190054c541ee86484f683b005396437586400f64190054d9e1e986384f583b0054bc01e586304ee83b0053d0a37186280ee41940,
0x4d6410e50ac0177020f04d0450e4057815f0203088dd51190b00068003009851d11987180e440400892e10e28708064003009851911987001e280c009850911986f80e240400892f70de159006200300984c711986e80e1404008928f0dc157806100300891f70db1568060803009870b11986d01d880c00986e511986c80d840400988e911983b81b900c00988e911983a81b880c0098ad511976b01ae00c005ac9311915006eac70005aed911914a06dac70005b07b11914886d6c70005ae2711914786d5c70005af4f11914286bac70005b26111914106b6c70005b02711914086b5c70005b15f1190a786aec70005b1a91190a686adc70005af3d11905406abc70005b360be586c031ec11c03b4031193cc068ac70003aeb91193b5062ac7000164f6e040da073488ef816498e010d2872c88eb8164f6dfd06b05cc883b8,
0x9084311988081c480c009082b11988000c440400907d711987f81c280c00907d911987f00c2404009073311987e80c14040090b8f11985c01b100c0090b4f11985b01b080c005505a0f77f6863d832c035a4a98608a8d498bf803588e97f1170d298be00358ae97a1130d258be00493510fb88c81a2820004915b0fa88c818a820002a8d911979e816680f004936b0f888c8162820002a8d911979e8666833004a2bf0f488c8066008800e9b81738798c4e441971fe0e0b88469b138c0ec4cb9b0f215d01f5023004cf170f115c01f4823004cc210f015a81f2823004d2970ef15401ed023004d1170ee15301ec823004d3570ed15081eb023004d2350ec14e01dd023c04d5e70eb14d01dc823c04d97d0ea14a81db023c04d51f0e90ac01d7023f04ce7f0e80b2817d020c04d2730e70b1817c820c04d55f0e60ae817b020c0,
0x88cdf119277018500c0088ce1119276018480c0088bd1119274018280c0043902d21882804c4078041fb30a488c83454600041c7b0a388c831546000164c819b2e212d48ebf841fdcf7488c82c546000164dc0cb2db12b48eaf8160640612d812ac8eab8164c859c1a90cd48bbf843900d2170d80cc419801613c2054b4989c8c23a531646271df83ea4640052e8a6241de83e94640052bae61c1dd03e546400533a861b1d403da46400531906181d283d946400534626171ce83d646400535dc6161ca83ba46500533c66141c983b9465005379e6131c683b646500539226120f183ae46540535e837c0fb82fa46100533d43780fa82f946100537c43750f602f64610053afe3710f182ee46140538d21d507d02be460409086511988201c880c009084711988180c840400816b21ef88c8048003809085d11988101c500c00,
0x1663419148c92cb0e3ae3bc3ab5c184068cc71801665e19948e12d30e3ee1664c19548d92cd0e3be1665c0c948c12b30e2ee1e31e08f88a19598c3cc1665e0c92c704b3038ee23c6b1198898cacc41444256ad1c88c813241e00164985a00d28d2c8beb84378cf7d809012c41e00164f65aa06b0d4c8bfb8164f65a60da0d348bef8164f6e0706b074c88fb84362ef7f80b813441e00434b2f7e80b013141e00164f631906b034c82fb88169a3b088c812200e00816483ae88c812100e004a01f10988c809880a0088dc7119883819100c0088d95119883019080c0088db911927c018a00c0088d8f11927a818900c0088d69119279818880c00]
def table (i : Fin 4377) : Row :=
  let v := (blocks.getD (i.val/32) 0) >>> (80*(i.val%32))
  ⟨((v >>> 0) % 34359738368), ((v >>> 35) % 8192), ((v >>> 48) % 8192), ((v >>> 61) % 16384), ((v >>> 75) % 32)⟩
def page (j : ℕ) : Bool := (List.range 64).all fun k =>
  if h : j*64+k < 4377 then subRow table 17 87381 43690 1640560 1000000 16383 21 ⟨j*64+k,h⟩ else true
end OMA.ShuffleRedirect.Small
namespace OMA.ShuffleRedirect.Small
def group (g : ℕ) : Bool := (List.range 3).all fun k => if 3*g+k < 69 then page (3*g+k) else true
end OMA.ShuffleRedirect.Small

section
namespace ShuffleBlocks
open OMA.S_oeis_a384728
theorem root_maps {length : ℕ} {word : Fin (2 * length) → Fin 2} {root : Fin length → Fin 2} :
    IsRoot word root ↔ ∃ first second : Fin length ↪o Fin (2 * length),
      (∀ left right, first left ≠ second right) ∧
      (∀ index, word (first index) = root index) ∧ (∀ index, word (second index) = root index) := by
  constructor
  · rintro ⟨front, back, frontCard, backCard, separate, firstFollows, secondFollows⟩
    refine ⟨front.orderEmbOfFin frontCard, back.orderEmbOfFin backCard, ?_, firstFollows, secondFollows⟩
    intro left right equal
    exact Finset.disjoint_left.mp separate (front.orderEmbOfFin_mem frontCard left)
      (equal ▸ back.orderEmbOfFin_mem backCard right)
  · rintro ⟨first, second, separate, firstFollows, secondFollows⟩
    let front := Finset.univ.map first.toEmbedding
    let back := Finset.univ.map second.toEmbedding
    have frontCard : front.card = length := by simp [front]
    have backCard : back.card = length := by simp [back]
    have firstEq : first = front.orderEmbOfFin frontCard := Finset.orderEmbOfFin_unique' frontCard
      (fun index => Finset.mem_map.mpr ⟨index, Finset.mem_univ _, rfl⟩)
    have secondEq : second = back.orderEmbOfFin backCard := Finset.orderEmbOfFin_unique' backCard
      (fun index => Finset.mem_map.mpr ⟨index, Finset.mem_univ _, rfl⟩)
    refine ⟨front, back, frontCard, backCard, Finset.disjoint_left.mpr ?_, firstEq ▸ firstFollows,
      secondEq ▸ secondFollows⟩
    intro point frontMem backMem
    obtain ⟨left, _, leftEq⟩ := Finset.mem_map.mp frontMem
    obtain ⟨right, _, rightEq⟩ := Finset.mem_map.mp backMem
    exact separate left right (leftEq.trans rightEq.symm)
def words {front back : ℕ} (first : Fin (2 * front) → Fin 2) (second : Fin (2 * back) → Fin 2) :
    Fin (2 * (front + back)) → Fin 2 := Fin.append first second ∘ Fin.cast (Nat.mul_add 2 front back)
def positions {front back : ℕ} (first : Fin front ↪o Fin (2 * front)) (second : Fin back ↪o Fin (2 * back)) :
    Fin (front + back) → Fin (2 * (front + back)) := Fin.append
      (fun index => Fin.cast (Nat.mul_add 2 front back).symm ((first index).castAdd (2 * back)))
      (fun index => Fin.cast (Nat.mul_add 2 front back).symm (Fin.natAdd (2 * front) (second index)))
theorem positions_strict {front back : ℕ} (first : Fin front ↪o Fin (2 * front))
    (second : Fin back ↪o Fin (2 * back)) : StrictMono (positions first second) := by
  intro early late order
  induction early using Fin.addCases <;> induction late using Fin.addCases <;>
    simp only [positions, Fin.append_left, Fin.append_right, Fin.lt_def, Fin.val_cast,
      Fin.val_castAdd, Fin.val_natAdd] at *
  · exact first.strictMono order
  · omega
  · omega
  · exact Nat.add_lt_add_left (second.strictMono (Nat.lt_of_add_lt_add_left order)) _
theorem positions_separate {front back : ℕ} {first other : Fin front ↪o Fin (2 * front)}
    {second last : Fin back ↪o Fin (2 * back)} (leftSep : ∀ left right, first left ≠ other right)
    (rightSep : ∀ left right, second left ≠ last right) :
    ∀ left right, positions first second left ≠ positions other last right := by
  intro left right equal
  induction left using Fin.addCases <;> induction right using Fin.addCases <;>
    have values := congrArg Fin.val equal <;> simp [positions] at values <;>
    first | exact leftSep _ _ values | exact rightSep _ _ values | exact leftSep _ _ (Fin.ext values) |
      exact rightSep _ _ (Fin.ext values) | omega
theorem positions_read {front back : ℕ} {first : Fin front ↪o Fin (2 * front)}
    {second : Fin back ↪o Fin (2 * back)} {left right rootLeft rootRight}
    (leftEq : ∀ index, left (first index) = rootLeft index)
    (rightEq : ∀ index, right (second index) = rootRight index) :
    ∀ index, words left right (positions first second index) = Fin.append rootLeft rootRight index := by
  intro index
  induction index using Fin.addCases <;> simp [words, positions, leftEq, rightEq]
theorem append_root {front back : ℕ} {first : Fin (2 * front) → Fin 2} {second : Fin (2 * back) → Fin 2}
    {rootLeft rootRight} (leftRoot : IsRoot first rootLeft) (rightRoot : IsRoot second rootRight) :
    IsRoot (words first second) (Fin.append rootLeft rootRight) := by
  obtain ⟨leftMap, otherLeft, leftSep, leftEq, otherLeftEq⟩ := root_maps.mp leftRoot
  obtain ⟨rightMap, otherRight, rightSep, rightEq, otherRightEq⟩ := root_maps.mp rightRoot
  exact root_maps.mpr ⟨OrderEmbedding.ofStrictMono _ (positions_strict leftMap rightMap),
    OrderEmbedding.ofStrictMono _ (positions_strict otherLeft otherRight), positions_separate leftSep rightSep,
    positions_read leftEq rightEq, positions_read otherLeftEq otherRightEq⟩
theorem count_append {front back : ℕ} (first : Fin (2 * front) → Fin 2) (second : Fin (2 * back) → Fin 2) :
    numRoots first * numRoots second ≤ numRoots (words first second) := by
  unfold numRoots
  rw [← Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn (fun pair => Fin.append pair.1 pair.2)
  · intro pair member
    exact append_root member.1 member.2
  · intro left _ right _ equal
    apply Prod.ext
    · funext index
      simpa only [Fin.append_left] using congrFun equal (Fin.castAdd back index)
    · funext index
      simpa only [Fin.append_right] using congrFun equal (Fin.natAdd front index)
theorem zero_count (length : ℕ) : 1 ≤ numRoots (fun _ : Fin (2 * length) => 0) := by
  let cast := (Fin.castOrderIso (two_mul length).symm).toOrderEmbedding
  let first := (Fin.castAddOrderEmb length).trans cast
  let second := (Fin.natAddOrderEmb length).trans cast
  have root : IsRoot (fun _ : Fin (2 * length) => 0) (fun _ => 0) := by
    refine root_maps.mpr ⟨first, second, ?_, fun _ => rfl, fun _ => rfl⟩
    intro left right equal
    have values := congrArg Fin.val equal
    change left.val = length + right.val at values
    omega
  unfold numRoots
  exact (Set.ncard_pos (Set.toFinite _)).2 ⟨_, root⟩
theorem block_bound {block : ℕ} (positive : 0 < block) (witness : Fin (2 * block) → Fin 2) (total : ℕ) :
    ∃ word : Fin (2 * total) → Fin 2, numRoots witness ^ (total / block) ≤ numRoots word := by
  induction total using Nat.strong_induction_on with
  | h total smaller =>
    by_cases short : total < block
    · exact ⟨fun _ => 0, by simpa [Nat.div_eq_of_lt short] using zero_count total⟩
    · obtain ⟨rest, bound⟩ := smaller (total - block) (by omega)
      have size : block + (total - block) = total := by omega
      have quotient : total / block = (total - block) / block + 1 := by
        calc total / block = ((total - block) + block) / block := by congr 1; omega
             _ = _ := Nat.add_div_right _ positive
      have combined : ∃ word : Fin (2 * (block + (total - block))) → Fin 2,
          numRoots witness ^ ((total - block) / block + 1) ≤ numRoots word := by
        refine ⟨words witness rest, ?_⟩
        rw [pow_succ, Nat.mul_comm]
        exact (Nat.mul_le_mul_left (numRoots witness) bound).trans (count_append witness rest)
      rw [size] at combined
      rwa [quotient]
end ShuffleBlocks
namespace ShuffleSeparation
open OMA.S_oeis_a384728
end ShuffleSeparation
namespace ShuffleSeparation
open OMA.S_oeis_a384728
end ShuffleSeparation
end
section
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
abbrev Bit := Fin 2
inductive Merge {α : Type*} : List α → List α → List α → Prop
  | nil : Merge [] [] []
  | left (a : α) {x y w} : Merge x y w → Merge (a::x) y (a::w)
  | right (a : α) {x y w} : Merge x y w → Merge x (a::y) (a::w)
theorem Merge.swap {α : Type*} {x y w : List α} (h : Merge x y w) : Merge y x w := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact .right a ih
  | right a _ ih => exact .left a ih
private theorem filter_merge {α β : Type*} (p : α → Bool) (f : α → β) (l : List α) :
    Merge ((l.filter p).map f) ((l.filter (!p ·)).map f) (l.map f) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases h : p a
    · simpa [List.filter_cons,h] using Merge.right (f a) ih
    · simpa [List.filter_cons,h] using Merge.left (f a) ih
private theorem positions_eq {N k : ℕ} (S : Finset (Fin N)) (h : S.card=k) :
    (List.finRange N).filter (fun i => decide (i∈S)) = List.ofFn (S.orderEmbOfFin h) := by
  apply List.SortedLT.eq_of_mem_iff
  · exact (List.sortedLT_finRange N).pairwise.filter _ |>.sortedLT
  · exact List.sortedLT_ofFn_iff.mpr (S.orderEmbOfFin h).strictMono
  · intro x
    simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_ofFn]
    change x∈S ↔ x∈Set.range (S.orderEmbOfFin h)
    rw [Finset.range_orderEmbOfFin]
    rfl
theorem root_merge {n : ℕ} {w : Fin (2*n) → Bit} {u : Fin n → Bit} (h : IsRoot w u) :
    Merge (List.ofFn u) (List.ofFn u) (List.ofFn w) := by
  obtain ⟨S,T,hS,hT,hd,hs,ht⟩ := h
  have hall : S∪T=Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hd,hS,hT,Fintype.card_fin]
    omega
  have hcomp (i : Fin (2*n)) : i∈T ↔ i∉S := by
    have hu : i∈S∪T := hall ▸ Finset.mem_univ _
    have hd' : i∈S → i∉T := fun hi => Finset.disjoint_left.mp hd hi
    simp only [Finset.mem_union] at hu
    tauto
  have pred : (fun i : Fin (2*n) => !(decide (i ∈ S))) = fun i => decide (i∈T) := by
    funext i; simp [hcomp]
  have hh := filter_merge (fun i : Fin (2*n) => decide (i∈S)) w (List.finRange _)
  rw [pred,positions_eq S hS,positions_eq T hT] at hh
  simpa [List.map_ofFn,← List.ofFn_eq_map,Function.comp_def,hs,ht] using hh
inductive Run {α : Type*} : List α → List α → List α → List α → Prop
  | stop (q) : Run [] q [] q
  | emit (a : α) {w q x r} : Run w (q++[a]) x r → Run (a::w) q (a::x) r
  | pop (a : α) {w q x r} : Run w q x r → Run (a::w) (a::q) x r
theorem merge_run {α : Type*} (w : List α) :
    ∀ x q, Merge x (q++x) w → Run w q x [] := by
  induction w with
  | nil =>
    intro x q h
    generalize hy : q++x=y at h
    cases h
    simp at hy
    exact hy ▸ Run.stop []
  | cons a w ih =>
    intro x q h
    generalize hy : q++x=y at h
    cases h with
    | left _ h' =>
      apply Run.emit
      apply ih
      simpa [←hy,List.append_assoc] using h'
    | right _ h' =>
      cases q with
      | nil =>
        simp only [List.nil_append] at hy
        subst x
        apply Run.emit
        apply ih
        simpa using h'.swap
      | cons b q =>
        simp only [List.cons_append,List.cons.injEq] at hy
        obtain ⟨rfl,rfl⟩ := hy
        exact Run.pop _ (ih _ _ h')
theorem root_run {n : ℕ} {w : Fin (2*n) → Bit} {u : Fin n → Bit} (h : IsRoot w u) :
    Run (List.ofFn w) [] (List.ofFn u) [] :=
  merge_run _ _ [] (root_merge h)
end OMA.ShuffleUpper
namespace OMA.ShuffleUpper
theorem Run.split {α : Type*} (w₁ w₂ : List α) {q x r : List α}
    (h : Run (w₁++w₂) q x r) :
    ∃ x₁ x₂ q', x=x₁++x₂ ∧ Run w₁ q x₁ q' ∧ Run w₂ q' x₂ r := by
  induction w₁ generalizing q x with
  | nil => exact ⟨[],x,q,rfl,.stop _,h⟩
  | cons a w₁ ih =>
    cases h with
    | emit _ hs =>
      obtain ⟨x₁,x₂,q',rfl,h₁,h₂⟩ := ih hs
      exact ⟨a::x₁,x₂,q',rfl,.emit _ h₁,h₂⟩
    | pop _ hs =>
      obtain ⟨x₁,x₂,q',rfl,h₁,h₂⟩ := ih hs
      exact ⟨x₁,x₂,q',rfl,.pop _ h₁,h₂⟩
theorem Run.block {α : Type*} {w q x r : List α} (h : Run w q x r) :
    ∃ y, Merge x y w ∧ q++x=y++r := by
  induction h with
  | stop q => exact ⟨[],.nil,by simp⟩
  | emit a _ ih =>
    obtain ⟨y,hy,eq⟩ := ih
    exact ⟨y,.left _ hy,by simpa [List.append_assoc] using eq⟩
  | pop a _ ih =>
    obtain ⟨y,hy,eq⟩ := ih
    exact ⟨a::y,.right _ hy,by simp [eq]⟩
theorem untouched {α : Type*} {q x y r : List α} (hs : y.length ≤ q.length) :
    q++x=y++r ↔ ∃ z, q=y++z ∧ r=z++x := by
  constructor
  · intro h
    rcases List.append_eq_append_iff.mp h with ⟨z,hy,hx⟩ | ⟨z,hq,hr⟩
    · have hlen := congrArg List.length hy
      simp only [List.length_append] at hlen
      have hz : z.length = 0 := by omega
      obtain rfl := List.length_eq_zero_iff.mp hz
      simp_all
    · exact ⟨z,hq,hr⟩
  · rintro ⟨z,rfl,rfl⟩
    simp [List.append_assoc]
theorem overlap {α : Type*} {q x y r : List α} (hs : q.length ≤ y.length) :
    q++x=y++r ↔ ∃ v, y=q++v ∧ x=v++r := by
  rw [eq_comm]
  exact untouched hs
end OMA.ShuffleUpper
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
def biparts : List Bit → Finset (List Bit × List Bit)
  | [] => {([],[])}
  | b::w => (biparts w).image (fun p => (b::p.1,p.2)) ∪
      (biparts w).image (fun p => (p.1,b::p.2))
theorem mem_biparts {w x y : List Bit} : (x,y)∈biparts w ↔ Merge x y w := by
  induction w generalizing x y with
  | nil => constructor
           · simp only [biparts,Finset.mem_singleton,Prod.mk.injEq]
             rintro ⟨rfl,rfl⟩; exact .nil
           · intro h; cases h; simp [biparts]
  | cons a w ih =>
    constructor
    · simp only [biparts,Finset.mem_union,Finset.mem_image]
      rintro (⟨⟨u,v⟩,hu,h⟩|⟨⟨u,v⟩,hu,h⟩)
      · cases h; exact .left _ (ih.mp hu)
      · cases h; exact .right _ (ih.mp hu)
    · intro h
      cases h with
      | left _ hy => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,ih.mpr hy,rfl⟩)
      | right _ hy => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,ih.mpr hy,rfl⟩)
def options (w q : List Bit) : Finset (List Bit × List Bit) :=
  (biparts w).biUnion fun p =>
    let r := (q++p.1).drop p.2.length
    if q++p.1=p.2++r then {(p.1,r)} else ∅
theorem mem_options {w q x r : List Bit} :
    (x,r)∈options w q ↔ ∃ y, Merge x y w ∧ q++x=y++r := by
  constructor
  · intro hm
    obtain ⟨⟨x',y⟩,hp,hh⟩ := Finset.mem_biUnion.mp hm
    dsimp at hh
    split at hh
    next he =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hh)
      exact ⟨y,mem_biparts.mp hp,he⟩
    next => exact (Finset.notMem_empty _ hh).elim
  · rintro ⟨y,hm,he⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨(x,y),mem_biparts.mpr hm,?_⟩
    simp [he]
def endings : List (List Bit) → List Bit → List Bit → Finset (List Bit)
  | [],q,r => if q=r then {[]} else ∅
  | w::ws,q,r => (options w q).biUnion fun p =>
      (endings ws p.2 r).image (p.1++·)
def pathCount : List (List Bit) → List Bit → List Bit → ℕ
  | [],q,r => if q=r then 1 else 0
  | w::ws,q,r => ∑ p ∈ options w q, pathCount ws p.2 r
theorem mem_endings_of_run {blocks : List (List Bit)} {q x r : List Bit}
    (h : Run blocks.flatten q x r) : x∈endings blocks q r := by
  induction blocks generalizing q x with
  | nil => cases h; simp [endings]
  | cons w ws ih =>
    obtain ⟨x₁,x₂,q',rfl,h₁,h₂⟩ := Run.split w ws.flatten h
    exact Finset.mem_biUnion.mpr ⟨(x₁,q'),mem_options.mpr h₁.block,
      Finset.mem_image.mpr ⟨x₂,ih h₂,rfl⟩⟩
theorem endings_le_count (blocks : List (List Bit)) (q r : List Bit) :
    (endings blocks q r).card ≤ pathCount blocks q r := by
  induction blocks generalizing q with
  | nil => by_cases h : q=r <;> simp [endings,pathCount,h]
  | cons w ws ih =>
    exact (Finset.card_biUnion_le).trans <| Finset.sum_le_sum fun p _ =>
      Finset.card_image_le.trans (ih p.2)
theorem roots_le_count {n : ℕ} (w : Fin (2*n) → Bit) (blocks : List (List Bit))
    (hw : blocks.flatten=List.ofFn w) :
    numRoots w ≤ pathCount blocks [] [] := by
  classical
  have he : Set.ncard {u : Fin n → Bit | IsRoot w u} ≤
      (↑(endings blocks [] []) : Set (List Bit)).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun u => List.ofFn u)
    · intro u hu
      exact mem_endings_of_run (hw ▸ root_run hu)
    · exact List.ofFn_injective.injOn
  rw [Set.ncard_coe_finset] at he
  exact he.trans (endings_le_count blocks [] [])
end OMA.ShuffleUpper
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
noncomputable def squareMass (f : List Bit → ℝ) (d : ℕ) : ℝ :=
  ∑ v : Fin d → Bit, f (List.ofFn v)^2
noncomputable def step (w : List Bit) (f : List Bit → ℝ) (q : List Bit) : ℝ :=
  ∑ p ∈ options w q, f p.2
def BlockEstimate (w : List Bit) (C : ℝ) : Prop :=
  ∀ (f : List Bit → ℝ) (K : ℝ), 0 ≤ K → (∀ d, squareMass f d ≤ K^2) →
    ∀ d, squareMass (step w f) d ≤ (C*K)^2
theorem repeated_mass (w : List Bit) {C : ℝ} (hC : 0 ≤ C) (h : BlockEstimate w C) (k d : ℕ) :
    squareMass (fun q => (pathCount (List.replicate k w) q [] : ℝ)) d ≤ (C^k)^2 := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero => simp [squareMass,pathCount]
    | succ d => simp [squareMass,pathCount]
  | succ k ih =>
    have hh := h (fun q => (pathCount (List.replicate k w) q [] : ℝ)) (C^k)
      (pow_nonneg hC k) ih d
    have eq : (fun q => (pathCount (List.replicate (k+1) w) q [] : ℝ)) =
        step w (fun q => (pathCount (List.replicate k w) q [] : ℝ)) := by
      funext q; simp [List.replicate_succ,pathCount,step]
    rw [eq,pow_succ' C k]
    exact hh
theorem count_replicate (w : List Bit) {C : ℝ} (hC : 0 ≤ C) (h : BlockEstimate w C) (k : ℕ) :
    (pathCount (List.replicate k w) [] [] : ℝ) ≤ C^k := by
  have hh := repeated_mass w hC h k 0
  simp [squareMass] at hh
  have hpos : 0 ≤ C^k := pow_nonneg hC k
  nlinarith
theorem pre_append_even (m n : ℕ) (hm : Even m) :
    List.ofFn (pre (m+n)) = List.ofFn (pre m) ++ List.ofFn (pre n) := by
  obtain ⟨k,hk⟩ := hm
  apply List.ext_getElem
  · simp; omega
  · intro i hA hB
    by_cases h : i < 2*m
    · rw [List.getElem_append_left (show i < (List.ofFn (pre m)).length by simpa using h)]
      simp only [List.getElem_ofFn,pre]
    · have h' : (List.ofFn (pre m)).length ≤ i := by simp; omega
      rw [List.getElem_append_right h']
      simp only [List.getElem_ofFn,List.length_ofFn,pre]
      have hmod : (i-2*m)/2%2=i/2%2 := by omega
      rw [hmod]
theorem pre_repeat (m : ℕ) (hm : Even m) (k : ℕ) :
    (List.replicate k (List.ofFn (pre m))).flatten = List.ofFn (pre (m*k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,ih, Nat.mul_succ, Nat.add_comm,
      pre_append_even m (m*k) hm]
theorem root_multiple_bound (m : ℕ) (hm : Even m) (C : ℕ)
    (test : BlockEstimate (List.ofFn (pre m)) C) (k : ℕ) : a (m*k) ≤ C^k := by
  have h₁ := roots_le_count (pre (m*k)) _ (pre_repeat m hm k)
  have h₂ := count_replicate _ (Nat.cast_nonneg C) test k
  exact h₁.trans (by exact_mod_cast h₂)
end OMA.ShuffleUpper
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
private theorem constant_one (b : Bit) : 1 ≤ numRoots (n:=1) (fun _ => b) := by
  let f : Fin 1 ↪o Fin (2*1) := Fin.castAddOrderEmb 1
  let g : Fin 1 ↪o Fin (2*1) := Fin.natAddOrderEmb 1
  have hh : IsRoot (n:=1) (fun _ => b) (fun _ => b) := by
    refine ShuffleBlocks.root_maps.mpr ⟨f,g,?_,fun _ => rfl,fun _ => rfl⟩
    intro i j
    fin_cases i; fin_cases j; decide
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,hh⟩
private theorem next_pair (n : ℕ) :
    pre (n+1)=ShuffleBlocks.words (pre n) (fun _ : Fin (2*1) => if n%2=0 then 0 else 1) := by
  funext i
  unfold ShuffleBlocks.words
  change pre (n+1) i = Fin.append (pre n) _ (Fin.cast _ i)
  by_cases h : i.val < 2*n
  · have eq : Fin.cast (Nat.mul_add 2 n 1) i =
        (⟨i.val,h⟩ : Fin (2*n)).castAdd (2*1) := Fin.ext rfl
    rw [eq,Fin.append_left]
    rfl
  · have hi := i.isLt
    have low : 2*n ≤ i.val := by omega
    let j : Fin (2*1) := ⟨i.val-2*n,by omega⟩
    have eq : Fin.cast (Nat.mul_add 2 n 1) i = Fin.natAdd (2*n) j := by
      apply Fin.ext; simp [j]; omega
    rw [eq,Fin.append_right]
    change (if i.val/2%2 = 0 then 0 else 1) = _
    have hi' : i.val/2=n := by omega
    rw [hi']
theorem monotone_a : Monotone a := by
  apply monotone_nat_of_le_succ
  intro n
  let b : Bit := if n%2=0 then 0 else 1
  have h := ShuffleBlocks.count_append (pre n) (fun _ : Fin (2*1) => b)
  calc
    a n = numRoots (pre n)*1 := by simp [a]
    _ ≤ numRoots (pre n)*numRoots (fun _ : Fin (2*1) => b) :=
      Nat.mul_le_mul_left _ (constant_one b)
    _ ≤ a (n+1) := by simpa [a,next_pair,b] using h
theorem upper_all_14 (test : BlockEstimate (List.ofFn (pre 14)) 1023) :
    ∀ n : ℕ, a n ≤ 1023^((n+13)/14) := by
  intro n
  refine (monotone_a (show n ≤ 14*((n+13)/14) by omega)).trans ?_
  exact root_multiple_bound 14 (by decide) 1023 test _
end OMA.ShuffleUpper
end
section
noncomputable section
namespace OMA.ShuffleSchur
open Finset
variable {R C : Type*} [Fintype R] [Fintype C]
theorem weighted_schur (M : R → C → ℝ) (u : C → ℝ) (L : ℝ)
    (hM : ∀ i j, 0≤M i j) (hu : ∀ j, 0<u j)
    (test : ∀ j, ∑ i, M i j*(∑ k, M i k*u k) ≤ L^2*u j) (x : C → ℝ) :
    ∑ i, (∑ j, M i j*x j)^2 ≤ L^2*∑ j, (x j)^2 := by
  let row := fun i=>∑ j, M i j*u j
  let wt := fun j=>(x j)^2/u j
  have wp (j:C) : 0≤wt j := div_nonneg (sq_nonneg _) (hu j).le
  have rowBound (i:R) : (∑ j,M i j*x j)^2 ≤ row i * ∑ j,M i j*wt j := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    · exact fun j _=>mul_nonneg (hM i j) (hu j).le
    · exact fun j _=>mul_nonneg (hM i j) (wp j)
    · intro j _
      apply le_of_eq
      dsimp [wt]
      field_simp [(hu j).ne']
  calc ∑ i, (∑ j,M i j*x j)^2 ≤ ∑ i, row i * ∑ j,M i j*wt j := Finset.sum_le_sum (fun i _=>rowBound i)
       _ = ∑ j, (∑ i,M i j*row i)*wt j := by
         simp only [Finset.mul_sum,Finset.sum_mul]
         rw [Finset.sum_comm]
         congr 1
         ext j
         apply Finset.sum_congr rfl
         intro i _
         ring
       _ ≤ ∑ j,(L^2*u j)*wt j := Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (test j) (wp j))
       _ = L^2*∑ j,(x j)^2 := by
         rw [Finset.mul_sum]
         apply Finset.sum_congr rfl
         intro j _
         dsimp [wt];field_simp [(hu j).ne']
end OMA.ShuffleSchur
end
end
section
noncomputable section
namespace OMA.ShuffleSchur
open Finset
variable {R C : Type*} [Fintype R] [Fintype C]
theorem transpose_bound (M:R→C→ℝ) (L:ℝ)
    (bound:∀ x:C→ℝ, ∑ r,(∑ c,M r c*x c)^2 ≤ L^2*∑ c,(x c)^2)
    (y:R→ℝ) : ∑ c,(∑ r,M r c*y r)^2 ≤ L^2*∑ r,(y r)^2 := by
  let z:=fun c=>∑ r,M r c*y r
  let az:=fun r=>∑ c,M r c*z c
  let S:=∑ c,(z c)^2
  have eq:S=∑ r,az r*y r := by
    change (∑ c,(z c)^2)=_
    simp only [az,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    calc (z c)^2 = (∑ r,M r c*y r)*z c := by rw [←pow_two]
         _ = _ := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; ring
  have cs:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ az y
  rw [←eq] at cs
  have prod:=mul_le_mul_of_nonneg_right (bound z) (show 0≤∑ r,(y r)^2 by positivity)
  change S≤_
  by_cases pos:0<S
  · have combined:S^2≤(L^2*S)*(∑ r,(y r)^2):=cs.trans prod
    apply le_of_mul_le_mul_left (a:=S) _ pos
    nlinarith only [combined]
  · have : 0≤L^2*∑ r,(y r)^2 := by positivity
    linarith
theorem sum_of_bounds {E:Type*} [Fintype E] (z:E→C→ℝ) (b:E→ℝ) (bp:∀e,0≤b e)
    (bound:∀e,∑ c,(z e c)^2≤(b e)^2) :
    ∑ c,(∑ e,z e c)^2 ≤ (∑ e,b e)^2 := by
  have pair (e f:E): (∑ c,z e c*z f c)≤b e*b f := by
    have cs:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (z e) (z f)
    have h:=mul_le_mul (bound e) (bound f) (show 0≤∑ c,(z f c)^2 by positivity) (sq_nonneg _)
    have squared: (∑ c,z e c*z f c)^2 ≤ (b e*b f)^2 := by simpa [mul_pow] using cs.trans h
    exact (abs_le_of_sq_le_sq' squared (mul_nonneg (bp e) (bp f))).2
  calc ∑ c,(∑ e,z e c)^2 = ∑ e,∑ f,∑ c,z e c*z f c := by
         simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
         rw [Finset.sum_comm]
         apply Finset.sum_congr rfl
         intro e _
         rw [Finset.sum_comm]
         simp only [mul_comm]
       _ ≤ ∑ e,∑ f,b e*b f := Finset.sum_le_sum (fun e _=>Finset.sum_le_sum (fun f _=>pair e f))
       _ = (∑ e,b e)^2 := by simp only [pow_two,Finset.sum_mul,Finset.mul_sum]; rw [Finset.sum_comm]
theorem backward_blocks {E : Type*} [Fintype E] {Rows:E→Type*} [∀e,Fintype (Rows e)]
    (M:∀ e,Rows e→C→ℝ) (L:E→ℝ) (K:ℝ) (hp:∀e,0≤L e) (kp:0≤K)
    (bound:∀ e (x:C→ℝ), ∑ r,(∑ c,M e r c*x c)^2≤(L e)^2*∑ c,(x c)^2)
    (y:∀ e,Rows e→ℝ) (yb:∀ e,∑ r,(y e r)^2≤K^2) :
    ∑ c,(∑ e,∑ r,M e r c*y e r)^2 ≤ (∑ e,L e)^2*K^2 := by
  rw [←mul_pow,Finset.sum_mul]
  apply sum_of_bounds _ _ (fun e=>mul_nonneg (hp e) kp)
  intro e
  rw [mul_pow]
  exact (transpose_bound (M e) (L e) (bound e) (y e)).trans
    (mul_le_mul_of_nonneg_left (yb e) (sq_nonneg _))
end OMA.ShuffleSchur
end
end
section
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
abbrev Word (d : ℕ) := Fin d → Bit
theorem Merge.lengths {α : Type*} {x y w : List α} (h : Merge x y w) :
    x.length+y.length=w.length := by
  induction h with
  | nil => rfl
  | left _ _ ih => simp only [List.length_cons]; omega
  | right _ _ ih => simp only [List.length_cons]; omega
theorem option_lengths {w q x r : List Bit} (h : (x,r)∈options w q) :
    x.length≤w.length ∧ r.length=q.length+2*x.length-w.length := by
  obtain ⟨y,hM,he⟩ := mem_options.mp h
  have hh := congrArg List.length he
  simp only [List.length_append] at hh
  have hl := hM.lengths
  omega
def targetGap (w : List Bit) (d j : ℕ) := d+2*j-w.length
noncomputable def entry (w : List Bit) (d : ℕ) (j : Fin (w.length+1))
    (r : Word (targetGap w d j.val)) (q : Word d) : ℝ :=
  ∑ p ∈ options w (List.ofFn q),
    if p.1.length=j.val ∧ p.2=List.ofFn r then 1 else 0
private theorem sum_word_indicator (f : List Bit → ℝ) (r : List Bit) (e : ℕ) (he : r.length=e) :
    (∑ u : Word e, if r = List.ofFn u then f (List.ofFn u) else 0) = f r := by
  subst e
  classical
  have hh : List.ofFn r.get = r := List.ofFn_get _
  rw [Finset.sum_eq_single r.get]
  · simp [hh]
  · intro b _ hne
    have ne : r ≠ List.ofFn b := fun he => hne (List.ofFn_injective (he.symm.trans hh.symm))
    simp [ne]
  · simp
theorem step_by_gap (w : List Bit) (f : List Bit → ℝ) (d : ℕ) (q : Word d) :
    step w f (List.ofFn q) = ∑ j : Fin (w.length+1),
      ∑ r : Word (targetGap w d j.val), entry w d j r q*f (List.ofFn r) := by
  classical
  unfold step entry
  simp_rw [Finset.sum_mul]
  let one (j : Fin (w.length+1)) (r : Word (targetGap w d j.val))
      (p : List Bit × List Bit) : ℝ :=
    (if p.1.length=j.val ∧ p.2=List.ofFn r then 1 else 0)*f (List.ofFn r)
  change _ = ∑ j, ∑ r, ∑ p ∈ options w (List.ofFn q), one j r p
  have inner (j : Fin (w.length+1)) :
      (∑ r, ∑ p ∈ options w (List.ofFn q), one j r p) =
      ∑ p ∈ options w (List.ofFn q), ∑ r, one j r p := Finset.sum_comm
  simp_rw [inner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  have hh := option_lengths (show (p.1,p.2) ∈ options w (List.ofFn q) from hp)
  simp only [List.length_ofFn] at hh
  let j : Fin (w.length+1) := ⟨p.1.length,by omega⟩
  rw [Finset.sum_eq_single j]
  · dsimp [one,j]
    simpa only [true_and,ite_mul,one_mul,zero_mul,eq_self] using
      (sum_word_indicator f p.2 (targetGap w d p.1.length) hh.2).symm
  · intro b _ hne
    have h : p.1.length ≠ b.val := fun he => hne (Fin.ext he.symm)
    simp [one,h]
  · simp
theorem block_estimate_of_entries (w : List Bit) (C : ℝ) (hC : 0 ≤ C)
    (L : (d : ℕ) → Fin (w.length+1) → ℝ)
    (hp : ∀ d j, 0 ≤ L d j) (hs : ∀ d, ∑ j, L d j ≤ C)
    (hb : ∀ d j (x : Word d → ℝ),
      ∑ r, (∑ q, entry w d j r q*x q)^2 ≤ (L d j)^2*∑ q, (x q)^2) :
    BlockEstimate w C := by
  intro f K hK hf d
  let y (j : Fin (w.length+1)) (r : Word (targetGap w d j.val)) := f (List.ofFn r)
  have hy (j : Fin (w.length+1)) : ∑ r,(y j r)^2 ≤ K^2 := hf _
  have bound := OMA.ShuffleSchur.backward_blocks
    (Rows:=fun j : Fin (w.length+1) => Word (targetGap w d j.val))
    (entry w d) (L d) K (hp d) hK (hb d) y hy
  unfold squareMass
  simp_rw [step_by_gap]
  refine bound.trans ?_
  have hL : 0 ≤ ∑ j, L d j := Finset.sum_nonneg fun j _ => hp d j
  have ht := hs d
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg K)
end OMA.ShuffleUpper
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
noncomputable def listEntry (w : List Bit) (j : ℕ) (r q : List Bit) : ℝ :=
  ∑ p ∈ options w q, if p.1.length=j ∧ p.2=r then 1 else 0
def MatrixBound (w : List Bit) (d e j : ℕ) (L : ℝ) : Prop :=
  ∀ (v : Word d → ℝ), ∑ r : Word e,
    (∑ q, listEntry w j (List.ofFn r) (List.ofFn q)*v q)^2 ≤ L^2*∑ q, (v q)^2
noncomputable def pairEntry (w x y : List Bit) : ℝ := if (x,y)∈biparts w then 1 else 0
theorem far_listEntry (w x y z u : List Bit)
    (hlen : x.length+y.length=w.length) (hu : z.length=u.length) :
    listEntry w x.length (u++x) (y++z) =
      if z=u then pairEntry w x y else 0 := by
  classical
  let p₀ := (x,u++x)
  have imp (p : List Bit × List Bit) (hm : p ∈ options w (y++z))
      (hs : p.1.length=x.length ∧ p.2=u++x) :
      p=p₀ ∧ z=u ∧ (x,y)∈biparts w := by
    obtain ⟨v,hv,he⟩ := mem_options.mp hm
    have hvlen := hv.lengths
    rw [hs.2,List.append_assoc] at he
    obtain ⟨hy,hzx⟩ := List.append_inj he (by omega)
    obtain ⟨hz,hx⟩ := List.append_inj hzx hu
    exact ⟨Prod.ext hx hs.2,hz,mem_biparts.mpr (hy ▸ hx ▸ hv)⟩
  unfold listEntry
  by_cases hh : z=u ∧ (x,y)∈biparts w
  · have hm : p₀ ∈ options w (y++z) :=
      mem_options.mpr ⟨y,mem_biparts.mp hh.2,by simp [hh.1,List.append_assoc]⟩
    rw [Finset.sum_eq_single p₀]
    · simp [p₀,hh.1,hh.2,pairEntry]
    · intro p hp hne
      exact if_neg (fun hs => hne (imp p hp hs).1)
    · exact fun hn => False.elim (hn hm)
  · rw [Finset.sum_eq_zero]
    · by_cases he : z=u <;> simp_all [pairEntry]
    · intro p hp
      exact if_neg (fun hs => hh (imp p hp hs).2)
private theorem sum_appended (a b : ℕ) (f : Word (a+b) → ℝ) :
    ∑ t, f t = ∑ x : Word a, ∑ y : Word b, f (Fin.append x y) := by
  rw [← (Fin.appendEquiv (α:=Bit) a b).sum_comp f,Fintype.sum_prod_type]
  rfl
theorem far_matrix_bound (w : List Bit) (i j k : ℕ) (hw : i+j=w.length) (L : ℝ)
    (test : ∀ v : Word i → ℝ, ∑ x : Word j,
      (∑ y, pairEntry w (List.ofFn x) (List.ofFn y)*v y)^2 ≤ L^2*∑ y, (v y)^2) :
    MatrixBound w (i+k) (k+j) j L := by
  intro v
  have row (z : Word k) (x : Word j) :
      (∑ q, listEntry w j (List.ofFn (Fin.append z x)) (List.ofFn q)*v q) =
      ∑ y, pairEntry w (List.ofFn x) (List.ofFn y)*v (Fin.append y z) := by
    rw [sum_appended i k]
    apply Finset.sum_congr rfl
    intro y _
    have ef (u : Word k) :
        listEntry w j (List.ofFn (Fin.append z x)) (List.ofFn (Fin.append y u)) =
        if u=z then pairEntry w (List.ofFn x) (List.ofFn y) else 0 := by
      have hh := far_listEntry w (List.ofFn x) (List.ofFn y) (List.ofFn u) (List.ofFn z)
        (by simp; omega) (by simp)
      simpa only [List.length_ofFn,List.ofFn_fin_append,List.ofFn_inj] using hh
    simp_rw [ef,ite_mul,zero_mul]
    simp
  rw [sum_appended k j]
  simp_rw [row]
  calc
    _ ≤ ∑ z : Word k, L^2*∑ y : Word i, (v (Fin.append y z))^2 :=
      Finset.sum_le_sum fun z _ => test (fun y => v (Fin.append y z))
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_comm,sum_appended i k]
theorem finite_gap_test (w : List Bit) (C : ℝ) (hC : 0 ≤ C)
    (L : Fin (w.length+1) → Fin (w.length+1) → ℝ)
    (hp : ∀ d j, 0 ≤ L d j) (hs : ∀ d, ∑ j, L d j ≤ C)
    (short : ∀ d j, MatrixBound w d.val (targetGap w d.val j.val) j.val (L d j))
    (large : ∀ j (v : Word (w.length-j.val) → ℝ),
      ∑ x : Word j.val, (∑ y, pairEntry w (List.ofFn x) (List.ofFn y)*v y)^2 ≤
        (L ⟨w.length,by omega⟩ j)^2*∑ y, (v y)^2) :
    BlockEstimate w C := by
  let clip (d : ℕ) : Fin (w.length+1) := ⟨min d w.length,by omega⟩
  apply block_estimate_of_entries w C hC (fun d j => L (clip d) j)
    (fun d j => hp (clip d) j) (fun d => hs (clip d))
  intro d j
  change MatrixBound w d (targetGap w d j.val) j.val (L (clip d) j)
  by_cases hd : d≤w.length
  · have he : (clip d).val=d := Nat.min_eq_left hd
    simpa only [he] using short (clip d) j
  · let i := w.length-j.val
    let k := d-i
    have hj := j.isLt
    have hlen : i+j.val=w.length := by dsimp [i]; omega
    have hg : k+j.val=targetGap w d j.val := by dsimp [k,i,targetGap]; omega
    have hin : i+k=d := by dsimp [k,i]; omega
    have hc : clip d=⟨w.length,by omega⟩ := Fin.ext (Nat.min_eq_right (by omega))
    rw [hc]
    simpa only [hin,hg] using far_matrix_bound w i j.val k hlen
      (L ⟨w.length,by omega⟩ j) (large j)
end OMA.ShuffleUpper
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
theorem near_listEntry (w q r : List Bit) (j o : ℕ)
    (hlen : q.length+o+j=w.length) (hend : o+r.length=j) :
    listEntry w j r q = ∑ v : Word o, pairEntry w (List.ofFn v ++ r) (q ++ List.ofFn v) := by
  classical
  let src := (Finset.univ : Finset (Word o)).filter fun v =>
    (List.ofFn v ++ r, q ++ List.ofFn v) ∈ biparts w
  let dst := (options w q).filter fun p => p.1.length=j ∧ p.2=r
  let ins (v : Word o) : List Bit × List Bit := (List.ofFn v++r,r)
  have he : src.image ins = dst := by
    ext p
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      have hm := mem_biparts.mp (Finset.mem_filter.mp hv).2
      apply Finset.mem_filter.mpr
      exact ⟨mem_options.mpr ⟨_,hm,by simp [List.append_assoc]⟩,by simp [ins,hend]⟩
    · intro h
      obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp h
      obtain ⟨z,hz,hbal⟩ := mem_options.mp hp
      have hl := hz.lengths
      have hplen : p.1.length=j := hp'.1
      have hzlen : z.length=q.length+o := by omega
      obtain ⟨v,hzv,hxv⟩ := (overlap (by omega : q.length≤z.length)).mp hbal
      have hv : v.length=o := by
        have h := congrArg List.length hzv
        simp only [List.length_append] at h; omega
      let u : Word o := fun i => v.get (Fin.cast hv.symm i)
      have hul : List.ofFn u=v := by
        apply List.ext_getElem <;> simp [u,hv]
      apply Finset.mem_image.mpr
      refine ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · rw [hul,← hzv,← hp'.2,← hxv]
        exact mem_biparts.mpr hz
      · apply Prod.ext
        · dsimp [ins]; rw [hul,← hp'.2,← hxv]
        · exact hp'.2.symm
  have inj : Function.Injective ins := by
    intro a b hab
    apply List.ofFn_injective
    have hh := congrArg Prod.fst hab
    exact List.append_cancel_right (bs:=r) hh
  have hc : dst.card=src.card := by rw [← he,Finset.card_image_of_injective _ inj]
  change (∑ p ∈ options w q, if p.1.length=j ∧ p.2=r then 1 else 0) =
    ∑ v : Word o, if (List.ofFn v++r,q++List.ofFn v) ∈ biparts w then 1 else 0
  simpa only [Finset.sum_boole, nsmul_eq_mul, Nat.cast_ofNat, mul_one, src, dst]
    using (show (dst.card : ℝ)=src.card by exact_mod_cast hc)
theorem impossible_listEntry (w q r : List Bit) (j : ℕ) (h : q.length+2*j<w.length) :
    listEntry w j r q=0 := by
  unfold listEntry
  apply Finset.sum_eq_zero
  intro p hp
  apply if_neg
  rintro ⟨hh,_⟩
  obtain ⟨y,hM,he⟩ := mem_options.mp hp
  have hl := hM.lengths
  have hb := congrArg List.length he
  simp only [List.length_append] at hb
  omega
end OMA.ShuffleUpper
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
def natPair (w x y : List Bit) : ℕ := if (x,y)∈biparts w then 1 else 0
def IntegerSchur {R C : Type*} [Fintype R] [Fintype C]
    (M : R → C → ℕ) (weight scale : ℕ) : Prop :=
  ∃ u : C → ℕ, (∀ c, 0 < u c) ∧ ∀ c,
    scale^2 * (∑ r, M r c*(∑ b, M r b*u b)) ≤ weight^2*u c
theorem IntegerSchur.bound {R C : Type*} [Fintype R] [Fintype C]
    (M : R → C → ℕ) {weight scale : ℕ} (hs : 0 < scale)
    (test : IntegerSchur M weight scale) (x : C → ℝ) :
    ∑ r, (∑ c,(M r c : ℝ)*x c)^2 ≤ ((weight : ℝ)/scale)^2*∑ c,(x c)^2 := by
  obtain ⟨u,hpos,hb⟩ := test
  apply OMA.ShuffleSchur.weighted_schur (fun r c => (M r c : ℝ)) (fun c => (u c : ℝ))
    ((weight : ℝ)/scale) (fun _ _ => by positivity) (fun c => by exact_mod_cast hpos c)
  intro c
  have hh : (scale : ℝ)^2 * (∑ r, (M r c : ℝ)*(∑ b, (M r b : ℝ)*(u b : ℝ))) ≤
      (weight : ℝ)^2*(u c : ℝ) := by exact_mod_cast hb c
  have hp : (0 : ℝ)<scale := by exact_mod_cast hs
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hp),mul_comm]
  exact hh
def nearNat (w : List Bit) (o : ℕ) (r q : List Bit) : ℕ :=
  ∑ v : Word o, natPair w (List.ofFn v++r) (q++List.ofFn v)
structure BlockCertificate (w : List Bit) (scale cap : ℕ) where
  weight : Fin (w.length+1) → Fin (w.length+1) → ℕ
  row : ∀ d, ∑ j, weight d j ≤ cap*scale
  far : ∀ d j : Fin (w.length+1), w.length-j.val ≤ d.val →
    IntegerSchur (fun (x : Word j.val) (y : Word (w.length-j.val)) =>
      natPair w (List.ofFn x) (List.ofFn y)) (weight d j) scale
  near : ∀ d j : Fin (w.length+1), d.val < w.length-j.val → w.length ≤ d.val+2*j.val →
    IntegerSchur (fun (r : Word (targetGap w d.val j.val)) (q : Word d.val) =>
      nearNat w (w.length-j.val-d.val) (List.ofFn r) (List.ofFn q)) (weight d j) scale
private theorem cast_natPair (w x y : List Bit) : (natPair w x y : ℝ) = pairEntry w x y := by
  unfold natPair pairEntry; split <;> simp
theorem certificate_estimate (w : List Bit) (scale cap : ℕ) (hs : 0 < scale)
    (cert : BlockCertificate w scale cap) : BlockEstimate w cap := by
  let L (d j : Fin (w.length+1)) : ℝ := (cert.weight d j : ℝ)/scale
  have farTest (d j : Fin (w.length+1)) (h : w.length-j.val ≤ d.val)
      (v : Word (w.length-j.val) → ℝ) :
      ∑ x : Word j.val, (∑ y, pairEntry w (List.ofFn x) (List.ofFn y)*v y)^2 ≤
        (L d j)^2*∑ y, (v y)^2 := by
    simpa only [cast_natPair,L] using IntegerSchur.bound _ hs (cert.far d j h) v
  apply finite_gap_test w cap (Nat.cast_nonneg _) L
    (fun d j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro d
    dsimp [L]
    rw [← Finset.sum_div,div_le_iff₀ (show (0:ℝ)<scale by exact_mod_cast hs)]
    exact_mod_cast cert.row d
  · intro d j
    have hj := j.isLt
    by_cases h : w.length-j.val ≤ d.val
    · let i := w.length-j.val
      let k := d.val-i
      have hlen : i+j.val=w.length := by dsimp [i]; omega
      have hg : k+j.val=targetGap w d.val j.val := by dsimp [k,i,targetGap]; omega
      have hin : i+k=d.val := by dsimp [k,i]; omega
      simpa only [hin,hg] using far_matrix_bound w i j.val k hlen (L d j) (farTest d j h)
    · by_cases he : w.length ≤ d.val+2*j.val
      · intro v
        have eq (r : Word (targetGap w d.val j.val)) (q : Word d.val) :
            listEntry w j.val (List.ofFn r) (List.ofFn q) =
            (nearNat w (w.length-j.val-d.val) (List.ofFn r) (List.ofFn q) : ℝ) := by
          have hrl : (List.ofFn r).length = targetGap w d.val j.val := List.length_ofFn
          rw [near_listEntry w (List.ofFn q) (List.ofFn r) j.val (w.length-j.val-d.val)
            (by simp; omega) (by rw [hrl]; unfold targetGap; omega)]
          simp only [nearNat,Nat.cast_sum,cast_natPair]
        simp_rw [eq]
        exact IntegerSchur.bound _ hs (cert.near d j (by omega) he) v
      · intro v
        have eq (r : Word (targetGap w d.val j.val)) (q : Word d.val) :
            listEntry w j.val (List.ofFn r) (List.ofFn q) = 0 :=
          impossible_listEntry _ _ _ _ (by simp; omega)
        simp only [eq,zero_mul,Finset.sum_const_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
          zero_pow]
        positivity
  · intro j
    exact farTest _ j (by simp)
end OMA.ShuffleUpper
namespace OMA.ShuffleComplete
open OMA.S_oeis_a384728 OMA.ShuffleUpper OMA.ShuffleFIFOLower
end OMA.ShuffleComplete
end
section
namespace OMA.ShuffleColumns
open OMA.ShuffleUpper
def ambient : List Bit → List Bit
  | [] => []
  | b::bs => b::b::ambient bs
def peel (b : Bit) : List Bit → List (List Bit)
  | [] => []
  | c::cs => if c=b then [cs] else []
@[simp]
theorem mem_peel {z y : List Bit} {b : Bit} : z∈peel b y ↔ y=b::z := by
  cases y with
  | nil => simp [peel]
  | cons c cs => by_cases h:c=b
                 · subst c; simp [peel,eq_comm]
                 · simp [peel,h]
theorem merge_pair {b : Bit} {x y w : List Bit} :
    Merge x y (b::b::w) ↔
      (∃ u, Merge u y w ∧ b::b::u=x) ∨
      (∃ v, y=b::v ∧ ((∃ u, Merge u v w ∧ b::u=x) ∨
                        ∃ z, v=b::z ∧ Merge x z w)) := by
  constructor
  · intro h
    cases h with
    | left _ h =>
      cases h with
      | left _ h => exact Or.inl ⟨_,h,rfl⟩
      | right _ h => exact Or.inr ⟨_,rfl,Or.inl ⟨_,h,rfl⟩⟩
    | right _ h =>
      cases h with
      | left _ h => exact Or.inr ⟨_,rfl,Or.inl ⟨_,h,rfl⟩⟩
      | right _ h => exact Or.inr ⟨_,rfl,Or.inr ⟨_,rfl,h⟩⟩
  · rintro (⟨u,h,rfl⟩|⟨v,rfl,(⟨u,h,rfl⟩|⟨z,rfl,h⟩)⟩)
    · exact .left b (.left b h)
    · exact .right b (.left b h)
    · exact .right b (.right b h)
def columnList : List Bit → List Bit → List (List Bit)
  | [],y => if y=[] then [[]] else []
  | b::bs,y =>
      (columnList bs y).map (fun x=>b::b::x) ++
      (peel b y).flatMap (fun v=>
        (columnList bs v).map (List.cons b) ++ (peel b v).flatMap (columnList bs))
theorem mem_columnList (bs y x : List Bit) : x∈columnList bs y ↔ Merge x y (ambient bs) := by
  induction bs generalizing x y with
  | nil =>
    constructor
    · by_cases h:y=[]
      · subst y; simp [columnList,ambient]; rintro rfl; exact .nil
      · simp [columnList,h]
    · intro h; cases h; simp [columnList]
  | cons b bs ih =>
    rw [ambient,merge_pair]
    simp only [columnList,List.mem_append,List.mem_map,List.mem_flatMap,mem_peel,ih]
def column (bs y : List Bit) : Finset (List Bit) := (columnList bs y).toFinset
@[simp]
theorem mem_column {bs y x : List Bit} : x∈column bs y ↔ Merge x y (ambient bs) := by
  simpa only [column,List.mem_toFinset] using mem_columnList bs y x
def packed (x : List Bit) (initial : ℕ := 1) : ℕ :=
  x.foldl (fun w b=>2*w+b.val) initial
def packedColumns (bs y : List Bit) (initial : ℕ := 1) : List ℕ :=
  match bs with
  | [] => if y=[] then [initial] else []
  | b::rs =>
    let k:=2*initial+b.val
    packedColumns rs y (2*k+b.val) ++
      (peel b y).flatMap (fun v=>
        packedColumns rs v k ++ (peel b v).flatMap (fun z=>packedColumns rs z initial))
theorem packedColumns_eq (bs y : List Bit) (initial : ℕ) :
    packedColumns bs y initial=(columnList bs y).map (fun x=>packed x initial) := by
  induction bs generalizing y initial with
  | nil => by_cases h:y=[] <;> simp [h,packedColumns,columnList,packed]
  | cons b bs ih =>
    simp only [packedColumns,columnList,List.map_append,List.map_map,List.map_flatMap,ih]
    rfl
@[simp]
theorem mem_packedColumns {bs y : List Bit} {initial k : ℕ} :
    k∈packedColumns bs y initial ↔ ∃ x, Merge x y (ambient bs) ∧ packed x initial=k := by
  rw [packedColumns_eq,List.mem_map]
  simp only [mem_columnList]
def reverseDecode (q:ℕ) : List Bit :=
  if h:q≤1 then [] else (⟨q%2,Nat.mod_lt _ (by decide)⟩ : Bit)::reverseDecode (q/2)
termination_by q
theorem reverseDecode_step (a:ℕ) (b:Bit) (ha:0<a):
    reverseDecode (2*a+b.val)=b::reverseDecode a := by
  rw [reverseDecode]
  have hb:=b.isLt
  have large:¬2*a+b.val≤1:=by omega
  rw [dif_neg large]
  congr 1
  · apply Fin.ext; dsimp; omega
  · congr 1; omega
theorem reverseDecode_packed (x:List Bit) (a:ℕ) (ha:0<a) :
    reverseDecode (packed x a)=x.reverse++reverseDecode a := by
  induction x generalizing a with
  | nil => simp [packed]
  | cons b x ih =>
    change reverseDecode (packed x (2*a+b.val))=_
    rw [ih _ (by omega),reverseDecode_step _ _ ha]
    simp
theorem packed_injective : Function.Injective (fun x:List Bit=>packed x 1) := by
  intro x y he
  have h:=congrArg reverseDecode he
  simp only [reverseDecode_packed _ 1 (by decide),List.append_cancel_right_eq] at h
  exact List.reverse_inj.mp h
def fastColumns (bs y:List Bit) (initial:ℕ := 1) : List ℕ :=
  if y.length>2*bs.length then [] else
    match bs with
    | [] => if y=[] then [initial] else []
    | b::rs =>
      let k:=2*initial+b.val
      fastColumns rs y (2*k+b.val) ++
        (peel b y).flatMap (fun v=>
          fastColumns rs v k ++ (peel b v).flatMap (fun z=>fastColumns rs z initial))
theorem merge_right_le {x y w : List Bit} (h:Merge x y w) : y.length≤w.length := by
  induction h with
  | nil => simp
  | left b _ ih => simp; omega
  | right b _ ih => simpa using ih
theorem ambient_length (bs:List Bit) : (ambient bs).length=2*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ambient,ih];omega
theorem fastColumns_eq (bs y : List Bit) (a:ℕ) : fastColumns bs y a=packedColumns bs y a := by
  induction bs generalizing y a with
  | nil => cases y <;> simp [fastColumns,packedColumns]
  | cons b bs ih =>
    rw [fastColumns]
    split_ifs with h
    · symm;apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      obtain ⟨x,hx,_⟩:=mem_packedColumns.mp hk
      exact (not_le_of_gt h) (by simpa only [ambient_length] using merge_right_le hx)
    · simp only [packedColumns,ih]
def codes (bs y:List Bit) : Finset ℕ := (fastColumns bs y 1).toFinset
@[simp]
theorem mem_codes {bs y x:List Bit} :
    packed x 1 ∈ codes bs y ↔ Merge x y (ambient bs) := by
  simp only [codes,List.mem_toFinset,fastColumns_eq,mem_packedColumns]
  constructor
  · rintro ⟨v,hv,eq⟩;exact packed_injective eq ▸ hv
  · exact fun h=>⟨x,h,rfl⟩
end OMA.ShuffleColumns
end
section
namespace OMA.ShuffleSparse
open OMA.ShuffleUpper
def middle (pre : List Bit) (d : ℕ) (x : List Bit) := (x.drop pre.length).take d
theorem natPair_swap (w x y : List Bit) : natPair w x y = natPair w y x := by
  have he : (x,y)∈biparts w ↔ (y,x)∈biparts w :=
    ⟨fun h => mem_biparts.mpr (mem_biparts.mp h).swap,
     fun h => mem_biparts.mpr (mem_biparts.mp h).swap⟩
  unfold natPair
  simp only [he]
end OMA.ShuffleSparse
namespace OMA.ShuffleSparse
open OMA.ShuffleUpper
theorem integerSchur_of_two_vectors {R C : Type*} [Fintype R] [Fintype C]
    (M : R → C → ℕ) (u : C → ℕ) (v : R → ℕ) (weight scale : ℕ)
    (pos : ∀ c, 0<u c)
    (row : ∀ r, ∑ c, M r c*u c ≤ v r)
    (column : ∀ c, scale^2*(∑ r, M r c*v r) ≤ weight^2*u c) :
    IntegerSchur M weight scale := by
  refine ⟨u,pos,fun c => ?_⟩
  apply Nat.le_trans _ (column c)
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ (row r)
end OMA.ShuffleSparse
namespace OMA.ShuffleSparse
open OMA.ShuffleUpper OMA.ShuffleColumns
end OMA.ShuffleSparse
end
section
namespace OMA.ShuffleSymmetry
open OMA.ShuffleUpper
theorem integer_transpose {R C : Type*} [Fintype R] [Fintype C]
    (M : R → C → ℕ) {wt scale : ℕ} (h : IntegerSchur M wt scale) :
    IntegerSchur (fun c r => M r c) wt scale := by
  obtain ⟨u,hpos,ht⟩ := h
  let v (r : R) := ∑ c, M r c*u c
  let t (r : R) := max 1 (v r)
  have he (r : R) (c : C) : M r c*t r = M r c*v r := by
    by_cases hr : 1≤v r
    · simp [t,max_eq_right hr]
    · have hsmall : M r c*u c ≤ v r :=
        Finset.single_le_sum (f:=fun c => M r c*u c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      have hzero : M r c = 0 := by
        by_contra hn
        have hprod := Nat.mul_pos (Nat.pos_of_ne_zero hn) (hpos c)
        omega
      simp [hzero]
  refine ⟨t,fun r => lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _),?_⟩
  intro r
  simp_rw [he]
  calc
    scale^2*(∑ c, M r c*(∑ r', M r' c*v r')) =
        ∑ c, M r c*(scale^2*(∑ r', M r' c*v r')) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
    _ ≤ ∑ c, M r c*(wt^2*u c) := Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left _ (ht c)
    _ = wt^2*v r := by
      unfold v; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
    _ ≤ wt^2*t r := Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
theorem integer_reindex {R C R' C' : Type*} [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (M : R → C → ℕ) (re : R'≃R) (ce : C'≃C) {wt scale : ℕ} (h : IntegerSchur M wt scale) :
    IntegerSchur (fun r c => M (re r) (ce c)) wt scale := by
  obtain ⟨u,hu,ht⟩ := h
  refine ⟨u ∘ ce,fun c => hu _,?_⟩
  intro c
  have hc (r : R') : (∑ b, M (re r) (ce b)*(u ∘ ce) b)=∑ b, M (re r) b*u b :=
    ce.sum_comp (fun b => M (re r) b*u b)
  simp_rw [hc]
  rw [re.sum_comp (fun r => M r (ce c)*(∑ b, M r b*u b))]
  exact ht _
def flip (b : Bit) : Bit := 1-b
def revFlip (w : List Bit) := w.reverse.map flip
theorem flip_invol (b : Bit) : flip (flip b)=b := by fin_cases b <;> decide
theorem revFlip_append (x y : List Bit) : revFlip (x++y)=revFlip y++revFlip x := by
  simp [revFlip]
theorem revFlip_invol (w : List Bit) : revFlip (revFlip w)=w := by
  simp [revFlip,List.map_map,Function.comp_def,flip_invol]
private theorem snoc_left {x y w : List Bit} (h : Merge x y w) (b : Bit) :
    Merge (x++[b]) y (w++[b]) := by
  induction h with
  | nil => exact .left b .nil
  | left a _ ih => exact .left a ih
  | right a _ ih => exact .right a ih
private theorem rc_merge {x y w : List Bit} (h : Merge x y w) :
    Merge (revFlip x) (revFlip y) (revFlip w) := by
  induction h with
  | nil => exact .nil
  | left a _ ih => simpa [revFlip,List.map_append] using snoc_left ih (flip a)
  | right a _ ih => simpa [revFlip,List.map_append] using (snoc_left ih.swap (flip a)).swap
theorem pair_revFlip (w x y : List Bit) : natPair (revFlip w) (revFlip x) (revFlip y)=natPair w x y := by
  have eq : (revFlip x,revFlip y)∈biparts (revFlip w) ↔ (x,y)∈biparts w := by
    rw [mem_biparts,mem_biparts]
    exact ⟨fun h => by simpa only [revFlip_invol] using rc_merge h,rc_merge⟩
  simp only [natPair,eq]
def flipWord {d : ℕ} (x : Word d) : Word d :=
  fun i => (revFlip (List.ofFn x)).get (Fin.cast (by simp [revFlip]) i)
theorem ofFn_flipWord {d : ℕ} (x : Word d) : List.ofFn (flipWord x)=revFlip (List.ofFn x) := by
  apply List.ext_getElem <;> simp [flipWord,revFlip] <;> intros <;> rfl
def wordEquiv (d : ℕ) : Word d ≃ Word d where
  toFun := flipWord
  invFun := flipWord
  left_inv x := List.ofFn_injective (by rw [ofFn_flipWord,ofFn_flipWord,revFlip_invol])
  right_inv x := List.ofFn_injective (by rw [ofFn_flipWord,ofFn_flipWord,revFlip_invol])
theorem near_reflect (w r q : List Bit) (o : ℕ) (hw : revFlip w=w) :
    nearNat w o (revFlip q) (revFlip r)=nearNat w o r q := by
  unfold nearNat
  rw [← (wordEquiv o).sum_comp (fun z =>
    natPair w (List.ofFn z++revFlip q) (revFlip r++List.ofFn z))]
  apply Finset.sum_congr rfl
  intro z _
  change natPair w (List.ofFn (flipWord z)++revFlip q) (revFlip r++List.ofFn (flipWord z))=_
  rw [ofFn_flipWord,← revFlip_append,← revFlip_append,← hw,pair_revFlip,hw]
  exact OMA.ShuffleSparse.natPair_swap _ _ _
theorem far_other (w : List Bit) (i j wt scale : ℕ)
    (h : IntegerSchur (fun (x : Word j) (y : Word i) => natPair w (List.ofFn x) (List.ofFn y)) wt scale) :
    IntegerSchur (fun (y : Word i) (x : Word j) => natPair w (List.ofFn y) (List.ofFn x)) wt scale := by
  have hh := integer_transpose _ h
  simpa only [OMA.ShuffleSparse.natPair_swap w (List.ofFn (_ : Word j)) (List.ofFn (_ : Word i))] using hh
theorem near_other (w : List Bit) (hw : revFlip w=w) (d e o wt scale : ℕ)
    (h : IntegerSchur (fun (r : Word e) (q : Word d) => nearNat w o (List.ofFn r) (List.ofFn q)) wt scale) :
    IntegerSchur (fun (q : Word d) (r : Word e) => nearNat w o (List.ofFn q) (List.ofFn r)) wt scale := by
  have hh := integer_reindex _ (wordEquiv d) (wordEquiv e) (integer_transpose _ h)
  change IntegerSchur (fun (q : Word d) (r : Word e) =>
    nearNat w o (List.ofFn (flipWord r)) (List.ofFn (flipWord q))) wt scale at hh
  simpa only [ofFn_flipWord,near_reflect w _ _ o hw] using hh
end OMA.ShuffleSymmetry
end
section
namespace OMA.ShuffleActive
open OMA.ShuffleUpper OMA.ShuffleColumns
def afterBit (b:Bit) : List Bit → Option (List Bit)
  | [] => none
  | c::cs => if c=b then some cs else afterBit b cs
def grow (b:Bit) (f : List Bit→List (List Bit)) (w:List Bit) : List (List Bit) :=
  match afterBit b w with
  | none => []
  | some z => (f z).map (List.cons b)
def words : ℕ → List Bit → List (List Bit)
  | 0,_ => [[]]
  | n+1,w => if n+1>w.length then [] else grow 0 (words n) w ++ grow 1 (words n) w
@[simp]
theorem nil_not_mem_grow {b:Bit} {w:List Bit} {f:List Bit→List (List Bit)} :
    []∉grow b f w := by cases h:afterBit b w <;> simp [grow,h]
end OMA.ShuffleActive
end
section
namespace OMA.ShuffleSparse
end OMA.ShuffleSparse
namespace OMA.ShuffleSparse
open OMA.ShuffleUpper OMA.ShuffleColumns
private theorem packed_linear (x : List Bit) (a : ℕ) :
    packed x a = a*2^x.length + packed x 0 := by
  induction x generalizing a with
  | nil => simp [packed]
  | cons b x ih =>
    change packed x (2*a+b.val) = a*2^(x.length+1) + packed x (2*0+b.val)
    rw [ih (2*a+b.val),ih (2*0+b.val),pow_succ]
    ring
private theorem raw_lt (x : List Bit) : packed x 0 < 2^x.length := by
  induction x with
  | nil => simp [packed]
  | cons b x ih =>
    change packed x (2*0+b.val)<2^(x.length+1)
    rw [packed_linear,pow_succ]
    have hb := b.isLt
    have hc : b.val=0 ∨ b.val=1 := by omega
    rcases hc with h|h <;> simp [h] <;> omega
theorem packed_cut (x y : List Bit) :
    packed (x++y) 1 / 2^y.length = packed x 1 ∧
    packed (x++y) 1 % 2^y.length = packed y 0 := by
  have he : packed (x++y) 1=packed y (packed x 1) := by simp [packed]
  rw [he,packed_linear]
  have hpos : 0<2^y.length := by positivity
  rw [Nat.mul_comm (packed x 1), Nat.mul_add_div hpos, Nat.mul_add_mod]
  simp [Nat.div_eq_of_lt (raw_lt y),Nat.mod_eq_of_lt (raw_lt y)]
theorem packed_marked (x : List Bit) : 2^x.length+packed x 0=packed x 1 := by
  rw [packed_linear x 1,one_mul]
end OMA.ShuffleSparse
namespace OMA.ShuffleSparse
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleActive
end OMA.ShuffleSparse
end
section
namespace OMA.ShuffleJobs
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.S_oeis_a384728
def runs : List Bit := [0,1,0,1,0,1,0,1,0,1,0,1,0,1]
theorem ambient_eq : ambient runs = List.ofFn (pre 14) := by decide
end OMA.ShuffleJobs
end
section
namespace OMA.ShuffleCompactAssembly
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleSymmetry OMA.ShuffleJobs
open OMA.S_oeis_a384728
def weightAt (B : ℕ→ℕ→ℕ) (d j : ℕ) : ℕ :=
  if d+2*j<28 then 0 else
    let l:=28-j
    let g:=min d l
    if j≤14 then B j g else B l (j-(l-g))
def RowBudget (B : ℕ→ℕ→ℕ) (scale cap : ℕ) : Prop :=
  ∀ d : Fin 29, (∑ j : Fin 29, weightAt B d j) ≤ cap*scale
def AllMatrices (w : List Bit) (B : ℕ→ℕ→ℕ) (scale : ℕ) : Prop :=
  ∀ j g : ℕ, j≤14 → 28≤g+2*j → g≤28-j →
    IntegerSchur (fun (r : Word (2*j+g-28)) (q : Word g) =>
      nearNat w (28-j-g) (List.ofFn r) (List.ofFn q)) (B j g) scale
theorem near_empty (w r q : List Bit) : nearNat w 0 r q=natPair w r q := by
  simp [nearNat]
theorem small_far {w : List Bit} {B : ℕ→ℕ→ℕ} {scale : ℕ}
    (h : AllMatrices w B scale) (j : ℕ) (hj : j≤14) :
    IntegerSchur (fun (r : Word j) (q : Word (28-j)) =>
      natPair w (List.ofFn r) (List.ofFn q)) (B j (28-j)) scale := by
  have H := h j (28-j) hj (by omega) (by omega)
  rw [show 2*j+(28-j)-28=j by omega, Nat.sub_self] at H
  simpa only [near_empty] using H
def certificate (B : ℕ→ℕ→ℕ) (scale cap : ℕ)
    (bounds : AllMatrices (ambient runs) B scale) (budget : RowBudget B scale cap) :
    BlockCertificate (ambient runs) scale cap where
  weight d j := weightAt B d.val j.val
  row d := budget d
  far := by
    intro d j hd
    change Fin 29 at d j
    change 28-j.val≤d.val at hd
    have hj : j.val≤28 := by have := j.isLt; omega
    change IntegerSchur (fun (r : Word j.val) (q : Word (28-j.val)) =>
      natPair (ambient runs) (List.ofFn r) (List.ofFn q)) (weightAt B d j) scale
    simp only [weightAt,show ¬d.val+2*j.val<28 by omega,if_false,min_eq_right hd,
      Nat.sub_self,Nat.sub_zero]
    split
    next h => exact small_far bounds _ h
    next h =>
      have H:=small_far bounds (28-j.val) (by omega)
      rw [show 28-(28-j.val)=j.val by omega] at H
      exact far_other _ _ _ _ _ H
  near := by
    intro d j hd hv
    change Fin 29 at d j
    change d.val<28-j.val at hd
    change 28≤d.val+2*j.val at hv
    have hj : j.val≤28 := by have := j.isLt; omega
    change IntegerSchur (fun (r : Word (d.val+2*j.val-28)) (q : Word d.val) =>
      nearNat (ambient runs) (28-j.val-d.val) (List.ofFn r) (List.ofFn q)) (weightAt B d j) scale
    simp only [weightAt,show ¬d.val+2*j.val<28 by omega,if_false,min_eq_left (le_of_lt hd)]
    split
    next h =>
      rw [Nat.add_comm d.val (2*j.val)]
      exact bounds _ _ h hv (by omega)
    next h =>
      let l:=28-j.val
      let g:=d.val+2*j.val-28
      have hl : l≤14 := by dsimp [l];omega
      have h₁ : 28≤g+2*l := by dsimp [g,l];omega
      have h₂ : g≤28-l := by dsimp [g,l];omega
      have H := bounds l g hl h₁ h₂
      have eq : 2*l+g-28=d.val := by dsimp [l,g];omega
      have eo : 28-l-g = 28-j.val-d.val := by dsimp [l,g];omega
      rw [eq,eo] at H
      have dual : revFlip (ambient runs)=ambient runs := by decide
      have ez : j.val-(28-j.val-d.val) = g := by dsimp [g];omega
      rw [ez]
      exact near_other _ dual _ _ _ _ _ H
def preCertificate (B : ℕ→ℕ→ℕ) (scale cap : ℕ)
    (bounds : AllMatrices (ambient runs) B scale) (budget : RowBudget B scale cap) :
    BlockCertificate (List.ofFn (pre 14)) scale cap := ambient_eq ▸ certificate B scale cap bounds budget
end OMA.ShuffleCompactAssembly
end
section
namespace OMA.ShuffleUpper
theorem sumWeightClass {ι : Type*} [Fintype ι] (k : ℕ) (p f : ι→ℕ)
    (hz : ∀ i, p i≠k → f i=0) :
    ∑ i, f i = ∑ i : {i // p i=k}, f i.val := by
  classical
  let s := Finset.univ.filter (fun i=>p i=k)
  calc
    _ = ∑ i ∈ s, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ h
      exact hz i (by simpa [s] using h)
    _ = _ := Finset.sum_subtype s (by intro i;simp [s]) f
theorem integerSchur_weight_classes {R C : Type*} [Fintype R] [Fintype C]
    (M : R→C→ℕ) (wr : R→ℕ) (wc : C→ℕ) (total wt scale : ℕ)
    (support : ∀ r c, wr r+wc c ≠ total → M r c = 0)
    (parts : ∀ k≤total, IntegerSchur
      (fun (r : {r // wr r=total-k}) (c : {c // wc c=k}) => M r c) wt scale) :
    IntegerSchur M wt scale := by
  classical
  let F (k : ℕ) (hk : k≤total) := (parts k hk).choose
  let u (c : C) := if h : wc c≤total then F (wc c) h ⟨c,rfl⟩ else 1
  have U (k : ℕ) (hk : k≤total) (c : {c // wc c=k}) : u c = F k hk c := by
    obtain ⟨c,rfl⟩:=c
    simp [u,hk]
  refine ⟨u,?_,?_⟩
  · intro c
    by_cases h : wc c≤total
    · exact (U _ h ⟨c,rfl⟩).symm ▸ (parts _ h).choose_spec.1 ⟨c,rfl⟩
    · simp [u,h]
  intro c
  by_cases hk : wc c≤total
  · let k:=wc c
    let row (r : R) := ∑ b, M r b*u b
    have H (r : {r // wr r=total-k}) :
        row r = ∑ b : {b // wc b=k}, M r b*F k hk b := by
      unfold row
      rw [sumWeightClass k wc (fun b=>M r b*u b)]
      · apply Finset.sum_congr rfl
        intro b _
        rw [U k hk b]
      · intro b hb
        have hr:=r.property
        rw [support r b (by dsimp [k] at *;omega),Nat.zero_mul]
    change scale^2 * (∑ r, M r c * row r) ≤ wt^2*u c
    rw [sumWeightClass (total-k) wr (fun r=>M r c*row r)]
    · simp_rw [H]
      rw [U k hk ⟨c,rfl⟩]
      exact (parts k hk).choose_spec.2 ⟨c,rfl⟩
    · intro r hr
      rw [support r c (by dsimp [k] at *;omega),Nat.zero_mul]
  · have Z (r : R) := support r c (by omega)
    simp [Z]
end OMA.ShuffleUpper
end
section
namespace OMA.ShuffleUpper
open OMA.S_oeis_a384728
theorem Merge.countParts {x y w : List Bit} (h : Merge x y w) (b : Bit) :
    x.count b + y.count b = w.count b := by
  induction h with
  | nil => simp
  | left a _ ih => by_cases h : a=b <;> simp [List.count_cons,h] at * <;> omega
  | right a _ ih => by_cases h : a=b <;> simp [List.count_cons,h] at * <;> omega
theorem natPair_weight_support (w x y : List Bit) (b : Bit)
    (ne : x.count b + y.count b ≠ w.count b) : natPair w x y = 0 := by
  have h : (x,y)∉biparts w := fun hg=> ne ((mem_biparts.mp hg).countParts b)
  simp [natPair,h]
theorem sum_injected_le {R S : Type*} [Fintype R] [Fintype S] (e : R↪S) (f : S→ℕ) :
    (∑ r, f (e r)) ≤ ∑ s, f s := by
  classical
  calc
    _ = ∑ s ∈ Finset.univ.map e, f s := by simp
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
theorem integerSchur_submatrix {R C S T : Type*} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
    (M : R→C→ℕ) (A : S→T→ℕ) (re : R↪S) (ce : C↪T) (wt scale : ℕ)
    (hle : ∀ r c, M r c ≤ A (re r) (ce c)) (h : IntegerSchur A wt scale) :
    IntegerSchur M wt scale := by
  obtain ⟨u,hu,hA⟩:=h
  refine ⟨fun c=>u (ce c),fun c=>hu _,?_⟩
  have row (r : R) : (∑ b, M r b*u (ce b)) ≤ ∑ y, A (re r) y*u y := by
    calc
      _ ≤ ∑ b, A (re r) (ce b)*u (ce b) :=
        Finset.sum_le_sum fun b _=>Nat.mul_le_mul_right _ (hle _ _)
      _ ≤ _ := sum_injected_le ce (fun y=> A (re r) y*u y)
  intro c
  apply le_trans _ (hA (ce c))
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ r, A (re r) (ce c)*(∑ y, A (re r) y*u y) :=
      Finset.sum_le_sum fun r _=>Nat.mul_le_mul (hle _ _) (row _)
    _ ≤ _ := sum_injected_le re (fun s=> A s (ce c)*(∑ y, A s y*u y))
end OMA.ShuffleUpper
end
section
namespace OMA.ShuffleUpper
open OMA.ShuffleSymmetry
def ones {d : ℕ} (x : Word d) : ℕ := (List.ofFn x).count (1:Bit)
theorem revFlip_ones (xs : List Bit) :
    (revFlip xs).count (1:Bit) + xs.count (1:Bit) = xs.length := by
  induction xs with
  | nil => simp [revFlip]
  | cons a xs ih =>
    have eq : revFlip (a::xs) = revFlip xs ++ [flip a] := by simp [revFlip]
    rw [eq,List.count_append]
    have f₀ : ShuffleSymmetry.flip (0:Bit)=1 := by decide
    have f₁ : ShuffleSymmetry.flip (1:Bit)=0 := by decide
    fin_cases a <;> simp [f₀,f₁,List.count_cons] at * <;> omega
theorem ones_flip {d : ℕ} (x : Word d) : ones (flipWord x) + ones x = d := by
  simp only [ones,ofFn_flipWord,revFlip_ones,List.length_ofFn]
def weightClassEquiv (d a b : ℕ) (hab : a+b=d) :
    {x : Word d // ones x=a} ≃ {x : Word d // ones x=b} where
  toFun x := ⟨flipWord x.val,by have := ones_flip x.val;have := x.property;omega⟩
  invFun x := ⟨flipWord x.val,by have := ones_flip x.val;have := x.property;omega⟩
  left_inv x := Subtype.ext ((wordEquiv d).left_inv x.val)
  right_inv x := Subtype.ext ((wordEquiv d).right_inv x.val)
theorem integerSchur_complement {a b k k' l l' wt scale : ℕ}
    (M : Word a → Word b → ℕ) (hkl : k+k'=a) (hll : l+l'=b)
    (inv : ∀ r c, M (flipWord r) (flipWord c)=M r c)
    (H : IntegerSchur (fun (r : {x : Word a // ones x=k}) (c : {x : Word b // ones x=l}) =>
      M r.val c.val) wt scale) :
    IntegerSchur (fun (r : {x : Word a // ones x=k'}) (c : {x : Word b // ones x=l'}) =>
      M r.val c.val) wt scale := by
  have hh:=integer_reindex _ (weightClassEquiv a k k' hkl).symm
    (weightClassEquiv b l l' hll).symm H
  change IntegerSchur (fun (r : {x : Word a // ones x=k'}) (c : {x : Word b // ones x=l'}) =>
    M (flipWord r.val) (flipWord c.val)) wt scale at hh
  simpa only [inv] using hh
def FarWeightBlock (w : List Bit) (j k wt scale : ℕ) : Prop :=
  IntegerSchur (fun (r : {x : Word (28-j) // ones x=14-k})
    (c : {x : Word j // ones x=k}) => natPair w (List.ofFn c.val) (List.ofFn r.val)) wt scale
theorem far_weight_complement (w : List Bit) (dual : revFlip w=w) (j k wt scale : ℕ)
    (hj : j≤14) (hk : k≤j) (H : FarWeightBlock w j k wt scale) :
    FarWeightBlock w j (j-k) wt scale := by
  apply integerSchur_complement (fun (r : Word (28-j)) (c : Word j) =>
    natPair w (List.ofFn c) (List.ofFn r)) (by omega) (by omega) _ H
  intro r c
  simp only [ofFn_flipWord]
  simpa only [dual] using pair_revFlip w (List.ofFn c) (List.ofFn r)
theorem far_of_half_weights (w : List Bit) (dual : revFlip w=w) (hw : w.count (1:Bit)=14)
    (j wt scale : ℕ) (hj : j≤14) (H : ∀ k≤j/2, FarWeightBlock w j k wt scale) :
    IntegerSchur (fun (c : Word j) (r : Word (28-j)) => natPair w (List.ofFn c) (List.ofFn r)) wt scale := by
  apply integer_transpose (fun (r : Word (28-j)) (c : Word j) => natPair w (List.ofFn c) (List.ofFn r))
  apply integerSchur_weight_classes _ ones ones 14
  · intro r c he
    apply natPair_weight_support _ _ _ (1:Bit)
    dsimp [ones] at he
    omega
  · intro k hk
    by_cases small : k≤j/2
    · exact H _ small
    by_cases fit : k≤j
    · have h:= far_weight_complement w dual j (j-k) wt scale hj (by omega) (H _ (by omega))
      rwa [show j-(j-k)=k by omega] at h
    · refine ⟨fun _=>1,fun _=>Nat.zero_lt_one,?_⟩
      intro c
      have hh := List.count_le_length (a:=(1:Bit)) (l:=List.ofFn c.val)
      have := c.property
      simp only [ones,List.length_ofFn] at *
      omega
end OMA.ShuffleUpper
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleSymmetry
theorem merge_empty_left {x y w : List Bit} (h : Merge x y w) : x=[] → y=w := by
  induction h with
  | nil => simp
  | left b h ih => simp
  | right b h ih =>
    intro h0
    exact congrArg (List.cons b) (ih h0)
set_option maxRecDepth 8192 in
theorem far_zero (w : List Bit) (scale : ℕ) : FarWeightBlock w 0 0 scale scale := by
  let R:={x : Word 28 // ones x=14}
  let C:={x : Word 0 // ones x=0}
  let c₀ : C := ⟨fun i=>Fin.elim0 i,by simp [ones]⟩
  have uniq (c : C) : c=c₀ := Subtype.ext (funext (fun i=>Fin.elim0 i))
  have sumC (f : C→ℕ) : ∑ c,f c=f c₀ := by
    apply Finset.sum_eq_single c₀
    · intro a _ h;exact (h (uniq a)).elim
    · simp
  have atMost (r : R) : natPair w [] (List.ofFn r.val) ≤ if List.ofFn r.val=w then 1 else 0 := by
    by_cases h : ([],List.ofFn r.val)∈biparts w
    · have he := merge_empty_left (mem_biparts.mp h) rfl
      rw [natPair,if_pos h,if_pos he]
    · rw [natPair,if_neg h]
      exact Nat.zero_le _
  have support : ∑ r : R, (if List.ofFn r.val=w then 1 else 0 : ℕ) ≤ 1 := by
    by_cases ex : ∃ r : R,List.ofFn r.val=w
    · obtain ⟨r,hr⟩:=ex
      rw [Finset.sum_eq_single r]
      · rw [if_pos hr]
      · intro t _ hne
        have h : List.ofFn t.val ≠ w := fun ht => hne (Subtype.ext (List.ofFn_injective (ht.trans hr.symm)))
        rw [if_neg h]
      · intro h; exact False.elim (h (Finset.mem_univ r))
    · have h (r : R) : List.ofFn r.val ≠ w := fun hr=>ex ⟨r,hr⟩
      have hh := Finset.sum_eq_zero (s:=Finset.univ) (f:=fun r : R=>if List.ofFn r.val=w then 1 else (0:ℕ))
        (fun r _ => if_neg (h r))
      rw [hh]
      decide
  have sq (z : List Bit) : natPair w [] z * natPair w [] z = natPair w [] z := by
    unfold natPair
    split <;> decide
  change IntegerSchur (fun (r:R) (c:C) => natPair w (List.ofFn c.val) (List.ofFn r.val)) scale scale
  refine ⟨fun _=>1,fun _=>Nat.zero_lt_one,?_⟩
  intro c
  simp only [List.ofFn_zero,Nat.mul_one,sumC,sq]
  exact Nat.mul_le_mul_left _ ((Finset.sum_le_sum (fun r _=>atMost r)).trans support) |>.trans_eq (Nat.mul_one _)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns
def cell (b : Bit) (stride k r : ℕ) (a c d : ℕ) : ℕ :=
  ((if 2≤k then a <<< (3*b.val*2^(k-2)*2^stride) else 0) |||
   (if 1≤k ∧ 1≤r then c <<< (b.val*2^(k-1)*2^stride+b.val*2^(r-1)) else 0)) |||
   (if 2≤r then d <<< (3*b.val*2^(r-2)) else 0)
def table : List Bit → ℕ → ℕ → Array ℕ
  | [],J,_ => Array.ofFn (fun (i : Fin (J+1)) => if i.val=0 then 1 else 0)
  | b::bs,J,L =>
    let prev:=table bs J L
    Array.ofFn (fun (i : Fin (J+1)) =>
      let k:=i.val
      let t:=2*bs.length+2
      let r:=t-k
      if t<k || L<r then 0 else
        cell b L k r (prev.getD (k-2) 0) (prev.getD (k-1) 0) (prev.getD k 0))
def bits (bs : List Bit) (j l : ℕ) : ℕ := (table bs j l).getD j 0
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def repeatWord (a w : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 =>
    let b:=repeatWord a w k
    b ||| (b <<< (w*2^k))
def popStep (logSize h v : ℕ) :=
  let width:=2^h
  let mask:=repeatWord (2^width-1) (2*width) (logSize-(h+1))
  (v &&& mask) + ((v >>> width) &&& mask)
def popRows (logSize : ℕ) (v : ℕ) : ℕ → ℕ
  | 0 => v
  | h+1 => popStep logSize h (popRows logSize v h)
def weightedBits (m : ℕ) (plane : ℕ) (j l : ℕ) :=
  m &&& repeatWord plane (2^l) j
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns
def hit (p e i : ℕ) (b : Bit) : Bool := i<e || (p >>> (i-e))%2=b.val
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def weightedRows (v j l : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => popRows (j+l) (weightedBits v p j l) l + 2*weightedRows v j l ps
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def lowMask (width : ℕ) := (1 <<< width)-1
def packStep (dim old new h v : ℕ) : ℕ :=
  let n := 2^h
  let mask := repeatWord (lowMask (new*n)) (2*old*n) (dim-(h+1))
  (v &&& mask) ||| ((v >>> ((old-new)*n)) &&& (mask <<< (new*n)))
def packDown (dim old new v : ℕ) : ℕ → ℕ
  | 0 => v
  | h+1 => packStep dim old new h (packDown dim old new v h)
def spreadStep (dim old new h v : ℕ) : ℕ :=
  let n := 2^h
  let mask := repeatWord (lowMask (old*n)) (2*new*n) (dim-(h+1))
  (v &&& mask) ||| (((v >>> (old*n)) &&& mask) <<< (new*n))
def packUp (dim old new : ℕ) : ℕ → ℕ → ℕ
  | 0,v => v
  | h+1,v => packUp dim old new h (spreadStep dim old new h v)
def repack (dim old new v : ℕ) : ℕ :=
  if new=old then v else if new<old then
    if dim=0 then v &&& lowMask new else packDown dim old new v dim
  else packUp dim old new dim v
def compactProduct (m e l width : ℕ) (ps : List ℕ) : ℕ :=
  if width≤2^l then repack e (2^l) width (weightedRows m e l ps) else
    ps.foldr (fun p a => repack e (2^l) width (popRows (e+l) (weightedBits m p e l) l) + 2*a) 0
def weightPlanes (dim width num v : ℕ) : List ℕ :=
  (List.range num).map fun k => repack dim width 1 (v >>> k)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def projectBit (N k : ℕ) (b : Bool) (x : ℕ) : ℕ :=
  repack (N-(k+1)) (2*2^k) (2^k) (if b then x >>> (2^k) else x)
def addPairs : List (ℕ × ℕ) → ℕ → List ℕ
  | [],carry => if carry=0 then [] else [carry]
  | (p,q)::ps,carry =>
    let t := p ^^^ q
    (t ^^^ carry) :: addPairs ps ((p &&& q) ||| (t &&& carry))
def addLayers (p q : List ℕ) (carry : ℕ) := addPairs (p.zip q) carry
def traceOuter (e d : ℕ) : ℕ → List ℕ → List ℕ
  | 0,ps => ps
  | o+1,ps =>
    let N := e+d+2*(o+1)
    let side := fun b v => projectBit (N-1) o b (projectBit N (N-1) b v)
    traceOuter e d o (addLayers (ps.map (side false)) (ps.map (side true)) 0)
def transposePlace (dim k : ℕ) : ℕ :=
  repeatWord (lowMask (2^k) <<< (2^k)) (2^(k+1)) (dim-(k+1))
def swapIndexBits (N a b x : ℕ) : ℕ :=
  if a=b then x else
    let i := min a b
    let k := max a b
    let d := 2^k-2^i
    let mask := transposePlace N i &&& (lowMask (2^N) ^^^ transposePlace N k)
    let t := ((x >>> d) ^^^ x) &&& mask
    (x ^^^ t) ^^^ (t <<< d)
def reverseIndexBlock (N start len : ℕ) (x : ℕ) : ℕ :=
  (List.range (len/2)).foldl (fun u i => swapIndexBits N (start+i) (start+len-1-i) u) x
def transposeBits (e d x : ℕ) : ℕ :=
  let n := e+d
  reverseIndexBlock n 0 n (reverseIndexBlock n d e (reverseIndexBlock n 0 d x))
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem repeatWord_bit (a w k q i : ℕ) (ha : a<2^w) (hi : i<w) :
    (repeatWord a w k).testBit (q*w+i) = if q<2^k then a.testBit i else false := by
  induction k generalizing q with
  | zero =>
    simp only [repeatWord,pow_zero]
    by_cases h : q=0
    · simp [h]
    · have hq : 1≤q := by omega
      have m := Nat.mul_le_mul_right w hq
      simp only [one_mul] at m
      have hb := Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le ha (Nat.pow_le_pow_right (n:=2) (by decide) (show w≤q*w+i by omega)))
      simp only [show ¬ q<1 by omega,if_false,hb]
  | succ k ih =>
    simp only [repeatWord,Nat.testBit_or,Nat.testBit_shiftLeft,ih]
    by_cases h : q<2^k
    · have m := Nat.mul_le_mul_right w (show q+1≤2^k by omega)
      rw [Nat.add_mul,one_mul] at m
      have dist : ¬ q*w+i ≥ w*2^k := by rw [Nat.mul_comm w];omega
      have hl : q<2^(k+1) := by rw [pow_succ];omega
      simp [h,dist,hl]
    · have ge : 2^k≤q := by omega
      have md := Nat.mul_le_mul_right w ge
      have dist : q*w+i ≥ w*2^k := by rw [Nat.mul_comm w];omega
      have rem : q*w+i-w*2^k=(q-2^k)*w+i := by rw [Nat.sub_mul,Nat.mul_comm w];omega
      rw [rem,ih]
      have cond : q-2^k<2^k ↔ q<2^(k+1) := by rw [pow_succ];omega
      simp [h,dist,cond]
def wideDigit (w x q : ℕ) := (x >>> (q*w)) % 2^w
private theorem subone_bound (w : ℕ) (hw : 0<w) : 2^w-1<2^(2*w) := by
  have pos : 0<2^w := by positivity
  have mono := Nat.pow_le_pow_right (n:=2) (by decide) (show w≤2*w by omega)
  omega
theorem masked_digit (w k q x : ℕ) (hw : 0<w) (hq : q<2^k) :
    wideDigit (2*w) (x &&& repeatWord (2^w-1) (2*w) k) q =
      (x >>> (q*(2*w)))%2^w := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [wideDigit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_and]
  by_cases hi : i<2*w
  · rw [repeatWord_bit _ _ _ _ _ (subone_bound w hw) hi,if_pos hq,Nat.testBit_two_pow_sub_one]
    by_cases h : i<w <;> simp [hi,h]
  · have hh : ¬i<w := by omega
    simp [hi,hh]
private theorem prefix_small (x m : ℕ) (h : x.testBit m=false) :
    x%2^(m+1)<2^m := by
  have eq : x%2^(m+1)=x%2^m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases hl : i < m
    · simp [hl,show i < m+1 by omega]
    · by_cases he : i=m
      · simp [he,h]
      · simp [hl,show ¬i < m+1 by omega]
  rw [eq]
  exact Nat.mod_lt _ (by positivity)
private theorem clipped_prefix (w k q x : ℕ) (hw : 0<w) :
    (x &&& repeatWord (2^w-1) (2*w) k)%2^((q+1)*(2*w)) < 2^(q*(2*w)+(2*w-1)) := by
  have hm : 2*w-1<2*w := by omega
  have high := repeatWord_bit (2^w-1) (2*w) k q (2*w-1) (subone_bound w hw) hm
  have hbit : (x &&& repeatWord (2^w-1) (2*w) k).testBit (q*(2*w)+(2*w-1))=false := by
    rw [Nat.testBit_and,high,Nat.testBit_two_pow_sub_one]
    simp [show ¬2*w-1<w by omega]
  have len : (q+1)*(2*w)=(q*(2*w)+(2*w-1))+1 := by rw [Nat.add_mul,one_mul];omega
  rw [len]
  exact prefix_small _ _ hbit
private theorem no_block_carry (w k q x y : ℕ) (hw : 0<w) :
    let mask := repeatWord (2^w-1) (2*w) k
    (x &&& mask)%2^(q*(2*w))+(y &&& mask)%2^(q*(2*w)) < 2^(q*(2*w)) := by
  cases q with
  | zero => simp [Nat.mod_one]
  | succ q =>
    dsimp only
    have ax := clipped_prefix w k q x hw
    have ay := clipped_prefix w k q y hw
    have len : (q+1)*(2*w)=(q*(2*w)+(2*w-1))+1 := by rw [Nat.add_mul,one_mul];omega
    have eq : 2^((q+1)*(2*w))=2^(q*(2*w)+(2*w-1))*2 := by rw [len,pow_succ]
    omega
theorem popStep_digit (N h v q : ℕ) (hq : q<2^(N-(h+1))) :
    wideDigit (2^(h+1)) (popStep N h v) q =
      wideDigit (2^h) v (2*q)+wideDigit (2^h) v (2*q+1) := by
  let w := 2^h
  let k := N-(h+1)
  let mask := repeatWord (2^w-1) (2*w) k
  let u := v &&& mask
  let t := (v >>> w) &&& mask
  have hw : 0<w := by dsimp [w];positivity
  have width : 2^(h+1)=2*w := by rw [pow_succ];exact Nat.mul_comm _ _
  have hx : wideDigit (2*w) u q=(v >>> (q*(2*w)))%2^w := masked_digit _ _ _ _ hw hq
  have hy : wideDigit (2*w) t q=((v>>>w) >>> (q*(2*w)))%2^w := masked_digit _ _ _ _ hw hq
  have hd : (u+t) / 2^(q*(2*w)) = u / 2^(q*(2*w)) + t / 2^(q*(2*w)) := by
    rw [Nat.add_div (by positivity),if_neg (Nat.not_le.mpr (no_block_carry w k q v (v>>>w) hw)),Nat.add_zero]
  have sumSmall : (v >>> (q*(2*w)))%2^w + ((v>>>w) >>> (q*(2*w)))%2^w < 2^(2*w) := by
    have x := Nat.mod_lt (v >>> (q*(2*w))) (show 0<2^w by positivity)
    have y := Nat.mod_lt ((v>>>w) >>> (q*(2*w))) (show 0<2^w by positivity)
    have big := Nat.pow_le_pow_right (n:=2) (by decide) (show w+1≤2*w by omega)
    rw [pow_succ] at big
    omega
  rw [width]
  change ((u+t) >>> (q*(2*w)))%2^(2*w)=_
  rw [Nat.shiftRight_eq_div_pow,hd,Nat.add_mod]
  simp only [wideDigit,Nat.shiftRight_eq_div_pow] at hx hy
  rw [hx,hy]
  simp only [Nat.shiftRight_eq_div_pow] at sumSmall
  rw [Nat.mod_eq_of_lt sumSmall]
  change _ = (v >>> ((2*q)*w))%2^w+(v >>> ((2*q+1)*w))%2^w
  rw [show (2*q)*w=q*(2*w) by ring,show (2*q+1)*w=w+q*(2*w) by ring]
  simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,pow_add]
theorem popRows_digit (N v h q : ℕ) (hh : h≤N) (hq : q<2^(N-h)) :
    wideDigit (2^h) (popRows N v h) q =
      ∑ i ∈ Finset.range (2^h), (v.testBit (q*2^h+i)).toNat := by
  induction h generalizing q with
  | zero =>
    simp only [pow_zero,popRows,wideDigit,Nat.mul_one,pow_one,Finset.sum_range_one,Nat.add_zero]
    have hb := Nat.testBit_shiftRight (i:=q) (j:=0) v
    rw [Nat.add_zero,Nat.testBit_zero] at hb
    have hr := Nat.mod_lt (v>>>q) (by decide : 0<2)
    by_cases h1 : (v>>>q)%2=1
    · simp [← hb,h1]
    · have h0 : (v>>>q)%2=0 := by omega
      simp [← hb,h0]
  | succ h ih =>
    let w := 2^h
    have width : 2^(h+1)=w+w := by rw [pow_succ];dsimp [w];omega
    have exp : N-h=N-(h+1)+1 := by omega
    have hq' := hq
    have a : 2*q<2^(N-h) := by rw [exp,pow_succ];omega
    have b : 2*q+1<2^(N-h) := by rw [exp,pow_succ];omega
    rw [popRows,popStep_digit _ _ _ _ hq,ih _ (by omega) a,ih _ (by omega) b]
    rw [width,Finset.sum_range_add]
    change (∑ i ∈ Finset.range w, (v.testBit (2*q*w+i)).toNat) +
      (∑ i ∈ Finset.range w, (v.testBit ((2*q+1)*w+i)).toNat) = _
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [show 2*q*w+i=q*(w+w)+i by ring]
    · apply Finset.sum_congr rfl
      intro i _
      rw [show (2*q+1)*w+i=q*(w+w)+(w+i) by ring]
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem bandMask_bit (a w k q i : ℕ) (aw : a ≤ w) (iw : i < w) (hq : q < 2^k) :
    (repeatWord (lowMask a) w k).testBit (q*w+i) = decide (i < a) := by
  have ha : lowMask a < 2^w := by
    unfold lowMask
    rw [Nat.one_shiftLeft]
    have pos : 0 < 2^a := by positivity
    have le := Nat.pow_le_pow_right (n:=2) (by decide) aw
    omega
  rw [repeatWord_bit _ _ _ _ _ ha iw,if_pos hq]
  simp [lowMask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
theorem bandShift_bit (a sh w k q i : ℕ) (aw : sh+a ≤ w) (iw : i < w) (hq : q < 2^k) :
    ((repeatWord (lowMask a) w k) <<< sh).testBit (q*w+i) = decide (sh ≤ i ∧ i < sh+a) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hi : sh ≤ i
  · have hh : sh ≤ q*w+i := by omega
    have eq : q*w+i-sh=q*w+(i-sh) := by omega
    simp only [decide_eq_true hh,Bool.true_and,eq]
    rw [bandMask_bit _ _ _ _ _ (by omega) (by omega) hq]
    by_cases h : i < sh+a <;> simp [hi,h,show (i-sh < a) ↔ i < sh+a by omega]
  · have hx : ¬(sh ≤ i ∧ i < sh+a) := by omega
    cases q with
    | zero => simp [hi]
    | succ q =>
      have dist : sh ≤ (q+1)*w+i := by rw [Nat.add_mul,one_mul];omega
      have eq : (q+1)*w+i-sh=q*w+(w-sh+i) := by rw [Nat.add_mul,one_mul];omega
      have hq' : q < 2^k := by omega
      simp only [decide_eq_true dist,Bool.true_and,eq]
      rw [bandMask_bit _ _ _ _ _ (by omega) (by omega) hq']
      simp [hx,show ¬w-sh+i < a by omega]
theorem compact_left (a gap w k q i v : ℕ) (hw : 2*a ≤ w) (hi : i < a) (hq : q < 2^k) :
  let m:=repeatWord (lowMask a) w k
  ((v &&& m) ||| ((v >>> gap) &&& (m <<< a))).testBit (q*w+i) = v.testBit (q*w+i) := by
  dsimp only
  simp only [Nat.testBit_or,Nat.testBit_and,bandMask_bit a w k q i (by omega) (by omega) hq,
    bandShift_bit a a w k q i (by omega) (by omega) hq,decide_eq_true hi,Bool.and_true]
  simp [show ¬ a ≤ i by omega]
theorem compact_right (a gap w k q i v : ℕ) (hw : 2*a ≤ w) (hi : i < a) (hq : q < 2^k) :
  let m:=repeatWord (lowMask a) w k
  ((v &&& m) ||| ((v >>> gap) &&& (m <<< a))).testBit (q*w+(a+i)) =
    v.testBit (q*w+(a+gap+i)) := by
  dsimp only
  simp only [Nat.testBit_or,Nat.testBit_and,bandMask_bit a w k q (a+i) (by omega) (by omega) hq,
    bandShift_bit a a w k q (a+i) (by omega) (by omega) hq,Nat.testBit_shiftRight]
  have h : ¬a+i < a := by omega
  have t : a ≤ a+i ∧ a+i < a+a := by omega
  simp [h,t,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem spread_left (a s w k q i v : ℕ) (hs : a ≤ s) (hw : s+a ≤ w) (hi : i < a) (hq : q < 2^k) :
  let m:=repeatWord (lowMask a) w k
  ((v &&& m) ||| (((v >>> a) &&& m) <<< s)).testBit (q*w+i) = v.testBit (q*w+i) := by
  dsimp only
  rw [Nat.shiftLeft_and_distrib]
  simp only [Nat.testBit_or,Nat.testBit_and,bandMask_bit a w k q i (by omega) (by omega) hq,
    bandShift_bit a s w k q i (by omega) (by omega) hq]
  simp [hi,show ¬s ≤ i by omega]
theorem spread_right (a s w k q i v : ℕ) (hs : a ≤ s) (hw : s+a ≤ w) (hi : i < a) (hq : q < 2^k) :
  let m:=repeatWord (lowMask a) w k
  ((v &&& m) ||| (((v >>> a) &&& m) <<< s)).testBit (q*w+(s+i)) = v.testBit (q*w+(a+i)) := by
  dsimp only
  rw [Nat.shiftLeft_and_distrib]
  simp only [Nat.testBit_or,Nat.testBit_and,bandMask_bit a w k q (s+i) (by omega) (by omega) hq,
    bandShift_bit a s w k q (s+i) (by omega) (by omega) hq,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  have h : ¬s+i < a := by omega
  have t : s ≤ s+i ∧ s+i < s+a := by omega
  have eq : q*w+(s+i)-s+a=q*w+(a+i) := by omega
  have hh : s ≤ q*w+(s+i) := by omega
  simp [h,t,hh,eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega
theorem spread_blank (a s w k q i v : ℕ) (hw : s+a ≤ w) (hi : i < w) (h₁ : a ≤ i)
    (h₂ : ¬(s ≤ i ∧ i < s+a)) (hq : q < 2^k) :
  let m:=repeatWord (lowMask a) w k
  ((v &&& m) ||| (((v >>> a) &&& m) <<< s)).testBit (q*w+i) = false := by
  dsimp only
  rw [Nat.shiftLeft_and_distrib]
  simp only [Nat.testBit_or,Nat.testBit_and,bandMask_bit a w k q i (by omega) hi hq,
    bandShift_bit a s w k q i hw hi hq]
  simp [Nat.not_lt.mpr h₁,h₂]
theorem insideLane {s n w k : ℕ} (hs : s < n) (hk : k < w) : s*w+k < w*n := by
  have hh:=Nat.mul_le_mul_right w (show s+1 ≤ n by omega)
  rw [Nat.add_mul,one_mul] at hh
  rw [Nat.mul_comm w n]
  omega
theorem pair_bounds {dim h q : ℕ} (hd : h+1 ≤ dim) (hq : q < 2^(dim-(h+1))) :
    2*q < 2^(dim-h) ∧ 2*q+1 < 2^(dim-h) := by
  rw [show dim-h=(dim-(h+1))+1 by omega,pow_succ]
  omega
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem packDown_bit (dim old new v h : ℕ) (hn : new ≤ old) (hd : h ≤ dim)
    (q s k : ℕ) (hq : q < 2^(dim-h)) (hs : s < 2^h) (hk : k < new) :
    (packDown dim old new v h).testBit (q*(old*2^h)+s*new+k) =
      v.testBit ((q*2^h+s)*old+k) := by
  induction h generalizing q s with
  | zero =>
    have e : s=0 := by simpa using hs
    simp [e,packDown]
  | succ h ih =>
    let n:=2^h
    have pow : 2^(h+1)=2*n := by rw [pow_succ]; exact Nat.mul_comm _ _
    have hlh : h ≤ dim := by omega
    obtain ⟨qlo,qhi⟩:=pair_bounds hd hq
    have stepwidth : 2*(new*n) ≤ 2*old*n := by
      have hh:=Nat.mul_le_mul_right n hn
      nlinarith only [hh]
    have gap : new*n+(old-new)*n=old*n := by rw [←Nat.add_mul, Nat.add_sub_of_le hn]
    rw [packDown, pow]
    by_cases small : s < n
    · have off := insideLane small hk
      have chip := compact_left (new*n) ((old-new)*n) (2*old*n) (dim-(h+1)) q (s*new+k)
        (packDown dim old new v h) stepwidth off hq
      change _ = _ at chip
      have pos : q*(old*(2*n))+s*new+k=q*(2*old*n)+(s*new+k) := by ring
      rw [pos]
      change (packStep dim old new h (packDown dim old new v h)).testBit _ = _
      rw [show (packStep dim old new h (packDown dim old new v h)).testBit (q*(2*old*n)+(s*new+k)) =
          (packDown dim old new v h).testBit (q*(2*old*n)+(s*new+k)) from chip]
      have pos' : q*(2*old*n)+(s*new+k)=(2*q)*(old*n)+s*new+k := by ring
      rw [pos',ih hlh (2*q) s qlo small]
      congr 1
      ring
    · let t:=s-n
      have st : s=n+t := by dsimp [t];omega
      rw [pow] at hs
      have ht : t < n := by omega
      have off := insideLane ht hk
      have chip := compact_right (new*n) ((old-new)*n) (2*old*n) (dim-(h+1)) q (t*new+k)
        (packDown dim old new v h) stepwidth off hq
      have pos : q*(old*(2*n))+s*new+k=q*(2*old*n)+(new*n+(t*new+k)) := by rw [st];ring
      rw [pos]
      rw [show (packStep dim old new h (packDown dim old new v h)).testBit
          (q*(2*old*n)+(new*n+(t*new+k))) =
          (packDown dim old new v h).testBit (q*(2*old*n)+(new*n+(old-new)*n+(t*new+k))) from chip]
      rw [gap]
      have pos' : q*(2*old*n)+(old*n+(t*new+k))=(2*q+1)*(old*n)+t*new+k := by ring
      rw [pos',ih hlh (2*q+1) t qhi ht]
      congr 1
      rw [st]
      ring
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem packUp_bit (dim old new h v : ℕ) (hn : old ≤ new) (hd : h ≤ dim)
    (q s k : ℕ) (hq : q < 2^(dim-h)) (hs : s < 2^h) (hk : k < old) :
    (packUp dim old new h v).testBit ((q*2^h+s)*new+k) =
      v.testBit (q*(new*2^h)+s*old+k) := by
  induction h generalizing q s v with
  | zero =>
    have e : s=0 := by simpa using hs
    simp [e,packUp]
  | succ h ih =>
    let n:=2^h
    have pow : 2^(h+1)=2*n := by rw [pow_succ];exact Nat.mul_comm _ _
    have hlh : h ≤ dim := by omega
    obtain ⟨qlo,qhi⟩:=pair_bounds hd hq
    have stepwidth : old*n ≤ new*n := Nat.mul_le_mul_right n hn
    have span : new*n+old*n ≤ 2*new*n := by nlinarith only [stepwidth]
    let w:=spreadStep dim old new h v
    rw [pow]
    change (packUp dim old new h w).testBit _ = _
    by_cases small : s < n
    · have off:=insideLane small hk
      have pos : (q*(2*n)+s)*new+k = ((2*q)*n+s)*new+k := by ring
      rw [pos,ih w hlh (2*q) s qlo small]
      have pos' : (2*q)*(new*n)+s*old+k=q*(2*new*n)+(s*old+k) := by ring
      rw [pos']
      have chip := spread_left (old*n) (new*n) (2*new*n) (dim-(h+1)) q (s*old+k) v stepwidth span off hq
      rw [show w.testBit (q*(2*new*n)+(s*old+k)) = v.testBit (q*(2*new*n)+(s*old+k)) from chip]
      congr 1
      ring
    · let t:=s-n
      have st : s=n+t := by dsimp [t];omega
      rw [pow] at hs
      have ht : t < n := by omega
      have off:=insideLane ht hk
      have pos : (q*(2*n)+s)*new+k=((2*q+1)*n+t)*new+k := by rw [st];ring
      rw [pos,ih w hlh (2*q+1) t qhi ht]
      have pos' : (2*q+1)*(new*n)+t*old+k=q*(2*new*n)+(new*n+(t*old+k)) := by ring
      rw [pos']
      have chip:=spread_right (old*n) (new*n) (2*new*n) (dim-(h+1)) q (t*old+k) v stepwidth span off hq
      rw [show w.testBit (q*(2*new*n)+(new*n+(t*old+k))) = v.testBit (q*(2*new*n)+(old*n+(t*old+k))) from chip]
      congr 1
      rw [st]
      ring
theorem last_spread (dim old new h v : ℕ) : ∃ t, packUp dim old new (h+1) v = spreadStep dim old new 0 t := by
  induction h generalizing v with
  | zero => exact ⟨v,rfl⟩
  | succ h ih => exact ih (spreadStep dim old new (h+1) v)
theorem packUp_pad (dim old new v i k : ℕ) (hd : 0 < dim) (hn : old ≤ new)
    (hi : i < 2^dim) (hk : old ≤ k) (kn : k < new) :
    (packUp dim old new dim v).testBit (i*new+k)=false := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show dim≠0 by omega)
  obtain ⟨z,hz⟩:=last_spread (d+1) old new d v
  rw [hz]
  let q:=i/2
  have pow : 2^(d+1)=2^d*2 := pow_succ _ _
  have bound : q < 2^d := by dsimp [q];rw [pow] at hi;omega
  have mod := Nat.mod_add_div i 2
  have hm := Nat.mod_lt i (by decide : 0 < 2)
  have parity : i=2*q ∨ i=2*q+1 := by dsimp [q];omega
  rcases parity with e|e
  · have c:=spread_blank old new (2*new) d q k z (by omega) (by omega) hk (by omega) bound
    rw [e,show 2*q*new+k=q*(2*new)+k by ring]
    simpa only [spreadStep,pow_zero,mul_one,Nat.add_sub_cancel] using c
  · have c:=spread_blank old new (2*new) d q (new+k) z (by omega) (by omega) (by omega) (by omega) bound
    rw [e,show (2*q+1)*new+k=q*(2*new)+(new+k) by ring]
    simpa only [spreadStep,pow_zero,mul_one,Nat.add_sub_cancel] using c
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem repack_bit (dim old new v i k : ℕ) (hi : i < 2^dim) (hk : k < new)
    (hv : v < 2^(old*2^dim)) :
    (repack dim old new v).testBit (i*new+k) = if k < old then v.testBit (i*old+k) else false := by
  by_cases eq : new=old
  · subst new
    simp [repack,hk]
  by_cases less : new < old
  · have ko : k < old := by omega
    by_cases zero : dim=0
    · subst dim
      have ei : i=0 := by simpa using hi
      simp [repack,eq,less,ei,ko,lowMask,Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hk]
    · have hq : 0 < 2^(dim-dim) := by simp
      have h := packDown_bit dim old new v dim (by omega) (by omega) 0 i k hq hi hk
      simpa only [repack,if_neg eq,if_pos less,if_neg zero,if_pos ko,Nat.zero_mul,Nat.zero_add] using h
  · have hn : old ≤ new := by omega
    simp only [repack,if_neg eq,if_neg less]
    by_cases ko : k < old
    · rw [if_pos ko]
      have hq : 0 < 2^(dim-dim) := by simp
      simpa only [Nat.zero_mul,Nat.zero_add] using packUp_bit dim old new dim v hn (by omega) 0 i k hq hi ko
    · rw [if_neg ko]
      by_cases zero : dim=0
      · subst dim
        have ei : i=0 := by simpa using hi
        have hl : v < 2^old := by simpa using hv
        have bound : v < 2^k := lt_of_lt_of_le hl (Nat.pow_le_pow_right (n:=2) (by decide) (by omega))
        simpa [ei,packUp] using Nat.testBit_eq_false_of_lt bound
      · exact packUp_pad dim old new v i k (by omega) hn hi (by omega) hk
theorem repack_digit (dim old new v i : ℕ) (_ho : 0 < old) (_hn : 0 < new)
    (hi : i < 2^dim) (hv : v < 2^(old*2^dim)) :
    wideDigit new (repack dim old new v) i = wideDigit old v i % 2^new := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [wideDigit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hk : k < new
  · rw [repack_bit dim old new v i k hi hk hv]
    by_cases ko : k < old <;> simp [hk,ko]
  · simp [hk]
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem lane_shift_bound (x w s : ℕ) (hx : x < 2^w) : x <<< s < 2^(w+s) := by
  rw [Nat.shiftLeft_eq,pow_add]
  exact Nat.mul_lt_mul_of_pos_right hx (by positivity)
theorem lowMask_shift_bound (a s : ℕ) : lowMask a <<< s < 2^(a+s) := by
  apply lane_shift_bound
  simp only [lowMask,Nat.one_shiftLeft]
  have pos : 0 < 2^a := by positivity
  omega
theorem repeated_shift_bound (a s w k : ℕ) (hw : a+s ≤ w) :
    repeatWord (lowMask a) w k <<< s < 2^(w*2^k) := by
  induction k with
  | zero =>
    simp only [repeatWord,pow_zero,mul_one]
    exact lt_of_lt_of_le (lowMask_shift_bound a s) (Nat.pow_le_pow_right (n:=2) (by decide) hw)
  | succ k ih =>
    let t:=w*2^k
    have eq : w*2^(k+1)=t+t := by dsimp [t];rw [pow_succ];ring
    have shifts (v : ℕ) : (v <<< t) <<< s = (v <<< s) <<< t := by
      simp only [Nat.shiftLeft_eq];ring
    rw [eq,repeatWord,Nat.shiftLeft_or_distrib]
    change _ ||| ((_ <<< t) <<< s) < _
    rw [shifts]
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (n:=2) (by decide) (by dsimp [t];omega))
    · exact lane_shift_bound _ t t ih
theorem packing_or_bound (m s n v z : ℕ) (h₁ : m < 2^n) (h₂ : m <<< s < 2^n) :
    (v &&& m) ||| (z &&& (m <<< s)) < 2^n := by
  apply Nat.or_lt_two_pow
  · exact lt_of_le_of_lt Nat.and_le_right h₁
  · exact lt_of_le_of_lt Nat.and_le_right h₂
theorem repack_bound (dim old new v : ℕ) (_ho : 0 < old) (_hn : 0 < new)
    (hv : v < 2^(old*2^dim)) : repack dim old new v < 2^(new*2^dim) := by
  by_cases eq : new=old
  · subst new
    simpa [repack] using hv
  by_cases less : new < old
  · simp only [repack,if_neg eq,if_pos less]
    cases dim with
    | zero =>
      simp only [if_pos rfl,pow_zero,mul_one]
      have h := lowMask_shift_bound new 0
      exact lt_of_le_of_lt Nat.and_le_right (by simpa using h)
    | succ d =>
      simp only [Nat.succ_ne_zero,if_false,packDown,packStep,Nat.sub_self,repeatWord]
      let a:=new*2^d
      have ex : new*2^(d+1)=a+a := by dsimp [a];rw [pow_succ];ring
      rw [ex]
      apply packing_or_bound
      · have h := lowMask_shift_bound a 0
        have h₀ : lowMask a < 2^a := by simpa using h
        exact lt_of_lt_of_le h₀ (Nat.pow_le_pow_right (n:=2) (by decide) (by omega))
      · exact lowMask_shift_bound a a
  · have hn : old ≤ new := by omega
    simp only [repack,if_neg eq,if_neg less]
    cases dim with
    | zero =>
      simp only [pow_zero,mul_one,packUp] at hv ⊢
      exact lt_of_lt_of_le hv (Nat.pow_le_pow_right (n:=2) (by decide) hn)
    | succ d =>
      obtain ⟨z,hz⟩:=last_spread (d+1) old new d v
      rw [hz]
      simp only [spreadStep,pow_zero,mul_one,Nat.add_sub_cancel,Nat.shiftLeft_and_distrib]
      have ex : new*2^(d+1)=(2*new)*2^d := by rw [pow_succ];ring
      rw [ex]
      apply packing_or_bound
      · have h:=repeated_shift_bound old 0 (2*new) d (by omega)
        simpa using h
      · exact repeated_shift_bound old new (2*new) d (by omega)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def planeValue : List ℕ→ℕ→ℕ
  | [],_ => 0
  | p::ps,y => (p.testBit y).toNat + 2*planeValue ps y
def dots (v e l : ℕ) (ps : List ℕ) : List ℕ :=
  ps.map fun p => popRows (e+l) (weightedBits v (p%2^(2^l)) e l) l
def fromDots (width : ℕ) : List ℕ→ℕ→ℕ
  | [],_ => 0
  | p::ps,r => wideDigit width p r + 2*fromDots width ps r
theorem dots_value (v e l r : ℕ) (hr : r<2^e) (ps : List ℕ) :
    fromDots (2^l) (dots v e l ps) r =
      ∑ i ∈ Finset.range (2^l), if v.testBit (r*2^l+i) then planeValue ps i else 0 := by
  induction ps with
  | nil => simp [dots,fromDots,planeValue]
  | cons p ps ih =>
    change wideDigit (2^l) (popRows (e+l) (weightedBits v (p%2^(2^l)) e l) l) r +
      2*fromDots (2^l) (dots v e l ps) r=_
    rw [popRows_digit _ _ _ _ (by omega) (by simpa only [Nat.add_sub_cancel] using hr),ih,
      Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hl := Finset.mem_range.mp hi
    simp only [weightedBits,Nat.testBit_and,repeatWord_bit _ _ _ _ _ (Nat.mod_lt _ (by positivity)) hl,
      if_pos hr,Nat.testBit_mod_two_pow,hl,decide_true,Bool.true_and]
    cases v.testBit (r*2^l+i) <;> simp [planeValue]
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem addPairs_value (pairs : List (ℕ×ℕ)) (carry i : ℕ) :
    planeValue (addPairs pairs carry) i =
      planeValue (pairs.map Prod.fst) i + planeValue (pairs.map Prod.snd) i +
        (carry.testBit i).toNat := by
  induction pairs generalizing carry with
  | nil =>
    by_cases h : carry=0
    · simp [h,addPairs,planeValue]
    · simp [h,addPairs,planeValue]
  | cons pair pairs ih =>
    rcases pair with ⟨p,q⟩
    simp only [addPairs,planeValue,List.map_cons,ih,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and]
    cases p.testBit i <;> cases q.testBit i <;> cases carry.testBit i <;>
      simp <;> omega
theorem addLayers_value (ps qs : List ℕ) (carry i : ℕ) (hl : ps.length=qs.length) :
    planeValue (addLayers ps qs carry) i = planeValue ps i +
      planeValue qs i + (carry.testBit i).toNat := by
  have hh : (ps.zip qs).map Prod.fst=ps ∧ (ps.zip qs).map Prod.snd=qs := by
    induction ps generalizing qs with
    | nil => cases qs <;> simp_all
    | cons p ps ih =>
      cases qs with
      | nil => simp at hl
      | cons q qs =>
        obtain ⟨h,k⟩ := ih qs (by simpa using hl)
        simp [h,k]
  simpa [addLayers,hh.1,hh.2] using addPairs_value (ps.zip qs) carry i
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def laneList (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0 + 2^w * laneList w n (fun i => f (i+1))
theorem lane_digit_succ (w x i : ℕ) :
    wideDigit w x (i+1) = wideDigit w (x / 2^w) i := by
  simp only [wideDigit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [show (i+1)*w = w+i*w by ring, pow_add]
theorem laneList_digit (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ i<n, f i < 2^w)
    (i : ℕ) (hi : i<n) : wideDigit w (laneList w n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h := hf 0 (by omega)
    cases i with
    | zero => simp [laneList,wideDigit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    | succ i =>
      rw [lane_digit_succ,laneList,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h,zero_add]
      exact ih _ (fun j hj => hf (j+1) (by omega)) i (by omega)
theorem laneList_bound (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ i<n, f i < 2^w) :
    laneList w n f < 2^(w*n) := by
  induction n generalizing f with
  | zero => simp [laneList]
  | succ n ih =>
    have h := hf 0 (by omega)
    have h' := ih (fun i => f (i+1)) (fun j hj => hf (j+1) (by omega))
    have h'' := Nat.mul_le_mul_left (2^w) (Nat.succ_le_of_lt h')
    rw [laneList,Nat.mul_succ,pow_add]
    nlinarith only [h,h'']
theorem laneList_eta (w n x : ℕ) (hx : x < 2^(w*n)) :
    laneList w n (wideDigit w x) = x := by
  induction n generalizing x with
  | zero => simp [laneList] at *; omega
  | succ n ih =>
    rw [laneList]
    simp only [lane_digit_succ]
    have hb : 0 < 2^w := by positivity
    have hh : x/2^w < 2^(w*n) := by
      apply (Nat.div_lt_iff_lt_mul hb).2
      simpa only [Nat.mul_succ,pow_add] using hx
    rw [ih _ hh]
    simpa [wideDigit] using Nat.mod_add_div x (2^w)
theorem laneList_linear (w n : ℕ) (f g : ℕ → ℕ) :
    laneList w n f + 2*laneList w n g = laneList w n (fun i => f i+2*g i) := by
  induction n generalizing f g with
  | zero => simp [laneList]
  | succ n ih =>
    simp only [laneList]
    rw [←ih (fun i=> f (i+1)) (fun i=> g (i+1))]
    ring
theorem laneList_congr (w n : ℕ) (f g : ℕ → ℕ) (h : ∀ i<n, f i=g i) :
    laneList w n f = laneList w n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [laneList]
    rw [h 0 (by omega),ih (fun i=>f (i+1)) (fun i=>g (i+1)) (fun i hi=>h _ (by omega))]
theorem laneList_zero (w n : ℕ) : laneList w n (fun _=>0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [laneList,ih]
theorem rowCount_bound (N v h : ℕ) (hh : h ≤ N) (hv : v<2^(2^N)) : popRows N v h < 2^(2^N) := by
  cases h with
  | zero => exact hv
  | succ h =>
    let w := 2^h
    let m := repeatWord (2^w-1) (2*w) (N-(h+1))
    have hw : 0<w := by dsimp [w];positivity
    have hm := repeated_shift_bound w 1 (2*w) (N-(h+1)) (by omega)
    have hn : (2*w)*2^(N-(h+1))=2^N := by
      change (2*2^h)*_=_
      rw [←Nat.pow_succ',←pow_add, Nat.add_sub_of_le hh]
    have H : m*2 < 2^(2^N) := by simpa only [m,lowMask,Nat.one_shiftLeft,Nat.shiftLeft_eq,pow_one,one_mul,hn] using hm
    let z := popRows N v h
    simp only [popRows,popStep]
    change (z &&& m) + ((z >>> w) &&& m) < _
    have h₁ : z &&& m ≤ m := Nat.and_le_right
    have h₂ : (z >>> w) &&& m ≤ m := Nat.and_le_right
    omega
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem planeValue_lt (ps : List ℕ) (i : ℕ) : planeValue ps i < 2^ps.length := by
  induction ps with
  | nil => simp [planeValue]
  | cons p ps ih =>
    cases h : p.testBit i <;> simp only [planeValue,h,Bool.toNat_true,Bool.toNat_false,
      List.length_cons,pow_succ] <;> omega
theorem dots_lt (m e l i : ℕ) (hi : i<2^e) (ps : List ℕ) :
    fromDots (2^l) (dots m e l ps) i < 2^(l+ps.length) := by
  rw [dots_value _ _ _ _ hi, pow_add]
  have pos : 0<2^ps.length := by positivity
  calc
    _ ≤ ∑ _ ∈ Finset.range (2^l), (2^ps.length-1) := by
      apply Finset.sum_le_sum
      intro c hc
      have h := planeValue_lt ps c
      split <;> omega
    _ = 2^l * (2^ps.length-1) := by simp
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
theorem oneRow_bound (m e l p : ℕ) (hm : m < 2^(2^(e+l))) :
    popRows (e+l) (weightedBits m p e l) l < 2^(2^l*2^e) := by
  rw [Nat.mul_comm (2^l),←pow_add]
  exact rowCount_bound _ _ _ (by omega) (lt_of_le_of_lt Nat.and_le_left hm)
theorem weightedRows_expand (m e l : ℕ) (ps : List ℕ) (hm : m < 2^(2^(e+l)))
    (hp : ∀ p∈ps, p < 2^(2^l)) :
    weightedRows m e l ps = laneList (2^l) (2^e) (fromDots (2^l) (dots m e l ps)) := by
  induction ps with
  | nil => simp [weightedRows,dots,fromDots,laneList_zero]
  | cons p ps ih =>
    let z := popRows (e+l) (weightedBits m p e l) l
    have H := laneList_eta (2^l) (2^e) z (oneRow_bound m e l p hm)
    have h := hp p (by simp)
    change z+2*weightedRows m e l ps = _
    rw [ih (fun q hq=>hp q (by simp [hq])),←H, laneList_linear]
    simp only [dots,List.map_cons,Nat.mod_eq_of_lt h,fromDots]
    rfl
theorem weightedRepack_expand (m e l w : ℕ) (ps : List ℕ) (hw : 2^l ≤ w)
    (hm : m < 2^(2^(e+l))) (hp : ∀ p∈ps, p < 2^(2^l)) :
    ps.foldr (fun p a => repack e (2^l) w (popRows (e+l) (weightedBits m p e l) l) + 2*a) 0 =
      laneList w (2^e) (fromDots (2^l) (dots m e l ps)) := by
  have pos : 0<2^l := by positivity
  have pw : 0<w := by omega
  induction ps with
  | nil => simp [dots,fromDots,laneList_zero]
  | cons p ps ih =>
    let z := popRows (e+l) (weightedBits m p e l) l
    have hz := oneRow_bound m e l p hm
    have R : repack e (2^l) w z = laneList w (2^e) (wideDigit (2^l) z) := by
      calc
        _ = laneList w (2^e) (wideDigit w (repack e (2^l) w z)) :=
          (laneList_eta _ _ _ (repack_bound _ _ _ _ pos pw hz)).symm
        _ = _ := by
          apply laneList_congr
          intro i hi
          rw [repack_digit _ _ _ _ _ pos pw hi hz, Nat.mod_eq_of_lt]
          exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (n:=2) (by decide) hw)
    have h := hp p (by simp)
    simp only [List.foldr_cons]
    rw [ih (fun q hq=>hp q (by simp [hq]))]
    change repack e (2^l) w z + _ = _
    rw [R,laneList_linear]
    simp only [dots,List.map_cons,Nat.mod_eq_of_lt h,fromDots]
    rfl
theorem compactProduct_digit (m e l width : ℕ) (ps : List ℕ) (i : ℕ)
    (hm : m < 2^(2^(e+l))) (hp : ∀ p∈ps, p < 2^(2^l)) (hi : i<2^e)
    (hw : l + ps.length ≤ width) :
    wideDigit width (compactProduct m e l width ps) i =
      ∑ c ∈ Finset.range (2^l), if m.testBit (i*2^l+c) then planeValue ps c else 0 := by
  rw [←dots_value _ _ _ _ hi]
  have H (q : ℕ) (hq : q<2^e) := dots_lt m e l q hq ps
  have Hn (q : ℕ) (hq : q<2^e) : fromDots (2^l) (dots m e l ps) q < 2^width :=
    lt_of_lt_of_le (H q hq) (Nat.pow_le_pow_right (n:=2) (by decide) hw)
  by_cases zero : width=0
  · subst width
    have len : ps.length=0 := by omega
    have emp := List.length_eq_zero_iff.mp len
    subst ps
    simp [wideDigit,dots,fromDots] <;> omega
  have pos : 0<width := by omega
  unfold compactProduct
  split
  next h =>
    have Hs (q : ℕ) (hq : q<2^e) : fromDots (2^l) (dots m e l ps) q < 2^(2^l) :=
      lt_of_lt_of_le (Hn q hq) (Nat.pow_le_pow_right (n:=2) (by decide) h)
    rw [weightedRows_expand _ _ _ _ hm hp,repack_digit _ _ _ _ _ (by positivity) pos hi
      (laneList_bound _ _ _ Hs),laneList_digit _ _ _ Hs _ hi,Nat.mod_eq_of_lt (Hn i hi)]
  next h =>
    rw [weightedRepack_expand _ _ _ _ _ (by omega) hm hp,laneList_digit _ _ _ Hn _ hi]
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem bit_as_digit (x k : ℕ) : (x.testBit k).toNat = x/2^k%2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (x/2^k) (by decide : 0<2)
  by_cases eq : x/2^k%2=1 <;> simp [eq] <;> omega
theorem plane_snoc (ps : List ℕ) (p i : ℕ) :
    planeValue (ps++[p]) i = planeValue ps i + 2^ps.length*(p.testBit i).toNat := by
  induction ps with
  | nil => simp [planeValue]
  | cons a ps ih =>
    simp only [List.cons_append,planeValue,ih,List.length_cons,pow_succ]
    ring
theorem weightPlanes_size (dim width num v : ℕ) : (weightPlanes dim width num v).length=num := by
  simp [weightPlanes]
theorem weightPlanes_bound (dim width num v : ℕ) (hw : 0<width) (hv : v<2^(width*2^dim))
    (p : ℕ) (hp : p∈weightPlanes dim width num v) : p<2^(2^dim) := by
  obtain ⟨k,_,rfl⟩:=List.mem_map.mp hp
  have h:=repack_bound dim width 1 (v>>>k) hw (by decide)
    (lt_of_le_of_lt (Nat.shiftRight_le _ _) hv)
  simpa using h
theorem weightPlanes_read (dim width num v q : ℕ) (hw : 0<width)
    (hn : num≤width) (hq : q<2^dim) (hv : v<2^(width*2^dim)) :
    planeValue (weightPlanes dim width num v) q = wideDigit width v q % 2^num := by
  induction num with
  | zero => simp [weightPlanes,planeValue,Nat.mod_one]
  | succ n ih =>
    have hn' : n<width := by omega
    rw [weightPlanes,List.range_succ,List.map_append,List.map_singleton,plane_snoc]
    change planeValue (weightPlanes dim width n v) q + _ = _
    rw [ih (by omega),List.length_map,List.length_range,Nat.mod_pow_succ]
    have h := repack_bit dim width 1 (v>>>n) q 0 hq (by decide)
      (lt_of_le_of_lt (Nat.shiftRight_le _ _) hv)
    simp only [mul_one,Nat.add_zero,if_pos hw,Nat.testBit_shiftRight] at h
    have d : (wideDigit width v q).testBit n = v.testBit (n+q*width) := by
      simp [wideDigit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hn',Nat.add_comm]
    rw [h,←d,bit_as_digit]
theorem checkedPlaneLimit (dim width bits v q : ℕ) (hw : bits≤width) (hq : q<2^dim)
    (ok : v &&& repeatWord (lowMask bits) width dim=v) :
    wideDigit width v q < 2^bits := by
  have hm : lowMask bits < 2^width := by
    have hp : 0<2^bits := by positivity
    have hle := Nat.pow_le_pow_right (n:=2) (by decide) hw
    simp only [lowMask,Nat.one_shiftLeft]
    omega
  have eq : wideDigit width (v &&& repeatWord (lowMask bits) width dim) q =
      (wideDigit width v q)%2^bits := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [wideDigit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_and]
    by_cases hk : k<width
    · rw [repeatWord_bit _ _ _ _ _ hm hk,if_pos hq]
      simp only [lowMask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hk,decide_true,Bool.true_and]
      exact Bool.and_comm _ _
    · simp [hk]
  rw [ok] at eq
  exact eq.trans_lt (Nat.mod_lt _ (by positivity))
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem compactProduct_bound (m e l width : ℕ) (ps : List ℕ)
    (hm : m < 2^(2^(e+l))) (hp : ∀ p∈ps, p < 2^(2^l))
    (hw : l + ps.length ≤ width) :
    compactProduct m e l width ps < 2^(width*2^e) := by
  by_cases zero : width=0
  · subst width
    have hl : ps.length=0 := by omega
    have emp := List.length_eq_zero_iff.mp hl
    subst ps
    have H : repack e (2^l) 0 0 = 0 := by
      cases e with
      | zero => simp [repack,lowMask]
      | succ e => simp [repack,packDown,packStep,lowMask,repeatWord]
    simp [compactProduct,weightedRows,H]
  have pos : 0<width := by omega
  have H (q : ℕ) (hq : q<2^e) : fromDots (2^l) (dots m e l ps) q < 2^width :=
    lt_of_lt_of_le (dots_lt m e l q hq ps) (Nat.pow_le_pow_right (n:=2) (by decide) hw)
  unfold compactProduct
  split
  next h =>
    have Hs (q : ℕ) (hq : q<2^e) : fromDots (2^l) (dots m e l ps) q < 2^(2^l) :=
      lt_of_lt_of_le (H q hq) (Nat.pow_le_pow_right (n:=2) (by decide) h)
    rw [weightedRows_expand _ _ _ _ hm hp]
    exact repack_bound _ _ _ _ (by positivity) pos (laneList_bound _ _ _ Hs)
  next h =>
    rw [weightedRepack_expand _ _ _ _ _ (by omega) hm hp]
    exact laneList_bound _ _ _ H
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleAllocation
open OMA.ShuffleUpper OMA.ShuffleColumns
inductive Node where
  | leaf (key payload : ℕ)
  | branch (cut : ℕ) (low high : Node)
def Node.get (k : ℕ) : Node → ℕ
  | .leaf key payload => if k=key then payload else 1
  | .branch cut low high => if k<cut then low.get k else high.get k
def getEntry (bits n payload i : ℕ) := 2^n + ((payload >>> (i*bits)) % 2^bits)
def search (atIndex : ℕ→ℕ) (target : ℕ) : ℕ→ℕ→ℕ→Bool
  | 0,_,_ => false
  | fuel+1,lo,hi =>
    if lo<hi then
      let mid:=(lo+hi)/2
      let value:=atIndex mid
      if value=target then true else if value<target then search atIndex target fuel (mid+1) hi
      else search atIndex target fuel lo mid
    else false
def member (n payload target : ℕ) : Bool :=
  let bits:=max 1 n
  let sz:=payload.log2/bits
  search (getEntry bits n payload) target (sz.log2+2) 0 sz
structure State where
  used : ℕ
  first : ℕ
  second : ℕ
deriving DecidableEq
def start : State := ⟨0,1,1⟩
def push (x : ℕ) (b : Bit) := 2*x+b.val
def next (s : State) (b : Bit) (how : ℕ) : State :=
  if how=0 then ⟨s.used+2,push (push s.first b) b,s.second⟩ else
  if how=1 then ⟨s.used+1,push s.first b,push s.second b⟩ else
    ⟨s.used,s.first,push (push s.second b) b⟩
end OMA.ShuffleAllocation
end
section
namespace OMA.ShuffleRaw
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleSparse OMA.ShuffleAllocation
theorem packed_append_one (x:List Bit) (b:Bit) (a:ℕ) :
    packed (x++[b]) a=2*packed x a+b.val := by simp [packed,List.foldl_append]
theorem packed_range (x:List Bit) :
    2^x.length ≤ packed x 1 ∧ packed x 1 < 2^(x.length+1) := by
  induction x using List.reverseRecOn with
  | nil => decide
  | append_singleton x b ih =>
    rw [packed_append_one,List.length_append]
    have hb:=b.isLt
    change 2^(x.length+1) ≤ 2*packed x 1+b.val ∧ 2*packed x 1+b.val < 2^(x.length+1+1)
    rw [pow_succ (2:ℕ) (x.length+1),pow_succ (2:ℕ) x.length]
    omega
def testSegment (f : ℕ → Bool) (start size : ℕ) : Bool :=
  (List.range size).all (fun i => f (start+i))
def RangeCover (f : ℕ → Bool) (start size : ℕ) : Prop :=
  ∀ i, start ≤ i → i < start+size → f i = true
theorem ofSegment {f : ℕ → Bool} {start size : ℕ} (h : testSegment f start size = true) :
    RangeCover f start size := by
  intro i lo hi
  have hh := List.all_eq_true.mp h (i-start) (List.mem_range.mpr (by omega))
  simpa only [show start+(i-start)=i by omega] using hh
theorem joinCover {f : ℕ → Bool} {start left right : ℕ}
    (h : RangeCover f start left) (h' : RangeCover f (start+left) right) :
    RangeCover f start (left+right) := by
  intro i lo hi
  by_cases a : i < start+left
  · exact h i lo a
  · exact h' i (by omega) (by omega)
def sumSpan (start : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => sumSpan start n f + f (start+n)
theorem span_range (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range n, f i = sumSpan 0 n f := by
  induction n with
  | zero => simp [sumSpan]
  | succ n ih => rw [Finset.sum_range_succ,ih,sumSpan,Nat.zero_add]
theorem word_bound (o : ℕ) (f : ℕ → ℕ) :
    ∑ z : Word o, f (packed (List.ofFn z) 0) ≤ sumSpan 0 (2^o) f := by
  let code := fun z : Word o => packed (List.ofFn z) 0
  have inj : Function.Injective code := by
    intro x y he
    have a := packed_marked (List.ofFn x)
    have b := packed_marked (List.ofFn y)
    simp only [List.length_ofFn] at a b
    change packed (List.ofFn x) 0 = packed (List.ofFn y) 0 at he
    exact List.ofFn_injective (packed_injective (a.symm.trans ((congrArg (2^o+·) he).trans b)))
  have sub : (Finset.univ.image code) ⊆ Finset.range (2^o) := by
    intro k hk
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hk
    have a := packed_marked (List.ofFn z)
    have b := (packed_range (List.ofFn z)).2
    simp only [List.length_ofFn,pow_succ] at a b
    apply Finset.mem_range.mpr
    change packed (List.ofFn z) 0 < 2 ^ o
    omega
  rw [← span_range]
  have subSum := Finset.sum_le_sum_of_subset (f:=f) sub
  rw [Finset.sum_image (fun _ _ _ _ h => inj h)] at subSum
  exact subSum
theorem raw_append (x y : List Bit) :
    packed (x++y) 0 = packed x 0 * 2^y.length + packed y 0 := by
  have hm := packed_marked (x++y)
  have hx := packed_marked x
  have h := packed_cut x y
  have hr := Nat.div_add_mod (packed (x++y) 1) (2^y.length)
  rw [h.1,h.2,← hx,← hm,List.length_append,pow_add] at hr
  nlinarith only [hr]
theorem rawBound {n : ℕ} (x : Word n) : packed (List.ofFn x) 0 < 2^n := by
  have a := packed_marked (List.ofFn x)
  have b := (packed_range (List.ofFn x)).2
  simp only [List.length_ofFn,pow_succ] at a b
  omega
end OMA.ShuffleRaw
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleRaw
def clip (n v : ℕ) := v &&& lowMask n
theorem clip_lt (n v : ℕ) : clip n v < 2^n := by
  have hh : v &&& lowMask n ≤ lowMask n := Nat.and_le_right
  have hp : 0<2^n := by positivity
  apply lt_of_le_of_lt hh
  simp only [lowMask,Nat.one_shiftLeft]
  omega
theorem clip_bit (n v i : ℕ) (hi : i<n) : (clip n v).testBit i = v.testBit i := by
  simp [clip,lowMask,Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hi]
def gramLimit (e d ub req wt scale uRaw rowRaw colRaw : ℕ) : Bool :=
  let u:=clip (ub*2^e) uRaw
  let row:=clip (2^(e+d)) rowRaw
  let col:=clip (2^(d+e)) colRaw
  let tw:=e+ub
  let tb:=min req tw
  let t:=compactProduct col d e tw (weightPlanes e ub ub u)
  let gw:=d+tb
  let g:=compactProduct row e d gw (weightPlanes d tw tb t)
  (t &&& repeatWord (lowMask tb) tw d == t) &&
    testSegment (fun i=> decide (0<wideDigit ub u i) &&
      decide (scale^2*wideDigit gw g i ≤ wt^2*wideDigit ub u i)) 0 (2^e)
theorem gramLimit_sound (e d ub req wt scale uRaw rowRaw colRaw : ℕ) (hub : 0<ub)
    (M : Fin (2^d)→Fin (2^e)→ℕ)
    (rowOK : ∀ i j,M i j ≤ ((rowRaw.testBit (j.val*2^d+i.val)).toNat))
    (colOK : ∀ i j,M i j ≤ ((colRaw.testBit (i.val*2^e+j.val)).toNat))
    (ok : gramLimit e d ub req wt scale uRaw rowRaw colRaw=true) : IntegerSchur M wt scale := by
  let u:=clip (ub*2^e) uRaw
  let row:=clip (2^(e+d)) rowRaw
  let col:=clip (2^(d+e)) colRaw
  let tw:=e+ub
  let tb:=min req tw
  let ups:=weightPlanes e ub ub u
  let t:=compactProduct col d e tw ups
  let gw:=d+tb
  let tps:=weightPlanes d tw tb t
  let g:=compactProduct row e d gw tps
  change ((t &&& repeatWord (lowMask tb) tw d == t) &&
    testSegment (fun i=> decide (0<wideDigit ub u i) &&
      decide (scale^2*wideDigit gw g i ≤ wt^2*wideDigit ub u i)) 0 (2^e))=true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨hmask,hf⟩:=ok
  have checks (i : Fin (2^e)) : 0<wideDigit ub u i ∧
      scale^2*wideDigit gw g i ≤ wt^2*wideDigit ub u i := by
    have hh:=ofSegment hf i.val (Nat.zero_le _) (by simpa using i.isLt)
    simpa using hh
  have hup : ∀ p∈ups,p<2^(2^e) := weightPlanes_bound _ _ _ _ hub (clip_lt _ _)
  have hut : e+ups.length≤tw := by simp [tw,ups,weightPlanes_size]
  have htv : t<2^(tw*2^d) := compactProduct_bound _ _ _ _ _ (clip_lt _ _) hup hut
  have htw : 0<tw := by dsimp [tw];omega
  have htp : ∀ p∈tps,p<2^(2^d) := weightPlanes_bound _ _ _ _ htw htv
  have htg : d+tps.length≤gw := by simp [gw,tps,weightPlanes_size]
  have hbt : tb≤tw := Nat.min_le_right _ _
  have ru (q : Fin (2^e)) : planeValue ups q=wideDigit ub u q := by
    rw [weightPlanes_read _ _ _ _ _ hub le_rfl q.isLt (clip_lt _ _),Nat.mod_eq_of_lt]
    exact Nat.mod_lt _ (by positivity)
  have rt (q : Fin (2^d)) : planeValue tps q=wideDigit tw t q := by
    rw [weightPlanes_read _ _ _ _ _ htw hbt q.isLt htv,Nat.mod_eq_of_lt]
    exact checkedPlaneLimit _ _ _ _ _ hbt q.isLt hmask
  apply OMA.ShuffleSparse.integerSchur_of_two_vectors M
    (fun j=>wideDigit ub u j) (fun i=>wideDigit tw t i) wt scale (fun j=>(checks j).1)
  · intro i
    change _ ≤ wideDigit tw (compactProduct col d e tw ups) i
    rw [compactProduct_digit _ _ _ _ _ _ (clip_lt _ _) hup i.isLt hut,
      ←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum
    intro j _
    rw [←ru j]
    have hi : i.val*2^e+j.val<2^(d+e) := by
      rw [pow_add]
      nlinarith [i.isLt,j.isLt,Nat.mul_le_mul_right (2^e) (show i.val+1≤2^d from i.isLt)]
    rw [show col.testBit (i.val*2^e+j.val)=colRaw.testBit (i.val*2^e+j.val) from clip_bit _ _ _ hi]
    have h:=colOK i j
    cases b:colRaw.testBit (i.val*2^e+j.val) <;> simp [b] at h ⊢
    · simp [h]
    · simpa using Nat.mul_le_mul_right (planeValue ups j) h
  · intro j
    apply Nat.le_trans _ (checks j).2
    apply Nat.mul_le_mul_left
    change _ ≤ wideDigit gw (compactProduct row e d gw tps) j
    rw [compactProduct_digit _ _ _ _ _ _ (clip_lt _ _) htp j.isLt htg,
      ←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum
    intro i _
    rw [←rt i]
    have hi : j.val*2^d+i.val<2^(e+d) := by
      rw [pow_add]
      nlinarith [i.isLt,j.isLt,Nat.mul_le_mul_right (2^d) (show j.val+1≤2^e from j.isLt)]
    rw [show row.testBit (j.val*2^d+i.val)=rowRaw.testBit (j.val*2^d+i.val) from clip_bit _ _ _ hi]
    have h:=rowOK i j
    cases b:rowRaw.testBit (j.val*2^d+i.val) <;> simp [b] at h ⊢
    · simp [h]
    · simpa using Nat.mul_le_mul_right (planeValue tps i) h
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns
def twinCell (b : Bit) (p e q f k r : ℕ) (a c d : ℕ) : ℕ :=
  ((if 2≤k && hit p e (k-2) b && hit p e (k-1) b then
       a <<< ((3*b.val*2^(k-2)%2^e)*2^f) else 0) |||
   (if 1≤k && 1≤r && hit p e (k-1) b && hit q f (r-1) b then
       c <<< ((b.val*2^(k-1)%2^e)*2^f+(b.val*2^(r-1)%2^f)) else 0)) |||
   (if 2≤r && hit q f (r-2) b && hit q f (r-1) b then d <<< (3*b.val*2^(r-2)%2^f) else 0)
def twinTable : List Bit → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Array ℕ
  | [],J,_,_,_,_,_ => Array.ofFn (fun (i : Fin (J+1)) => if i.val=0 then 1 else 0)
  | b::bs,J,L,e,p,f,q =>
    let prev:=twinTable bs J L e p f q
    Array.ofFn (fun (i : Fin (J+1)) =>
      let k:=i.val
      let t:=2*bs.length+2
      let r:=t-k
      if t<k || L<r then 0 else
        twinCell b p e q f k r (prev.getD (k-2) 0) (prev.getD (k-1) 0) (prev.getD k 0))
def twin (bs : List Bit) (j l e p f q : ℕ) : ℕ := (twinTable bs j l e p f q).getD j 0
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def gammaHead (x : ℕ) : ℕ × ℕ :=
  let k := (x ^^^ (x-1)).log2
  (2^k + ((x >>> (k+1)) % 2^k), x >>> (2*k+1))
def weightIncrements (width : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | fuel+1,x =>
    if x ≤ 1 then 0 else
      let (gap,left) := gammaHead x
      let (v,tail) := gammaHead left
      (v + (weightIncrements width fuel tail <<< width)) <<< (width*(gap-1))
def weightPayload : ℕ → ℕ → ℕ × ℕ
  | 4,22 => (1,0x64)
  | 5,20 => (1,0x64)
  | 6,18 => (1,0x64)
  | 6,19 => (2,0x1924)
  | 6,20 => (3,0x1d3444)
  | 7,16 => (1,0x64)
  | 7,17 => (1,0x64)
  | 7,18 => (5,0x1eeee44)
  | 8,14 => (1,0x64)
  | 8,15 => (1,0x144)
  | 8,16 => (5,0x1eeee44)
  | 8,17 => (8,0x6aa444ad1124)
  | 8,18 => (9,0x1d34d34d3234d24)
  | 9,12 => (2,0x1a65)
  | 9,14 => (3,0x1d3444)
  | 9,16 => (10,0x1d153492b45234d24)
  | 10,10 => (2,0x1a65)
  | 10,12 => (4,0x7bb444)
  | 10,14 => (6,0x745232323224)
  | 11,8 => (2,0x1d1a9)
  | 11,10 => (4,0x7bb444)
  | 11,12 => (12,0x7454d4d16e54d216e5444)
  | 12,8 => (6,0x69b6a659465)
  | 12,10 => (12,0x1d3454d3bb45216e5444)
  | 13,8 => (19,0x1d966659c6e6539b626e31953a989a996104)
  | _,_ => (0,1)
def rowWeights (j g w : ℕ) : ℕ :=
  let e := 2*j+g-28
  let (n,v) := weightPayload j g
  repeatWord 1 w e + weightIncrements w n v
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def multiProduct (e d width : ℕ) (ps : List ℕ) : List ℕ → ℕ
  | [] => 0
  | m::rest =>
    (if m=0 then 0 else compactProduct m e d width ps) +
      2*multiProduct e d width ps rest
def runningBits : List OMA.ShuffleUpper.Bit := [0,1,0,1,0,1,0,1,0,1,0,1,0,1]
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem pack_down_read (dim new old v q i : ℕ) (hn : new < old)
    (hq : q<2^dim) (hi : i<new) :
    (repack dim old new v).testBit (q*new+i) = v.testBit (q*old+i) := by
  by_cases hd : dim=0
  · subst dim
    have hq0 : q=0 := by simpa using hq
    simp [repack,ne_of_lt hn,hn,hq0,lowMask,Nat.one_shiftLeft,Nat.testBit_and,
      Nat.testBit_two_pow_sub_one,hi]
  · have h := packDown_bit dim old new v dim hn.le le_rfl 0 q i (by simp) hq hi
    simpa [repack,ne_of_lt hn,hn,hd] using h
theorem project_bit_any (N k v i q : ℕ) (b : Bool)
    (hi : i<2^k) (hq : q<2^(N-(k+1))) :
    (projectBit N k b v).testBit (q*2^k+i) =
      v.testBit (q*(2*2^k)+b.toNat*2^k+i) := by
  have hp : 2^k<2*2^k := by
    have hp : 0<2^k := by positivity
    omega
  cases b with
  | false =>
    simpa [projectBit] using pack_down_read _ _ _ v q i hp hq hi
  | true =>
    simpa [projectBit,Nat.testBit_shiftRight,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      using pack_down_read _ _ _ (v >>> 2^k) q i hp hq hi
theorem join_bound (a b A B : ℕ) (ha : a<A) (hb : b<B) : a*B+b<A*B := by
  calc a*B+b < a*B+B := by omega
       _ = (a+1)*B := by ring
       _ ≤ A*B := Nat.mul_le_mul_right _ ha
def traceAddress (n o q z : ℕ) := (z*2^n+q)*2^o+z
theorem double_project (n o q z v : ℕ) (b : Bool) (hq : q<2^n) (hz : z<2^o) :
    (projectBit (n+2*(o+1)-1) o b (projectBit (n+2*(o+1)) (n+2*(o+1)-1) b v)).testBit
      (traceAddress n o q z) = v.testBit (traceAddress n (o+1) q (z+b.toNat*2^o)) := by
  let N:=n+2*(o+1)
  let a:=z*2^n+q
  have ha : a<2^(o+n) := by rw [pow_add];exact join_bound _ _ _ _ hz hq
  have hh : a < 2^(N-1-(o+1)) := by
    rwa [show N-1-(o+1)=o+n by dsimp [N];omega]
  have hb : b.toNat*2^o+z<2*2^o := by
    cases b <;> simp_all <;> omega
  have idx : a*(2*2^o)+b.toNat*2^o+z < 2^(N-1) := by
    have h := join_bound a (b.toNat*2^o+z) (2^(o+n)) (2*2^o) ha hb
    have e : 2^(o+n)*(2*2^o) = 2^(N-1) := by
      rw [←Nat.pow_succ',←pow_add]
      congr 1;dsimp [N];omega
    simpa only [e,Nat.add_assoc] using h
  have t := project_bit_any (N-1) o (projectBit N (N-1) b v) z a b hz hh
  have h := project_bit_any N (N-1) v (a*(2*2^o)+b.toNat*2^o+z) 0 b idx (by positivity)
  simp only [Nat.zero_mul,Nat.zero_add] at h
  change _ = _ at t
  change (projectBit (N-1) o b (projectBit N (N-1) b v)).testBit (a*2^o+z) = _
  rw [t,h]
  congr 1
  have ex : N-1 = n+o+o+1 := by dsimp [N];omega
  simp only [traceAddress,ex,pow_add,pow_one,a]
  ring
theorem plane_map_read (ps : List ℕ) (f : ℕ→ℕ) (i j : ℕ)
    (h : ∀ p,(f p).testBit i = p.testBit j) :
    planeValue (ps.map f) i = planeValue ps j := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,planeValue,ih,h]
theorem trace_value (e d o q : ℕ) (ps : List ℕ) (hq : q<2^(e+d)) :
    planeValue (traceOuter e d o ps) q =
      ∑ z ∈ Finset.range (2^o), planeValue ps (traceAddress (e+d) o q z) := by
  induction o generalizing ps with
  | zero => simp [traceOuter,traceAddress]
  | succ o ih =>
    let N := e+d+2*(o+1)
    let side := fun b v => projectBit (N-1) o b (projectBit N (N-1) b v)
    change planeValue (traceOuter e d o (addLayers (ps.map (side false)) (ps.map (side true)) 0)) q = _
    rw [ih]
    have add (i : ℕ) := addLayers_value (ps.map (side false)) (ps.map (side true)) 0 i (by simp)
    simp_rw [add]
    simp only [Nat.zero_testBit,Bool.toNat_false,Nat.add_zero]
    conv_rhs => rw [show 2^(o+1)=2^o+2^o by rw [pow_succ];omega,Finset.sum_range_add]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    have h := Finset.mem_range.mp hz
    have left := plane_map_read ps (side false) _ _ (fun v => double_project (e+d) o q z v false hq h)
    have right := plane_map_read ps (side true) _ _ (fun v => double_project (e+d) o q z v true hq h)
    rw [left,right]
    simp [Nat.add_comm]
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleBitDP
open OMA.ShuffleColumns OMA.ShuffleUpper OMA.ShuffleSparse
def cell (b : Bit) (last cap : ℕ) (y : List Bit) (a c d : ℕ) : ℕ :=
  if last+2 < y.length || cap < last+2-y.length then 0 else
    ((a <<< (3*b.val*2^(last-y.length))) |||
      (if y.head? = some b then c <<< (b.val*2^(last-y.tail.length)) else 0)) |||
      (if y.take 2 = [b,b] then d else 0)
def table : List Bit → (y : List Bit) → ℕ → Array ℕ
  | [],y,_ => Array.ofFn (fun (i : Fin (y.length+1)) => if i.val=y.length then 1 else 0)
  | b::bs,y,cap =>
    let prev := table bs y cap
    Array.ofFn (fun (i : Fin (y.length+1)) =>
      cell b (2*bs.length) cap (y.drop i.val) (prev.getD i.val 0)
        (prev.getD (i.val+1) 0) (prev.getD (i.val+2) 0))
def bits (bs y : List Bit) : ℕ := (table bs y (2*bs.length-y.length)).getD 0 0
end OMA.ShuffleBitDP
end
section
namespace OMA.ShuffleBitDP
open OMA.ShuffleColumns OMA.ShuffleUpper
theorem mergeSize {x y w : List Bit} (h : Merge x y w) :
    x.length+y.length=w.length := by
  induction h with
  | nil => rfl
  | left _ _ ih => simp only [List.length_cons]; omega
  | right _ _ ih => simp only [List.length_cons]; omega
private theorem packed_linear (x : List Bit) (a : ℕ) :
    packed x a = a*2^x.length + packed x 0 := by
  induction x generalizing a with
  | nil => simp [packed]
  | cons b x ih =>
    change packed x (2*a+b.val) = a*2^(x.length+1) + packed x (2*0+b.val)
    rw [ih (2*a+b.val),ih (2*0+b.val),pow_succ]
    ring
theorem raw_cons (b : Bit) (x : List Bit) :
    packed (b::x) 0 = b.val*2^x.length+packed x 0 := by
  change packed x (2*0+b.val)=_
  rw [Nat.mul_zero,Nat.zero_add,packed_linear]
theorem rawBound (x : List Bit) : packed x 0 < 2^x.length := by
  induction x with
  | nil => decide
  | cons b x ih =>
    rw [raw_cons,List.length_cons,pow_succ]
    have hb := b.isLt
    have hc : b.val=0 ∨ b.val=1 := by omega
    rcases hc with h|h <;> simp [h] <;> omega
theorem raw_twice (b : Bit) (x : List Bit) :
    packed (b::b::x) 0 = 3*b.val*2^x.length+packed x 0 := by
  rw [raw_cons,raw_cons,List.length_cons,pow_succ]
  ring
end OMA.ShuffleBitDP
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleBitDP
def index (L : ℕ) (x y : List Bit) := packed x 0 * 2^L + packed y 0
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleBitDP
def Fits (p e : ℕ) : List Bit → Prop
  | [] => True
  | b::x => hit p e x.length b=true ∧ Fits p e x
theorem fits_of_word (x : List Bit) (e full : ℕ) (h : full%2^x.length=packed x 0) :
    Fits (full/2^e) e x := by
  induction x with
  | nil => trivial
  | cons b x ih =>
    rw [List.length_cons,raw_cons] at h
    have tail : full%2^x.length=packed x 0 := by
      have hh := congrArg (fun z => z%2^x.length) h
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega)), Nat.mul_add_mod',Nat.mod_eq_of_lt (rawBound x)] at hh
      exact hh
    refine ⟨?_,ih tail⟩
    by_cases small : x.length<e
    · simp [hit,small]
    have d : e+(x.length-e)=x.length := by omega
    have hh := congrArg (fun z => z/2^x.length) h
    rw [pow_succ, Nat.mod_mul_right_div_self, Nat.mul_comm b.val, Nat.mul_add_div (by positivity),Nat.div_eq_of_lt (rawBound x),Nat.add_zero] at hh
    simp [hit,small,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add,d,hh]
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleBitDP
private theorem tileMod (a k r e : ℕ) (hr : r<2^k) :
    (a*2^k+r)%2^e=(a*2^k)%2^e+r%2^e := by
  by_cases leq : e≤k
  · have dv : 2^e∣a*2^k := dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ leq) _
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,Nat.zero_add,Nat.mod_mod]
  · have hk : k≤e := by omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
    have p : 0<2^s := by positivity
    have lr : r<2^s*2^k := by calc
      r < 2 ^ k := hr
      _ ≤ 2 ^ s * 2 ^ k := Nat.le_mul_of_pos_left _ p
    have hm := Nat.mod_lt a p
    have ub : (a%2^s)*2^k+r<2^s*2^k := by
      have h := Nat.mul_le_mul_right (2^k) (show a%2^s+1≤2^s by omega)
      rw [Nat.add_mul,one_mul] at h
      omega
    rw [pow_add,Nat.mul_comm (2^k) (2^s),Nat.add_mod,Nat.mul_mod_mul_right,Nat.mod_eq_of_lt lr,Nat.mod_eq_of_lt ub]
private theorem tileGet {n i : ℕ} (f : Fin n → ℕ) (hi : i<n) :
    (Array.ofFn f).getD i 0 = f ⟨i,hi⟩ := by simp [Array.getD,Array.size_ofFn,hi]
private theorem tileShift {mask pos : ℕ} (d : ℕ) (h : mask.testBit pos=true) :
    (mask <<< d).testBit (d+pos)=true := by simp [Nat.testBit_shiftLeft,h]
def tileIndex (e f : ℕ) (x y : List Bit) := (packed x 0%2^e)*2^f+(packed y 0%2^f)
theorem twinTable_covers (bs : List Bit) (J L e p f q : ℕ) {x y : List Bit}
    (hm : Merge x y (ambient bs)) (hx : x.length≤J) (hy : y.length≤L) (hf : Fits p e x) (hg : Fits q f y) :
    ((twinTable bs J L e p f q).getD x.length 0).testBit (tileIndex e f x y)=true := by
  induction bs generalizing x y with
  | nil =>
    cases hm
    rw [twinTable,tileGet _ (by simp)]
    simp [tileIndex,packed]
  | cons b bs ih =>
    have len := mergeSize hm
    simp only [ambient_length,List.length_cons] at len
    have rr : 2*bs.length+2-x.length=y.length := by omega
    have hk : ¬2*bs.length+2<x.length := by omega
    have hl : ¬L<y.length := by omega
    rw [twinTable,tileGet _ (by omega)]
    simp only [rr,hk,hl,decide_false,Bool.false_or,Bool.false_eq_true,if_false,twinCell,Nat.testBit_or]
    rcases merge_pair.mp hm with ⟨u,hu,rfl⟩ | ⟨v,rfl,(⟨u,hu,rfl⟩ | ⟨z,rfl,hz⟩)⟩
    · have huc : u.length≤J := by simp only [List.length_cons] at hx;omega
      have hf0 := hf.2.1
      have hf1 := hf.1
      have hh := tileShift ((3*b.val*2^u.length%2^e)*2^f) (ih hu huc hy hf.2.2 hg)
      have eq : tileIndex e f (b::b::u) y= (3*b.val*2^u.length%2^e)*2^f+tileIndex e f u y := by
        simp only [tileIndex,raw_twice,tileMod _ _ _ _ (rawBound u)];ring
      simp only [List.length_cons,show 2≤u.length+1+1 by omega,if_true,
        show u.length+1+1-2=u.length by omega,show u.length+1+1-1=u.length+1 by omega,hf0,show hit p e (u.length+1) b=true from hf1,decide_true,Bool.true_and,Bool.and_true,if_true,eq,hh,Bool.true_or]
    · have huc : u.length≤J := by simp only [List.length_cons] at hx;omega
      have hvc : v.length≤L := by simp only [List.length_cons] at hy;omega
      have hf0 := hf.1
      have hg0 := hg.1
      have hh := tileShift ((b.val*2^u.length%2^e)*2^f+(b.val*2^v.length%2^f)) (ih hu huc hvc hf.2 hg.2)
      have eq : tileIndex e f (b::u) (b::v)= (b.val*2^u.length%2^e)*2^f+(b.val*2^v.length%2^f)+tileIndex e f u v := by
        simp only [tileIndex,raw_cons,tileMod _ _ _ _ (rawBound u),tileMod _ _ _ _ (rawBound v)];ring
      simp only [List.length_cons,show 1≤u.length+1 by omega,show 1≤v.length+1 by omega,
        true_and,if_true,Nat.add_sub_cancel,hf0,hg0,decide_true,Bool.true_and,Bool.and_true,if_true,eq,hh,Bool.or_true,Bool.true_or]
    · have hzc : z.length≤L := by simp only [List.length_cons] at hy;omega
      have hg0 := hg.2.1
      have hg1 := hg.1
      have hh := tileShift (3*b.val*2^z.length%2^f) (ih hz hx hzc hf hg.2.2)
      have eq : tileIndex e f x (b::b::z)=3*b.val*2^z.length%2^f+tileIndex e f x z := by
        simp only [tileIndex,raw_twice,tileMod _ _ _ _ (rawBound z)];ring
      simp only [List.length_cons,show 2≤z.length+1+1 by omega,if_true,
        show z.length+1+1-2=z.length by omega,show z.length+1+1-1=z.length+1 by omega,hg0,show hit q f (z.length+1) b=true from hg1,decide_true,Bool.and_true,if_true,eq,hh,Bool.or_true]
theorem twin_covers (bs : List Bit) (e f : ℕ) {x y : List Bit} (h : Merge x y (ambient bs)) :
    (twin bs x.length y.length e (packed x 0/2^e) f (packed y 0/2^f)).testBit (tileIndex e f x y)=true :=
  twinTable_covers bs x.length y.length e _ f _ h le_rfl le_rfl
    (fits_of_word x e _ (Nat.mod_eq_of_lt (rawBound x)))
    (fits_of_word y f _ (Nat.mod_eq_of_lt (rawBound y)))
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleRaw
def tracedTile (bs : List Bit) (e d o D p : ℕ) :=
  traceOuter e D o [twin bs (o+e) (d+o) (o+e) 0 (D+o) p]
theorem split_pack (q z D o : ℕ) (hz : z<2^o) :
    (q*2^o+z)/2^(D+o)=q/2^D ∧
    (q*2^o+z)%2^(D+o)=q%2^D*2^o+z := by
  let base:=2^(D+o)
  let rest:=q%2^D*2^o+z
  have hr : rest < base := by
    dsimp [rest,base]
    rw [pow_add]
    exact join_bound _ _ _ _ (Nat.mod_lt _ (by positivity)) hz
  have he : q*2^o+z = q/2^D*base+rest := by
    dsimp [base,rest]
    conv_lhs => lhs;lhs;rw [←Nat.mod_add_div q (2^D)]
    rw [pow_add]
    ring
  change _ / base = _ ∧ _ % base = rest
  rw [he,Nat.mul_comm (q/2^D) base,Nat.mul_add_div (by dsimp [base];positivity),Nat.div_eq_of_lt hr,
    Nat.add_zero,Nat.mul_comm base (q/2^D),Nat.mul_add_mod',Nat.mod_eq_of_lt hr]
  trivial
theorem near_tile_entry (bs : List Bit) (e d o D : ℕ) (r : Word e) (q : Word d) :
    nearNat (ambient bs) o (List.ofFn r) (List.ofFn q) ≤
      planeValue (tracedTile bs e d o D (packed (List.ofFn q) 0 / 2^D))
        (packed (List.ofFn r) 0*2^D+packed (List.ofFn q) 0%2^D) := by
  let R:=packed (List.ofFn r) 0
  let Q:=packed (List.ofFn q) 0
  let original:=twin bs (o+e) (d+o) (o+e) 0 (D+o) (Q/2^D)
  have hr : R<2^e := OMA.ShuffleRaw.rawBound r
  have hidx : R*2^D+Q%2^D < 2^(e+D) := by
    rw [pow_add]
    exact join_bound _ _ _ _ hr (Nat.mod_lt _ (by positivity))
  let weight := fun Z => planeValue [original] (traceAddress (e+D) o (R*2^D+Q%2^D) Z)
  have cmp (z : Word o) : natPair (ambient bs) (List.ofFn z++List.ofFn r)
      (List.ofFn q++List.ofFn z) ≤ weight (packed (List.ofFn z) 0) := by
    let Z:=packed (List.ofFn z) 0
    have hz : Z<2^o := OMA.ShuffleRaw.rawBound z
    have hx : Z*2^e+R <2^(o+e) := by rw [pow_add];exact join_bound _ _ _ _ hz hr
    by_cases hm : (List.ofFn z++List.ofFn r,List.ofFn q++List.ofFn z)∈biparts (ambient bs)
    · have h := twin_covers bs (o+e) (D+o) (mem_biparts.mp hm)
      simp only [List.length_append,List.length_ofFn,tileIndex,raw_append] at h
      change (twin bs (o+e) (d+o) (o+e) ((Z*2^e+R)/2^(o+e)) (D+o)
        ((Q*2^o+Z)/2^(D+o))).testBit
          (((Z*2^e+R)%2^(o+e))*2^(D+o)+(Q*2^o+Z)%2^(D+o))=true at h
      obtain ⟨hd,hmod⟩:=split_pack Q Z D o hz
      rw [Nat.div_eq_of_lt hx,hd,Nat.mod_eq_of_lt hx,hmod] at h
      have ex : traceAddress (e+D) o (R*2^D+Q%2^D) Z =
          (Z*2^e+R)*2^(D+o)+(Q%2^D*2^o+Z) := by simp only [traceAddress,pow_add];ring
      change original.testBit _=true at h
      change natPair _ _ _ ≤ weight Z
      simp only [natPair,hm,if_true,weight,planeValue,ex,h]
      decide
    · simp [natPair,hm]
  change _ ≤ planeValue (traceOuter e D o [original]) (R*2^D+Q%2^D)
  rw [trace_value _ _ _ _ _ hidx]
  apply le_trans (Finset.sum_le_sum (fun z _ => cmp z))
  simpa only [←span_range] using word_bound o weight
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleRaw
def traceInner (d e : ℕ) : ℕ → List ℕ → List ℕ
  | 0,ps => ps
  | o+1,ps =>
    let N := d+e+2*(o+1)
    let side := fun b v => projectBit (N-1) (e+o) b (projectBit N (e+2*o+1) b v)
    traceInner d e o (addLayers (ps.map (side false)) (ps.map (side true)) 0)
def innerAddress (e o q r z : ℕ) := ((q*2^o+z)*2^o+z)*2^e+r
theorem inner_double (d e o q r z v : ℕ) (b : Bool)
    (hq : q<2^d) (hr : r<2^e) (hz : z<2^o) :
    (projectBit (d+e+2*(o+1)-1) (e+o) b (projectBit (d+e+2*(o+1)) (e+2*o+1) b v)).testBit
      (innerAddress e o q r z) = v.testBit (innerAddress e (o+1) q r (z+b.toNat*2^o)) := by
  let N := d+e+2*(o+1)
  let rest:=z*2^e+r
  let upper:=q*2^o+z
  let middle:=z*(2*2^(e+o))+b.toNat*2^(e+o)+rest
  have restSmall : rest<2^(e+o) := by
    rw [add_comm e o,pow_add]
    exact join_bound _ _ _ _ hz hr
  have upperSmall : upper<2^(N-1-(e+o+1)) := by
    rw [show N-1-(e+o+1)=d+o by dsimp [N];omega,pow_add]
    exact join_bound _ _ _ _ hq hz
  have bSmall : b.toNat<2 := by cases b <;> decide
  have hmid := join_bound _ _ _ _ bSmall restSmall
  have hmain := join_bound _ _ _ _ hz hmid
  have midSmall : middle<2^(e+2*o+1) := by
    have eq : 2^o*(2*2^(e+o))=2^(e+2*o+1) := by
      rw [←Nat.pow_succ',←pow_add]
      congr 1;omega
    simpa only [middle,eq,add_assoc] using hmain
  have t := project_bit_any (N-1) (e+o) (projectBit N (e+2*o+1) b v) rest upper b restSmall upperSmall
  have h := project_bit_any N (e+2*o+1) v middle q b midSmall
    (by simpa only [show N-(e+2*o+1+1)=d by dsimp [N];omega] using hq)
  have ex₀ : innerAddress e o q r z=upper*2^(e+o)+rest := by
    simp only [innerAddress,upper,rest,pow_add];ring
  have ex₁ : upper*(2*2^(e+o))+b.toNat*2^(e+o)+rest=q*2^(e+2*o+1)+middle := by
    simp only [upper,middle,show 2*o=o+o by omega,pow_add,pow_one];ring
  rw [ex₀,t,ex₁,h]
  congr 1
  simp only [innerAddress,middle,rest,show 2*o=o+o by omega,pow_add,pow_one]
  ring
theorem trace_inner_value (d e o q r : ℕ) (ps : List ℕ) (hq : q<2^d) (hr : r<2^e) :
    planeValue (traceInner d e o ps) (q*2^e+r) =
      ∑ z ∈ Finset.range (2^o), planeValue ps (innerAddress e o q r z) := by
  induction o generalizing ps with
  | zero => simp [traceInner,innerAddress]
  | succ o ih =>
    let N:=d+e+2*(o+1)
    let side:=fun b v => projectBit (N-1) (e+o) b (projectBit N (e+2*o+1) b v)
    change planeValue (traceInner d e o (addLayers (ps.map (side false)) (ps.map (side true)) 0)) _=_
    rw [ih]
    have add (i : ℕ) := addLayers_value (ps.map (side false)) (ps.map (side true)) 0 i (by simp)
    simp_rw [add]
    simp only [Nat.zero_testBit,Bool.toNat_false,Nat.add_zero]
    conv_rhs => rw [show 2^(o+1)=2^o+2^o by rw [pow_succ];omega,Finset.sum_range_add]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    have h := Finset.mem_range.mp hz
    have left := plane_map_read ps (side false) _ _ (fun v => inner_double d e o q r z v false hq hr h)
    have right := plane_map_read ps (side true) _ _ (fun v => inner_double d e o q r z v true hq hr h)
    rw [left,right]
    simp [Nat.add_comm]
def innerTile (bs : List Bit) (e d o D p : ℕ) :=
  traceInner D e o [twin bs (d+o) (o+e) (D+o) p (o+e) 0]
theorem near_tile_inner (bs : List Bit) (e d o D : ℕ) (r : Word e) (q : Word d) :
    nearNat (ambient bs) o (List.ofFn r) (List.ofFn q) ≤
      planeValue (innerTile bs e d o D (packed (List.ofFn q) 0 / 2^D))
        ((packed (List.ofFn q) 0%2^D)*2^e+packed (List.ofFn r) 0) := by
  let R:=packed (List.ofFn r) 0
  let Q:=packed (List.ofFn q) 0
  let original:=twin bs (d+o) (o+e) (D+o) (Q/2^D) (o+e) 0
  have hr : R<2^e := OMA.ShuffleRaw.rawBound r
  let weight := fun Z => planeValue [original] (innerAddress e o (Q%2^D) R Z)
  have cmp (z : Word o) : natPair (ambient bs) (List.ofFn z++List.ofFn r)
      (List.ofFn q++List.ofFn z) ≤ weight (packed (List.ofFn z) 0) := by
    let Z:=packed (List.ofFn z) 0
    have hz : Z<2^o := OMA.ShuffleRaw.rawBound z
    have hx : Z*2^e+R <2^(o+e) := by rw [pow_add];exact join_bound _ _ _ _ hz hr
    by_cases hm : (List.ofFn z++List.ofFn r,List.ofFn q++List.ofFn z)∈biparts (ambient bs)
    · have h := twin_covers bs (D+o) (o+e) (mem_biparts.mp hm).swap
      simp only [List.length_append,List.length_ofFn,tileIndex,raw_append] at h
      change (twin bs (d+o) (o+e) (D+o) ((Q*2^o+Z)/2^(D+o)) (o+e) ((Z*2^e+R)/2^(o+e))).testBit
        (((Q*2^o+Z)%2^(D+o))*2^(o+e)+(Z*2^e+R)%2^(o+e))=true at h
      obtain ⟨hd,hmod⟩:=split_pack Q Z D o hz
      rw [Nat.div_eq_of_lt hx,hd,Nat.mod_eq_of_lt hx,hmod] at h
      have ex : innerAddress e o (Q%2^D) R Z = (Q%2^D*2^o+Z)*2^(o+e)+(Z*2^e+R) := by
        simp only [innerAddress,pow_add];ring
      change original.testBit _=true at h
      change natPair _ _ _ ≤ weight Z
      simp only [natPair,hm,if_true,weight,planeValue,ex,h]
      decide
    · simp [natPair,hm]
  change _ ≤ planeValue (traceInner D e o [original]) _
  rw [trace_inner_value _ _ _ _ _ _ (Nat.mod_lt _ (by positivity)) hr]
  apply le_trans (Finset.sum_le_sum (fun z _ => cmp z))
  simpa only [←span_range] using word_bound o weight
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper
def nchoose (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial*(n-k).factorial) else 0
def logCap (n : ℕ) := if n ≤ 1 then 0 else (n-1).log2+1
def classStep (b : Bit) (n s h : ℕ) : ℕ :=
  if b.val=0 || h=0 then 0 else
    nchoose (n-1) s + (if h=2 then nchoose (n-2) (s-1) else 0)
def canDrop (b : Bit) (n s h : ℕ) : Bool :=
  if b.val=1 then decide (h ≤ s) else decide (h ≤ n-s)
def classRead (old : Array ℕ) (b : Bit) (K n s m t stride h : ℕ) (transpose : Bool) : ℕ :=
  if canDrop b n s h && canDrop b m t (2-h) then
    let atPos := (n-h)*(K+1)+(s-h*b.val)
    let x := classStep b n s h
    let y := classStep b m t (2-h)
    old.getD atPos 0 <<< (if transpose then y*stride+x else x*stride+y)
  else 0
def classTable : List Bit → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Array ℕ
  | [],J,K,_,_,_,_ => Array.ofFn (fun (i : Fin ((J+1)*(K+1))) => if i.val=0 then 1 else 0)
  | b::bs,J,K,L,H,stride,tr =>
    let prev:=classTable bs J K L H stride tr
    let letters:=2*(bs.length+1)
    let ones:=2*((b::bs).count 1)
    Array.ofFn (fun (idx : Fin ((J+1)*(K+1))) =>
      let n:=idx.val/(K+1)
      let s:=idx.val%(K+1)
      let m:=letters-n
      let t:=ones-s
      if letters<n || s>n || s>ones || t>m || n-s>J-K || t>H || m-t>L-H then 0 else
      classRead prev b K n s m t stride 0 tr ||| classRead prev b K n s m t stride 1 tr |||
        classRead prev b K n s m t stride 2 tr)
def orientedClass (bs : List Bit) (J K L H : ℕ) (tr : Bool) :=
  let stride := 2^logCap (if tr then nchoose J K else nchoose L H)
  (classTable bs J K L H stride tr).getD (J*(K+1)+K) 0
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper
theorem nchoose_eq (n k : ℕ) : nchoose n k=n.choose k := by
  by_cases h : k ≤ n
  · simp [nchoose,h,Nat.choose_eq_factorial_div_factorial h]
  · simp [nchoose,h,Nat.choose_eq_zero_of_lt (by omega : n<k)]
def rankWord : List Bit → ℕ
  | [] => 0
  | b::xs => rankWord xs+b.val*nchoose xs.length (xs.count 1+1)
theorem one_cons (b : Bit) (xs : List Bit) :
    (b::xs).count 1=xs.count 1+b.val := by
  fin_cases b <;> simp [List.count_cons]
theorem rankWord_lt (xs : List Bit) : rankWord xs<xs.length.choose (xs.count 1) := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [rankWord,List.length_cons,one_cons,nchoose_eq]
    fin_cases b
    · simpa using ih.trans_le (Nat.choose_le_choose (xs.count 1) (Nat.le_succ xs.length))
    · simp only [Fin.isValue,Fin.val_one,one_mul,Nat.choose_succ_succ']
      omega
theorem rank_inj {x y : List Bit} (len : x.length=y.length) (ones : x.count 1=y.count 1)
    (eq : rankWord x=rankWord y) : x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a xs ih =>
    cases y with
    | nil => simp at len
    | cons b ys =>
      have hl : xs.length=ys.length := by simpa using len
      rw [one_cons,one_cons] at ones
      rw [rankWord,rankWord,nchoose_eq,nchoose_eq] at eq
      have hx:=rankWord_lt xs
      have hy:=rankWord_lt ys
      fin_cases a <;> fin_cases b
      · exact congrArg (List.cons 0) (ih hl (by simpa using ones) (by simpa using eq))
      · simp only [Fin.isValue,Fin.val_zero,Fin.val_one,zero_mul,one_mul,Nat.add_zero] at ones eq
        rw [hl,ones] at hx
        omega
      · simp only [Fin.isValue,Fin.val_zero,Fin.val_one,zero_mul,one_mul,Nat.add_zero] at ones eq
        rw [←hl,←ones] at hy
        omega
      · have ho : xs.count 1=ys.count 1 := by simpa using ones
        exact congrArg (List.cons 1) (ih hl ho (by simpa [hl,ho] using eq))
theorem classStep_one (b : Bit) (xs : List Bit) :
    rankWord (b::xs)=classStep b (xs.length+1) (xs.count 1+b.val) 1+rankWord xs := by
  fin_cases b <;> simp [rankWord,classStep,Nat.add_comm]
theorem classStep_two (b : Bit) (xs : List Bit) :
    rankWord (b::b::xs)=classStep b (xs.length+2) (xs.count 1+2*b.val) 2+rankWord xs := by
  fin_cases b <;> simp [rankWord,classStep,one_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> congr 1 <;> omega
theorem ambient_count (bs : List Bit) : (OMA.ShuffleColumns.ambient bs).count 1=2*bs.count 1 := by
  induction bs with
  | nil => rfl
  | cons t ts hi =>
    simp only [OMA.ShuffleColumns.ambient,one_cons,hi]
    omega
theorem merge_ones {x y w : List Bit} (h : Merge x y w) :
    x.count 1+y.count 1=w.count 1 := by
  induction h with
  | nil => rfl
  | left b m ih => simp only [one_cons]; omega
  | right b m ih => simp only [one_cons]; omega
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleBitDP
def Room (J K : ℕ) (xs : List Bit) : Prop :=
  xs.length≤J ∧ xs.count 1≤K ∧ xs.length-xs.count 1≤J-K
theorem room_tail {J K : ℕ} {b : Bit} {xs : List Bit} (h : Room J K (b::xs)) : Room J K xs := by
  have hc:=List.count_le_length (a:=(1:Bit)) (l:=xs)
  simp only [Room,List.length_cons,one_cons] at h ⊢
  fin_cases b <;> simp at h <;> omega
def orientedIndex (tr : Bool) (stride : ℕ) (x y : List Bit) :=
  if tr then rankWord y*stride+rankWord x else rankWord x*stride+rankWord y
theorem replicated_count (b : Bit) (h : ℕ) (xs : List Bit) :
    (List.replicate h b++xs).count 1=xs.count 1+h*b.val := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.replicate_succ,List.cons_append,one_cons,ih]
    ring
theorem replicated_rank (b : Bit) (h : ℕ) (xs : List Bit) (hh : h≤2) :
    rankWord (List.replicate h b++xs)=
      classStep b (xs.length+h) (xs.count 1+h*b.val) h+rankWord xs := by
  interval_cases h
  · simp [classStep]
  · simpa using classStep_one b xs
  · simpa [List.replicate_succ] using classStep_two b xs
theorem drop_ok (b : Bit) (n s h : ℕ) (hs : s≤n) :
    canDrop b (n+h) (s+h*b.val) h=true := by
  fin_cases b <;> simp [canDrop] <;> omega
theorem classRead_cover (old : Array ℕ) (tr : Bool) (b : Bit) (K stride h : ℕ)
    (xs ys : List Bit) (hh : h≤2)
    (ih : (old.getD (xs.length*(K+1)+xs.count 1) 0).testBit (orientedIndex tr stride xs ys)=true) :
    let x:=List.replicate h b++xs
    let y:=List.replicate (2-h) b++ys
    (classRead old b K x.length (x.count 1) y.length (y.count 1) stride h tr).testBit
      (orientedIndex tr stride x y)=true := by
  dsimp only
  simp only [List.length_append,List.length_replicate,replicated_count]
  rw [Nat.add_comm h xs.length,Nat.add_comm (2-h) ys.length]
  unfold classRead
  rw [drop_ok _ _ _ _ (List.count_le_length ..),drop_ok _ _ _ _ (List.count_le_length ..)]
  simp only [Bool.and_self,if_true,Nat.add_sub_cancel]
  rw [orientedIndex,replicated_rank b h xs hh,replicated_rank b (2-h) ys (by omega)]
  cases tr <;> simp only [Bool.false_eq_true,if_false,if_true,orientedIndex] at ih ⊢
  all_goals
    rw [Nat.testBit_shiftLeft]
    simp only [Nat.add_mul] at *
    have comm (a b c d : ℕ) : (a+b)+(c+d)=(a+c)+(b+d) := by omega
    rw [comm]
    simpa [Array.getD] using ih
theorem class_get {n i : ℕ} (f : Fin n→ℕ) (hi : i<n) :
    (Array.ofFn f).getD i 0 = f ⟨i,hi⟩ := by simp [Array.getD,Array.size_ofFn,hi]
theorem classTable_cover (bs : List Bit) (J K L H stride : ℕ) (tr : Bool)
    {x y : List Bit} (hm : Merge x y (ambient bs)) (hx : Room J K x) (hy : Room L H y) :
    ((classTable bs J K L H stride tr).getD (x.length*(K+1)+x.count 1) 0).testBit
      (orientedIndex tr stride x y)=true := by
  induction bs generalizing x y with
  | nil =>
    cases hm
    simp [classTable,class_get,orientedIndex,rankWord]
  | cons b bs ih =>
    have ln:=mergeSize hm
    simp only [ambient_length,List.length_cons] at ln
    have ones:=merge_ones hm
    rw [ambient_count] at ones
    have xcount:=List.count_le_length (a:=(1:Bit)) (l:=x)
    have ycount:=List.count_le_length (a:=(1:Bit)) (l:=y)
    obtain ⟨hx0,hx1,hx2⟩:=hx
    obtain ⟨hy0,hy1,hy2⟩:=hy
    have hs : x.count 1<K+1 := by omega
    have hi : x.length*(K+1)+x.count 1 < (J+1)*(K+1) := join_bound _ _ _ _ (by omega) hs
    have hd : (x.length*(K+1)+x.count 1)/(K+1)=x.length := by
      rw [Nat.mul_comm x.length,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hs,Nat.add_zero]
    have hmod : (x.length*(K+1)+x.count 1)%(K+1)=x.count 1 := by
      rw [Nat.mul_add_mod',Nat.mod_eq_of_lt hs]
    have ry : 2*(bs.length+1)-x.length=y.length := by omega
    have sy : 2*(List.count 1 (b::bs))-x.count 1=y.count 1 := by omega
    rw [classTable,class_get _ hi]
    simp only [hd,hmod,ry,sy,show ¬2*(bs.length+1)<x.length by omega,
      show ¬x.count 1>x.length by omega,show ¬x.count 1>2*(List.count 1 (b::bs)) by omega,
      show ¬y.count 1>y.length by omega,show ¬x.length-x.count 1>J-K by omega,
      show ¬y.count 1>H by omega,show ¬y.length-y.count 1>L-H by omega,
      decide_false,Bool.false_or,Bool.false_eq_true,if_false,Nat.testBit_or]
    rcases merge_pair.mp hm with ⟨u,hu,rfl⟩ | ⟨v,rfl,(⟨u,hu,rfl⟩ | ⟨z,rfl,hz⟩)⟩
    · have h := ih hu (room_tail (room_tail ⟨hx0,hx1,hx2⟩)) ⟨hy0,hy1,hy2⟩
      have hh := classRead_cover _ tr b K stride 2 u y (by decide) h
      simpa only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
        show 2-2=0 by decide,Bool.or_eq_true] using Or.inr hh
    · have h := ih hu (room_tail ⟨hx0,hx1,hx2⟩) (room_tail ⟨hy0,hy1,hy2⟩)
      have hh := classRead_cover _ tr b K stride 1 u v (by decide) h
      simpa only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
        show 2-1=1 by decide,Bool.or_eq_true] using Or.inl (Or.inr hh)
    · have h := ih hz ⟨hx0,hx1,hx2⟩ (room_tail (room_tail ⟨hy0,hy1,hy2⟩))
      have hh := classRead_cover _ tr b K stride 0 x z (by decide) h
      simpa only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
        Nat.sub_zero,Bool.or_eq_true] using Or.inl (Or.inl hh)
theorem class_cover (bs : List Bit) (tr : Bool) {x y : List Bit}
    (hm : Merge x y (ambient bs)) :
    (orientedClass bs x.length (x.count 1) y.length (y.count 1) tr).testBit
      (orientedIndex tr (2^logCap (if tr then nchoose x.length (x.count 1) else nchoose y.length (y.count 1))) x y)=true :=
  classTable_cover bs _ _ _ _ _ tr hm ⟨le_rfl,le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl,le_rfl⟩
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def classPayload : ℕ → ℕ → ℕ × ℕ
  | 3,1 => (2,0x1c8a1)
  | 4,2 => (4,0x489c5c2e41)
  | 5,2 => (6,0x6888ac2885608981)
  | 6,2 => (9,0x41022c09b05d02b8262021f011a029d01)
  | 6,3 => (6,0x1f296492d)
  | 7,2 => (11,0x6a44ab4a92d489)
  | 7,3 => (18,0x520a502820560a425c09c81140a080838081c033d02110098404d80b0402ea025901)
  | 8,2 => (7,0x6ab92bb)
  | 8,3 => (19,0x1a9898a4ca5a4a933d25a4ab)
  | 8,4 => (36,0x16823409d04d02982ac0a381ec091402982340c282ec0bd06702ee027c08b817408d028e02fe07d029b008a0c7c0a380914029b01ee029b00a38096c04b8096c020f01)
  | 9,3 => (33,0x6a972a93296aa4b7293292c99aac99498922312c89498925)
  | 9,4 => (61,0x4c80be808c80a6c029d00a2c07ec02cb00a6a0082d0067600a710023202f41c98321c020f008d20094e01248023f4008a80c39008560089a00a9a00b7a01dc8023e802f4802ba40136c009cf800b54024f8030c4020dc0084f006ee00819800a02008790044300294807c340081b80108c00a458009dc0330a00ad9002af400839801704008b6800825002bac01d580204e00238401)
  | 10,3 => (21,0x1a98ab2ba4a46262932964abca592e)
  | 10,4 => (100,0x10c0878088808281720226020c097402e300832016b00af808de00a1a018d00aba009d022202520705029c0c182f2026100b1404ac024602eb0096e016300ab600a08087c03008099c02f101de0245802d602d606c80824021e0212802308024180794027500aca0086b0054a009870020a027c1c18314402e602058021e806a402c4802840c76025d0096e00b1a008270068600b6c02a180271c01b2802122002cb0094600c2700b9a0084d0057a00b0b0025a802c180764025700b960086100462009d5002160316c0268802e480235c017f8025dc008b200b9e017100b9a0084e01)
  | 10,5 => (109,0x1984c912cc4b6b2488cdf2652a267218d2d0a4c5d2dacb7d4d3eab2652a22e5210b2e309d8a9c9c2e731932252618498b9ca898b9a2222dc46bd95a271c9c7a731af5b327222231c8c2e211a226222625)
  | 11,3 => (18,0x6abcaab2bb4942acae9263ac)
  | 11,4 => (126,0x524a924952acb5226c2aaaab4a92d4b142aba4e2aabc92ac8899224a8b922104a8412c894a88a9cb8a932922698abcb2498989922df88c589c2ac8c9722648b9bba4b222248926211227092cca22a7230b2d492a2a7211cac8899c842489a225)
  | 11,5 => (206,0x52282a82e87898922c0b1021605e0a42a408681982f408a0a70232070102cc0c6826c09c808fc06502a82da028d012602ad008f8085403068081c02a1013a02eb00b780b58162a2cba08f026c1140960a1020a0430226024b21c2282b82f85e099024c62b091024202ae06302b821a022701dc09b402f40ac80c8c0b08091404880ac402a202ea05a08a08a8099819c0af8098c0827409a80814045808fc021e02b205a08d80a102182c409681c9409f80c541f1022900b5407502e822300b8405480bcc02ce028700cde07690083601aa024b8028b00a0c071a09903261f811cd40b180c42076e022d0184088c02da02c603221d13022c08f80ac40231806780b302c30097e011300a62009bc023980308407d700bfc049c02b6802f9008ea0174085024300a3406880b840290c2c0a080b440249804dc022e8028f0088e01f40a5c0247008e808cc031a81d14020c805a8085600924027b00c0c1c36023e020d0080a0182020e8027900aec047020b00894022202aa028c1)
  | 12,4 => (123,0x6aabcaab2ba782a62aacaec42acae84362aaba912496a925adf092ab92ba530b8aaad2912cb52ac894884a84292d9322688abcadacabcaa54a92dac50aae938aa5aa4b6884f2b688aac496b18aa5ac4ee)
  | 12,5 => (240,0x1b8f3ca5ca5aafa932964a933eb6caad40f2bbba932baa933e964ab23a10e8eea88e8af2924ca59112dca5aafa48993266989226bd7ca94a8b2462b92b94c2e29259122688a932922698924c496918a4b688a96aed2d4ff6bf5f22a64ca94a9f266bf548a94b889f18eb958ed2b6bd55226b2dd6b913ac4b64c89a62488c5f2252e2cb3125ac62b2252624b64aa933d22688b754d3eadac92daa4e)
  | 12,6 => (398,0x698a8a962224be08b02341382708f0284148294088942b1c6210cc8e0ad020606e0bc2dc09481140a080920be0cb089021a05e09680ae0aa1a250988b024c09506d0224085809881ac0b2809889cb1208102740a9055024a02631c2d823c085809081dc089022a0215013202bb009d021a033a0a3808a404c80b64024602d604902f828e02e20498096c0290c1409580b28090c06080b2c024a021b015c084c025202498b9c2210cc9c22409d07c2108902ac1482dc08102840c782f82b4148216021c0b61caccbc18a43160a42b8442d82882f0cf32c920ab0202045024823202a6057020d009502060336089808c81c4091402fc0a18178248232025207102fa0210c782c40a08080404c808ec022202e204702be02420270a20c08214088817824202c40970309c90b425c098811c0ad8080809d8128206020602d0a20b468ac2e2340950254106027409080a3810202070084211cccf8284086808f8106020500a43220ab028409880a3815202ac085402bb01a60238802a408f80c0c0b8809940548083a009b8082404680ad02290099404c80bdc02b8308808f4024300adc0404021e802c6028b016202db0086402cb72cb09e0ba0830760b302583020be0f0b089472e0870246026e07f021700a20cc40b1809280b18122023300a5026a040808ac024202cc90b61cd09b02882940b28081c06080b702bb008e2010d00a060092808140333025b00bdc07e8099e0085c027f015a021602d90083a01450099e00b60c42026700b2c021e804ec02f5008cc0208806d8088a00b0402d82ac0cf8256023d01c4099c02c6029e031473608b021300b6c06f8088a008ac02a10106029100a14026c08f80bf06a0b60b580824061809fc02f0c5c0a78086c028b01e202088026a0243017602a10081c02ccd08b072208f80a502520219014202c100908081c04180a14024500a20a502fc1d0bf02fc0961)
  | 13,4 => (73,0x1ab8aae4aeca0aab2ba183bb0aaea92ab9125a5f092c92bacc310aae4a59442acae563ae2ab92ba490aea42965616462ba84128)
  | 13,5 => (357,0x14b2dc4b2264c89aca925caf2b2264c99a62a4caa2688aa183abc0aaf2b2d912dac4a463cac899322688a932922688aa62b92bb30d8ae44b6884f2b688aacae938aec4d8b8a941222271222664c89a22488a94d226abd262e52a62e52e2ca9aa5f2e52e2c931029712daafac88c4b6b2488c5d2268892c8ed8e88eabe5aa23232226742262e52a62e52a2de8b94f266a9722a231cab89c48a426211afde89c72b09889c492dcab22526142925a4e3262a72aa2512270b26312a251cac22226422672a18488a9c942c89b29297297298b9908a94a888a9afdf2e521088b48ed8ed296ab7adb2cb4a8a2226462e52e2c98c498b9c942222332272618a22a7230b226c912ca499a6222410ada22c89abc)
  | 13,6 => (769,0x6a4222222de82c82d09609208e1d821820c08905209302aabc142940ba0be0b60b21a408502c40bd051023202a2a72cb0ba08502241040a7022318b4262f0bc2d1140be08209d80a780aa811a024c0b78088c043808fc0250860921ce270cc850286029a06302b82a6020d01c408f4028822c0cd09f02a6041020100be0b610c0ad02040a280a680a881d2027e075d00b1c04e40246802f82a87430c4e0282073100954048c0724802d87be41fd80b50276028a06680bd025100ba40738093a00a1022603320b580b04053808ca009080a4813a020a02a100b8c04e40255802c87b1e074900834028101e6024e8025a022701d40a0c024a06c18b208e0820bc2d1d82582f82141782640b209e1c10c709e0ae0b61a8264094328821d81704312308c2513082084332e743c5087026825c095025411e029c090809f81fc080402e82987430c1e02d41f480be81aa02cd00ae1eef07b2021c0b502f410a024c0b48093c04e80b4402e826c0c18222020301a409d4029c084811202d40904026701a20201802a87b06071900a78089c05d80b9c020e02d606d025700858092dc4c50b20be08307a0ab02b87b70aa0f0934b9cb0b60bf020e06f028e02887bbc0ac80a1021a05d02d202d82ac15c0b5808b02b18861c22182e2a2682782684502f82f0804021d00894050809f0239009dc04e80a44021820c09107020a20c10bb026d00a7c05680a1028b00816019a022f802bc09580c1c0a580acc0408081e00888083812c0bd0224087c022d008c40634022101fb402468069407c08020c0b21d1431d80be81d94029f015901d72008107b06071f0083c028d00aec0664020101e9c026c8072c072e400b68094c030480bdc028a805f4022d4009dc0204807d80a781cba009b201cd01c250026c1ef581c32008a600a6a01ff008f90028f0094201d602708028100a8bc23871c228338b20a680ba813c0960a48084c0610233009c808040335021a021701640974024e02fc1cca8ccf090ae0ca40aa080811821202d40be0cdce2e2b4087c0247017202ac0aa40219806e8097600af80914030380a6402b7013700ac2008e402c5010202ac0a7c02bf013b0091600960cd4086c02df008e2018500a860093c0212804d808120093c028828c0cf8226025f019409fc021f009680c11c6829825e0287012202f3008a402b3011c0864021300a6097027849021a025408ac0233008cc0754025501c760099e01cf01fba0099073c1b3d1ef781cf40577402078069407be8077c1595b81e0c073b00b8c02078042a0093c078f80228c011c8079b400bc8099403078087600b1a018d009210028f0085e01cf01d240563200ada019b01ccd0072e056de4078180769802e08049e0095d002df00a72018d01c310020c802509c5367b4c08e81dd80a48166024f01c581e5541d881d21067b70b21c3202aa07cf00be405dc07798073205655b01d2601e34020e805b40294802ca029b014f01e2a009140231ef61c981d3209e809702740ae80b4819a02fc08f200a3a011300b46008980b580c8c09b402858041c02f08021300944065809b80962009e6010780200c008f0649a02db0091a00a820104802cb802b7009d201ee0284802fb00a2099032a09580ac407b02db009bc028e03047220b6085402208075809e600a7c023d807d02db00b1c02140bb025c1640a702a100b1405940248802b87b1a025700aec02378064c02d08020f00b8c05540289802630098c482cc1cf82ba02cc08c8085404c8081e008c8081404580bdc02bb008a08d027c1b08380bd0291)
  | 14,4 => (48,0x1aaaf2aacae9e0aaf2aacaec42acaed8e960ec502aacaec42acaed8ecc2d82bb63bd0a8)
  | 14,5 => (232,0x76318290f3b63bbe02b83a1300ad8942925ca49329644a989849312592af2964a2202a93296d250a4ca5912616530b60a59585968843e2ae2be3a925ca4932964bd2d4fd6bfe92cc4b6b2fdaffadb2ab5034e96bfea4caeaa5affa592c8aed8e98affbaa22f0aab2ba4a98f292cc4b6b2a5cadb2a43a682ac4b6b13cadb2f2bad8ec182932964a96abe96cba3b63a62abeea889c2ba4f296caaa363b1250eabc24c8)
  | 14,6 => (1178,0x1b0ac2909c48b2ab0b42d1a2cb42f122f14ad88432e82f82d8442624ba08502241d0a885023c1708b02ca884712232b8be083044222f82241308b02a250cc842d8488102a226a92c2d0ac271540830208214085021c12c09209f02a41982cc04cc288302f09a09a09a11408a08b024c1682740ab218bc228238460a60aca62b081020c0be15408302f09b80b68082c04e809b02170097c04e809dc0258214091073c268338af02e6021b010a021c0854026d012e02b1009b020e032e08d808ac063027100ab029c190820842c40b502ec13a026c09980ab81dc0bf809889cb0e09b02c40b706702520223042a827408b8091812a0244084c0281013602db008f02dc0c7825a026301bc0b0402dc080814821828202a204e8083c02633c28c0bf027606f02790093020e06c21a02d82c210a382582584892a38268288442c9a0a61e2882382f82241cd0960ce2e2f8224110b2f822c1308f021829830c2908b0689102b0a8c40489cb0920ce24b420852ab0821c820b42583042a2587268250b1e04ce2ae6b8b8a10c9a0a20a217084222840af02e4178290af020a05a081809208502441cf09a0ce28409880ac81cc0ba0ac808a4042809a402440b9032608680bd816408ec028c09f0788c2623c09302641cc0830206023a057027e0222d22c2e823409304702e40b328920950216022e041808702a60239010a028d008b02c40c6823a022d01940a1402bc0bb0460b424a026604280b48088cb09902f409c81b409ac025408381908180b609262e708a8c4b89502841308891028c190a702440b903260920b905c20e02f82d063904b8c882a2a848ae0a60a922a8423c0970742e21a024e04e099808702bc0c6821a02c6059023d00a702bc1e2a2a40b10590226024ca2882c409381840894023c0b904427c0aa0b210c62b0a904c2ac0a102d0cf1249422c110a3020409f072582582488b9292c2d0a42717408d0228224089022c15409e0a902cc1b82f40a92bc142cc0ba08b022408907702140808087814c092809889cb1c2e8214089041028c0b308a42d0870224085065024c08e081c023f0097406080af026500afc05e80b5c026822c09707020a20c10b902250093c049808f023f00a9c05480bc4028408880cd8252025901ac0a9402cc0af05d02cc0ba082c0225008f407b809381e0c02f90119008ce00ae08e1ca308809481c34022501ce02bd008e1ecd074e022202ce02f607380bf027f0085601d60266802ec09c80c240834020180578094a009d80ac811202940a0402b3011900876008a1ee107ea02e6025d01a6023d8023e0207014408d4020606c08aa0bc2f0bc2f1a82082c82f84e08b0298228728c108a09609a1482040b8c2251d83ca32a8a8b9a250a8ca2743c30be08a09502540970438095022e025e06702ae02a8238728c0e02e41f080b8816a0277008a1ec90232020c0af02dc1dc08502c6023b0102028d00b2093033c2f40ba81440914025c0a9075025c086402330166029300860c4c0a0808880a981020285009f024604302da025c0a972c62382582685208502287b62f170e89ce22824409504902ec0bc7b2408b80b609907208f808a08306a09080961c48472842cbc25c09b025c19c093023824900a0c02ab019e02d40a6c020580668084200be0ad0206072608d032c24602a700bbc06380a902b7008ae01ca02638021e02b2031b02e60204804b808f60098809181940bd020c096c027300a54061c02ee07e500942016701e5a00b20921ca30c80a681ca4024f010500be402487b441dd8092402b300bc40614029a078b0092e016301fa200af80904033f02b9009a6012700bf2009040291017e021202e70087a016701e0600aa1ec681d8402bd008d6016f0080b0022900b9404580bc402f202108609a1c90920ce2d82ca020d012c08a0ad80874057023500a68088c03008082808d4051026f009680af0732a33043c90aa0ccc0a208581f08780bf02a833728a8a702270094404f809502b10085a016e0242802d6025700c1602a500806011700ab2008d402870184089027100a24045c020a80290c2c0a880a7402158051c02998021d00b04061028700b88092095032a0bb0257014c09ac0223008380ca70a08e0bd024501940a8c0203009e405a0a880a7808a0ba0b478a42a2a40ab02b416a02bc0a380b0810a021300a899cb1a080808c8091811e02de02e32c2440b1028e02a606380b102a90088e01be025d802a408c80cd82c602db0122022e8023a027a05a808080aac02d701fa0232802987b0e073f00ba8098c06b808f20094808840730291008e80ab228a60ae0b61b825c0a21ee88e170e99c90ba088808c810202ba02987b02071f00b1025606b023500890206065023500950732d1cc8a0842b8202020e06902e828100b5c0428081a00930206032a0a080bbc040808a200878093818c08d028900a9c04ac0212802d0c440b180a0402fb0127008da00be80a7c065028700b880a426832c254083407a087402da027c0c271c2b0818091c06b02b500bf80a1c0660b780b480bc2a8208688c21a022604080a88088cb0a3022e02d204780aac02a409c8102029100b50712b1c22982b0ae0a906e0b680b20a30620b080a980a8ac2f1af0bc25)
  | 14,7 => (1060,0x1a9898ab2ba498ecb0296afaacaeaa4cf964ba3b63b63eea88bc2aacae92918f2b266422a6a892cca4a9ae2494892bb30d84964c99aa2a4ca499ae2493125a4e29698a96d2bca5aafa22a6422a6a8b2a6bc9522e5230a9d863aad58ed12da5c9dca9aa76726bf44ad644b30899a62488c5c8b94942222332d48862b265230b226c92adaa5f211a10a9c94d174a89aa22266492a52c0d27098ed8eed8ee8eea88a680f42840d3a932964ab33eb6c9298eab563b4adaa55489a222726e44af92ac4b6ca9329226a892ccae938ada22a5aaa96a974a9aa22725345eab622c89a92a5a3b63a62abeeab3913ab824ac3964a234f93aabcab20a49329644a463ca621192884521092232b211a30b25caad2a4b6b142aba4e2b2252aa251c9c2488ca22514ac2222332272618ac9949c2489b292953adaafaa211928845211d9d46be9d6271cac711e863aad58e544894976772e6b9e9526bfc4a55aaa2114ab89c7291d9d46bd95e2312208731571aaa2e488c72b2109c68820b89c52e2a2499afd56271ca47315e6ad535722271cac231e46a8b8b2625224aea42bad8ae422a6b8abc499aa2a5908994a9ca492d4a8ab6ca5c0ae9844e44e5504b64a21148c2488ca223149c22226a98a92211caca88c48842a231aa262a4cfcb9ae2a7248aa2231c942e231a62a24b24ca5a46292d4a8ab6a89342b6a892da62612ae2953fdafd6a88464a2114847a77149579258a472d1cc5694e952df238a5b335d9cb5692488c5231c4569a5f22af5d5eb88c52a30ac72d1f9ec697a754708689e1dc5746aa8b92231cac84291a2082e2914842a767714b56924c70848821511591a5d713e9da7a2b122f1d47b1ae210a9c42ca2b9585908e9755adb2dfa5d52aad29a0e93aa22b525f772e6847a549a5d713e9da74a9ae267e6cb267a2d3ca84124c62a6a89223122271cb422223088922a18a22e48a4222a622c9226bf722714a4731e8cf4df2629122b1cc751ae210b262ccae9384b6a8ab6a89341265210b266a8b8a92ccd2cf4a9aa267d4d17492e5210a9c46c8899f894c345b24b6a4ab2c10)
  | _,_ => (0,1)
def classU (j k nb : ℕ) : ℕ :=
  let (fuel,c) := classPayload j k
  repeatWord 1 nb (logCap (nchoose j k)) + weightIncrements nb fuel c
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns
theorem logCap_bound (n : ℕ) : n≤2^logCap n := by
  unfold logCap
  split
  next h => simpa using h
  next h => have hh:=Nat.lt_log2_self (n:=n-1);omega
def classEmbedding (n k : ℕ) : {x : Word n // ones x=k} ↪ Fin (2^logCap (nchoose n k)) where
  toFun x := ⟨rankWord (List.ofFn x.val), by
    have hh:=rankWord_lt (List.ofFn x.val)
    have hx : (List.ofFn x.val).count 1=k := x.property
    rw [List.length_ofFn,hx,←nchoose_eq] at hh
    exact hh.trans_le (logCap_bound _)⟩
  inj' := by
    intro x y he
    apply Subtype.ext
    apply List.ofFn_injective
    apply rank_inj (by simp) (x.property.trans y.property.symm)
    exact congrArg Fin.val he
def classLimit (bs : List Bit) (j k ub tb wt scale : ℕ) : Bool :=
  gramLimit (logCap (nchoose j k)) (logCap (nchoose (28-j) (14-k))) ub tb wt scale
    (classU j k ub) (orientedClass bs j k (28-j) (14-k) false)
    (orientedClass bs j k (28-j) (14-k) true)
theorem classLimit_sound (bs : List Bit) (j k ub tb wt scale : ℕ) (hub : 0<ub)
    (ok : classLimit bs j k ub tb wt scale=true) : FarWeightBlock (ambient bs) j k wt scale := by
  let e:=logCap (nchoose j k)
  let d:=logCap (nchoose (28-j) (14-k))
  let row:=orientedClass bs j k (28-j) (14-k) false
  let col:=orientedClass bs j k (28-j) (14-k) true
  let M (i : Fin (2^d)) (a : Fin (2^e)) :=
    min ((row.testBit (a.val*2^d+i.val)).toNat) ((col.testBit (i.val*2^e+a.val)).toNat)
  have H := gramLimit_sound e d ub tb wt scale (classU j k ub) row col hub M
    (fun _ _=>Nat.min_le_left _ _) (fun _ _=>Nat.min_le_right _ _) ok
  apply integerSchur_submatrix _ M (classEmbedding (28-j) (14-k)) (classEmbedding j k) wt scale _ H
  intro r c
  by_cases mem : (List.ofFn c.val,List.ofFn r.val)∈biparts (ambient bs)
  · rw [natPair,if_pos mem]
    have hm:=mem_biparts.mp mem
    have a:=class_cover bs false hm
    have b:=class_cover bs true hm
    have hc : (List.ofFn c.val).count 1=k := c.property
    have hr : (List.ofFn r.val).count 1=14-k := r.property
    simp only [List.length_ofFn,hc,hr,orientedIndex,Bool.false_eq_true,if_false,if_true] at a b
    change 1 ≤ min ((row.testBit (rankWord (List.ofFn c.val)*2^d+rankWord (List.ofFn r.val))).toNat)
      ((col.testBit (rankWord (List.ofFn r.val)*2^e+rankWord (List.ofFn c.val))).toNat)
    rw [show row.testBit _=true from a,show col.testBit _=true from b]
    decide
  · rw [natPair,if_neg mem]
    exact Nat.zero_le _
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleStationaryConclusion
open OMA.S_oeis_a384728
private theorem powers_with_margin {A D : ℕ} (h : D<A) (hD : 0<D)
    {t : ℕ} (ht : D^2<t) : D^(t+1) < A^t := by
  have lower (r : ℕ) : (D+r)*D^r ≤ D*A^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      calc
        (D+(r+1))*D^(r+1) ≤ ((D+r)*D^r)*(D+1) := by
          rw [pow_succ]
          nlinarith [Nat.zero_le (r*D^r)]
        _ ≤ (D*A^r)*A := Nat.mul_le_mul ih (by omega)
        _ = D*A^(r+1) := by ring
  have hm : D*D^(t+1) < (D+t)*D^t := by
    calc
      _ = D^2*D^t := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hD _)
  exact Nat.lt_of_mul_lt_mul_left (hm.trans_le (lower t))
theorem strict_after_power_gap {B L k : ℕ} (hB : 0<B) (hL : 0<L) (hk : 0<k)
    (upper : ∀ n : ℕ, a n ≤ B^((n+L-1)/L))
    (witness : Fin (2*k) → Fin 2) (lower : B^k < (numRoots witness)^L)
    (n : ℕ) (hn : ((B^k)^2+1)*(L*k)≤n) :
    ∃ word : Fin (2*n) → Fin 2, a n < numRoots word := by
  let D := B^k
  let t := n/(L*k)
  have hLk : 0<L*k := Nat.mul_pos hL hk
  have ht : D^2<t := (Nat.le_div_iff_mul_le hLk).mpr hn
  have hlo : t*(L*k)≤n := Nat.div_mul_le_self _ _
  have hhi : n < (t+1)*(L*k) :=
    (Nat.div_lt_iff_lt_mul hLk).mp (Nat.lt_succ_self t)
  have hceil : (n+L-1)/L ≤ k*(t+1) := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hL).mpr
    have e : (k*(t+1)+1)*L=(t+1)*(L*k)+L := by ring
    rw [e]
    omega
  have hblock : L*t ≤ n/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    calc
      L*t*k = t*(L*k) := by ring
      _ ≤ n := hlo
  have hp : 0<numRoots witness := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz,hL.ne'] at lower
  obtain ⟨word,hw⟩ := ShuffleBlocks.block_bound hk witness n
  refine ⟨word,?_⟩
  calc
    a n ≤ B^((n+L-1)/L) := upper n
    _ ≤ B^(k*(t+1)) := Nat.pow_le_pow_right hB hceil
    _ = D^(t+1) := by rw [pow_mul]
    _ < ((numRoots witness)^L)^t := powers_with_margin lower (pow_pos hB _) ht
    _ = (numRoots witness)^(L*t) := (pow_mul _ _ _).symm
    _ ≤ (numRoots witness)^(n/k) := Nat.pow_le_pow_right hp hblock
    _ ≤ numRoots word := hw
theorem disproof_of_power_gap {B L k : ℕ} (hB : 0<B) (hL : 0<L) (hk : 0<k)
    (upper : ∀ n : ℕ, a n ≤ B^((n+L-1)/L))
    (witness : Fin (2*k) → Fin 2) (lower : B^k < (numRoots witness)^L) :
    ¬ (type_of% @OMA.S_oeis_a384728.main) := by
  intro hi
  let N := ((B^k)^2+1)*(L*k)
  have hsub :
      {n : ℕ | 1≤n ∧ ∀ w : Fin (2*n) → Fin 2, numRoots w ≤ a n} ⊆ Set.Iio N := by
    intro n hn
    by_contra h
    have hl : N≤n := Nat.le_of_not_gt h
    obtain ⟨word,hw⟩ := strict_after_power_gap hB hL hk upper witness lower n hl
    exact (not_lt_of_ge (hn.2 word)) hw
  exact hi ((Set.finite_Iio N).subset hsub)
theorem disproof_of_alternating_power_gap
    (upper : ∀ n : ℕ, a n ≤ 1023^((n+13)/14))
    (lower : ∃ k≥1, 1023^k < (numRoots (OMA.ShuffleFIFOLower.alternating (n:=k)))^14) :
    ¬ (type_of% @OMA.S_oeis_a384728.main) := by
  obtain ⟨k,hk,hlo⟩ := lower
  have hu (n : ℕ) : a n ≤ 1023^((n+14-1)/14) := by
    simpa [show n+14-1=n+13 by omega] using upper n
  exact disproof_of_power_gap (by decide) (by decide) (by omega : 0<k) hu _ hlo
end OMA.ShuffleStationaryConclusion
end
section
namespace OMA.ShuffleWhole
def multiScalar (d : ℕ) (ps ms : List ℕ) (i : ℕ) : ℕ :=
  ∑ c ∈ Finset.range (2^d), planeValue ms (i*2^d+c) * planeValue ps c
theorem multiScalar_lt (d : ℕ) (ps ms : List ℕ) (i : ℕ) :
    multiScalar d ps ms i < 2^(d+ps.length+ms.length) := by
  let B:=2^ps.length * 2^ms.length
  have Bpos : 0<B := by dsimp [B];positivity
  have h (c : ℕ) : planeValue ms (i*2^d+c)*planeValue ps c < B := by
    have a:=planeValue_lt ms (i*2^d+c)
    have b:=planeValue_lt ps c
    dsimp [B]
    rw [mul_comm (2^ps.length)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt a)) (Nat.mul_lt_mul_of_pos_left b (by positivity))
  calc
    _ ≤ ∑ _ ∈ Finset.range (2^d), (B-1) := by
      apply Finset.sum_le_sum
      intro c hc
      have := h c
      omega
    _ = 2^d*(B-1) := by simp
    _ < 2^d*B := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := by simp only [B,pow_add];ring
theorem multiProduct_expand (e d w : ℕ) (ps ms : List ℕ) (hp : ∀ p∈ps, p<2^(2^d))
    (hm : ∀ m∈ms, m<2^(2^(e+d))) (hw : d+ps.length ≤ w) :
    multiProduct e d w ps ms = laneList w (2^e) (multiScalar d ps ms) := by
  induction ms with
  | nil =>
    have emp : multiScalar d ps [] = (fun _=>0) := by funext i; simp [multiScalar,planeValue]
    simp [multiProduct,emp,laneList_zero]
  | cons m ms ih =>
    have h := hm m (by simp)
    let wdot (i : ℕ) := ∑ c ∈ Finset.range (2^d), if m.testBit (i*2^d+c) then planeValue ps c else 0
    have R : (if m=0 then 0 else compactProduct m e d w ps) = laneList w (2^e) wdot := by
      by_cases zero : m=0
      · subst m
        simp [wdot,laneList_zero]
      · rw [if_neg zero,←laneList_eta w (2^e) (compactProduct m e d w ps) (compactProduct_bound _ _ _ _ _ h hp hw)]
        apply laneList_congr
        intro i hi
        exact compactProduct_digit _ _ _ _ _ _ h hp hi hw
    rw [multiProduct, R,ih (fun m' h' => hm m' (by simp [h'])),laneList_linear]
    apply laneList_congr
    intro i hi
    simp only [wdot,multiScalar,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    cases b : m.testBit (i*2^d+c) <;> simp [planeValue,b] <;> ring
theorem multiProduct_digit (e d w : ℕ) (ps ms : List ℕ) (hp : ∀ p∈ps,p<2^(2^d))
    (hm : ∀ m∈ms,m<2^(2^(e+d))) (hw : d+ps.length+ms.length ≤ w)
    (i : ℕ) (hi : i<2^e) :
    wideDigit w (multiProduct e d w ps ms) i =
      ∑ c ∈ Finset.range (2^d), planeValue ms (i*2^d+c) * planeValue ps c := by
  rw [multiProduct_expand _ _ _ _ _ hp hm (by omega)]
  apply laneList_digit _ _ _ _ _ hi
  intro q hq
  exact lt_of_lt_of_le (multiScalar_lt _ _ _ _) (Nat.pow_le_pow_right (n:=2) (by decide) hw)
theorem multiProduct_bound (e d w : ℕ) (ps ms : List ℕ) (hp : ∀ p∈ps,p<2^(2^d))
    (hm : ∀ m∈ms,m<2^(2^(e+d))) (hw : d+ps.length+ms.length ≤ w) :
    multiProduct e d w ps ms < 2^(w*2^e) := by
  rw [multiProduct_expand _ _ _ _ _ hp hm (by omega)]
  apply laneList_bound
  intro q hq
  exact lt_of_lt_of_le (multiScalar_lt _ _ _ _) (Nat.pow_le_pow_right (n:=2) (by decide) hw)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem laneList_add (w n : ℕ) (f g : ℕ→ℕ) :
    laneList w n f + laneList w n g = laneList w n (fun i=> f i + g i) := by
  induction n generalizing f g with
  | zero => simp [laneList]
  | succ n ih =>
    simp only [laneList]
    rw [←ih (fun i=>f (i+1)) (fun i=>g (i+1))]
    ring
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def clipPlanes (dim : ℕ) (ps : List ℕ) := ps.map (clip (2^dim))
theorem clipPlanes_read (dim : ℕ) (ps : List ℕ) (i : ℕ) (h : i<2^dim) :
    planeValue (clipPlanes dim ps) i=planeValue ps i := by
  induction ps with
  | nil => rfl
  | cons a ps ih => simp only [clipPlanes,List.map_cons,planeValue];rw [clip_bit _ _ _ h,←ih];rfl
theorem clipPlanes_bound (dim : ℕ) (ps : List ℕ) (m : ℕ) (h : m∈clipPlanes dim ps) :
    m<2^(2^dim) := by
  obtain ⟨v,_,rfl⟩:=List.mem_map.mp h
  exact clip_lt _ _
def foldBlocks {α : Type*} (op : α→α→α) (leaf : ℕ→α) : ℕ→ℕ→α
  | 0,p => leaf p
  | h+1,p => op (foldBlocks op leaf h (2*p)) (foldBlocks op leaf h (2*p+1))
def gramJoin (a b : Bool×ℕ) : Bool×ℕ := (a.1 && b.1,a.2+b.2)
theorem foldBlocks_sum (f : ℕ→ℕ) (h p : ℕ) :
    foldBlocks (·+·) f h p=∑ i∈Finset.range (2^h),f (p*2^h+i) := by
  induction h generalizing p with
  | zero => simp [foldBlocks]
  | succ h ih =>
    rw [foldBlocks,ih,ih,pow_succ, Nat.mul_two,Finset.sum_range_add]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> congr 1 <;> ring
theorem foldBlocks_gram (leaf : ℕ→Bool×ℕ) (h p : ℕ) :
    (foldBlocks gramJoin leaf h p).2=foldBlocks (·+·) (fun n=>(leaf n).2) h p := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih => simp only [foldBlocks,gramJoin,ih]
theorem foldBlocks_ok (leaf : ℕ→Bool×ℕ) (h p n : ℕ) (hn:n<2^h)
    (ok : (foldBlocks gramJoin leaf h p).1=true) : (leaf (p*2^h+n)).1=true := by
  induction h generalizing p n with
  | zero =>
    have hn' : n=0 := by simpa using hn
    simpa [hn',foldBlocks] using ok
  | succ h ih =>
    simp only [foldBlocks,gramJoin,Bool.and_eq_true] at ok
    by_cases small : n<2^h
    · rw [show p*2^(h+1)+n=(2*p)*2^h+n by rw [pow_succ];ring]
      exact ih (2*p) n small ok.1
    · have h' : n-2^h<2^h := by rw [pow_succ] at hn; omega
      have hh := ih (2*p+1) (n-2^h) h' ok.2
      rw [show p*2^(h+1)+n=(2*p+1)*2^h+(n-2^h) by
        rw [pow_succ];nlinarith [Nat.sub_add_cancel (show 2^h≤n by omega)]]
      exact hh
theorem laneList_sum_range (w n K : ℕ) (f : ℕ→ℕ→ℕ) :
    (∑ p∈Finset.range K,laneList w n (f p)) =
      laneList w n (fun i=>∑ p∈Finset.range K,f p i) := by
  induction K with
  | zero => simp [laneList_zero]
  | succ k ih =>
    simp only [Finset.sum_range_succ,ih,laneList_add]
theorem sum_lt_power (h b : ℕ) (f : ℕ→ℕ) (hf : ∀ i<2^h,f i<2^b) :
    (∑ i∈Finset.range (2^h),f i)<2^(h+b) := by
  have hb : 0<2^b := by positivity
  calc
    _ ≤ ∑ _i∈Finset.range (2^h),(2^b-1) := by
      apply Finset.sum_le_sum
      intro i hi
      have := hf i (Finset.mem_range.mp hi)
      omega
    _ = 2^h*(2^b-1) := by simp
    _ < 2^h*2^b := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := (pow_add _ _ _).symm
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def pieceEntry (e d : ℕ) (rows cols : List ℕ) (i j : ℕ) : ℕ :=
  min (planeValue rows (i*2^d+j)) (planeValue cols (j*2^e+i))
def pieceT (e d w : ℕ) (u cols : List ℕ) :=
  multiProduct d e w u (clipPlanes (d+e) cols)
def pieceWeights (e d w tb : ℕ) (u cols : List ℕ) :=
  weightPlanes d w tb (pieceT e d w u cols)
def pieceScalar (e d w tb : ℕ) (u rows cols : List ℕ) (i : ℕ) :=
  if rows.all (· == 0) then 0 else multiScalar d (pieceWeights e d w tb u cols) (clipPlanes (e+d) rows) i
def pieceGram (e d w tb : ℕ) (u rows cols : List ℕ) : Bool×ℕ :=
  if rows.all (· == 0) then (true,0) else
  let t:=pieceT e d w u cols
  ((t &&& repeatWord (lowMask tb) w d)==t,
    multiProduct e d w (weightPlanes d w tb t) (clipPlanes (e+d) rows))
theorem planeZero (ps : List ℕ) (i : ℕ) (hh : ps.all (· == 0)=true) : planeValue ps i=0 := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at hh
    simp [planeValue,hh.1,ih hh.2]
theorem pieceGram_expand (e d w tb : ℕ) (u rows cols : List ℕ) (hw : 0<w)
    (htb : tb≤w) (hu : ∀ p∈u,p<2^(2^e)) (hc : e+u.length+cols.length≤w)
    (hr : d+tb≤w) :
    (pieceGram e d w tb u rows cols).2=laneList w (2^e) (pieceScalar e d w tb u rows cols) := by
  by_cases z : rows.all (· == 0)=true
  · have h : pieceScalar e d w tb u rows cols = fun _=>0 := funext (fun i=>by simp [pieceScalar,z])
    simp [pieceGram,z,h,laneList_zero]
  · have tBound : pieceT e d w u cols <2^(w*2^d) :=
      multiProduct_bound _ _ _ _ _ hu (clipPlanes_bound _ _) (by simpa [clipPlanes] using hc)
    rw [pieceGram,if_neg z]
    change multiProduct e d w (pieceWeights e d w tb u cols) (clipPlanes (e+d) rows)=_
    rw [multiProduct_expand e d w (pieceWeights e d w tb u cols) (clipPlanes (e+d) rows) (weightPlanes_bound _ _ _ _ hw tBound)
      (clipPlanes_bound _ _) (by simpa [pieceWeights,weightPlanes_size] using hr)]
    congr 1
    funext i
    simp [pieceScalar,z]
theorem pieceScalar_lt (e d w tb B : ℕ) (u rows cols : List ℕ) (hr : rows.length≤B) (i : ℕ) :
    pieceScalar e d w tb u rows cols i < 2^(d+tb+B) := by
  unfold pieceScalar
  split
  · positivity
  · apply lt_of_lt_of_le (multiScalar_lt _ _ _ _)
    apply Nat.pow_le_pow_right (by decide)
    simpa [pieceWeights,weightPlanes_size,clipPlanes] using Nat.add_le_add_left hr (d+tb)
theorem pieceGram_dominates (e d w tb : ℕ) (u rows cols : List ℕ) (hw : 0<w)
    (htb : tb≤w) (hu : ∀ p∈u,p<2^(2^e)) (hc : e+u.length+cols.length≤w)
    (ok : (pieceGram e d w tb u rows cols).1=true) (i : ℕ) (hi : i<2^e) :
    (∑ j∈Finset.range (2^d),pieceEntry e d rows cols i j *
      ∑ a∈Finset.range (2^e),pieceEntry e d rows cols a j*planeValue u a) ≤
      pieceScalar e d w tb u rows cols i := by
  by_cases z : rows.all (· == 0)=true
  · simp [pieceEntry,pieceScalar,z,fun (x : ℕ)=>planeZero rows x z]
  simp only [pieceGram,if_neg z,beq_iff_eq] at ok
  have tBound : pieceT e d w u cols <2^(w*2^d) :=
    multiProduct_bound _ _ _ _ _ hu (clipPlanes_bound _ _) (by simpa [clipPlanes] using hc)
  simp only [pieceScalar,if_neg z,multiScalar]
  apply Finset.sum_le_sum
  intro j hj
  have hj':=Finset.mem_range.mp hj
  apply Nat.mul_le_mul
  · rw [clipPlanes_read _ _ _ (by rw [pow_add]; exact join_bound _ _ _ _ hi hj')]
    exact Nat.min_le_left _ _
  · change _ ≤ planeValue (weightPlanes d w tb (pieceT e d w u cols)) j
    rw [weightPlanes_read _ _ _ _ _ hw htb hj' tBound,Nat.mod_eq_of_lt (checkedPlaneLimit _ _ _ _ _ htb hj' ok)]
    rw [pieceT,multiProduct_digit _ _ _ _ _ hu (clipPlanes_bound _ _) (by simpa [clipPlanes] using hc) _ hj']
    apply Finset.sum_le_sum
    intro a ha
    rw [clipPlanes_read _ _ _ (by rw [pow_add];exact join_bound _ _ _ _ hj' (Finset.mem_range.mp ha))]
    exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleRaw
def pieceCheck (e d h w ub tb wt scale seed : ℕ) (rows cols : ℕ→List ℕ) : Bool :=
  let u:=clip (ub*2^e) seed
  let ups:=weightPlanes e ub ub u
  let v:=foldBlocks gramJoin (fun p=>pieceGram e d w tb ups (rows p) (cols p)) h 0
  v.1 && testSegment (fun i=>decide (0<wideDigit ub u i) &&
    decide (scale^2*wideDigit w v.2 i≤wt^2*wideDigit ub u i)) 0 (2^e)
theorem pieceCheck_sound (e d h w ub tb B wt scale seed : ℕ) (rows cols : ℕ→List ℕ)
    (hub : 0<ub) (hw : 0<w) (he : e+ub+B≤w) (hd : h+(d+tb+B)≤w)
    (roles : ∀ p<2^h,(rows p).length≤B ∧ (cols p).length≤B)
    (ok : pieceCheck e d h w ub tb wt scale seed rows cols=true) :
    IntegerSchur (fun (q : Fin (2^h) × Fin (2^d)) (a : Fin (2^e)) =>
      pieceEntry e d (rows q.1.val) (cols q.1.val) a.val q.2.val) wt scale := by
  let u:=clip (ub*2^e) seed
  let ups:=weightPlanes e ub ub u
  let leaf p:=pieceGram e d w tb ups (rows p) (cols p)
  let v:=foldBlocks gramJoin leaf h 0
  let F p:=pieceScalar e d w tb ups (rows p) (cols p)
  have ht : tb≤w := by omega
  have hup : ∀ x∈ups,x<2^(2^e) := weightPlanes_bound _ _ _ _ hub (clip_lt _ _)
  have hul : ups.length=ub := weightPlanes_size _ _ _ _
  have ru (q : ℕ) (hq:q<2^e) : planeValue ups q=wideDigit ub u q := by
    rw [weightPlanes_read _ _ _ _ _ hub le_rfl hq (clip_lt _ _),Nat.mod_eq_of_lt]
    exact Nat.mod_lt _ (by positivity)
  change (v.1 && testSegment (fun i=>decide (0<wideDigit ub u i) &&
    decide (scale^2*wideDigit w v.2 i≤wt^2*wideDigit ub u i)) 0 (2^e))=true at ok
  simp only [Bool.and_eq_true] at ok
  have checks (i : Fin (2^e)) : 0<wideDigit ub u i ∧ scale^2*wideDigit w v.2 i≤wt^2*wideDigit ub u i := by
    have hh:=ofSegment ok.2 i.val (Nat.zero_le _) (by simpa using i.isLt)
    simpa using hh
  have hleaf (p : ℕ) (hp : p<2^h) : (leaf p).1=true := by
    simpa using foldBlocks_ok leaf h 0 p hp ok.1
  have hcol (p : ℕ) (hp : p<2^h) : e+ups.length+(cols p).length≤w := by
    have hh:=(roles p hp).2
    omega
  have hsum : v.2=laneList w (2^e) (fun i=>∑ p∈Finset.range (2^h),F p i) := by
    change (foldBlocks gramJoin leaf h 0).2=_
    rw [foldBlocks_gram,foldBlocks_sum]
    simp only [Nat.zero_mul,Nat.zero_add]
    rw [←laneList_sum_range]
    apply Finset.sum_congr rfl
    intro p hp
    exact pieceGram_expand _ _ _ _ _ _ _ hw ht hup (hcol _ (Finset.mem_range.mp hp)) (by omega)
  have hbound (i : ℕ) : (∑ p∈Finset.range (2^h),F p i)<2^w := by
    apply lt_of_lt_of_le (sum_lt_power h (d+tb+B) _ ?_) (Nat.pow_le_pow_right (by decide) hd)
    intro p hp
    exact pieceScalar_lt _ _ _ _ _ _ _ _ (roles p hp).1 _
  refine ⟨fun a=>wideDigit ub u a,fun a=>(checks a).1,?_⟩
  intro i
  apply Nat.le_trans _ (checks i).2
  apply Nat.mul_le_mul_left
  rw [hsum,laneList_digit _ _ _ (fun j _=>hbound j) _ i.isLt]
  rw [Fintype.sum_prod_type,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro p _
  have hh:=pieceGram_dominates e d w tb ups (rows p.val) (cols p.val) hw ht hup
    (hcol _ p.isLt) (hleaf _ p.isLt) i.val i.isLt
  simp only [←Fin.sum_univ_eq_sum_range] at hh
  simpa only [ru _ (Fin.isLt _)] using hh
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleRaw OMA.ShuffleColumns OMA.ShuffleSymmetry OMA.ShuffleAllocation OMA.ShuffleSparse
theorem len_addPairs (ps : List (ℕ×ℕ)) (v : ℕ) : (addPairs ps v).length≤ps.length+1 := by
  induction ps generalizing v with
  | nil => simp [addPairs];split <;> simp
  | cons a ps ih =>
    obtain ⟨x,y⟩:=a
    simp only [addPairs,List.length_cons]
    exact Nat.succ_le_succ (ih _)
theorem len_addMaps (ps : List ℕ) (f g : ℕ→ℕ) :
    (addLayers (ps.map f) (ps.map g) 0).length≤ps.length+1 := by
  simpa [addLayers] using len_addPairs ((ps.map f).zip (ps.map g)) 0
theorem traceOuter_len (e d o : ℕ) (ps : List ℕ) : (traceOuter e d o ps).length≤ps.length+o := by
  induction o generalizing ps with
  | zero => simp [traceOuter]
  | succ o ih =>
    unfold traceOuter
    apply (ih _).trans
    have hh:=len_addMaps ps (fun v=>projectBit (e+d+2*(o+1)-1) o false (projectBit (e+d+2*(o+1)) (e+d+2*(o+1)-1) false v))
      (fun v=>projectBit (e+d+2*(o+1)-1) o true (projectBit (e+d+2*(o+1)) (e+d+2*(o+1)-1) true v))
    exact (Nat.add_le_add_right hh _).trans (by omega)
theorem traceInner_len (d e o : ℕ) (ps : List ℕ) : (traceInner d e o ps).length≤ps.length+o := by
  induction o generalizing ps with
  | zero => simp [traceInner]
  | succ o ih =>
    unfold traceInner
    apply (ih _).trans
    have hh:=len_addMaps ps (fun v=>projectBit (d+e+2*(o+1)-1) (e+o) false (projectBit (d+e+2*(o+1)) (e+2*o+1) false v))
      (fun v=>projectBit (d+e+2*(o+1)-1) (e+o) true (projectBit (d+e+2*(o+1)) (e+2*o+1) true v))
    exact (Nat.add_le_add_right hh _).trans (by omega)
def wordAddress (n : ℕ) : Word n ↪ Fin (2^n) where
  toFun x:=⟨packed (List.ofFn x) 0,rawBound x⟩
  inj' := by
    intro x y he
    have a:=packed_marked (List.ofFn x)
    have b:=packed_marked (List.ofFn y)
    simp only [List.length_ofFn] at a b
    exact List.ofFn_injective (packed_injective (a.symm.trans ((congrArg (2^n+·) (congrArg Fin.val he)).trans b)))
def splitWord (g D : ℕ) (hD : D≤g) : Word g ↪ Fin (2^(g-D))×Fin (2^D) where
  toFun x:=let q:=(wordAddress g x).val
           (⟨q/2^D,by
             apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
             rw [←pow_add,Nat.sub_add_cancel hD]
             exact (wordAddress g x).isLt⟩,⟨q%2^D,Nat.mod_lt _ (by positivity)⟩)
  inj' := by
    intro x y he
    apply (wordAddress g).injective
    apply Fin.ext
    have hd:=congrArg (fun (t : Fin (2^(g-D))×Fin (2^D))=>t.1.val) he
    have hm:=congrArg (fun (t : Fin (2^(g-D))×Fin (2^D))=>t.2.val) he
    have hx:=Nat.mod_add_div (wordAddress g x).val (2^D)
    have hy:=Nat.mod_add_div (wordAddress g y).val (2^D)
    dsimp at hd hm
    rw [hd,hm] at hx
    exact hx.symm.trans hy
theorem nearPiece_general (bs : List Bit) (e g o D w ub tb wt scale seed : ℕ)
    (cols : ℕ→List ℕ) (hD : D≤g) (hub:0<ub) (hw:0<w)
    (he : e+ub+(1+o)≤w) (hd : (g-D)+(D+tb+(1+o))≤w)
    (hlen : ∀ p<2^(g-D),(cols p).length≤1+o)
    (hcover : ∀ (r : Word e) (q : Word g),
      nearNat (ambient bs) o (List.ofFn r) (List.ofFn q) ≤
      planeValue (cols ((wordAddress g q).val/2^D))
        (((wordAddress g q).val%2^D)*2^e+(wordAddress e r).val))
    (ok : pieceCheck e D (g-D) w ub tb wt scale seed (tracedTile bs e g o D) cols=true) :
    IntegerSchur (fun (r : Word e) (q : Word g)=>nearNat (ambient bs) o (List.ofFn r) (List.ofFn q)) wt scale := by
  have H := pieceCheck_sound e D (g-D) w ub tb (1+o) wt scale seed (tracedTile bs e g o D) cols
    hub hw he hd (fun p hp=>⟨traceOuter_len _ _ _ _,hlen p hp⟩) ok
  apply integer_transpose (fun (q : Word g) (r : Word e)=>nearNat (ambient bs) o (List.ofFn r) (List.ofFn q))
  apply integerSchur_submatrix _ _ (splitWord g D hD) (wordAddress e) wt scale _ H
  intro q r
  exact Nat.le_min.mpr ⟨near_tile_entry bs e g o D r q,hcover r q⟩
def innerPieceCheck (bs : List Bit) (e g o D w ub tb wt scale seed : ℕ) :=
  pieceCheck e D (g-D) w ub tb wt scale seed (tracedTile bs e g o D) (innerTile bs e g o D)
theorem innerPiece_sound (bs : List Bit) (e g o D w ub tb wt scale seed : ℕ)
    (hD : D≤g) (hub:0<ub) (hw:0<w)
    (he : e+ub+(1+o)≤w) (hd : (g-D)+(D+tb+(1+o))≤w)
    (ok : innerPieceCheck bs e g o D w ub tb wt scale seed=true) :
    IntegerSchur (fun (r : Word e) (q : Word g)=>nearNat (ambient bs) o (List.ofFn r) (List.ofFn q)) wt scale :=
  nearPiece_general _ _ _ _ _ _ _ _ _ _ _ _ hD hub hw he hd
    (fun p _=>traceInner_len _ _ _ _) (near_tile_inner _ _ _ _ _) ok
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def IsBitReindex (F : ℕ → ℕ) := ∀ i, ∃ j, ∀ v, (F v).testBit i = v.testBit j
private theorem reindex_comp {F G : ℕ → ℕ} (f : IsBitReindex F) (g : IsBitReindex G) :
    IsBitReindex (fun x => F (G x)) := by
  intro i
  obtain ⟨j,hj⟩:=f i
  obtain ⟨k,hk⟩:=g j
  exact ⟨k,fun v=>(hj (G v)).trans (hk v)⟩
def swapLanesGood (N a b : ℕ) : Bool :=
  if a=b then true else
    let i:=min a b
    let k:=max a b
    let m:=transposePlace N i &&& (lowMask (2^N) ^^^ transposePlace N k)
    (m &&& (m <<< (2^k-2^i))) == 0
private theorem xorExchange (m d : ℕ) (h : m &&& (m <<< d)=0) :
    IsBitReindex (fun x:ℕ => let t:=((x >>> d) ^^^ x) &&& m; (x ^^^ t) ^^^ (t <<< d)) := by
  intro i
  have H:=congrArg (fun z:ℕ => z.testBit i) h
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit] at H
  by_cases a : m.testBit i=true
  · refine ⟨d+i,?_⟩; intro x
    simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
    by_cases b : d ≤ i
    · have c : m.testBit (i-d)=false := by simpa [a,b] using H
      simp [a,b,c] <;> cases x.testBit i <;> cases x.testBit (d+i) <;> rfl
    · simp [a,b] <;> cases x.testBit i <;> cases x.testBit (d+i) <;> rfl
  · have c : m.testBit i=false := by simpa using a
    by_cases b : d ≤ i ∧ m.testBit (i-d)=true
    · refine ⟨i-d,?_⟩; intro x
      simp [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,c,b.1,b.2,
        show d+(i-d)=i by omega]
    · refine ⟨i,?_⟩; intro x
      by_cases dist : d ≤ i
      · have z : m.testBit (i-d)=false := by cases e:m.testBit (i-d) <;> simp_all
        simp [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,c,dist,z]
      · simp [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,c,dist]
theorem swapIndex_reindex (N a b : ℕ) (ok : swapLanesGood N a b=true) :
    IsBitReindex (swapIndexBits N a b) := by
  by_cases h : a=b
  · exact fun i=>⟨i,by simp [swapIndexBits,h]⟩
  · simp only [swapLanesGood,if_neg h,beq_iff_eq] at ok
    change IsBitReindex (fun x => swapIndexBits N a b x)
    simp only [swapIndexBits,if_neg h]
    exact xorExchange _ _ ok
def reverseLanesGood (N start len : ℕ) :=
  (List.range (len/2)).all fun i=>swapLanesGood N (start+i) (start+len-1-i)
private theorem list_reindex (l : List ℕ) (F : ℕ→ℕ→ℕ) (h : ∀ i∈l, IsBitReindex (F i)) :
    IsBitReindex (fun x=>l.foldl (fun u i=>F i u) x) := by
  induction l with
  | nil => exact fun i=>⟨i,fun _=>rfl⟩
  | cons a t ih =>
    exact reindex_comp (ih (fun i hi=>h i (by simp [hi]))) (h a (by simp))
theorem reverseIndex_reindex (N start len : ℕ) (ok : reverseLanesGood N start len=true) :
    IsBitReindex (reverseIndexBlock N start len) := by
  exact list_reindex _ _ (fun i hi=>swapIndex_reindex _ _ _ (List.all_eq_true.mp ok i hi))
def transposeLanesGood (e d : ℕ) :=
  reverseLanesGood (e+d) 0 d && reverseLanesGood (e+d) d e && reverseLanesGood (e+d) 0 (e+d)
theorem transpose_reindex (e d : ℕ) (ok : transposeLanesGood e d=true) :
    IsBitReindex (transposeBits e d) := by
  simp only [transposeLanesGood,Bool.and_eq_true] at ok
  let f:=reverseIndexBlock (e+d) 0 d
  let g:=reverseIndexBlock (e+d) d e
  let h:=reverseIndexBlock (e+d) 0 (e+d)
  exact reindex_comp (F:=h) (G:=fun x=>g (f x)) (reverseIndex_reindex _ _ _ ok.2)
    (reindex_comp (F:=g) (G:=f) (reverseIndex_reindex _ _ _ ok.1.2) (reverseIndex_reindex _ _ _ ok.1.1))
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
theorem transposePlace_bit (N k i : ℕ) (hk : k < N) (hi : i < 2^N) :
    (transposePlace N k).testBit i = i.testBit k := by
  let w:=2^(k+1)
  let t:=2^k
  let q:=i/w
  let r:=i%w
  have hw : w=t+t := by simp [w,t,pow_succ];omega
  have wp : 0<w := by dsimp [w];positivity
  have hr : r<w := Nat.mod_lt _ wp
  have eq : q*w+r=i := Nat.div_add_mod' i w
  have ep : 2^(N-(k+1))*w=2^N := by
    dsimp [w];rw [←pow_add];congr 1;omega
  have hq : q < 2^(N-(k+1)) := (Nat.div_lt_iff_lt_mul wp).mpr (by simpa only [ep] using hi)
  have lm : lowMask t < 2^t := by
    simp only [lowMask,Nat.one_shiftLeft]
    have p : 0<2^t := by positivity
    omega
  have bound : lowMask t <<< t < 2^w := by
    rw [Nat.shiftLeft_eq,hw,pow_add]
    exact Nat.mul_lt_mul_of_pos_right lm (by positivity)
  have H := repeatWord_bit (lowMask t <<< t) w (N-(k+1)) q r bound hr
  rw [eq,if_pos hq] at H
  have J : i.testBit k=r.testBit k := by
    rw [←eq,Nat.mul_comm q w]
    exact (Nat.testBit_two_pow_mul_add q hr k).trans (if_pos (by omega))
  change (repeatWord (lowMask t <<< t) w (N-(k+1))).testBit i=_
  rw [H,J,Nat.testBit_shiftLeft]
  by_cases small : r<t
  · have K:=Nat.testBit_lt_two_pow (i:=k) small
    simp [show ¬r ≥ t by omega,K]
  · have K:=Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (i:=k) (by exact Nat.le_of_not_gt small) hr
    simp [lowMask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,Nat.le_of_not_gt small,K,
      show r-t<t by omega]
theorem address_concat_bit (q r e j : ℕ) (hr : r < 2^e) :
    (q*2^e+r).testBit j = if j<e then r.testBit j else q.testBit (j-e) := by
  rw [Nat.mul_comm q]
  exact Nat.testBit_two_pow_mul_add q hr j
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def transposeCoordinate (e d j : ℕ) := if j<d then e+j else j-d
def transposeShapeOK (e d : ℕ) :=
  let n:=e+d
  let full:=lowMask (2^n)
  transposeLanesGood e d && (transposeBits e d full == full) &&
    (List.range n).all (fun j=>transposeBits e d (transposePlace n j) ==
      transposePlace n (transposeCoordinate e d j))
theorem transposeBits_correct (e d v q r : ℕ) (hq : q<2^d) (hr : r<2^e)
    (ok : transposeShapeOK e d=true) :
    (transposeBits e d v).testBit (q*2^e+r)=v.testBit (r*2^d+q) := by
  let N:=e+d
  let dest:=q*2^e+r
  let src:=r*2^d+q
  have hd : dest < 2^N := by
    have H:=Nat.mul_le_mul_right (2^e) (show q+1≤2^d by omega)
    dsimp [dest,N];rw [pow_add,Nat.mul_comm (2^e)];rw [Nat.add_mul,one_mul] at H;omega
  have hs : src < 2^N := by
    have H:=Nat.mul_le_mul_right (2^d) (show r+1≤2^e by omega)
    dsimp [src,N];rw [pow_add];rw [Nat.add_mul,one_mul] at H;omega
  simp only [transposeShapeOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨j,hj⟩:=transpose_reindex e d ok.1.1 dest
  have Hj:=hj (lowMask (2^N))
  rw [ok.1.2] at Hj
  simp only [lowMask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one] at Hj
  have jl : j<2^N := by
    change decide (dest < 2^N) = decide (j < 2^N) at Hj
    simpa [hd] using Hj.symm
  have eq : j=src := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases small : k<N
    · have hpos : transposeCoordinate e d k<N := by
        dsimp [transposeCoordinate,N] at *;split <;> omega
      have hh:=hj (transposePlace N k)
      rw [ok.2 k small, transposePlace_bit _ _ _ hpos hd, transposePlace_bit _ _ _ small jl] at hh
      rw [←hh]
      dsimp [src,dest]
      rw [address_concat_bit _ _ _ _ hr,address_concat_bit _ _ _ _ hq]
      by_cases h : k<d
      · simp [transposeCoordinate,h]
      · have hk : k-d<e := by dsimp [N] at small;omega
        simp [transposeCoordinate,h,hk]
    · have h:=Nat.pow_le_pow_right (n:=2) (by decide) (show N≤k by omega)
      rw [Nat.testBit_lt_two_pow (jl.trans_le h),Nat.testBit_lt_two_pow (hs.trans_le h)]
  exact (hj v).trans (congrArg (fun t=>v.testBit t) eq)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleRaw OMA.ShuffleColumns
def transposedTiles (bs : List Bit) (e g o D p : ℕ) :=
  (tracedTile bs e g o D p).map (transposeBits e D)
def transposePieceCheck (bs : List Bit) (e g o D w ub tb wt scale seed : ℕ) :=
  pieceCheck e D (g-D) w ub tb wt scale seed (tracedTile bs e g o D) (transposedTiles bs e g o D)
theorem transposedPiece_sound (bs : List Bit) (e g o D w ub tb wt scale seed : ℕ)
    (hD : D≤g) (hub:0<ub) (hw:0<w) (he : e+ub+(1+o)≤w) (hd : (g-D)+(D+tb+(1+o))≤w)
    (shape : transposeShapeOK e D=true) (ok : transposePieceCheck bs e g o D w ub tb wt scale seed=true) :
    IntegerSchur (fun (r : Word e) (q : Word g)=>nearNat (ambient bs) o (List.ofFn r) (List.ofFn q)) wt scale := by
  apply nearPiece_general bs e g o D w ub tb wt scale seed (transposedTiles bs e g o D) hD hub hw he hd _ _ ok
  · intro p _
    simpa [transposedTiles,tracedTile] using traceOuter_len e D o [twin bs (o+e) (g+o) (o+e) 0 (D+o) p]
  · intro r q
    let Q:=(wordAddress g q).val
    let R:=(wordAddress e r).val
    change _ ≤ planeValue ((tracedTile bs e g o D (Q/2^D)).map (transposeBits e D)) ((Q%2^D)*2^e+R)
    rw [plane_map_read _ _ _ _ (fun v=>transposeBits_correct e D v (Q%2^D) R (Nat.mod_lt _ (by positivity)) (wordAddress e r).isLt shape)]
    exact near_tile_entry _ _ _ _ _ _ _
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns
abbrev NearBlock (j g wt : ℕ) :=
  IntegerSchur (fun (r : Word (2*j+g-28)) (q : Word g)=>
    nearNat (ambient runningBits) (28-j-g) (List.ofFn r) (List.ofFn q)) wt 10000
def safeShape (j g D u t : ℕ) :=
  let e:=2*j+g-28
  let o:=28-j-g
  decide (D≤g ∧ 0<u ∧ e+u+(1+o)≤96 ∧ (g-D)+(D+t+(1+o))≤96)
def testTransposed (j g D u t wt : ℕ) :=
  let e:=2*j+g-28
  let o:=28-j-g
  safeShape j g D u t && transposeShapeOK e D &&
    transposePieceCheck runningBits e g o D 96 u t wt 10000 (rowWeights j g u)
def testInner (j g D u t wt : ℕ) :=
  let e:=2*j+g-28
  let o:=28-j-g
  safeShape j g D u t && innerPieceCheck runningBits e g o D 96 u t wt 10000 (rowWeights j g u)
theorem certifyTransposed (j g D u t wt : ℕ) (ok : testTransposed j g D u t wt=true) : NearBlock j g wt := by
  simp only [testTransposed,safeShape,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hD,hu,he,hd⟩,hs⟩,h⟩:=ok
  exact transposedPiece_sound _ _ _ _ _ _ _ _ _ _ _ hD hu (by decide) he hd hs h
theorem certifyInner (j g D u t wt : ℕ) (ok : testInner j g D u t wt=true) : NearBlock j g wt := by
  simp only [testInner,safeShape,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hD,hu,he,hd⟩,h⟩:=ok
  exact innerPiece_sound _ _ _ _ _ _ _ _ _ _ _ hD hu (by decide) he hd h
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleSymmetry OMA.ShuffleBitDP
def revCode : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x => 2*revCode n (x % 2^n) + (1 - (x/2^n)%2)
def revMask : ℕ → ℕ → ℕ
  | 0,v => v &&& 1
  | n+1,v =>
    if v=0 then 0 else if v=lowMask (2^(n+1)) then v else
      revMask n (projectBit (n+1) 0 true v) |||
        (revMask n (projectBit (n+1) 0 false v) <<< (2^n))
theorem revCode_lt (n x : ℕ) : revCode n x < 2^n := by
  induction n generalizing x with
  | zero => simp [revCode]
  | succ n ih =>
    simp only [revCode,pow_succ]
    have h := ih (x%2^n)
    omega
theorem revMask_bound (n v : ℕ) : revMask n v < 2^(2^n) := by
  induction n generalizing v with
  | zero =>
    simp only [revMask,pow_zero,pow_one]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  | succ n ih =>
    rw [revMask]
    split_ifs with h0 h1
    · positivity
    · rw [h1,lowMask,Nat.one_shiftLeft]
      have h : 0<2^(2^(n+1)) := by positivity
      omega
    · apply Nat.or_lt_two_pow
      · exact lt_of_lt_of_le (ih _) (Nat.pow_le_pow_right (n:=2) (by decide) (by rw [pow_succ];omega))
      · have h:=lane_shift_bound _ (2^n) (2^n) (ih (projectBit (n+1) 0 false v))
        simpa only [pow_succ,←two_mul,Nat.mul_comm] using h
theorem revMask_bit (n v q : ℕ) (hq : q<2^n) :
    (revMask n v).testBit q = v.testBit (revCode n q) := by
  induction n generalizing q v with
  | zero =>
    have hq0 : q=0 := by simpa using hq
    simp [revMask,revCode,hq0,Nat.testBit_and]
  | succ n ih =>
    let k:=2^n
    have pos : 0<k := by dsimp [k];positivity
    have h2 : q<2*k := by simpa only [k,pow_succ,Nat.mul_comm] using hq
    rw [revMask]
    split_ifs with h0 h1
    · simp [h0]
    · rw [h1]
      simp only [lowMask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hq,revCode_lt,decide_true]
    · by_cases less : q<k
      · have h := ih (projectBit (n+1) 0 true v) q less
        have p := project_bit_any (n+1) 0 v 0 (revCode n q) true (by decide) (by simpa using revCode_lt n q)
        simp only [pow_zero,mul_one,Nat.add_zero,Bool.toNat_true] at p
        simp only [Nat.testBit_or,Nat.testBit_shiftLeft,show ¬2^n≤q by exact Nat.not_le.mpr less,
          decide_false,Bool.false_and,Bool.or_false]
        rw [h,p]
        have hless : q<2^n := less
        simp [revCode,Nat.mod_eq_of_lt hless,Nat.div_eq_of_lt hless,Nat.mul_comm]
      · let r:=q-k
        have hr : r<k := by dsimp [r];omega
        have eq : q=r+k := by dsimp [r];omega
        have outside := Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le (revMask_bound n (projectBit (n+1) 0 true v))
            (Nat.pow_le_pow_right (n:=2) (by decide) (show 2^n≤q by omega)))
        have h:=ih (projectBit (n+1) 0 false v) r hr
        have p := project_bit_any (n+1) 0 v 0 (revCode n r) false (by decide) (by simpa using revCode_lt n r)
        simp only [pow_zero,mul_one,Nat.add_zero,Bool.toNat_false,Nat.zero_mul] at p
        have qm : q%k=r := by rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt hr]
        have qd : q/k=1 := by rw [eq,Nat.add_div_right _ pos,Nat.div_eq_of_lt hr]
        simp only [Nat.testBit_or,outside,Bool.false_or,Nat.testBit_shiftLeft,show 2^n≤q by omega,
          decide_true,Bool.true_and]
        change (revMask n (projectBit (n+1) 0 false v)).testBit r = _
        rw [h,p]
        change _=v.testBit (2*revCode n (q%k)+(1-(q/k)%2))
        simp [qm,qd,Nat.mul_comm]
theorem revCode_list (xs : List Bit) :
    revCode xs.length (packed xs 0) = packed (revFlip xs) 0 := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    have hr := OMA.ShuffleBitDP.rawBound xs
    rw [List.length_cons,revCode,raw_cons,Nat.mul_add_mod',Nat.mod_eq_of_lt hr,
      Nat.mul_comm b.val (2^xs.length),Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hr,Nat.add_zero,ih]
    simp only [revFlip,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      OMA.ShuffleRaw.raw_append,List.length_cons,List.length_nil,Nat.zero_add,pow_one]
    fin_cases b <;> simp [OMA.ShuffleSymmetry.flip,packed] <;> ring
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper
theorem address_dot_le {C : Type*} [Fintype C] (n : ℕ) (address : C ↪ Fin n)
    (a f : C → ℕ) (A F : ℕ → ℕ)
    (ha : ∀ c, a c ≤ A (address c).val) (hf : ∀ c, f c ≤ F (address c).val) :
    (∑ c, a c*f c) ≤ ∑ t ∈ Finset.range n, A t*F t := by
  calc
    _ ≤ ∑ c, A (address c).val * F (address c).val :=
      Finset.sum_le_sum fun c _=>Nat.mul_le_mul (ha c) (hf c)
    _ ≤ ∑ t : Fin n, A t.val * F t.val :=
      sum_injected_le address (fun t=> A t.val * F t.val)
    _ = _ := Fin.sum_univ_eq_sum_range (fun t=> A t*F t) n
theorem address_planes_le {C : Type*} [Fintype C] (d i : ℕ) (address : C ↪ Fin (2^d))
    (ms ps : List ℕ) (a f : C→ℕ)
    (ha : ∀ c, a c ≤ planeValue ms (i*2^d+(address c).val))
    (hf : ∀ c, f c ≤ planeValue ps (address c).val) :
    (∑ c, a c*f c) ≤ ∑ t ∈ Finset.range (2^d), planeValue ms (i*2^d+t)*planeValue ps t :=
  address_dot_le _ address a f _ _ ha hf
theorem address_multiProduct_le {C : Type*} [Fintype C] (e d w i : ℕ)
    (address : C ↪ Fin (2^d)) (ms ps : List ℕ) (a f : C→ℕ)
    (hp : ∀ p∈ps, p<2^(2^d)) (hm : ∀ m∈ms, m<2^(2^(e+d))) (hi : i<2^e)
    (hw : d+ps.length+ms.length≤w)
    (ha : ∀ c, a c ≤ planeValue ms (i*2^d+(address c).val))
    (hf : ∀ c, f c ≤ planeValue ps (address c).val) :
    (∑ c, a c*f c) ≤ wideDigit w (multiProduct e d w ps ms) i := by
  rw [multiProduct_digit _ _ _ _ _ hp hm hw _ hi]
  exact address_planes_le _ _ address ms ps a f ha hf
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleSymmetry OMA.ShuffleRaw
def codedWeights (n b seed : ℕ) := weightPlanes n b b (clip (b*2^n) seed)
def facing (rev : Bool) (n i : ℕ) := if rev then revCode n i else i
def orientedWeights (rev : Bool) (n b seed : ℕ) :=
  if rev then (codedWeights n b seed).map (revMask n) else codedWeights n b seed
def weightValue (rev : Bool) (n b seed i : ℕ) :=
  wideDigit b (clip (b*2^n) seed) (facing rev n i)
theorem orientedBound (rev : Bool) (n b seed : ℕ) (hb : 0<b) (p : ℕ) (hp:p∈orientedWeights rev n b seed) :
    p<2^(2^n) := by
  cases rev
  · exact weightPlanes_bound _ _ _ _ hb (clip_lt _ _) p hp
  · obtain ⟨x,_,rfl⟩:=List.mem_map.mp hp
    exact revMask_bound _ _
theorem orientedLen (rev : Bool) (n b seed : ℕ) : (orientedWeights rev n b seed).length=b := by
  cases rev <;> simp [orientedWeights,codedWeights,weightPlanes_size]
theorem orientedRead (rev : Bool) (n b seed i : ℕ) (hb:0<b) (hi:i<2^n) :
    planeValue (orientedWeights rev n b seed) i=weightValue rev n b seed i := by
  have digit (j : ℕ) (hj:j<2^n) : planeValue (codedWeights n b seed) j=wideDigit b (clip (b*2^n) seed) j := by
    rw [codedWeights,weightPlanes_read _ _ _ _ _ hb le_rfl hj (clip_lt _ _),Nat.mod_eq_of_lt]
    exact Nat.mod_lt _ (by positivity)
  cases rev with
  | false => exact digit i hi
  | true =>
    change planeValue ((codedWeights n b seed).map (revMask n)) i=_
    rw [plane_map_read _ _ _ _ (fun x=>revMask_bit n x i hi)]
    exact digit _ (revCode_lt _ _)
def sidePage (bs : List Bit) (rev : Bool) (e d o D w ib ob input output lhs rhs p : ℕ) :=
  let ms:=innerTile bs e d o D p
  if ms.all (· == 0) then true else
    let ps:=orientedWeights rev e ib input
    let value:=multiProduct D e w ps (clipPlanes (D+e) ms)
    testSegment (fun l=>decide (lhs*wideDigit w value l ≤ rhs*weightValue rev d ob output (p*2^D+l))) 0 (2^D)
theorem sidePages_sound (bs : List Bit) (rev : Bool) (e d o D w ib ob input output lhs rhs : ℕ)
    (hD:D≤d) (hib : 0 < ib) (hw:e+ib+(1+o)≤w)
    (H:∀ p<2^(d-D),sidePage bs rev e d o D w ib ob input output lhs rhs p=true)
    (q : Word d) : lhs*(∑ r : Word e, nearNat (ambient bs) o (List.ofFn r) (List.ofFn q)*
      weightValue rev e ib input ((wordAddress e r).val)) ≤ rhs*weightValue rev d ob output ((wordAddress d q).val) := by
  let Q:=(wordAddress d q).val
  let p:=Q/2^D
  let l:=Q%2^D
  let ms:=innerTile bs e d o D p
  let ps:=orientedWeights rev e ib input
  have hp : p<2^(d-D) := ((splitWord d D hD q).1).isLt
  have hl : l<2^D := Nat.mod_lt _ (by positivity)
  have ex : p*2^D+l=Q := by simp [p,l,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have entry (r : Word e) : nearNat (ambient bs) o (List.ofFn r) (List.ofFn q) ≤
      planeValue ms (l*2^e+(wordAddress e r).val) := near_tile_inner _ _ _ _ _ _ _
  have ok:=H p hp
  by_cases z : ms.all (· == 0)=true
  · have zero (r : Word e) : nearNat (ambient bs) o (List.ofFn r) (List.ofFn q)=0 := by
      have hh:=entry r
      rw [planeZero _ _ z] at hh
      omega
    simp [zero]
  change (if ms.all (· == 0) then true else testSegment (fun a=>decide
    (lhs*wideDigit w (multiProduct D e w ps (clipPlanes (D+e) ms)) a ≤
    rhs*weightValue rev d ob output (p*2^D+a))) 0 (2^D))=true at ok
  rw [if_neg z] at ok
  have result:=ofSegment ok l (Nat.zero_le _) (by simpa using hl)
  simp only [decide_eq_true_eq,ex] at result
  apply Nat.le_trans _ result
  apply Nat.mul_le_mul_left
  apply address_multiProduct_le D e w l (wordAddress e) (clipPlanes (D+e) ms) ps
    _ _ (orientedBound _ _ _ _ hib) (clipPlanes_bound _ _) hl
  · have hm : ms.length≤1+o := traceInner_len _ _ _ _
    simp only [clipPlanes,List.length_map,ps,orientedLen]
    omega
  · intro r
    rw [clipPlanes_read _ _ _ (by rw [pow_add];exact join_bound _ _ _ _ hl (wordAddress e r).isLt)]
    exact entry r
  · intro r
    exact (orientedRead _ _ _ _ _ hib (wordAddress e r).isLt).ge
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleRaw OMA.ShuffleColumns OMA.ShuffleSymmetry
def seedValue (rev : Bool) (n b seed : ℕ) (x : Word n) :=
  weightValue rev n b seed (wordAddress n x).val
theorem seed_reflect (n b seed : ℕ) (x : Word n) :
    seedValue true n b seed (flipWord x)=seedValue false n b seed x := by
  have hh:=revCode_list (List.ofFn (flipWord x))
  rw [List.length_ofFn,ofFn_flipWord,revFlip_invol] at hh
  change wideDigit b (clip (b*2^n) seed) (revCode n (packed (List.ofFn (flipWord x)) 0))=_
  rw [ofFn_flipWord,hh]
  rfl
def checkPositive (n b seed : ℕ) :=
  testSegment (fun i=>decide (0<weightValue false n b seed i)) 0 (2^n)
theorem pairSides_sound (bs : List Bit) (dual : revFlip (ambient bs)=ambient bs)
    (e g o Dr Dc w ub vb b u v wt scale : ℕ)
    (hr:Dr≤e) (hc:Dc≤g) (hu:0<ub) (hv:0<vb)
    (wr:g+vb+(1+o)≤w) (wc:e+ub+(1+o)≤w)
    (pos:checkPositive g vb v=true)
    (row:RangeCover (sidePage bs true g e o Dr w vb ub v u 1 b) 0 (2^(e-Dr)))
    (col:RangeCover (sidePage bs false e g o Dc w ub vb u v (scale^2*b) (wt^2)) 0 (2^(g-Dc))) :
    IntegerSchur (fun (r : Word e) (q : Word g)=>nearNat (ambient bs) o (List.ofFn r) (List.ofFn q)) wt scale := by
  have R:=sidePages_sound bs true g e o Dr w vb ub v u 1 b hr hv wr
    (fun p hp=>row p (Nat.zero_le _) (by simpa using hp))
  have C:=sidePages_sound bs false e g o Dc w ub vb u v (scale^2*b) (wt^2) hc hu wc
    (fun p hp=>col p (Nat.zero_le _) (by simpa using hp))
  apply OMA.ShuffleSparse.integerSchur_of_two_vectors _
    (seedValue false g vb v) (fun r=>b*seedValue false e ub u r) wt scale
  · intro q
    exact of_decide_eq_true (ofSegment pos _ (Nat.zero_le _) (by simpa using (wordAddress g q).isLt))
  · intro r
    have hh:=R (flipWord r)
    change 1*(∑ q : Word g,nearNat (ambient bs) o (List.ofFn q) (List.ofFn (flipWord r))*seedValue true g vb v q) ≤
      b*seedValue true e ub u (flipWord r) at hh
    rw [one_mul,seed_reflect, ←(wordEquiv g).sum_comp (fun q=>nearNat (ambient bs) o (List.ofFn q) (List.ofFn (flipWord r))*seedValue true g vb v q)] at hh
    change (∑ q : Word g,nearNat (ambient bs) o (List.ofFn (flipWord q)) (List.ofFn (flipWord r))*seedValue true g vb v (flipWord q)) ≤ _ at hh
    simp only [seed_reflect,ofFn_flipWord,near_reflect _ _ _ _ dual] at hh
    exact hh
  · intro q
    have hh:=C q
    change (scale^2*b)*(∑ r : Word e,nearNat (ambient bs) o (List.ofFn r) (List.ofFn q)*seedValue false e ub u r) ≤ _ at hh
    rw [Nat.mul_assoc,Finset.mul_sum] at hh
    simpa only [Nat.mul_left_comm b,seedValue] using hh
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def weights12D15S0 : ℕ := repeatWord 1 2 11 + weightIncrements 2 54 0x1c42a20310c4244088843083108880a08084223108431088c1038822310c8922222231088c422210a20c422222493083040888422210c4310a208430831088a080c420409c80
def weights12D15S1 : ℕ := repeatWord 1 2 15 + weightIncrements 2 491 0x1c0200c20843020259b000ce0c20ef226c0c8fb08208323eaeba88c8fa70ed43340c42a82034d8b8aa8ffbbaa682bb2d8338350810323ec20820c8fabaeab0eb8fead2ff92cebbbab63ba6a02cebab0ec20820eeecfabfeb4aa8ffbbaa4fabaff98ebabffffffd7ffabfea234a93eaffa42323ea8ffa5ffd75efabfe913e96ca917933ba362e2b98ffbbaa8834d434a93eaffa88c8fa2223bab108080c1034ac42040c8fa228820834a93eaffa42323e422234ac4148e903020323e88a20a080c8f2ba2323e422234aa43e96ca9248434a93eafd6908c8f908affa5fffd7beaffa44fa5b2a45e4bba88323e88a20e42454aaa5eaffa42321790888d2b10522983a2323e8434aa43e96ca9248891034ac420822310523e4228820832263ab0ec4310a0200c080a8afbbaa834b60ce0a6a0080200cd02b10810323ec20820d2a4fabfea2323eb42b108080c080c8fa228826700c20ecd4033500
def weights13D14S0 : ℕ := repeatWord 1 2 12 + weightIncrements 2 294 0x1c4223082882221088a20c431091022322488c8922210c422310888422210842231088924889102231082088c89222224922210c4222108888932222108422310b103082083224c20c8c8ad21090808080c8922222492b488924a942488934a9210c8924824aa92aa2488ad24c884310ad24d34a20ad310ad3224820842083108884223224888888490910892488888892488c42108892492488c892108852248842249249210c4223108892492488c892222223224924422492228821084223108888a102040889249248888924888888a424422492222222222222108422310a20c42224922210c4223108892492488c8922249249322488889248884310c42440889222488c8922210c422208210888421088c42224c891022310a20c42224922210c422208210c20d20
def weights13D14S1 : ℕ := repeatWord 1 2 14 + weightIncrements 2 418 0x7008030824c8a04030824a43232284093230202a0400d6a00ec20b60d2bab0843babfe63ae88d8ec20c8fb0820834d3eaffa88c8fad0d43382b10ed8eeefea2b4affaeecfba082d83bbc8aa0eeaffefabfebabfebbeffa5faffefabaebc8eaffa5faffefabfe88d34fabaea90fb23eaebffa4affb4ac8fb08323ec20820c8fabfea43ec8fabaebed3fe88c8fa42032263a90fb0820834a93eaffa2323e8893eaffffb4ffabfebfaffefabfea2323eaebab0ec8fabaffefabfe88c8fb108422323eb3a88208323eaffa2323ec43108080c080c8fb08208323eaebaac3ad0d424080323ec20820c8fabaec4323eafabed3ae88c8fa4203234eea43ec208080d080ca80
def weights14D13S0 : ℕ := repeatWord 1 2 13 + weightIncrements 2 191 0x7420308310d10310a880c4210888431088c103440c4310e20a2088c428202220210a2088c42221091022310a20c42040a20843082e100c20c20c209aa00d210c42b4c20a20ad32248888932210c43109102b4c89223232210c4223040c422304081031088843082e20210c431082084222882221088c89310c4210c208208884223224c4310a20842221084223108892488910223108208884222224922210c42231088932222108422310804025100c4210c431088b1022310a20c425100c4223040810310c89222882082224c888c8922210c4223040c42a20310c8c88431088c102620388308310b44031088c1026900
def weights14D13S1 : ℕ := repeatWord 1 3 13 + weightIncrements 3 611 0x1a20800c20932302020203083bc888eeaa4c8a1024c8c20ef2223bad24ad3b6310eb3bc8820c20ef224080308310d102a100ae88b8feed8eefea223ffebbfefabae88c8fabfea2323ec8fafffffbeaffad2b23eed8eefb3abaebabf5aefbfe97ebfb8eac2baebbecd3cfff5ffffff5affff5ffe96caf5d56b7ff5d6bfabffd7beaffaafff5fad7fafabfea2323eaffa2323e8893eaffffb4ffabfebfeffbeaffa88c8c8c4323eaebafb4ffa2323ec8f92ff5d7beaffa4bffd7fbffd7a5ffd75efabffd7b4f92bffd7ff5d797abfea234a93eaffa42323e4224f92ff5d7beaffa4fa4224fb08323ec20820c8fabaeab0ec8fabafea3e488d34fa420250f30a90323eaffa2323e8893eaebfe63e4affaebbfefabfe88c8fbabb10c8fabaffed3fe88c893083224c20820c8d3b2909308350
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
def testE12D15S0 := sidePage runningBits true 15 11 1 5 96 2 2 weights12D15S1 weights12D15S0 1 256
def testE12D15S1 := sidePage runningBits false 11 15 1 9 96 2 2 weights12D15S0 weights12D15S1 25600000000 887000425249
def testE13D14S0 := sidePage runningBits true 14 12 1 6 96 2 2 weights13D14S1 weights13D14S0 1 128
def testE13D14S1 := sidePage runningBits false 12 14 1 8 96 2 2 weights13D14S0 weights13D14S1 12800000000 857400069681
def testE14D13S0 := sidePage runningBits true 13 13 1 7 96 3 2 weights14D13S1 weights14D13S0 1 128
def testE14D13S1 := sidePage runningBits false 13 13 1 7 96 2 3 weights14D13S0 weights14D13S1 12800000000 895300117209
end OMA.ShuffleWhole
end
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns
inductive NumericalJob where
  | lower (g : ℕ)
  | far (j k u t wt : ℕ)
  | inner (j g d u t wt : ℕ)
  | transposed (j g d u t wt : ℕ)
  | side0 (p : ℕ)
  | side1 (p : ℕ)
  | side2 (p : ℕ)
  | side3 (p : ℕ)
  | side4 (p : ℕ)
  | side5 (p : ℕ)
  deriving DecidableEq
def verifyJob : NumericalJob→Bool
  | .lower i => OMA.ShuffleRedirect.Small.group i
  | .far j k u t wt => classLimit runningBits j k u t wt 10000
  | .inner j g d u t wt => testInner j g d u t wt
  | .transposed j g d u t wt => testTransposed j g d u t wt
  | .side0 p => OMA.ShuffleRaw.testSegment testE12D15S0 p 8
  | .side1 p => OMA.ShuffleRaw.testSegment testE12D15S1 p 8
  | .side2 p => OMA.ShuffleRaw.testSegment testE13D14S0 p 8
  | .side3 p => OMA.ShuffleRaw.testSegment testE13D14S1 p 8
  | .side4 p => OMA.ShuffleRaw.testSegment testE14D13S0 p 8
  | .side5 p => OMA.ShuffleRaw.testSegment testE14D13S1 p 8
def allJobs : Array NumericalJob := #[
  .lower 0,
  .lower 1,
  .lower 2,
  .lower 3,
  .lower 4,
  .lower 5,
  .lower 6,
  .lower 7,
  .lower 8,
  .lower 9,
  .lower 10,
  .lower 11,
  .lower 12,
  .lower 13,
  .lower 14,
  .lower 15,
  .lower 16,
  .lower 17,
  .lower 18,
  .lower 19,
  .lower 20,
  .lower 21,
  .lower 22,
  .lower 23,
  .lower 24,
  .lower 25,
  .lower 26,
  .lower 27,
  .lower 28,
  .lower 29,
  .far 1 0 1 1 26458,
  .far 2 0 1 1 52916,
  .far 2 1 1 1 52916,
  .far 3 0 5 5 92347,
  .far 3 1 5 5 92347,
  .far 4 0 6 7 145075,
  .far 4 1 6 7 145075,
  .far 4 2 6 7 145075,
  .far 5 0 7 8 197746,
  .far 5 1 7 8 197746,
  .far 5 2 7 8 197746,
  .far 6 0 8 10 258101,
  .far 6 1 8 10 258101,
  .far 6 2 8 10 258101,
  .far 6 3 8 10 258101,
  .far 7 0 8 11 327719,
  .far 7 1 8 11 327719,
  .far 7 2 8 11 327719,
  .far 7 3 8 11 327719,
  .far 8 0 8 11 420629,
  .far 8 1 8 11 420629,
  .far 8 2 8 11 420629,
  .far 8 3 8 11 420629,
  .far 8 4 8 11 420629,
  .far 9 0 11 15 498098,
  .far 9 1 11 15 498098,
  .far 9 2 11 15 498098,
  .far 9 3 11 15 498098,
  .far 9 4 11 15 498098,
  .far 10 0 11 15 581418,
  .far 10 1 11 15 581418,
  .far 10 2 11 15 581418,
  .far 10 3 11 15 581418,
  .far 10 4 11 15 581418,
  .far 10 5 11 15 581418,
  .far 11 0 9 14 651808,
  .far 11 1 9 14 651808,
  .far 11 2 9 14 651808,
  .far 11 3 9 14 651808,
  .far 11 4 9 14 651808,
  .far 11 5 9 14 651808,
  .far 12 0 9 14 724839,
  .far 12 1 9 14 724839,
  .far 12 2 9 14 724839,
  .far 12 3 9 14 724839,
  .far 12 4 9 14 724839,
  .far 12 5 9 14 724839,
  .far 12 6 9 14 724839,
  .far 13 0 10 16 746404,
  .far 13 1 10 16 746404,
  .far 13 2 10 16 746404,
  .far 13 3 10 16 746404,
  .far 13 4 10 16 746404,
  .far 13 5 10 16 746404,
  .far 13 6 10 16 746404,
  .far 14 0 10 16 762850,
  .far 14 1 10 16 762850,
  .far 14 2 10 16 762850,
  .far 14 3 10 16 762850,
  .far 14 4 10 16 762850,
  .far 14 5 10 16 762850,
  .far 14 6 10 16 762850,
  .far 14 7 10 16 762850,
  .inner 1 26 20 1 1 26458,
  .inner 2 24 18 1 1 52916,
  .inner 2 25 19 1 1 51962,
  .transposed 3 22 18 1 2 92196,
  .transposed 3 23 19 1 1 84262,
  .inner 3 24 18 1 2 115759,
  .transposed 4 20 16 1 2 141775,
  .transposed 4 21 17 1 1 126886,
  .transposed 4 22 18 2 3 135423,
  .inner 4 23 17 1 2 155564,
  .transposed 5 18 14 1 3 311127,
  .transposed 5 19 15 1 2 167929,
  .transposed 5 20 16 2 3 197241,
  .transposed 6 16 12 1 3 243516,
  .transposed 6 17 13 1 2 221811,
  .transposed 11 6 3 1 6 1079815,
  .transposed 12 4 3 1 7 1147999,
  .transposed 12 5 3 1 5 327262,
  .transposed 13 2 2 1 7 1179661,
  .transposed 13 3 3 1 5 268329,
  .transposed 14 1 1 1 1 0,
  .transposed 5 21 17 1 2 205427,
  .transposed 5 22 16 1 3 276948,
  .transposed 6 18 14 2 4 269850,
  .transposed 6 19 15 2 3 227104,
  .transposed 6 20 16 2 4 223751,
  .transposed 6 21 17 1 3 399750,
  .transposed 7 14 11 1 4 317491,
  .transposed 7 15 12 1 2 251794,
  .transposed 7 16 12 2 4 322272,
  .transposed 7 17 13 2 4 283522,
  .transposed 7 18 14 2 5 297197,
  .transposed 7 19 15 1 4 493964,
  .transposed 7 20 16 1 4 521249,
  .transposed 8 12 9 1 4 411947,
  .transposed 8 13 10 1 3 344094,
  .transposed 8 14 11 2 5 419464,
  .transposed 8 15 12 2 4 297409,
  .transposed 8 16 12 2 5 383940,
  .transposed 8 17 13 2 5 348158,
  .transposed 8 18 14 2 5 365622,
  .transposed 8 19 15 1 4 605641,
  .transposed 9 10 8 1 5 529623,
  .transposed 9 11 8 1 3 394209,
  .transposed 9 12 9 3 7 525478,
  .transposed 9 13 10 1 4 476341,
  .transposed 9 14 11 2 6 451145,
  .transposed 9 15 12 1 4 733553,
  .transposed 9 16 12 2 6 470715,
  .transposed 9 17 13 1 5 724776,
  .transposed 9 18 14 1 5 771363,
  .transposed 10 8 5 1 5 625540,
  .transposed 10 9 6 1 3 315278,
  .transposed 10 10 7 3 8 665854,
  .transposed 10 11 8 1 4 540833,
  .transposed 10 12 9 2 6 538271,
  .transposed 10 13 10 1 5 751399,
  .transposed 10 14 11 2 6 592351,
  .transposed 10 15 12 1 5 842259,
  .transposed 10 16 12 1 5 880228,
  .transposed 10 17 13 1 6 929732,
  .transposed 11 7 4 1 4 289828,
  .transposed 11 8 5 4 10 794580,
  .transposed 11 9 6 1 5 620806,
  .transposed 11 10 7 2 7 658198,
  .transposed 11 11 8 1 5 696563,
  .transposed 11 12 9 3 7 624132,
  .transposed 11 13 10 1 6 955825,
  .transposed 11 14 11 1 6 994385,
  .transposed 11 15 12 1 6 893757,
  .transposed 11 16 12 1 6 960261,
  .transposed 12 6 3 1 7 1332967,
  .transposed 12 7 4 1 5 539352,
  .transposed 12 8 5 4 9 779350,
  .transposed 12 9 6 1 6 699500,
  .transposed 12 10 7 2 8 729586,
  .transposed 12 11 8 1 6 861511,
  .transposed 12 12 9 1 6 1060425,
  .transposed 12 13 10 1 6 940585,
  .transposed 12 14 11 1 7 918967,
  .transposed 13 4 3 1 7 1380471,
  .transposed 13 5 3 1 5 402493,
  .transposed 13 6 3 1 7 1199709,
  .transposed 13 7 4 1 6 679412,
  .transposed 13 8 5 4 10 772345,
  .transposed 13 9 6 1 7 784921,
  .transposed 13 10 7 1 7 997698,
  .transposed 13 11 8 1 7 966954,
  .transposed 13 12 9 1 7 995038,
  .transposed 13 13 10 1 7 914714,
  .transposed 14 0 0 1 7 910000,
  .transposed 14 2 0 1 8 1401321,
  .transposed 14 3 0 1 6 313369,
  .transposed 14 4 3 1 8 1175415,
  .transposed 14 5 3 1 6 518074,
  .transposed 14 6 3 1 8 1180848,
  .transposed 14 7 4 1 7 715263,
  .transposed 14 8 5 1 7 972009,
  .transposed 14 9 6 1 7 859535,
  .transposed 14 10 7 1 8 1035906,
  .transposed 14 11 8 1 8 942020,
  .transposed 14 12 8 1 8 913401,
  .side0 0,
  .side0 8,
  .side0 16,
  .side0 24,
  .side0 32,
  .side0 40,
  .side0 48,
  .side0 56,
  .side1 0,
  .side1 8,
  .side1 16,
  .side1 24,
  .side1 32,
  .side1 40,
  .side1 48,
  .side1 56,
  .side2 0,
  .side2 8,
  .side2 16,
  .side2 24,
  .side2 32,
  .side2 40,
  .side2 48,
  .side2 56,
  .side3 0,
  .side3 8,
  .side3 16,
  .side3 24,
  .side3 32,
  .side3 40,
  .side3 48,
  .side3 56,
  .side4 0,
  .side4 8,
  .side4 16,
  .side4 24,
  .side4 32,
  .side4 40,
  .side4 48,
  .side4 56,
  .side5 0,
  .side5 8,
  .side5 16,
  .side5 24,
  .side5 32,
  .side5 40,
  .side5 48,
  .side5 56]
def jobAt (i : ℕ) := allJobs.getD i (.lower 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem numericalCase (i : Fin 243) : verifyJob (jobAt i.val)=true := by
  fin_cases i <;> decide +kernel
theorem getChecked (job : NumericalJob) (i : Fin 243) (h:jobAt i.val=job) : verifyJob job=true := h ▸ numericalCase i
theorem knownLower (g : ℕ) (i : Fin 243) (h:jobAt i.val=.lower g) :
    OMA.ShuffleRedirect.Small.group g=true := getChecked _ i h
theorem indexedFar (j k u t wt : ℕ) (pos:0<u) (i : Fin 243) (h:jobAt i.val=.far j k u t wt) :
    FarWeightBlock (ambient runningBits) j k wt 10000 :=
  classLimit_sound _ _ _ _ _ _ _ pos (getChecked _ i h)
theorem indexedInner (j g d u t wt : ℕ) (i : Fin 243) (h:jobAt i.val=.inner j g d u t wt) : NearBlock j g wt := certifyInner _ _ _ _ _ _ (getChecked _ i h)
theorem indexedTransposed (j g d u t wt : ℕ) (i : Fin 243) (h:jobAt i.val=.transposed j g d u t wt) : NearBlock j g wt := certifyTransposed _ _ _ _ _ _ (getChecked _ i h)
theorem knownSide0 (p : ℕ) (i : Fin 243) (h:jobAt i.val=.side0 p) : OMA.ShuffleRaw.testSegment testE12D15S0 p 8=true := getChecked _ i h
theorem knownSide1 (p : ℕ) (i : Fin 243) (h:jobAt i.val=.side1 p) : OMA.ShuffleRaw.testSegment testE12D15S1 p 8=true := getChecked _ i h
theorem knownSide2 (p : ℕ) (i : Fin 243) (h:jobAt i.val=.side2 p) : OMA.ShuffleRaw.testSegment testE13D14S0 p 8=true := getChecked _ i h
theorem knownSide3 (p : ℕ) (i : Fin 243) (h:jobAt i.val=.side3 p) : OMA.ShuffleRaw.testSegment testE13D14S1 p 8=true := getChecked _ i h
theorem knownSide4 (p : ℕ) (i : Fin 243) (h:jobAt i.val=.side4 p) : OMA.ShuffleRaw.testSegment testE14D13S0 p 8=true := getChecked _ i h
theorem knownSide5 (p : ℕ) (i : Fin 243) (h:jobAt i.val=.side5 p) : OMA.ShuffleRaw.testSegment testE14D13S1 p 8=true := getChecked _ i h
end OMA.ShuffleWhole

namespace OMA.ShuffleRedirect.Small
open OMA.S_oeis_a384728 OMA.ShuffleFIFOLower OMA.ShuffleFIFOLower.Table
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem groups_ok (g : ℕ) (h:g<30) : group g=true :=
  OMA.ShuffleWhole.knownLower g ⟨g,by omega⟩ (by change OMA.ShuffleWhole.jobAt g = .lower g; interval_cases g <;> decide)
theorem page_ok (j : Fin 69) : page j=true := by
  have hg : j.val/3 < 30 := by omega
  have hm : j.val%3 < 3 := Nat.mod_lt _ (by decide)
  have he : 3*(j.val/3)+j.val%3=j.val := Nat.div_add_mod _ _
  have ok := groups_ok (j.val/3) hg
  unfold group at ok
  have h := List.all_eq_true.mp ok (j.val%3) (List.mem_range.mpr hm)
  rwa [he,if_pos j.isLt] at h
theorem all_rows (i : Fin 4377) : subRow table 17 87381 43690 1640560 1000000 16383 21 i=true := by
  have hp : i.val/64 < 69 := by omega
  have hi : i.val%64 < 64 := Nat.mod_lt _ (by decide)
  have he : i.val/64*64+i.val%64 = i.val := by rw [mul_comm (i.val/64)]; exact Nat.div_add_mod _ _
  have hb : i.val/64*64+i.val%64 < 4377 := by rw [he]; exact i.isLt
  have h := page_ok ⟨i.val/64,hp⟩
  change (List.range 64).all _ = true at h
  have v := List.all_eq_true.mp h (i.val%64) (List.mem_range.mpr hi)
  dsimp only at v
  rw [dif_pos hb] at v
  exact (show (⟨i.val/64*64+i.val%64,hb⟩ : Fin 4377)=i from Fin.ext he) ▸ v

set_option maxRecDepth 8192 in
theorem window (n : ℕ) :
    (1640560:ℕ)^n * 2488 ≤ (16383:ℕ)*1000000^n *
      ∑ d ∈ Finset.range (21+1), numRoots (alternating (n:=n+d)) := by
  change _ * weight table 0 ≤ _
  apply sub_stationary table 17 87381 43690 1640560 1000000 16383 21 0 _ _ all_rows n
  · unfold PhaseCorrect
    decide
  · rfl

theorem block_gap (N : ℕ) : ∃ n ≥ N, 1023^((n+14-1)/14) < numRoots (alternating (n:=n)) := by
  exact OMA.ShuffleStationaryCompare.exists_block_from_window_growth
    (fun n => numRoots (alternating (n:=n))) (p:=1640560) (q:=1000000) (U:=16383)
    (M:=21) (w:=2488) (L:=14) (B:=1023)
    (by decide) (by decide) (by decide) (by decide) (by decide) window N

theorem power_gap (N : ℕ) : ∃ n ≥ N, 1023^n < (numRoots (alternating (n:=n)))^14 := by
  obtain ⟨n,hn,hh⟩ := block_gap N
  refine ⟨n,hn,?_⟩
  have hd := Nat.div_add_mod (n+14-1) 14
  have hm := Nat.mod_lt (n+14-1) (by decide : 0<(14:ℕ))
  have hl : n≤14*((n+14-1)/14) := by omega
  calc
    1023^n ≤ 1023^(14*((n+14-1)/14)) := Nat.pow_le_pow_right (by decide) hl
    _ = (1023^((n+14-1)/14))^14 := by rw [←pow_mul,mul_comm (14:ℕ)]
    _ < _ := Nat.pow_lt_pow_left hh (by decide)
end OMA.ShuffleRedirect.Small
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleRaw
set_option maxRecDepth 16384 in
theorem GramCertified01W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 1 0 26458 10000 :=
  indexedFar 1 0 1 1 26458 (by decide) ⟨30,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified02W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 2 0 52916 10000 :=
  indexedFar 2 0 1 1 52916 (by decide) ⟨31,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified02W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 2 1 52916 10000 :=
  indexedFar 2 1 1 1 52916 (by decide) ⟨32,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified03W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 3 0 92347 10000 :=
  indexedFar 3 0 5 5 92347 (by decide) ⟨33,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified03W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 3 1 92347 10000 :=
  indexedFar 3 1 5 5 92347 (by decide) ⟨34,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified04W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 4 0 145075 10000 :=
  indexedFar 4 0 6 7 145075 (by decide) ⟨35,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified04W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 4 1 145075 10000 :=
  indexedFar 4 1 6 7 145075 (by decide) ⟨36,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified04W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 4 2 145075 10000 :=
  indexedFar 4 2 6 7 145075 (by decide) ⟨37,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified05W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 5 0 197746 10000 :=
  indexedFar 5 0 7 8 197746 (by decide) ⟨38,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified05W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 5 1 197746 10000 :=
  indexedFar 5 1 7 8 197746 (by decide) ⟨39,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified05W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 5 2 197746 10000 :=
  indexedFar 5 2 7 8 197746 (by decide) ⟨40,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified06W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 6 0 258101 10000 :=
  indexedFar 6 0 8 10 258101 (by decide) ⟨41,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified06W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 6 1 258101 10000 :=
  indexedFar 6 1 8 10 258101 (by decide) ⟨42,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified06W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 6 2 258101 10000 :=
  indexedFar 6 2 8 10 258101 (by decide) ⟨43,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified06W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 6 3 258101 10000 :=
  indexedFar 6 3 8 10 258101 (by decide) ⟨44,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified07W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 7 0 327719 10000 :=
  indexedFar 7 0 8 11 327719 (by decide) ⟨45,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified07W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 7 1 327719 10000 :=
  indexedFar 7 1 8 11 327719 (by decide) ⟨46,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified07W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 7 2 327719 10000 :=
  indexedFar 7 2 8 11 327719 (by decide) ⟨47,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified07W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 7 3 327719 10000 :=
  indexedFar 7 3 8 11 327719 (by decide) ⟨48,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified08W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 8 0 420629 10000 :=
  indexedFar 8 0 8 11 420629 (by decide) ⟨49,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified08W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 8 1 420629 10000 :=
  indexedFar 8 1 8 11 420629 (by decide) ⟨50,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified08W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 8 2 420629 10000 :=
  indexedFar 8 2 8 11 420629 (by decide) ⟨51,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified08W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 8 3 420629 10000 :=
  indexedFar 8 3 8 11 420629 (by decide) ⟨52,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified08W04 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 8 4 420629 10000 :=
  indexedFar 8 4 8 11 420629 (by decide) ⟨53,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified09W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 9 0 498098 10000 :=
  indexedFar 9 0 11 15 498098 (by decide) ⟨54,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified09W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 9 1 498098 10000 :=
  indexedFar 9 1 11 15 498098 (by decide) ⟨55,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified09W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 9 2 498098 10000 :=
  indexedFar 9 2 11 15 498098 (by decide) ⟨56,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified09W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 9 3 498098 10000 :=
  indexedFar 9 3 11 15 498098 (by decide) ⟨57,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified09W04 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 9 4 498098 10000 :=
  indexedFar 9 4 11 15 498098 (by decide) ⟨58,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified10W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 10 0 581418 10000 :=
  indexedFar 10 0 11 15 581418 (by decide) ⟨59,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified10W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 10 1 581418 10000 :=
  indexedFar 10 1 11 15 581418 (by decide) ⟨60,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified10W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 10 2 581418 10000 :=
  indexedFar 10 2 11 15 581418 (by decide) ⟨61,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified10W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 10 3 581418 10000 :=
  indexedFar 10 3 11 15 581418 (by decide) ⟨62,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified10W04 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 10 4 581418 10000 :=
  indexedFar 10 4 11 15 581418 (by decide) ⟨63,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified10W05 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 10 5 581418 10000 :=
  indexedFar 10 5 11 15 581418 (by decide) ⟨64,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified11W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 11 0 651808 10000 :=
  indexedFar 11 0 9 14 651808 (by decide) ⟨65,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified11W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 11 1 651808 10000 :=
  indexedFar 11 1 9 14 651808 (by decide) ⟨66,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified11W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 11 2 651808 10000 :=
  indexedFar 11 2 9 14 651808 (by decide) ⟨67,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified11W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 11 3 651808 10000 :=
  indexedFar 11 3 9 14 651808 (by decide) ⟨68,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified11W04 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 11 4 651808 10000 :=
  indexedFar 11 4 9 14 651808 (by decide) ⟨69,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified11W05 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 11 5 651808 10000 :=
  indexedFar 11 5 9 14 651808 (by decide) ⟨70,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified12W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 12 0 724839 10000 :=
  indexedFar 12 0 9 14 724839 (by decide) ⟨71,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified12W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 12 1 724839 10000 :=
  indexedFar 12 1 9 14 724839 (by decide) ⟨72,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified12W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 12 2 724839 10000 :=
  indexedFar 12 2 9 14 724839 (by decide) ⟨73,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified12W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 12 3 724839 10000 :=
  indexedFar 12 3 9 14 724839 (by decide) ⟨74,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified12W04 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 12 4 724839 10000 :=
  indexedFar 12 4 9 14 724839 (by decide) ⟨75,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified12W05 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 12 5 724839 10000 :=
  indexedFar 12 5 9 14 724839 (by decide) ⟨76,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified12W06 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 12 6 724839 10000 :=
  indexedFar 12 6 9 14 724839 (by decide) ⟨77,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified13W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 13 0 746404 10000 :=
  indexedFar 13 0 10 16 746404 (by decide) ⟨78,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified13W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 13 1 746404 10000 :=
  indexedFar 13 1 10 16 746404 (by decide) ⟨79,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified13W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 13 2 746404 10000 :=
  indexedFar 13 2 10 16 746404 (by decide) ⟨80,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified13W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 13 3 746404 10000 :=
  indexedFar 13 3 10 16 746404 (by decide) ⟨81,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified13W04 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 13 4 746404 10000 :=
  indexedFar 13 4 10 16 746404 (by decide) ⟨82,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified13W05 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 13 5 746404 10000 :=
  indexedFar 13 5 10 16 746404 (by decide) ⟨83,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified13W06 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 13 6 746404 10000 :=
  indexedFar 13 6 10 16 746404 (by decide) ⟨84,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W00 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 0 762850 10000 :=
  indexedFar 14 0 10 16 762850 (by decide) ⟨85,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W01 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 1 762850 10000 :=
  indexedFar 14 1 10 16 762850 (by decide) ⟨86,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W02 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 2 762850 10000 :=
  indexedFar 14 2 10 16 762850 (by decide) ⟨87,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W03 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 3 762850 10000 :=
  indexedFar 14 3 10 16 762850 (by decide) ⟨88,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W04 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 4 762850 10000 :=
  indexedFar 14 4 10 16 762850 (by decide) ⟨89,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W05 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 5 762850 10000 :=
  indexedFar 14 5 10 16 762850 (by decide) ⟨90,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W06 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 6 762850 10000 :=
  indexedFar 14 6 10 16 762850 (by decide) ⟨91,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem GramCertified14W07 : OMA.ShuffleUpper.FarWeightBlock (OMA.ShuffleColumns.ambient runningBits) 14 7 762850 10000 :=
  indexedFar 14 7 10 16 762850 (by decide) ⟨92,by decide⟩ (by decide)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleSymmetry OMA.ShuffleCompactAssembly
def exactRows : List (List ℕ) := [[10000], [26458, 26458], [52916, 51962, 52916], [92196, 84262, 115759, 92347], [141775, 126886, 135423, 155564, 145075], [311127, 167929, 197241, 205427, 276948, 197746], [243516, 221811, 269850, 227104, 223751, 399750, 258101], [317491, 251794, 322272, 283522, 297197, 493964, 521249, 327719], [411947, 344094, 419464, 297409, 383940, 348158, 365622, 605641, 420629], [529623, 394209, 525478, 476341, 451145, 733553, 470715, 724776, 771363, 498098], [625540, 315278, 665854, 540833, 538271, 751399, 592351, 842259, 880228, 929732, 581418], [1079815, 289828, 794580, 620806, 658198, 696563, 624132, 955825, 994385, 893757, 960261, 651808], [1147999, 327262, 1332967, 539352, 779350, 699500, 729586, 861511, 1060425, 940585, 918967, 941807, 724839], [1179661, 268329, 1380471, 402493, 1199709, 679412, 772345, 784921, 997698, 966954, 995038, 914714, 925959, 746404], [910000, 0, 1401321, 313369, 1175415, 518074, 1180848, 715263, 972009, 859535, 1035906, 942020, 913401, 946203, 762850]]
def exactBound (j g : ℕ) : ℕ := ((exactRows.getD j []).getD (g-(28-2*j)) 0)
theorem exactBudget : RowBudget exactBound 10000 1023 := by
  intro d
  fin_cases d <;> decide +kernel
theorem farAll (j : Fin 15) : IntegerSchur (fun (c : Word j.val) (r : Word (28-j.val))=>natPair (ambient runningBits) (List.ofFn c) (List.ofFn r)) (exactBound j (28-j)) 10000 := by
  apply far_of_half_weights _ (by decide) (by decide) _ _ _ (by have :=j.isLt; omega)
  intro k hk
  fin_cases j
  · change k≤0 at hk
    interval_cases k
    · exact far_zero _ _
  · change k≤0 at hk
    interval_cases k
    · exact GramCertified01W00
  · change k≤1 at hk
    interval_cases k
    · exact GramCertified02W00
    · exact GramCertified02W01
  · change k≤1 at hk
    interval_cases k
    · exact GramCertified03W00
    · exact GramCertified03W01
  · change k≤2 at hk
    interval_cases k
    · exact GramCertified04W00
    · exact GramCertified04W01
    · exact GramCertified04W02
  · change k≤2 at hk
    interval_cases k
    · exact GramCertified05W00
    · exact GramCertified05W01
    · exact GramCertified05W02
  · change k≤3 at hk
    interval_cases k
    · exact GramCertified06W00
    · exact GramCertified06W01
    · exact GramCertified06W02
    · exact GramCertified06W03
  · change k≤3 at hk
    interval_cases k
    · exact GramCertified07W00
    · exact GramCertified07W01
    · exact GramCertified07W02
    · exact GramCertified07W03
  · change k≤4 at hk
    interval_cases k
    · exact GramCertified08W00
    · exact GramCertified08W01
    · exact GramCertified08W02
    · exact GramCertified08W03
    · exact GramCertified08W04
  · change k≤4 at hk
    interval_cases k
    · exact GramCertified09W00
    · exact GramCertified09W01
    · exact GramCertified09W02
    · exact GramCertified09W03
    · exact GramCertified09W04
  · change k≤5 at hk
    interval_cases k
    · exact GramCertified10W00
    · exact GramCertified10W01
    · exact GramCertified10W02
    · exact GramCertified10W03
    · exact GramCertified10W04
    · exact GramCertified10W05
  · change k≤5 at hk
    interval_cases k
    · exact GramCertified11W00
    · exact GramCertified11W01
    · exact GramCertified11W02
    · exact GramCertified11W03
    · exact GramCertified11W04
    · exact GramCertified11W05
  · change k≤6 at hk
    interval_cases k
    · exact GramCertified12W00
    · exact GramCertified12W01
    · exact GramCertified12W02
    · exact GramCertified12W03
    · exact GramCertified12W04
    · exact GramCertified12W05
    · exact GramCertified12W06
  · change k≤6 at hk
    interval_cases k
    · exact GramCertified13W00
    · exact GramCertified13W01
    · exact GramCertified13W02
    · exact GramCertified13W03
    · exact GramCertified13W04
    · exact GramCertified13W05
    · exact GramCertified13W06
  · change k≤7 at hk
    interval_cases k
    · exact GramCertified14W00
    · exact GramCertified14W01
    · exact GramCertified14W02
    · exact GramCertified14W03
    · exact GramCertified14W04
    · exact GramCertified14W05
    · exact GramCertified14W06
    · exact GramCertified14W07
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleComplete
open OMA.S_oeis_a384728 OMA.ShuffleUpper
theorem disproof_of_upper_certificate
    (upper : BlockCertificate (List.ofFn (pre 14)) 10000 1023) :
    ¬ (type_of% @OMA.S_oeis_a384728.main) := by
  exact OMA.ShuffleStationaryConclusion.disproof_of_alternating_power_gap
    (upper_all_14 (certificate_estimate _ 10000 1023 (by decide) upper))
    (OMA.ShuffleRedirect.Small.power_gap 1)
end OMA.ShuffleComplete
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleRaw
set_option maxRecDepth 16384 in
theorem NearInner01D26 : NearBlock 1 26 26458 := indexedInner 1 26 20 1 1 26458 ⟨93,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner02D24 : NearBlock 2 24 52916 := indexedInner 2 24 18 1 1 52916 ⟨94,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner02D25 : NearBlock 2 25 51962 := indexedInner 2 25 19 1 1 51962 ⟨95,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner03D22 : NearBlock 3 22 92196 := indexedTransposed 3 22 18 1 2 92196 ⟨96,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner03D23 : NearBlock 3 23 84262 := indexedTransposed 3 23 19 1 1 84262 ⟨97,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner03D24 : NearBlock 3 24 115759 := indexedInner 3 24 18 1 2 115759 ⟨98,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner04D20 : NearBlock 4 20 141775 := indexedTransposed 4 20 16 1 2 141775 ⟨99,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner04D21 : NearBlock 4 21 126886 := indexedTransposed 4 21 17 1 1 126886 ⟨100,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner04D22 : NearBlock 4 22 135423 := indexedTransposed 4 22 18 2 3 135423 ⟨101,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner04D23 : NearBlock 4 23 155564 := indexedInner 4 23 17 1 2 155564 ⟨102,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner05D18 : NearBlock 5 18 311127 := indexedTransposed 5 18 14 1 3 311127 ⟨103,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner05D19 : NearBlock 5 19 167929 := indexedTransposed 5 19 15 1 2 167929 ⟨104,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner05D20 : NearBlock 5 20 197241 := indexedTransposed 5 20 16 2 3 197241 ⟨105,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner06D16 : NearBlock 6 16 243516 := indexedTransposed 6 16 12 1 3 243516 ⟨106,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner06D17 : NearBlock 6 17 221811 := indexedTransposed 6 17 13 1 2 221811 ⟨107,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner11D06 : NearBlock 11 6 1079815 := indexedTransposed 11 6 3 1 6 1079815 ⟨108,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner12D04 : NearBlock 12 4 1147999 := indexedTransposed 12 4 3 1 7 1147999 ⟨109,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner12D05 : NearBlock 12 5 327262 := indexedTransposed 12 5 3 1 5 327262 ⟨110,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner13D02 : NearBlock 13 2 1179661 := indexedTransposed 13 2 2 1 7 1179661 ⟨111,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner13D03 : NearBlock 13 3 268329 := indexedTransposed 13 3 3 1 5 268329 ⟨112,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearInner14D01 : NearBlock 14 1 0 := indexedTransposed 14 1 1 1 1 0 ⟨113,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose05D21 : NearBlock 5 21 205427 := indexedTransposed 5 21 17 1 2 205427 ⟨114,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose05D22 : NearBlock 5 22 276948 := indexedTransposed 5 22 16 1 3 276948 ⟨115,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose06D18 : NearBlock 6 18 269850 := indexedTransposed 6 18 14 2 4 269850 ⟨116,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose06D19 : NearBlock 6 19 227104 := indexedTransposed 6 19 15 2 3 227104 ⟨117,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose06D20 : NearBlock 6 20 223751 := indexedTransposed 6 20 16 2 4 223751 ⟨118,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose06D21 : NearBlock 6 21 399750 := indexedTransposed 6 21 17 1 3 399750 ⟨119,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose07D14 : NearBlock 7 14 317491 := indexedTransposed 7 14 11 1 4 317491 ⟨120,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose07D15 : NearBlock 7 15 251794 := indexedTransposed 7 15 12 1 2 251794 ⟨121,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose07D16 : NearBlock 7 16 322272 := indexedTransposed 7 16 12 2 4 322272 ⟨122,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose07D17 : NearBlock 7 17 283522 := indexedTransposed 7 17 13 2 4 283522 ⟨123,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose07D18 : NearBlock 7 18 297197 := indexedTransposed 7 18 14 2 5 297197 ⟨124,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose07D19 : NearBlock 7 19 493964 := indexedTransposed 7 19 15 1 4 493964 ⟨125,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose07D20 : NearBlock 7 20 521249 := indexedTransposed 7 20 16 1 4 521249 ⟨126,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D12 : NearBlock 8 12 411947 := indexedTransposed 8 12 9 1 4 411947 ⟨127,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D13 : NearBlock 8 13 344094 := indexedTransposed 8 13 10 1 3 344094 ⟨128,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D14 : NearBlock 8 14 419464 := indexedTransposed 8 14 11 2 5 419464 ⟨129,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D15 : NearBlock 8 15 297409 := indexedTransposed 8 15 12 2 4 297409 ⟨130,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D16 : NearBlock 8 16 383940 := indexedTransposed 8 16 12 2 5 383940 ⟨131,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D17 : NearBlock 8 17 348158 := indexedTransposed 8 17 13 2 5 348158 ⟨132,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D18 : NearBlock 8 18 365622 := indexedTransposed 8 18 14 2 5 365622 ⟨133,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose08D19 : NearBlock 8 19 605641 := indexedTransposed 8 19 15 1 4 605641 ⟨134,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D10 : NearBlock 9 10 529623 := indexedTransposed 9 10 8 1 5 529623 ⟨135,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D11 : NearBlock 9 11 394209 := indexedTransposed 9 11 8 1 3 394209 ⟨136,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D12 : NearBlock 9 12 525478 := indexedTransposed 9 12 9 3 7 525478 ⟨137,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D13 : NearBlock 9 13 476341 := indexedTransposed 9 13 10 1 4 476341 ⟨138,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D14 : NearBlock 9 14 451145 := indexedTransposed 9 14 11 2 6 451145 ⟨139,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D15 : NearBlock 9 15 733553 := indexedTransposed 9 15 12 1 4 733553 ⟨140,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D16 : NearBlock 9 16 470715 := indexedTransposed 9 16 12 2 6 470715 ⟨141,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D17 : NearBlock 9 17 724776 := indexedTransposed 9 17 13 1 5 724776 ⟨142,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose09D18 : NearBlock 9 18 771363 := indexedTransposed 9 18 14 1 5 771363 ⟨143,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D08 : NearBlock 10 8 625540 := indexedTransposed 10 8 5 1 5 625540 ⟨144,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D09 : NearBlock 10 9 315278 := indexedTransposed 10 9 6 1 3 315278 ⟨145,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D10 : NearBlock 10 10 665854 := indexedTransposed 10 10 7 3 8 665854 ⟨146,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D11 : NearBlock 10 11 540833 := indexedTransposed 10 11 8 1 4 540833 ⟨147,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D12 : NearBlock 10 12 538271 := indexedTransposed 10 12 9 2 6 538271 ⟨148,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D13 : NearBlock 10 13 751399 := indexedTransposed 10 13 10 1 5 751399 ⟨149,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D14 : NearBlock 10 14 592351 := indexedTransposed 10 14 11 2 6 592351 ⟨150,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D15 : NearBlock 10 15 842259 := indexedTransposed 10 15 12 1 5 842259 ⟨151,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D16 : NearBlock 10 16 880228 := indexedTransposed 10 16 12 1 5 880228 ⟨152,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose10D17 : NearBlock 10 17 929732 := indexedTransposed 10 17 13 1 6 929732 ⟨153,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D07 : NearBlock 11 7 289828 := indexedTransposed 11 7 4 1 4 289828 ⟨154,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D08 : NearBlock 11 8 794580 := indexedTransposed 11 8 5 4 10 794580 ⟨155,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D09 : NearBlock 11 9 620806 := indexedTransposed 11 9 6 1 5 620806 ⟨156,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D10 : NearBlock 11 10 658198 := indexedTransposed 11 10 7 2 7 658198 ⟨157,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D11 : NearBlock 11 11 696563 := indexedTransposed 11 11 8 1 5 696563 ⟨158,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D12 : NearBlock 11 12 624132 := indexedTransposed 11 12 9 3 7 624132 ⟨159,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D13 : NearBlock 11 13 955825 := indexedTransposed 11 13 10 1 6 955825 ⟨160,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D14 : NearBlock 11 14 994385 := indexedTransposed 11 14 11 1 6 994385 ⟨161,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D15 : NearBlock 11 15 893757 := indexedTransposed 11 15 12 1 6 893757 ⟨162,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose11D16 : NearBlock 11 16 960261 := indexedTransposed 11 16 12 1 6 960261 ⟨163,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D06 : NearBlock 12 6 1332967 := indexedTransposed 12 6 3 1 7 1332967 ⟨164,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D07 : NearBlock 12 7 539352 := indexedTransposed 12 7 4 1 5 539352 ⟨165,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D08 : NearBlock 12 8 779350 := indexedTransposed 12 8 5 4 9 779350 ⟨166,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D09 : NearBlock 12 9 699500 := indexedTransposed 12 9 6 1 6 699500 ⟨167,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D10 : NearBlock 12 10 729586 := indexedTransposed 12 10 7 2 8 729586 ⟨168,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D11 : NearBlock 12 11 861511 := indexedTransposed 12 11 8 1 6 861511 ⟨169,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D12 : NearBlock 12 12 1060425 := indexedTransposed 12 12 9 1 6 1060425 ⟨170,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D13 : NearBlock 12 13 940585 := indexedTransposed 12 13 10 1 6 940585 ⟨171,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose12D14 : NearBlock 12 14 918967 := indexedTransposed 12 14 11 1 7 918967 ⟨172,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D04 : NearBlock 13 4 1380471 := indexedTransposed 13 4 3 1 7 1380471 ⟨173,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D05 : NearBlock 13 5 402493 := indexedTransposed 13 5 3 1 5 402493 ⟨174,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D06 : NearBlock 13 6 1199709 := indexedTransposed 13 6 3 1 7 1199709 ⟨175,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D07 : NearBlock 13 7 679412 := indexedTransposed 13 7 4 1 6 679412 ⟨176,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D08 : NearBlock 13 8 772345 := indexedTransposed 13 8 5 4 10 772345 ⟨177,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D09 : NearBlock 13 9 784921 := indexedTransposed 13 9 6 1 7 784921 ⟨178,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D10 : NearBlock 13 10 997698 := indexedTransposed 13 10 7 1 7 997698 ⟨179,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D11 : NearBlock 13 11 966954 := indexedTransposed 13 11 8 1 7 966954 ⟨180,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D12 : NearBlock 13 12 995038 := indexedTransposed 13 12 9 1 7 995038 ⟨181,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose13D13 : NearBlock 13 13 914714 := indexedTransposed 13 13 10 1 7 914714 ⟨182,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D00 : NearBlock 14 0 910000 := indexedTransposed 14 0 0 1 7 910000 ⟨183,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D02 : NearBlock 14 2 1401321 := indexedTransposed 14 2 0 1 8 1401321 ⟨184,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D03 : NearBlock 14 3 313369 := indexedTransposed 14 3 0 1 6 313369 ⟨185,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D04 : NearBlock 14 4 1175415 := indexedTransposed 14 4 3 1 8 1175415 ⟨186,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D05 : NearBlock 14 5 518074 := indexedTransposed 14 5 3 1 6 518074 ⟨187,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D06 : NearBlock 14 6 1180848 := indexedTransposed 14 6 3 1 8 1180848 ⟨188,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D07 : NearBlock 14 7 715263 := indexedTransposed 14 7 4 1 7 715263 ⟨189,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D08 : NearBlock 14 8 972009 := indexedTransposed 14 8 5 1 7 972009 ⟨190,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D09 : NearBlock 14 9 859535 := indexedTransposed 14 9 6 1 7 859535 ⟨191,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D10 : NearBlock 14 10 1035906 := indexedTransposed 14 10 7 1 8 1035906 ⟨192,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTranspose14D11 : NearBlock 14 11 942020 := indexedTransposed 14 11 8 1 8 942020 ⟨193,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem NearTuned14D12W08 : NearBlock 14 12 913401 := indexedTransposed 14 12 8 1 8 913401 ⟨194,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P00 : OMA.ShuffleRaw.testSegment testE12D15S0 0 8=true := knownSide0 0 ⟨195,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P08 : OMA.ShuffleRaw.testSegment testE12D15S0 8 8=true := knownSide0 8 ⟨196,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P16 : OMA.ShuffleRaw.testSegment testE12D15S0 16 8=true := knownSide0 16 ⟨197,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P24 : OMA.ShuffleRaw.testSegment testE12D15S0 24 8=true := knownSide0 24 ⟨198,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P32 : OMA.ShuffleRaw.testSegment testE12D15S0 32 8=true := knownSide0 32 ⟨199,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P40 : OMA.ShuffleRaw.testSegment testE12D15S0 40 8=true := knownSide0 40 ⟨200,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P48 : OMA.ShuffleRaw.testSegment testE12D15S0 48 8=true := knownSide0 48 ⟨201,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S0P56 : OMA.ShuffleRaw.testSegment testE12D15S0 56 8=true := knownSide0 56 ⟨202,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P00 : OMA.ShuffleRaw.testSegment testE12D15S1 0 8=true := knownSide1 0 ⟨203,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P08 : OMA.ShuffleRaw.testSegment testE12D15S1 8 8=true := knownSide1 8 ⟨204,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P16 : OMA.ShuffleRaw.testSegment testE12D15S1 16 8=true := knownSide1 16 ⟨205,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P24 : OMA.ShuffleRaw.testSegment testE12D15S1 24 8=true := knownSide1 24 ⟨206,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P32 : OMA.ShuffleRaw.testSegment testE12D15S1 32 8=true := knownSide1 32 ⟨207,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P40 : OMA.ShuffleRaw.testSegment testE12D15S1 40 8=true := knownSide1 40 ⟨208,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P48 : OMA.ShuffleRaw.testSegment testE12D15S1 48 8=true := knownSide1 48 ⟨209,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE12D15S1P56 : OMA.ShuffleRaw.testSegment testE12D15S1 56 8=true := knownSide1 56 ⟨210,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P00 : OMA.ShuffleRaw.testSegment testE13D14S0 0 8=true := knownSide2 0 ⟨211,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P08 : OMA.ShuffleRaw.testSegment testE13D14S0 8 8=true := knownSide2 8 ⟨212,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P16 : OMA.ShuffleRaw.testSegment testE13D14S0 16 8=true := knownSide2 16 ⟨213,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P24 : OMA.ShuffleRaw.testSegment testE13D14S0 24 8=true := knownSide2 24 ⟨214,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P32 : OMA.ShuffleRaw.testSegment testE13D14S0 32 8=true := knownSide2 32 ⟨215,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P40 : OMA.ShuffleRaw.testSegment testE13D14S0 40 8=true := knownSide2 40 ⟨216,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P48 : OMA.ShuffleRaw.testSegment testE13D14S0 48 8=true := knownSide2 48 ⟨217,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S0P56 : OMA.ShuffleRaw.testSegment testE13D14S0 56 8=true := knownSide2 56 ⟨218,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P00 : OMA.ShuffleRaw.testSegment testE13D14S1 0 8=true := knownSide3 0 ⟨219,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P08 : OMA.ShuffleRaw.testSegment testE13D14S1 8 8=true := knownSide3 8 ⟨220,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P16 : OMA.ShuffleRaw.testSegment testE13D14S1 16 8=true := knownSide3 16 ⟨221,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P24 : OMA.ShuffleRaw.testSegment testE13D14S1 24 8=true := knownSide3 24 ⟨222,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P32 : OMA.ShuffleRaw.testSegment testE13D14S1 32 8=true := knownSide3 32 ⟨223,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P40 : OMA.ShuffleRaw.testSegment testE13D14S1 40 8=true := knownSide3 40 ⟨224,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P48 : OMA.ShuffleRaw.testSegment testE13D14S1 48 8=true := knownSide3 48 ⟨225,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE13D14S1P56 : OMA.ShuffleRaw.testSegment testE13D14S1 56 8=true := knownSide3 56 ⟨226,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P00 : OMA.ShuffleRaw.testSegment testE14D13S0 0 8=true := knownSide4 0 ⟨227,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P08 : OMA.ShuffleRaw.testSegment testE14D13S0 8 8=true := knownSide4 8 ⟨228,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P16 : OMA.ShuffleRaw.testSegment testE14D13S0 16 8=true := knownSide4 16 ⟨229,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P24 : OMA.ShuffleRaw.testSegment testE14D13S0 24 8=true := knownSide4 24 ⟨230,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P32 : OMA.ShuffleRaw.testSegment testE14D13S0 32 8=true := knownSide4 32 ⟨231,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P40 : OMA.ShuffleRaw.testSegment testE14D13S0 40 8=true := knownSide4 40 ⟨232,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P48 : OMA.ShuffleRaw.testSegment testE14D13S0 48 8=true := knownSide4 48 ⟨233,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S0P56 : OMA.ShuffleRaw.testSegment testE14D13S0 56 8=true := knownSide4 56 ⟨234,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P00 : OMA.ShuffleRaw.testSegment testE14D13S1 0 8=true := knownSide5 0 ⟨235,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P08 : OMA.ShuffleRaw.testSegment testE14D13S1 8 8=true := knownSide5 8 ⟨236,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P16 : OMA.ShuffleRaw.testSegment testE14D13S1 16 8=true := knownSide5 16 ⟨237,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P24 : OMA.ShuffleRaw.testSegment testE14D13S1 24 8=true := knownSide5 24 ⟨238,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P32 : OMA.ShuffleRaw.testSegment testE14D13S1 32 8=true := knownSide5 32 ⟨239,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P40 : OMA.ShuffleRaw.testSegment testE14D13S1 40 8=true := knownSide5 40 ⟨240,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P48 : OMA.ShuffleRaw.testSegment testE14D13S1 48 8=true := knownSide5 48 ⟨241,by decide⟩ (by decide)
set_option maxRecDepth 16384 in
theorem ThreeCoverE14D13S1P56 : OMA.ShuffleRaw.testSegment testE14D13S1 56 8=true := knownSide5 56 ⟨242,by decide⟩ (by decide)
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleRaw OMA.ShuffleUpper OMA.ShuffleColumns
theorem fullE12D15S0 : RangeCover testE12D15S0 0 64 := (joinCover (joinCover (joinCover (ofSegment ThreeCoverE12D15S0P00) (ofSegment ThreeCoverE12D15S0P08)) (joinCover (ofSegment ThreeCoverE12D15S0P16) (ofSegment ThreeCoverE12D15S0P24))) (joinCover (joinCover (ofSegment ThreeCoverE12D15S0P32) (ofSegment ThreeCoverE12D15S0P40)) (joinCover (ofSegment ThreeCoverE12D15S0P48) (ofSegment ThreeCoverE12D15S0P56))))
theorem fullE12D15S1 : RangeCover testE12D15S1 0 64 := (joinCover (joinCover (joinCover (ofSegment ThreeCoverE12D15S1P00) (ofSegment ThreeCoverE12D15S1P08)) (joinCover (ofSegment ThreeCoverE12D15S1P16) (ofSegment ThreeCoverE12D15S1P24))) (joinCover (joinCover (ofSegment ThreeCoverE12D15S1P32) (ofSegment ThreeCoverE12D15S1P40)) (joinCover (ofSegment ThreeCoverE12D15S1P48) (ofSegment ThreeCoverE12D15S1P56))))
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem specialNear12D15 : IntegerSchur (fun (r : Word 11) (q : Word 15)=>nearNat (ambient runningBits) 1 (List.ofFn r) (List.ofFn q)) 941807 10000 :=
  pairSides_sound _ (by decide) _ _ _ 5 9 96 2 2 256 weights12D15S0 weights12D15S1 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) fullE12D15S0 fullE12D15S1
theorem fullE13D14S0 : RangeCover testE13D14S0 0 64 := (joinCover (joinCover (joinCover (ofSegment ThreeCoverE13D14S0P00) (ofSegment ThreeCoverE13D14S0P08)) (joinCover (ofSegment ThreeCoverE13D14S0P16) (ofSegment ThreeCoverE13D14S0P24))) (joinCover (joinCover (ofSegment ThreeCoverE13D14S0P32) (ofSegment ThreeCoverE13D14S0P40)) (joinCover (ofSegment ThreeCoverE13D14S0P48) (ofSegment ThreeCoverE13D14S0P56))))
theorem fullE13D14S1 : RangeCover testE13D14S1 0 64 := (joinCover (joinCover (joinCover (ofSegment ThreeCoverE13D14S1P00) (ofSegment ThreeCoverE13D14S1P08)) (joinCover (ofSegment ThreeCoverE13D14S1P16) (ofSegment ThreeCoverE13D14S1P24))) (joinCover (joinCover (ofSegment ThreeCoverE13D14S1P32) (ofSegment ThreeCoverE13D14S1P40)) (joinCover (ofSegment ThreeCoverE13D14S1P48) (ofSegment ThreeCoverE13D14S1P56))))
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem specialNear13D14 : IntegerSchur (fun (r : Word 12) (q : Word 14)=>nearNat (ambient runningBits) 1 (List.ofFn r) (List.ofFn q)) 925959 10000 :=
  pairSides_sound _ (by decide) _ _ _ 6 8 96 2 2 128 weights13D14S0 weights13D14S1 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) fullE13D14S0 fullE13D14S1
theorem fullE14D13S0 : RangeCover testE14D13S0 0 64 := (joinCover (joinCover (joinCover (ofSegment ThreeCoverE14D13S0P00) (ofSegment ThreeCoverE14D13S0P08)) (joinCover (ofSegment ThreeCoverE14D13S0P16) (ofSegment ThreeCoverE14D13S0P24))) (joinCover (joinCover (ofSegment ThreeCoverE14D13S0P32) (ofSegment ThreeCoverE14D13S0P40)) (joinCover (ofSegment ThreeCoverE14D13S0P48) (ofSegment ThreeCoverE14D13S0P56))))
theorem fullE14D13S1 : RangeCover testE14D13S1 0 64 := (joinCover (joinCover (joinCover (ofSegment ThreeCoverE14D13S1P00) (ofSegment ThreeCoverE14D13S1P08)) (joinCover (ofSegment ThreeCoverE14D13S1P16) (ofSegment ThreeCoverE14D13S1P24))) (joinCover (joinCover (ofSegment ThreeCoverE14D13S1P32) (ofSegment ThreeCoverE14D13S1P40)) (joinCover (ofSegment ThreeCoverE14D13S1P48) (ofSegment ThreeCoverE14D13S1P56))))
set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem specialNear14D13 : IntegerSchur (fun (r : Word 13) (q : Word 13)=>nearNat (ambient runningBits) 1 (List.ofFn r) (List.ofFn q)) 946203 10000 :=
  pairSides_sound _ (by decide) _ _ _ 7 7 96 2 3 128 weights14D13S0 weights14D13S1 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) fullE14D13S0 fullE14D13S1
end OMA.ShuffleWhole
end
section
namespace OMA.ShuffleWhole
open OMA.ShuffleUpper OMA.ShuffleColumns OMA.ShuffleCompactAssembly OMA.S_oeis_a384728
def CheckedNear (j g : ℕ) : Prop :=
  IntegerSchur (fun (r : Word (2*j+g-28)) (q : Word g)=>nearNat (ambient runningBits) (28-j-g) (List.ofFn r) (List.ofFn q)) (exactBound j g) 10000
theorem farAsNear (j : Fin 15) : CheckedNear j.val (28-j.val) := by
  unfold CheckedNear
  have hj:=j.isLt
  rw [show 2*j.val+(28-j.val)-28=j.val by omega,Nat.sub_self]
  simpa only [near_empty] using farAll j
theorem compactRow00 (k : Fin 1) : CheckedNear 0 (28+k.val) := by
  fin_cases k
  · exact (farAsNear (⟨0,by decide⟩ : Fin 15))
theorem compactRow01 (k : Fin 2) : CheckedNear 1 (26+k.val) := by
  fin_cases k
  · exact NearInner01D26
  · exact (farAsNear (⟨1,by decide⟩ : Fin 15))
theorem compactRow02 (k : Fin 3) : CheckedNear 2 (24+k.val) := by
  fin_cases k
  · exact NearInner02D24
  · exact NearInner02D25
  · exact (farAsNear (⟨2,by decide⟩ : Fin 15))
theorem compactRow03 (k : Fin 4) : CheckedNear 3 (22+k.val) := by
  fin_cases k
  · exact NearInner03D22
  · exact NearInner03D23
  · exact NearInner03D24
  · exact (farAsNear (⟨3,by decide⟩ : Fin 15))
theorem compactRow04 (k : Fin 5) : CheckedNear 4 (20+k.val) := by
  fin_cases k
  · exact NearInner04D20
  · exact NearInner04D21
  · exact NearInner04D22
  · exact NearInner04D23
  · exact (farAsNear (⟨4,by decide⟩ : Fin 15))
theorem compactRow05 (k : Fin 6) : CheckedNear 5 (18+k.val) := by
  fin_cases k
  · exact NearInner05D18
  · exact NearInner05D19
  · exact NearInner05D20
  · exact NearTranspose05D21
  · exact NearTranspose05D22
  · exact (farAsNear (⟨5,by decide⟩ : Fin 15))
theorem compactRow06 (k : Fin 7) : CheckedNear 6 (16+k.val) := by
  fin_cases k
  · exact NearInner06D16
  · exact NearInner06D17
  · exact NearTranspose06D18
  · exact NearTranspose06D19
  · exact NearTranspose06D20
  · exact NearTranspose06D21
  · exact (farAsNear (⟨6,by decide⟩ : Fin 15))
theorem compactRow07 (k : Fin 8) : CheckedNear 7 (14+k.val) := by
  fin_cases k
  · exact NearTranspose07D14
  · exact NearTranspose07D15
  · exact NearTranspose07D16
  · exact NearTranspose07D17
  · exact NearTranspose07D18
  · exact NearTranspose07D19
  · exact NearTranspose07D20
  · exact (farAsNear (⟨7,by decide⟩ : Fin 15))
theorem compactRow08 (k : Fin 9) : CheckedNear 8 (12+k.val) := by
  fin_cases k
  · exact NearTranspose08D12
  · exact NearTranspose08D13
  · exact NearTranspose08D14
  · exact NearTranspose08D15
  · exact NearTranspose08D16
  · exact NearTranspose08D17
  · exact NearTranspose08D18
  · exact NearTranspose08D19
  · exact (farAsNear (⟨8,by decide⟩ : Fin 15))
theorem compactRow09 (k : Fin 10) : CheckedNear 9 (10+k.val) := by
  fin_cases k
  · exact NearTranspose09D10
  · exact NearTranspose09D11
  · exact NearTranspose09D12
  · exact NearTranspose09D13
  · exact NearTranspose09D14
  · exact NearTranspose09D15
  · exact NearTranspose09D16
  · exact NearTranspose09D17
  · exact NearTranspose09D18
  · exact (farAsNear (⟨9,by decide⟩ : Fin 15))
theorem compactRow10 (k : Fin 11) : CheckedNear 10 (8+k.val) := by
  fin_cases k
  · exact NearTranspose10D08
  · exact NearTranspose10D09
  · exact NearTranspose10D10
  · exact NearTranspose10D11
  · exact NearTranspose10D12
  · exact NearTranspose10D13
  · exact NearTranspose10D14
  · exact NearTranspose10D15
  · exact NearTranspose10D16
  · exact NearTranspose10D17
  · exact (farAsNear (⟨10,by decide⟩ : Fin 15))
theorem compactRow11 (k : Fin 12) : CheckedNear 11 (6+k.val) := by
  fin_cases k
  · exact NearInner11D06
  · exact NearTranspose11D07
  · exact NearTranspose11D08
  · exact NearTranspose11D09
  · exact NearTranspose11D10
  · exact NearTranspose11D11
  · exact NearTranspose11D12
  · exact NearTranspose11D13
  · exact NearTranspose11D14
  · exact NearTranspose11D15
  · exact NearTranspose11D16
  · exact (farAsNear (⟨11,by decide⟩ : Fin 15))
theorem compactRow12 (k : Fin 13) : CheckedNear 12 (4+k.val) := by
  fin_cases k
  · exact NearInner12D04
  · exact NearInner12D05
  · exact NearTranspose12D06
  · exact NearTranspose12D07
  · exact NearTranspose12D08
  · exact NearTranspose12D09
  · exact NearTranspose12D10
  · exact NearTranspose12D11
  · exact NearTranspose12D12
  · exact NearTranspose12D13
  · exact NearTranspose12D14
  · exact specialNear12D15
  · exact (farAsNear (⟨12,by decide⟩ : Fin 15))
theorem compactRow13 (k : Fin 14) : CheckedNear 13 (2+k.val) := by
  fin_cases k
  · exact NearInner13D02
  · exact NearInner13D03
  · exact NearTranspose13D04
  · exact NearTranspose13D05
  · exact NearTranspose13D06
  · exact NearTranspose13D07
  · exact NearTranspose13D08
  · exact NearTranspose13D09
  · exact NearTranspose13D10
  · exact NearTranspose13D11
  · exact NearTranspose13D12
  · exact NearTranspose13D13
  · exact specialNear13D14
  · exact (farAsNear (⟨13,by decide⟩ : Fin 15))
theorem compactRow14 (k : Fin 15) : CheckedNear 14 (0+k.val) := by
  fin_cases k
  · exact NearTranspose14D00
  · exact NearInner14D01
  · exact NearTranspose14D02
  · exact NearTranspose14D03
  · exact NearTranspose14D04
  · exact NearTranspose14D05
  · exact NearTranspose14D06
  · exact NearTranspose14D07
  · exact NearTranspose14D08
  · exact NearTranspose14D09
  · exact NearTranspose14D10
  · exact NearTranspose14D11
  · exact NearTuned14D12W08
  · exact specialNear14D13
  · exact (farAsNear (⟨14,by decide⟩ : Fin 15))
theorem rowLookup (j : Fin 15) : ∀ k : Fin (j.val+1), CheckedNear j.val (28-2*j.val+k.val) := by
  fin_cases j
  · exact compactRow00
  · exact compactRow01
  · exact compactRow02
  · exact compactRow03
  · exact compactRow04
  · exact compactRow05
  · exact compactRow06
  · exact compactRow07
  · exact compactRow08
  · exact compactRow09
  · exact compactRow10
  · exact compactRow11
  · exact compactRow12
  · exact compactRow13
  · exact compactRow14
theorem allNear : AllMatrices (ambient runningBits) exactBound 10000 := by
  intro j g hj hlo hhi
  have hk : g-(28-2*j)<j+1 := by omega
  have H:=rowLookup (⟨j,by omega⟩ : Fin 15) ⟨g-(28-2*j),hk⟩
  change CheckedNear j (28-2*j+(g-(28-2*j))) at H
  rwa [show 28-2*j+(g-(28-2*j))=g by omega] at H
noncomputable def compactUpper : BlockCertificate (List.ofFn (pre 14)) 10000 1023 :=
  preCertificate exactBound 10000 1023 allNear exactBudget
end OMA.ShuffleWhole
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a384728.main) :=
  OMA.ShuffleComplete.disproof_of_upper_certificate OMA.ShuffleWhole.compactUpper
end
