import OMAReductions.R_oeis_a383442_R1_H1_R1
import Mathlib

/- Adapted from proofs/oeis-a383442.R1.H1.R1.H1.lean, PR #178382 (Apache-2.0).
   The reduction transfers coverage of multiples of 32 to all integers. -/

namespace TriangularWalkProof

open Set OMA.S_oeis_a383442
open private dec_injective triangularStep triangularStep_iff verified_trace state22 WalkState
  from OMAReductions.R_oeis_a383442_R1_H1_R1

private def rank (neg : Bool) (r : ℕ) : ℕ := 2*r - (if neg then 0 else 1)
private def radius (i : ℕ) : ℕ := (i+1)/2
private def negative (i : ℕ) : Bool := i%2 == 0

private theorem index (i : ℕ) (hi : 0 < i) : rank (negative i) (radius i) = i := by
  simp only [rank, negative, radius, beq_iff_eq]
  split <;> omega

private theorem radius_rank (s : Bool) {r : ℕ} (hr : 0 < r) :
    radius (rank s r) = r := by cases s <;> simp [radius, rank] <;> omega

private theorem negative_rank (s : Bool) {r : ℕ} (hr : 0 < r) :
    negative (rank s r) = s := by cases s <;> simp [negative, rank]; omega

private theorem rank_pos (s : Bool) {r : ℕ} (hr : 0 < r) : 0 < rank s r := by
  cases s <;> simp [rank] <;> omega

private theorem decode_rank (s : Bool) {r : ℕ} (hr : 0 < r) :
    dec (rank s r) = if s then -(r : ℤ) else r := by
  cases s <;> simp [rank, dec, show (2*r-1)%2=1 by omega]; omega

private def dist (x y : ℕ) : ℕ := ((y : ℤ) - x).natAbs

private theorem dist_same (s : Bool) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (dec (rank s y) - dec (rank s x)).natAbs = dist x y := by
  rw [decode_rank s hx, decode_rank s hy]
  cases s
  · rfl
  · simp only [if_true, dist]
    rw [show -(y : ℤ) - - (x : ℤ) = -((y : ℤ) - x) by ring, Int.natAbs_neg]

private theorem dist_other (s : Bool) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (dec (rank (!s) y) - dec (rank s x)).natAbs = x+y := by
  rw [decode_rank s hx, decode_rank (!s) hy]
  cases s
  · change (-(y : ℤ) - x).natAbs = x+y
    rw [show -(y : ℤ) - x = -((x+y : ℕ) : ℤ) by push_cast; ring]
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  · change ((y : ℤ) - - (x : ℤ)).natAbs = x+y
    rw [show (y : ℤ) - - (x : ℤ) = ((x+y : ℕ) : ℤ) by push_cast; ring]
    rw [Int.natAbs_natCast]

private def tr (k : ℕ) : ℕ := k*(k+1)/2

private theorem tr_succ (k : ℕ) : tr (k+1) = tr k+(k+1) := by
  unfold tr
  rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring]
  omega

private theorem tr_mono : StrictMono tr :=
  strictMono_nat_of_lt_succ fun k => by rw [tr_succ]; omega

private theorem tr_mem {k : ℕ} (hk : 0 < k) : tr k ∈ Tri := ⟨k, hk, rfl⟩

private theorem tr_unique {k d : ℕ} (hd : d ∈ Tri)
    (lo : ∀ j, j < k → tr j < d) (hi : d < tr (k+1)) : d = tr k := by
  obtain ⟨j, _, rfl⟩ := hd
  change tr j = tr k
  by_cases h : j < k
  · exact (lt_irrefl _ (lo j h)).elim
  · have hj : j < k+1 := tr_mono.lt_iff_lt.mp hi
    congr 1
    omega

private def used (n i : ℕ) : Prop := dec i ∈ H Tri n

private theorem used_zero (n : ℕ) : used n 0 := by
  induction n with
  | zero => simp [used, dec, H]
  | succ n ih =>
    unfold used at *
    rw [H]
    exact List.mem_cons_of_mem _ ih

private def allowed (i j : ℕ) : Prop := (dec j-dec i).natAbs ∈ Tri

private theorem move {n i j : ℕ} (head : a n = dec i) (fresh : ¬used n j)
    (pass : allowed i j) (first : ∀ k < j, allowed i k → used n k) :
    a (n+1) = dec j ∧ ∀ k, used (n+1) k ↔ k=j ∨ used n k := by
  let E : Set ℕ := {k | ¬used n k ∧ allowed i k}
  have hj : j ∈ E := ⟨fresh,pass⟩
  have least : sInf E = j := by
    refine le_antisymm (Nat.sInf_le hj) (le_csInf ⟨j,hj⟩ ?_)
    intro k hk
    by_contra! h
    exact hk.1 (first k h hk.2)
  have heq : H Tri (n+1) = dec j :: H Tri n := by
    rw [H]
    change dec (sInf {k : ℕ | ¬used n k ∧ (dec k-a n).natAbs ∈ Tri}) :: H Tri n = _
    rw [head]
    exact congrArg (fun z => dec z :: H Tri n) least
  refine ⟨by simp [a,heq], ?_⟩
  intro k
  simp [used,heq,dec_injective.eq_iff]

private theorem history_hit (n : ℕ) {m : ℤ} (hm : m ∈ H Tri n) : ∃ k, a k = m := by
  induction n with
  | zero =>
    have h : m=0 := by simpa [H] using hm
    exact ⟨0, by simp [a,H,h]⟩
  | succ n ih =>
    rw [H,List.mem_cons] at hm
    rcases hm with he | hp
    · exact ⟨n+1,by simpa [a,H] using he.symm⟩
    · exact ih hp

private def lane (n : ℕ) (s : Bool) (f : ℕ) (U : Set ℕ) : Prop :=
  ∀ r, 0 < r → (used n (rank s r) ↔ r < f ∨ r ∈ U)

private def filled (n : ℕ) (s : Bool) (f : ℕ) : Prop :=
  ∀ r, 0 < r → r < f → used n (rank s r)

private theorem lane_fill {n s f U} (h : lane n s f U) : filled n s f :=
  fun r hr hrf => (h r hr).2 (Or.inl hrf)

private def tail (f p : ℕ) : Set ℕ := {r | f < r ∧ r ≤ f+p}

private theorem rank_eq {s t : Bool} {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    rank s x = rank t y ↔ s=t ∧ x=y := by
  constructor
  · intro h
    exact ⟨by simpa [negative_rank _ hx, negative_rank _ hy] using congrArg negative h,
      by simpa [radius_rank _ hx, radius_rank _ hy] using congrArg radius h⟩
  · rintro ⟨rfl,rfl⟩
    rfl


private structure Model where
  head : ℕ
  seen : Finset ℕ
deriving DecidableEq

private def possible (adj : ℕ → ℕ → Bool) (st : Model) (i : ℕ) : Bool :=
  adj st.head i && !(decide (i ∈ st.seen))

private def run (adj : ℕ → ℕ → Bool) (done : Model → Bool) (cap : ℕ) :
    ℕ → Model → Option Model
  | 0, st => if done st then some st else none
  | k+1, st => if done st then some st else
    match (List.range cap).find? (possible adj st) with
    | none => none
    | some i => run adj done cap k ⟨i, insert i st.seen⟩

private def represents (n : ℕ) (enc : ℕ → ℕ) (bg : Set ℕ) (st : Model) : Prop :=
  a n = dec (enc st.head) ∧ ∀ j, used n j ↔ j ∈ bg ∨ ∃ u ∈ st.seen, enc u = j

private def fits (enc : ℕ → ℕ) (bg : Set ℕ) (adj : ℕ → ℕ → Bool) (x y : ℕ) : Prop :=
  (adj x y = true → enc y ∉ bg ∧ allowed (enc x) (enc y)) ∧
  ∀ j < enc y, allowed (enc x) j → j ∈ bg ∨ ∃ u < y, enc u = j ∧ adj x u = true

private theorem run_sound {enc bg adj done cap fuel st fin n}
    (model : represents n enc bg st) (inj : Function.Injective enc) (hx : st.head < cap)
    (valid : ∀ st y, done st = false → st.head < cap → y < cap → fits enc bg adj st.head y)
    (hrun : run adj done cap fuel st = some fin) :
    ∃ m, represents m enc bg fin := by
  induction fuel generalizing st n with
  | zero =>
    by_cases h : done st = true
    · have eq : st=fin := by simpa [run,h] using hrun
      exact ⟨n,eq ▸ model⟩
    · simp [run,h] at hrun
  | succ fuel ih =>
    by_cases hf : done st = true
    · have eq : st=fin := by simpa [run,hf] using hrun
      exact ⟨n,eq ▸ model⟩
    · cases hfind : (List.range cap).find? (possible adj st) with
      | none => simp [run,hf,hfind] at hrun
      | some y =>
        have hb : done st = false := Bool.eq_false_iff.mpr hf
        obtain ⟨hy, k, hk, eq, least⟩ := List.find?_eq_some_iff_getElem.mp hfind
        have hky : k=y := by simpa using eq
        subst k
        have hcap : y < cap := by simpa using hk
        have hy' : adj st.head y = true ∧ y ∉ st.seen := by
          simpa [possible, Bool.and_eq_true] using hy
        have fit := valid st y hb hx hcap
        obtain ⟨hbg,hpass⟩ := fit.1 hy'.1
        have hfresh : ¬used n (enc y) := by
          rw [model.2]
          rintro (hb' | ⟨u,hu,eq⟩)
          · exact hbg hb'
          · exact hy'.2 (inj eq ▸ hu)
        have hfirst : ∀ j < enc y, allowed (enc st.head) j → used n j := by
          intro j hj hp
          rw [model.2]
          rcases fit.2 j hj hp with h | ⟨u,hu,rfl,ha⟩
          · exact Or.inl h
          · refine Or.inr ⟨u, ?_, rfl⟩
            have test := least u hu
            simpa [possible, ha] using test
        obtain ⟨head,seen⟩ := move model.1 hfresh hpass hfirst
        have next : represents (n+1) enc bg ⟨y,insert y st.seen⟩ := by
          refine ⟨head, fun j => ?_⟩
          rw [seen, model.2 j]
          simp only [Finset.mem_insert]
          constructor
          · rintro (rfl | hb' | ⟨u,hu,rfl⟩)
            · exact Or.inr ⟨y,Or.inl rfl,rfl⟩
            · exact Or.inl hb'
            · exact Or.inr ⟨u,Or.inr hu,rfl⟩
          · rintro (hb' | ⟨u,(rfl | hu),rfl⟩)
            · exact Or.inr (Or.inl hb')
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨u,hu,rfl⟩)
        exact ih next hcap (by simpa [run,hf,hfind] using hrun)

private theorem dist_up {x y : ℕ} (h : x ≤ y) : dist x y = y-x := by
  unfold dist
  rw [show (y : ℤ)-x = ((y-x : ℕ) : ℤ) by omega, Int.natAbs_natCast]

private theorem dist_down {x y : ℕ} (h : y ≤ x) : dist x y = x-y := by
  unfold dist
  rw [show (y : ℤ)-x = -((x-y : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]

private theorem same_step {n s x y f U g V}
    (head : a n = dec (rank s x)) (hx : 0 < x) (hy : 0 < y)
    (same : lane n s f U) (other : lane n (!s) g V)
    (fresh : ¬(y < f ∨ y ∈ U)) (how : dist x y ∈ Tri)
    (less : ∀ r, 0 < r → r < y → dist x r ∈ Tri → r < f ∨ r ∈ U)
    (cross : ∀ r, 0 < r → r ≤ y → x+r ∈ Tri → r < g ∨ r ∈ V) :
    a (n+1) = dec (rank s y) ∧ lane (n+1) s f (insert y U) ∧ lane (n+1) (!s) g V := by
  have first : ∀ j < rank s y, allowed (rank s x) j → used n j := by
    intro j hj hp
    by_cases hjz : j=0
    · exact hjz ▸ used_zero n
    have rpos : 0 < radius j := by unfold radius; omega
    rw [← index j (by omega)] at hj hp ⊢
    by_cases h : negative j = s
    · rw [h] at hj hp ⊢
      have hlt : radius j < y := by unfold rank at hj; omega
      exact (same _ rpos).2 (less _ rpos hlt (by simpa [allowed,dist_same s hx rpos] using hp))
    · have h' : negative j = !s := by cases s <;> cases hn : negative j <;> simp_all
      rw [h'] at hj hp ⊢
      have hle : radius j ≤ y := by cases s <;> simp [rank] at hj <;> omega
      exact (other _ rpos).2
        (cross _ rpos hle (by simpa [allowed,dist_other s hx rpos] using hp))
  obtain ⟨hl,hu⟩ := move head (fun h => fresh ((same _ hy).1 h))
    (by simpa [allowed,dist_same s hx hy] using how) first
  refine ⟨hl, ?_, ?_⟩
  · intro r hr
    rw [hu,rank_eq hr hy,same r hr]
    simp only [true_and, Set.mem_insert_iff]
    tauto
  · intro r hr
    rw [hu,rank_eq hr hy,other r hr]
    have hn : (!s) ≠ s := by cases s <;> decide
    simp [hn]

private theorem lane_change {n s f U g V} (h : lane n s f U)
    (he : ∀ r, r < f ∨ r ∈ U ↔ r < g ∨ r ∈ V) : lane n s g V :=
  fun r hr => (h r hr).trans (he r)

-- Without a sign change, a filled prefix advances by one step of length 1,
-- or by visiting the next two magnitudes in reverse order with steps of lengths 3 and 1.
private theorem sweep {L f d n s U g V} (hf : 3 ≤ f) (hfL : f ≤ L+1)
    (hd : d=1 ∨ d=2) (head : a n = dec (rank s (f-d)))
    (hs : lane n s f U) (ho : lane n (!s) g V)
    (far : ∀ r ∈ U, L < r)
    (safe : ∀ x y, f-2 ≤ x → x ≤ L → 0 < y → y ≤ L → x+y ∈ Tri → y < g ∨ y ∈ V) :
    ∃ m F, L ≤ F ∧ F ≤ L+1 ∧ f ≤ F ∧ a m = dec (rank s (F-d)) ∧ lane m s F U ∧ lane m (!s) g V := by
  by_cases stop : L ≤ f
  · exact ⟨n,f,stop,hfL,le_rfl,head,hs,ho⟩
  have clear (y : ℕ) (hy : y ≤ L) : y ∉ U := fun h => (not_lt_of_ge hy) (far y h)
  rcases hd with rfl | rfl
  · have hdist : dist (f-1) f ∈ Tri := by rw [dist_up (by omega),show f-(f-1)=1 by omega]; exact tr_mem (k:=1) (by decide)
    obtain ⟨h,byes,bother⟩ := same_step head (by omega) (by omega) hs ho
      (by simp [clear f (by omega)]) hdist (fun _ _ h _ => Or.inl h)
      (fun r hr hle h => safe (f-1) r (by omega) (by omega) hr (by omega) h)
    have hnext : lane (n+1) s (f+1) U := lane_change byes (by
      intro r; by_cases h : r∈U <;> (simp [h]; all_goals omega))
    obtain ⟨m,F,hF,hF',hmono,hm,hms,hmo⟩ := sweep (f:=f+1) (by omega) (by omega) (Or.inl rfl)
      (by simpa using h) hnext bother far (fun x y hx => safe x y (by omega))
    exact ⟨m,F,hF,hF',by omega,hm,hms,hmo⟩
  · have hdist : dist (f-2) (f+1) ∈ Tri := by rw [dist_up (by omega),show f+1-(f-2)=3 by omega]; exact tr_mem (k:=2) (by decide)
    have two : (2 : ℕ) ∉ Tri := by
      intro h
      have hh := tr_unique (k:=2) h (by intro j hj; exact lt_of_le_of_lt (tr_mono.monotone (show j≤1 by omega)) (by decide)) (by decide)
      norm_num [tr] at hh
    obtain ⟨h,byes,bother⟩ := same_step head (by omega) (by omega) hs ho
      (by simp [clear (f+1) (by omega)]) hdist (by
        intro r _ hlt htri
        by_cases hr : r < f
        · exact Or.inl hr
        · have e : r=f := by omega
          subst r
          rw [dist_up (by omega),show f-(f-2)=2 by omega] at htri
          exact (two htri).elim)
      (fun r hr hle h => safe (f-2) r (by omega) (by omega) hr (by omega) h)
    have hback : dist (f+1) f ∈ Tri := by rw [dist_down (by omega),show f+1-f=1 by omega]; exact tr_mem (k:=1) (by decide)
    obtain ⟨h',byes',bother'⟩ := same_step h (by omega) (by omega) byes bother
      (by simp [clear f (by omega)]) hback (fun _ _ hh _ => Or.inl hh)
      (fun r hr hle htri => safe (f+1) r (by omega) (by omega) hr (by omega) htri)
    have hnext : lane (n+1+1) s (f+2) U := lane_change byes' (by
      intro r; by_cases h : r∈U <;> (simp [h]; all_goals omega))
    obtain ⟨m,F,hF,hF',hmono,hm,hms,hmo⟩ := sweep (f:=f+2) (by omega) (by omega) (Or.inr rfl)
      (by simpa using h') hnext bother' far (fun x y hx => safe x y (by omega))
    exact ⟨m,F,hF,hF',by omega,hm,hms,hmo⟩
termination_by L-f
decreasing_by all_goals omega

private def oneBg (n : ℕ) (s : Bool) (b : ℕ) (U : Set ℕ) : Set ℕ :=
  {j | j=0 ∨ if negative j=s then radius j < b ∨ radius j ∈ U else used n j}

private def translate (b : ℕ) (seen : Finset ℕ) : Set ℕ :=
  (fun i => b+i) '' (seen : Set ℕ)

private theorem one_model {n m s b U st} (hb : 0<b) :
    represents m (fun i => rank s (b+i)) (oneBg n s b U) st ↔
      a m = dec (rank s (b+st.head)) ∧ lane m s b (U ∪ translate b st.seen) ∧
        ∀ r, 0<r → (used m (rank (!s) r) ↔ used n (rank (!s) r)) := by
  have hnot : (!s) ≠ s := by cases s <;> decide
  have rke (r u : ℕ) (hr : 0<r) (t : Bool) :
      rank s (b+u)=rank t r ↔ s=t ∧ b+u=r := rank_eq (by omega) hr
  have same (r : ℕ) (hr : 0<r) :
      (rank s r ∈ oneBg n s b U ∨ ∃ u∈st.seen, rank s (b+u)=rank s r) ↔
        r < b ∨ r ∈ U ∪ translate b st.seen := by
    simp [oneBg,ne_of_gt (rank_pos s hr),negative_rank _ hr,radius_rank _ hr,
      rke r _ hr,translate,Set.mem_image]
    tauto
  have other (r : ℕ) (hr : 0<r) :
      (rank (!s) r ∈ oneBg n s b U ∨ ∃ u∈st.seen, rank s (b+u)=rank (!s) r) ↔
        used n (rank (!s) r) := by
    have hne : s ≠ !s := Ne.symm hnot
    simp [oneBg,ne_of_gt (rank_pos (!s) hr),negative_rank _ hr,hnot,hne,
      rke r _ hr]
  constructor
  · intro h
    exact ⟨h.1, fun r hr => (h.2 _).trans (same r hr),fun r hr => (h.2 _).trans (other r hr)⟩
  · rintro ⟨h,hs,ho⟩
    refine ⟨h, fun j => ?_⟩
    by_cases hj : j=0
    · subst j
      simp [oneBg,used_zero]
    have hp : 0<radius j := by unfold radius; omega
    rw [← index j (by omega)]
    by_cases hsg : negative j=s
    · rw [hsg]
      exact (hs _ hp).trans (same _ hp).symm
    · have e : negative j= !s := by cases s <;> cases h : negative j <;> simp_all
      rw [e]
      exact (ho _ hp).trans (other _ hp).symm

private def oneAdj (x y : ℕ) : Bool := triangularStep (dist x y)

private theorem dist_shift (b x y : ℕ) : dist (b+x) (b+y) = dist x y := by
  unfold dist
  congr 1
  push_cast
  ring

private theorem one_run {n s b U g V st fin cap fuel done}
    (hb : 0<b) (hx : st.head<cap) (hf : ∀ r∈U, b+cap ≤ r) (hg : b+cap ≤ g)
    (head : a n = dec (rank s (b+st.head))) (hs : lane n s b (U ∪ translate b st.seen))
    (ho : lane n (!s) g V) (runEq : run oneAdj done cap fuel st = some fin) :
    ∃ m, a m = dec (rank s (b+fin.head)) ∧ lane m s b (U ∪ translate b fin.seen) ∧
      lane m (!s) g V := by
  have encInj : Function.Injective (fun i => rank s (b+i)) := by
    intro i j h
    have := (rank_eq (by omega : 0<b+i) (by omega : 0<b+j)).1 h
    omega
  have init := (one_model (n:=n) hb).2 ⟨head,hs,fun _ _ => Iff.rfl⟩
  have fit (st : Model) (y : ℕ) (hx : st.head<cap) (hy : y<cap) :
      fits (fun i => rank s (b+i)) (oneBg n s b U) oneAdj st.head y := by
    have hp (i : ℕ) : 0 < b+i := by omega
    constructor
    · intro hd
      refine ⟨?_, ?_⟩
      · simp [oneBg,ne_of_gt (rank_pos s (hp y)), negative_rank _ (hp y),radius_rank _ (hp y)]
        exact fun hu => by have := hf _ hu; omega
      · simpa [allowed,dist_same s (hp _) (hp _),dist_shift,oneAdj,triangularStep_iff] using hd
    · intro j hj hd
      by_cases hjz : j=0
      · exact Or.inl (Or.inl hjz)
      have hr : 0<radius j := by unfold radius; omega
      rw [← index j (by omega)] at hj hd ⊢
      by_cases hsg : negative j=s
      · rw [hsg] at hj hd ⊢
        have hle : radius j < b+y := by dsimp at hj; unfold rank at hj; omega
        by_cases lo : radius j < b
        · exact Or.inl (by simp [oneBg,rank_pos s hr |>.ne',negative_rank _ hr,radius_rank _ hr,lo])
        · let u := radius j-b
          have eu : b+u=radius j := by dsimp [u]; omega
          refine Or.inr ⟨u,by omega,by change rank s (b+u)=_; rw [eu],?_⟩
          simpa [oneAdj,triangularStep_iff,← dist_shift b st.head u,eu,
            allowed,dist_same s (hp _) hr] using hd
      · have opp : negative j = !s := by cases s <;> cases h : negative j <;> simp_all
        rw [opp] at hj ⊢
        have hle : radius j ≤ b+y := by cases s <;> simp [rank] at hj <;> omega
        exact Or.inl (by
          simp [oneBg,rank_pos (!s) hr |>.ne',negative_rank _ hr,
            lane_fill ho _ hr (show radius j < g by omega),
            show (!s) ≠ s by cases s <;> decide])

  obtain ⟨m,hm⟩ := run_sound init encInj hx (fun st y _ => fit st y) runEq
  obtain ⟨mh,ms,mo⟩ := (one_model hb).1 hm
  exact ⟨m,mh,ms,fun r hr => (mo r hr).trans (ho r hr)⟩

private def clean (st : Model) : Bool :=
  decide (st.seen = Finset.range st.seen.card ∧
    (st.head+1=st.seen.card ∨ st.head+2=st.seen.card))

private def bottomStart (p x : ℕ) : Model :=
  ⟨x, insert x ((Finset.range p).image (·+1))⟩

private def obstacleStart (x d : ℕ) : Model :=
  ⟨2-d, insert x (Finset.range 2)⟩

private def oneOutput (cap low : ℕ) (r : Option Model) : Prop :=
  match r with
  | none => False
  | some st =>
    st.seen = Finset.range st.seen.card ∧
    (st.head+1=st.seen.card ∨ st.head+2=st.seen.card) ∧
    low < st.seen.card ∧ st.seen.card ≤ cap

private instance (cap low : ℕ) (r : Option Model) : Decidable (oneOutput cap low r) := by
  cases r <;> unfold oneOutput <;> infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem bottom_cert :
    ∀ (p : Fin 3) (x : Fin 18), (¬ (0 < x.val ∧ x.val ≤ p.val)) →
      oneOutput (x.val+8) x.val
        (run oneAdj clean (x.val+8) 25 (bottomStart p.val x.val)) := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem obstacle_cert :
    ∀ (x : Fin 2) (d : Fin 2),
      oneOutput (x.val+10) (x.val+2)
        (run oneAdj clean (x.val+10) 15 (obstacleStart (x.val+2) (d.val+1))) := by decide +kernel

private theorem oneOutput_cases {cap low r} (h : oneOutput cap low r) :
    ∃ F d, (d=1 ∨ d=2) ∧ d ≤ F ∧ low < F ∧ F ≤ cap ∧
      r = some ⟨F-d,Finset.range F⟩ := by
  cases r with
  | none => exact False.elim h
  | some st =>
    obtain ⟨hs,hd,hl,hc⟩ := h
    obtain ⟨d,hd,he⟩ : ∃ d : ℕ, (d=1 ∨ d=2) ∧ st.head+d=st.seen.card := by
      rcases hd with h1 | h2
      · exact ⟨1,Or.inl rfl,h1⟩
      · exact ⟨2,Or.inr rfl,h2⟩
    refine ⟨st.seen.card,d,hd,by omega,hl,hc,congrArg some ?_⟩
    have hh : st.seen.card-d=st.head := by omega
    rw [hh,← hs]

private theorem translate_range (b F r : ℕ) :
    r ∈ translate b (Finset.range F) ↔ b ≤ r ∧ r < b+F := by
  simp only [translate,Set.mem_image,Finset.mem_coe,Finset.mem_range]
  constructor
  · rintro ⟨u,hu,rfl⟩
    omega
  · intro h
    exact ⟨r-b,by omega,by omega⟩

private theorem bottom {n s b p x g V U} (hb : 3≤b) (hp : p<3) (hx : x<18)
    (hfree : ¬ (0<x ∧ x≤p)) (hfar : ∀ r∈U, b+x+8 ≤ r) (hg : b+x+8 ≤ g)
    (head : a n = dec (rank s (b+x))) (hs : lane n s b (U ∪ insert (b+x) (tail b p)))
    (ho : lane n (!s) g V) :
    ∃ m F d, b+x < F ∧ F ≤ b+x+8 ∧ (d=1 ∨ d=2) ∧
      a m = dec (rank s (F-d)) ∧ lane m s F U ∧ lane m (!s) g V := by
  obtain ⟨F,d,hd,hdF,hl,hc,hr⟩ := oneOutput_cases (bottom_cert ⟨p,hp⟩ ⟨x,hx⟩ hfree)
  change x < F at hl
  change F ≤ x+8 at hc
  have he : translate b (bottomStart p x).seen = insert (b+x) (tail b p) := by
    ext r
    simp only [bottomStart,translate,Finset.coe_insert,Set.image_insert_eq,Set.mem_insert_iff]
    apply or_congr_right
    simp only [Finset.coe_image,Finset.coe_range,Set.mem_image,Set.mem_Iio,tail,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      omega
    · intro h
      exact ⟨r-b,⟨r-b-1,by omega,by omega⟩,by omega⟩
  rw [← he] at hs
  obtain ⟨m,h,ms,mo⟩ := one_run (st:=bottomStart p x) (show 0<b by omega)
    (show (bottomStart p x).head<x+8 by simp [bottomStart]) (by simpa [Nat.add_assoc] using hfar)
    (by omega) head hs ho hr
  refine ⟨m,b+F,d,by omega,by omega,hd,?_,lane_change ms ?_,mo⟩
  · simpa [show b+(F-d)=b+F-d by omega] using h
  · intro r
    by_cases h : r ∈ U <;> (simp [Set.mem_union,translate_range,h]; all_goals omega)

private theorem obstacle {n s f o d g V U} (hf : 3≤f)
    (hfo : f ≤ o ∧ o ≤ f+1) (hd : d=1 ∨ d=2)
    (hfar : ∀ r∈U, o+8 ≤ r) (hg : o+8 ≤ g)
    (head : a n = dec (rank s (f-d))) (hs : lane n s f (insert o U))
    (ho : lane n (!s) g V) :
    ∃ m F D, o < F ∧ F ≤ o+8 ∧ (D=1 ∨ D=2) ∧
      a m=dec (rank s (F-D)) ∧ lane m s F U ∧ lane m (!s) g V := by
  let b := f-2
  let x := o-b
  have hx : x=o-f+2 := by dsimp [x,b]; omega
  have hd' : d-1+1=d := by omega
  have he := obstacle_cert ⟨o-f,by omega⟩ ⟨d-1,by omega⟩
  change oneOutput (o-f+10) (o-f+2) _ at he
  rw [show o-f+10=x+8 by omega,← hx,hd'] at he
  obtain ⟨F,D,hD,hDF,hl,hc,hr⟩ := oneOutput_cases he
  have hs' : lane n s b (U ∪ translate b (obstacleStart x d).seen) := lane_change hs (by
    intro r
    simp only [obstacleStart,translate,Finset.coe_insert,Set.image_insert_eq,Set.mem_union,
      Set.mem_insert_iff]
    have h : r∈(fun i : ℕ => b+i) '' (Finset.range 2 : Finset ℕ) ↔ b ≤ r ∧ r < b+2 :=
      translate_range b 2 r
    rw [h]
    dsimp [b,x] at *
    by_cases h : r∈U <;> (simp [h]; all_goals omega))
  obtain ⟨m,h,ms,mo⟩ := one_run (st:=obstacleStart x d) (show 0<b by dsimp [b]; omega)
    (show (obstacleStart x d).head<x+8 by simp [obstacleStart]; omega)
    (fun r hu => by have := hfar r hu; dsimp [x,b] at *; omega)
    (show b+(x+8)≤g by dsimp [x,b]; omega)
    (by simpa [obstacleStart,show b+(2-d)=f-d by dsimp [b]; omega] using head)
    hs' ho (show run oneAdj clean (x+8) 15 (obstacleStart x d) = _ from hr)
  have hbo : b+x=o := by dsimp [b,x]; omega
  refine ⟨m,b+F,D,by omega,by omega,hD,?_,lane_change ms ?_,mo⟩
  · simpa [show b+(F-D)=b+F-D by omega] using h
  · intro r
    by_cases h : r ∈ U <;> (simp [Set.mem_union,translate_range,h]; all_goals omega)

-- A landing far above the first unused position can descend by at least 15.
-- The visited positions left by these descents are therefore separated by at least 15.
private theorem descend_step {n s f p x g V U}
    (hf : 0 < f) (hlarge : f+p+16 ≤ x) (hopp : x-15 < g)
    (hu : ∀ r∈U, x ≤ r)
    (head : a n = dec (rank s x))
    (hs : lane n s f (tail f p ∪ U)) (ho : lane n (!s) g V) :
    ∃ y, f ≤ y ∧ y+15 ≤ x ∧ ¬(f<y ∧ y≤f+p) ∧
      a (n+1)=dec (rank s y) ∧ lane (n+1) s f (tail f p ∪ insert y U) ∧
      lane (n+1) (!s) g V := by
  let E : Set ℕ := {j | ¬used n j ∧ allowed (rank s x) j}
  have hp : 0 < x-15 := by omega
  have candidate : rank s (x-15) ∈ E := by
    refine ⟨?_,?_⟩
    · rw [hs _ hp]
      rintro (h | h | h)
      · omega
      · change f < x-15 ∧ x-15 ≤ f+p at h
        omega
      · have := hu _ h
        omega
    · unfold allowed
      rw [dist_same _ (by omega) hp,dist_down (by omega),show x-(x-15)=15 by omega]
      exact tr_mem (k:=5) (by decide)
  let j := sInf E
  have jmem : j ∈ E := Nat.sInf_mem ⟨_,candidate⟩
  have jle : j ≤ rank s (x-15) := Nat.sInf_le candidate
  have jpos : 0<j := by
    by_contra! h
    exact jmem.1 (by rw [show j=0 by omega]; exact used_zero n)
  have yr : 0 < radius j := by unfold radius; omega
  have ji := index j jpos
  have jrad : radius j ≤ x-15 := by
    have h := jle
    rw [← ji] at h
    cases s <;> cases hj : negative j <;> simp [rank,hj] at h <;> omega
  have jsg : negative j=s := by
    by_contra h
    have h' : negative j= !s := by cases s <;> cases hj : negative j <;> simp_all
    apply jmem.1
    rw [← ji,h']
    exact lane_fill ho _ yr (by omega)
  rw [jsg] at ji
  have fresh := jmem.1
  rw [← ji, hs _ yr] at fresh
  obtain ⟨hn,hm⟩ := move head jmem.1 jmem.2 (by
    intro k hk he
    by_contra h
    exact (not_le_of_gt hk) (Nat.sInf_le (show k ∈ E from ⟨h,he⟩)))
  refine ⟨radius j,by omega,by omega,fun he => fresh (Or.inr (Or.inl he)),by rwa [ji], ?_,?_⟩
  · intro r hr
    rw [hm,← ji,rank_eq hr yr,hs r hr]
    simp only [true_and,Set.mem_union,Set.mem_insert_iff,radius_rank _ yr]
    tauto
  · intro r hr
    rw [hm,← ji,rank_eq hr yr,ho r hr]
    simp [show (!s) ≠ s by cases s <;> decide]

private def pile (B : ℕ) (os : List ℕ) : Set ℕ := {r | r=B ∨ r ∈ os}

private theorem pile_cons (B x : ℕ) (os : List ℕ) :
    pile B (x::os) = insert x (pile B os) := by
  ext r
  simp only [pile,Set.mem_ofPred_eq,List.mem_cons,Set.mem_insert_iff]
  tauto

-- On the return toward the crossing window, each separated position is passed locally.
private theorem tidy {B c g s V} (os : List ℕ) {n f d : ℕ} (hc : 20 ≤ c)
    (hB : c-1 ≤ B ∧ B ≤ c+2) (hg : c ≤ g)
    (hOS : os.Pairwise (fun i j => i+15 ≤ j)) (hhi : ∀ o∈os, o+15 ≤ B)
    (hf : 3≤f) (hfmax : f ≤ c-5) (hlo : ∀ o∈os, f≤o)
    (hd : d=1 ∨ d=2) (head : a n=dec (rank s (f-d)))
    (hs : lane n s f (pile B os)) (ho : lane n (!s) g V) :
    ∃ m F D, c-6 ≤ F ∧ F ≤ c-5 ∧ (D=1 ∨ D=2) ∧
      a m=dec (rank s (F-D)) ∧ lane m s F {B} ∧ lane m (!s) g V := by
  induction os generalizing n f d with
  | nil =>
    have hfar : ∀ r ∈ pile B [], c-6 < r := by
      intro r hr
      have e : r=B := by simpa [pile] using hr
      omega
    obtain ⟨m,F,hF,hF',hmono,hm,hs',ho'⟩ := sweep (L:=c-6) hf (by omega) hd head hs ho hfar
      (fun x y _ _ _ hy _ => Or.inl (by omega))
    exact ⟨m,F,d,hF,by omega,hd,hm,lane_change hs' (by simp [pile]),ho'⟩
  | cons o os ih =>
    rw [List.pairwise_cons] at hOS
    have h1 := hhi o (by simp)
    have h2 := hlo o (by simp)
    have hfar : ∀ r ∈ pile B (o::os), o-1<r := by
      intro r hr
      rcases (show r=B ∨ r=o ∨ r∈os by simpa [pile] using hr) with rfl | rfl | h
      · omega
      · omega
      · have := hOS.1 r h
        omega
    obtain ⟨m,F,hF,hF',hmono,hm,hs',ho'⟩ := sweep (L:=o-1) hf (by omega) hd head hs ho hfar
      (fun x y _ _ _ hy _ => Or.inl (by omega))
    have hgap : ∀ r ∈ pile B os, o+8≤r := by
      intro r hr
      rcases hr with rfl | h
      · omega
      · have := hOS.1 r h
        omega
    rw [pile_cons] at hs'
    obtain ⟨k,G,D,hG,hG',hD,hk,hs'',ho''⟩ :=
      obstacle (by omega) (by omega) hd hgap (by omega) hm hs' ho'
    exact ih hOS.2 (fun r hr => hhi r (by simp [hr])) (by omega) (by omega)
      (fun r hr => by have := hgap r (Or.inr hr); omega) hD hk hs'' ho''

private theorem drain_low {c B g s V f p} {n x : ℕ} (hc : 20 ≤ c)
    (hf : 3 ≤ f) (hp : p < 3) (hB : c-1 ≤ B ∧ B ≤ c+2) (hg : c ≤ g)
    (os : List ℕ) (hOS : os.Pairwise (fun i j => i+15 ≤ j))
    (hhi : ∀ o∈os, o+15 ≤ B) (hlo : ∀ o∈os, x+15≤o)
    (hx : f≤x) (hxB : x+15 ≤ B) (hfree : ¬(f<x ∧ x≤f+p))
    (head : a n=dec (rank s x))
    (hs : lane n s f (tail f p ∪ insert x (pile B os)))
    (ho : lane n (!s) g V) :
    ∃ m F D, c-6 ≤ F ∧ F ≤ c-5 ∧ (D=1 ∨ D=2) ∧
      a m=dec (rank s (F-D)) ∧ lane m s F {B} ∧ lane m (!s) g V := by
  have high (r : ℕ) (hr : r∈pile B os) : x+15 ≤ r := by
    rcases hr with rfl | h
    · exact hxB
    · exact hlo _ h
  by_cases large : f+p+16 ≤ x
  · obtain ⟨y,hy,hy',hyf,hm,hs',ho'⟩ :=
      descend_step (by omega) large (by omega) (fun r hr => by
        rcases hr with (h : r=x) | h
        · omega
        · have := high r h
          omega) head hs ho
    rw [← pile_cons] at hs'
    exact drain_low hc hf hp hB hg (x::os) (List.pairwise_cons.mpr ⟨hlo,hOS⟩)
      (fun o ho' => by
        rcases List.mem_cons.mp ho' with rfl | h
        · exact hxB
        · exact hhi _ h)
      (fun o ho' => by
        rcases List.mem_cons.mp ho' with rfl | h
        · omega
        · have := high o (Or.inr h)
          omega)
      hy (by omega) hyf hm hs' ho'
  · have hs' : lane n s f (pile B os ∪ insert (f+(x-f)) (tail f p)) :=
      lane_change hs (by intro r; rw [show f+(x-f)=x by omega]; simp only [Set.mem_union,Set.mem_insert_iff]; tauto)
    obtain ⟨m,G,D,hG,hG',hD,hm,hs'',ho''⟩ :=
      bottom hf hp (x:=x-f) (by omega) (by omega)
        (fun r hr => by have := high r hr; omega) (by omega)
        (by simpa [show f+(x-f)=x by omega] using head) hs' ho
    exact tidy os hc hB hg hOS hhi (by omega) (by omega)
      (fun o ho' => by have := hlo o ho'; omega) hD hm hs'' ho''
termination_by x

private theorem drain {c B g s V f p n} (hc : 20≤c) (hf : 3≤f) (hp : p<3)
    (hB : c-1≤B ∧ B≤c+2) (hg : c≤g) (hd : f+p+16 ≤ B)
    (head : a n=dec (rank s B))
    (hs : lane n s f (tail f p ∪ {B})) (ho : lane n (!s) g V) :
    ∃ m F D, c-6 ≤ F ∧ F ≤ c-5 ∧ (D=1 ∨ D=2) ∧
      a m=dec (rank s (F-D)) ∧ lane m s F {B} ∧ lane m (!s) g V := by
  obtain ⟨y,hy,hy',hyf,hm,hs',ho'⟩ := descend_step (by omega) hd (by omega)
    (fun r hr => le_of_eq (Set.mem_singleton_iff.mp hr).symm) head hs ho
  exact drain_low hc hf hp hB hg [] (by simp) (by simp) (by simp) hy hy' hyf hm
    (lane_change hs' (by simp [pile])) ho'

-- In a window about half a triangular number, only that triangular number can cross signs.
private def center (k : ℕ) : ℕ := tr k / 2
private def parity (k : ℕ) : ℕ := tr k % 2

private theorem center_eq (k : ℕ) : 2*center k+parity k=tr k := by
  unfold center parity
  omega

private theorem parity_lt (k : ℕ) : parity k < 2 := Nat.mod_lt _ (by decide)

private def slot (s : Bool) (x : ℕ) : ℕ := 2*x + (if s then 1 else 0)
private def side (i : ℕ) : Bool := i%2 == 1
private def enc (b i : ℕ) : ℕ := 2*b-1+i

private theorem slot_side (s : Bool) (x : ℕ) : side (slot s x)=s := by cases s <;> simp [side,slot]
private theorem slot_div (s : Bool) (x : ℕ) : slot s x / 2=x := by unfold slot; split <;> omega
private theorem slot_self (i : ℕ) : slot (side i) (i/2)=i := by
  simp only [slot,side,beq_iff_eq]
  split <;> omega

private theorem slot_eq {s t x y} : slot s x = slot t y ↔ s=t ∧ x=y := by
  constructor
  · intro h
    exact ⟨by simpa only [slot_side] using congrArg side h,
      by simpa only [slot_div] using congrArg (· / 2 : ℕ → ℕ) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem enc_slot {b : ℕ} (hb : 0<b) (s : Bool) (x : ℕ) :
    enc b (slot s x) = rank s (b+x) := by cases s <;> simp [enc,slot,rank] <;> omega

private theorem enc_side {b : ℕ} (hb : 0<b) (i : ℕ) :
    enc b i = rank (side i) (b+i/2) := by rw [← enc_slot hb,slot_self]

private def shellAdj (t x y : ℕ) : Bool :=
  if side x=side y then oneAdj (x/2) (y/2) else decide (x/2+y/2=t)

private def shellBg (n b : ℕ) : Set ℕ := {j | j<enc b 0 ∧ used n j}

private theorem shell_view {n m b st} (hb : 0<b) :
    represents m (enc b) (shellBg n b) st ↔
      a m=dec (enc b st.head) ∧ ∀ s r, 0<r →
        (used m (rank s r) ↔ if r<b then used n (rank s r) else slot s (r-b)∈st.seen) := by
  have hre (s : Bool) {r : ℕ} (hr : 0<r) :
      (rank s r ∈ shellBg n b ∨ ∃ u ∈ st.seen, enc b u=rank s r) ↔
        if r<b then used n (rank s r) else slot s (r-b)∈st.seen := by
    by_cases h : r<b
    · have hlt : rank s r < enc b 0 := by cases s <;> simp [rank,enc] <;> omega
      simp only [h,if_true,shellBg,Set.mem_ofPred_eq,hlt,true_and,or_iff_left_iff_imp]
      rintro ⟨u,_,e⟩
      unfold enc at e hlt
      omega
    · have eq : enc b (slot s (r-b))=rank s r := by rw [enc_slot hb,show b+(r-b)=r by omega]
      have hlt : ¬ rank s r < enc b 0 := by unfold enc at *; omega
      have hei (u : ℕ) : enc b u=rank s r ↔ u=slot s (r-b) := by rw [← eq]; unfold enc; omega
      simp [h,shellBg,hlt,hei]
  constructor
  · intro h
    exact ⟨h.1,fun s r hr => (h.2 _).trans (hre s hr)⟩
  · rintro ⟨h,hs⟩
    refine ⟨h,fun j => ?_⟩
    by_cases hzero : j=0
    · subst j
      have hh : 0<enc b 0 := by unfold enc; omega
      simp [shellBg,hh,used_zero]
    · have hpos : 0<radius j := by unfold radius; omega
      rw [← index j (by omega)]
      exact (hs _ _ hpos).trans (hre _ hpos).symm

private theorem tr_prev {j k : ℕ} (hj : j<k) : tr j ≤ tr (k-1) :=
  tr_mono.monotone (by omega)

private theorem shell_run {k n b cap fuel st fin done} (hk : 45≤k)
    (hb : b=center k-8) (hcap : cap≤48) (hx : st.head<cap)
    (hsmall : ∀ st, done st=false → st.head<cap → ∀ j<enc b 0,
      allowed (enc b st.head) j → used n j)
    (hstart : represents n (enc b) (shellBg n b) st)
    (hRun : run (shellAdj (16+parity k)) done cap fuel st=some fin) :
    ∃ m, represents m (enc b) (shellBg n b) fin := by
  have hC := center_eq k
  have hpar := parity_lt k
  have htr := tr_succ k
  have hpr : tr k = tr (k-1)+k := by
    simpa [show k-1+1=k by omega] using tr_succ (k-1)
  have hc : 40≤center k := by
    have hh := tr_mono.monotone (show 45≤k from hk)
    change 1035 ≤ tr k at hh
    omega
  have hb' : 0<b := by omega
  have legal (x y : ℕ) (hx : x<cap) (hy : y<cap) :
      shellAdj (16+parity k) x y=true ↔ allowed (enc b x) (enc b y) := by
    have px : 0<b+x/2 := by omega
    have py : 0<b+y/2 := by omega
    rw [enc_side hb',enc_side hb']
    unfold shellAdj allowed
    by_cases he : side x=side y
    · rw [if_pos he,← he,dist_same _ px py,dist_shift]
      exact triangularStep_iff
    · have e : side y= !(side x) := by cases hx : side x <;> cases hy : side y <;> simp_all
      rw [if_neg he,e,dist_other _ px py,decide_eq_true_eq]
      constructor
      · intro h
        have eq : (b+x/2)+(b+y/2)=tr k := by omega
        rw [eq]
        exact tr_mem (by omega)
      · intro h
        have eq := tr_unique (k:=k) h (fun j hj => lt_of_le_of_lt (tr_prev hj) (by omega)) (by omega)
        omega
  apply run_sound hstart (by intro i j h; unfold enc at h; omega) hx _ hRun
  intro st y hd hx hy
  constructor
  · intro h
    exact ⟨by unfold shellBg enc; simp, (legal _ _ hx hy).1 h⟩
  · intro j hj h
    by_cases hjb : j < enc b 0
    · exact Or.inl ⟨hjb,hsmall _ hd hx _ hjb h⟩
    · let u := j-(2*b-1)
      have eq : enc b u=j := by unfold enc at hjb ⊢; dsimp [u]; omega
      have hu : u<y := by rw [← eq] at hj; unfold enc at hj; omega
      rw [← eq] at h
      exact Or.inr ⟨u,hu,eq,(legal _ _ hx (by omega)).2 h⟩

private def mask (s : Bool) (f p : ℕ) : Finset ℕ :=
  (((Finset.range (f+p+1)).erase f).image (slot s))

private theorem mask_mem (s t : Bool) (r f p : ℕ) :
    slot t r ∈ mask s f p ↔ t=s ∧ (r < f ∨ f<r ∧ r≤f+p) := by
  simp only [mask,Finset.mem_image,Finset.mem_erase,Finset.mem_range,slot_eq]
  constructor
  · rintro ⟨i,⟨hi,hl⟩,rfl,rfl⟩
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,h⟩
    exact ⟨r,⟨by omega,by omega⟩,rfl,rfl⟩

private def frontier (st : Model) (s : Bool) : ℕ :=
  ((List.range 24).find? fun r => decide (slot s r ∉ st.seen)).getD 24

private def tailSize (st : Model) (s : Bool) (f : ℕ) : ℕ :=
  if slot s (f+2) ∈ st.seen then 2 else if slot s (f+1) ∈ st.seen then 1 else 0

private def firstStart (s : Bool) (F D : ℕ) : Model :=
  ⟨slot s (F-D), mask s F 0⟩

private def firstDone (s : Bool) (st : Model) : Bool := side st.head != s

private def crossCase (e : ℕ) (s : Bool) (g p z : ℕ) : Bool :=
  if e=0 then [(9,0,8),(8,1,7),(9,0,9)].contains (g,p,z)
  else if s then [(9,0,9),(8,1,8),(9,0,10)].contains (g,p,z)
  else [(10,0,8),(10,0,9),(9,1,7)].contains (g,p,z)

private def firstOutput (e : ℕ) (s : Bool) (result : Option Model) : Prop :=
  match result with
  | none => False
  | some st =>
    let g := frontier st s
    let p := tailSize st s g
    let z := st.head/2
    8≤g ∧ g≤10 ∧ p<2 ∧ 7≤z ∧ z≤10 ∧ st.head=slot (!s) z ∧ crossCase e s g p z = true ∧
      st.seen=insert (slot (!s) z) (mask s g p)

private instance (e : ℕ) (s : Bool) (r : Option Model) : Decidable (firstOutput e s r) := by
  cases r <;> unfold firstOutput <;> infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
private theorem first_cert :
    ∀ (e : Fin 2) (s : Bool) (f d : Fin 2), firstOutput e.val s
      (run (shellAdj (16+e.val)) (firstDone s) 34 12 (firstStart s (f.val+2) (d.val+1))) := by
  decide +kernel

private def lastStart (s : Bool) (F D G P B : ℕ) : Model :=
  ⟨slot s (F-D), insert (slot s B) (mask s F 0 ∪ mask (!s) G P)⟩

private def lastDone (st : Model) : Bool :=
  if st.head/2 < 13 then false else
  let s := side st.head
  let f := frontier st s
  decide (15≤f ∧
    st.seen.filter (fun i => side i=s) = mask s f 0 ∧
    (st.head = slot s (f-1) ∨ st.head = slot s (f-2)))

private def lastOutput (result : Option Model) : Prop :=
  match result with
  | none => False
  | some st =>
    let s := side st.head
    let f := frontier st s
    let g := frontier st (!s)
    let p := tailSize st (!s) g
    15≤f ∧ f≤20 ∧ 7≤g ∧ g≤13 ∧ g+p≤14 ∧ p<3 ∧
      (st.head=slot s (f-1) ∨ st.head=slot s (f-2)) ∧
      st.seen=mask s f 0 ∪ mask (!s) g p

private instance (r : Option Model) : Decidable (lastOutput r) := by
  cases r <;> unfold lastOutput <;> infer_instance

private def LastCases (e : ℕ) (s : Bool) (g p B : ℕ) : Prop :=
  ∀ (f d : Fin 2), lastOutput (run (shellAdj (16+e)) lastDone 32 30
    (lastStart s (f.val+2) (d.val+1) g p B))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 18000 in
private theorem last_cert (e : ℕ) (he : e<2) (s : Bool) (g p B : ℕ)
    (h : crossCase e (!s) g p B = true) : LastCases e s g p B := by
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl <;> cases s <;>
    simp [crossCase] at h <;>
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    unfold LastCases <;> decide +kernel

private theorem signs (s t : Bool) : t=s ∨ t= !s := by cases s <;> cases t <;> decide

private theorem flip_ne (s : Bool) : (!s) ≠ s := by cases s <;> decide

private theorem center_ge {k : ℕ} (hk : 45≤k) : 517≤center k := by
  have h := tr_mono.monotone hk
  change 1035 ≤ tr k at h
  unfold center
  omega

private theorem next_gap {k : ℕ} (hk : 45≤k) : center k+23≤center (k+1) := by
  have h := tr_succ k
  unfold center
  omega

private def Finished (k : ℕ) : Prop :=
  ∃ (n : ℕ) (s : Bool) (f g p d : ℕ), center k+7≤f ∧ f≤center k+12 ∧ center k-1≤g ∧
    g+p≤center k+6 ∧ p<3 ∧ (d=1 ∨ d=2) ∧ a n=dec (rank s (f-d)) ∧
    lane n s f ∅ ∧ lane n (!s) g (tail g p)

private theorem read_mask {n m b st s F P} (hb : 0<b)
    (hrep : represents m (enc b) (shellBg n b) st) (lo : filled n s b)
    (bits : ∀ r, slot s r∈st.seen ↔ r<F ∨ F<r ∧ r≤F+P) :
    lane m s (b+F) (tail (b+F) P) := by
  intro r hr
  rw [(shell_view hb).1 hrep |>.2 s r hr]
  by_cases h : r<b
  · simp [h,lo r hr h,show r<b+F by omega]
  · simp only [h,if_false,bits,tail,Set.mem_ofPred_eq]
    omega

private theorem finish_shell {k n s f d g p B} (hk : 45≤k)
    (hf : center k-6≤f ∧ f≤center k-5) (hg : center k≤g ∧ g≤center k+2)
    (hB : center k-1≤B ∧ B≤center k+2) (hp : p<2) (hd : d=1 ∨ d=2)
    (hcase : crossCase (parity k) (!s) (g-(center k-8)) p (B-(center k-8)) = true)
    (head : a n=dec (rank s (f-d))) (hs : lane n s f {B})
    (ho : lane n (!s) g (tail g p)) : Finished k := by
  let c := center k
  let b := c-8
  let st := lastStart s (f-b) d (g-b) p (B-b)
  have hc : 517≤c := center_ge hk
  have hb : 0<b := by dsimp [b]; omega
  have hf' : f-b-2+2=f-b := by dsimp [b] at *; omega
  have hd' : d-1+1=d := by omega
  have test := last_cert (parity k) (parity_lt _) s (g-b) p (B-b) hcase
    ⟨f-b-2,by dsimp [b] at *; omega⟩ ⟨d-1,by omega⟩
  change lastOutput (run (shellAdj (16+parity k)) lastDone 32 30
    (lastStart s (f-b-2+2) (d-1+1) (g-b) p (B-b))) at test
  rw [hf',hd'] at test
  change lastOutput (run (shellAdj (16+parity k)) lastDone 32 30 st) at test
  cases hrun : run (shellAdj (16+parity k)) lastDone 32 30 st with
  | none => rw [hrun] at test; exact False.elim test
  | some fin =>
    rw [hrun] at test
    let t := side fin.head
    let F := frontier fin t
    let G := frontier fin (!t)
    let P := tailSize fin (!t) G
    change 15≤F ∧ F≤20 ∧ 7≤G ∧ G≤13 ∧ G+P≤14 ∧ P<3 ∧
      (fin.head=slot t (F-1) ∨ fin.head=slot t (F-2)) ∧
        fin.seen=mask t F 0 ∪ mask (!t) G P at test
    obtain ⟨hF,hF',hG,hG',hGP,hP,hhead,hseen⟩ := test
    have low (u : Bool) : filled n u b := by
      rcases signs s u with rfl | rfl
      · exact fun r hr hh => lane_fill hs _ hr (by dsimp [b] at *; omega)
      · exact fun r hr hh => lane_fill ho _ hr (by dsimp [b] at *; omega)
    have hstart : represents n (enc b) (shellBg n b) st := (shell_view hb).2 (by
      constructor
      · change a n=dec (enc b (slot s (f-b-d)))
        rw [enc_slot hb,show b+(f-b-d)=f-d by dsimp [b] at *; omega]
        exact head
      · intro t r hr
        by_cases h : r<b
        · simp [h]
        · rcases signs s t with rfl | rfl
          · rw [hs r hr]
            have H : b+(B-b)=B := by dsimp [b] at *; omega
            simp [h,st,lastStart,slot_eq,mask_mem]
            omega
          · rw [ho r hr]
            simp [h,st,lastStart,slot_eq,mask_mem,tail]
            dsimp [b] at *
            omega)
    have small (i : ℕ) (hi : i<enc b 0) : used n i := by
      by_cases hz : i=0
      · exact hz ▸ used_zero n
      · have rpos : 0<radius i := by unfold radius; omega
        have hR : radius i < b := by unfold enc radius at *; omega
        rw [← index i (by omega)]
        exact low _ _ rpos hR
    have hst : st.head<32 := by
      change slot s (f-b-d)<32
      have hB : f-b-d≤3 := by dsimp [b] at *; omega
      cases s <;> simp [slot] <;> omega
    obtain ⟨m,hm⟩ := shell_run hk (b:=b) rfl (by decide : 32≤48) hst
      (fun _ _ _ i hi _ => small i hi) hstart hrun
    have hplain : lane m t (b+F) (tail (b+F) 0) := read_mask hb hm (low t) (by
      intro r
      simp [hseen,mask_mem])
    have hout : lane m (!t) (b+G) (tail (b+G) P) := read_mask hb hm (low (!t)) (by
      intro r
      simp [hseen,mask_mem])
    obtain ⟨D,hD,hh⟩ : ∃ D : ℕ, (D=1 ∨ D=2) ∧ fin.head=slot t (F-D) := by
      rcases hhead with h | h
      · exact ⟨1,Or.inl rfl,h⟩
      · exact ⟨2,Or.inr rfl,h⟩
    refine ⟨m,t,b+F,b+G,P,D,?_,?_,?_,?_,hP,hD,?_,lane_change hplain ?_,hout⟩
    all_goals try (dsimp [b,c] at *; omega)
    · rw [hm.1,hh,enc_slot hb,show b+(F-D)=b+F-D by omega]
    · intro r
      simp [tail]

private theorem enter_shell {k n s f d g p} (hk : 46≤k)
    (hf : center k-6≤f ∧ f≤center k-5)
    (hg : center (k-1)-1≤g) (hg' : g+p≤center (k-1)+6) (hp : p<3)
    (hd : d=1 ∨ d=2) (head : a n=dec (rank s (f-d)))
    (hs : lane n s f ∅) (ho : lane n (!s) g (tail g p)) : Finished k := by
  let c := center k
  let b := c-8
  let st := firstStart s (f-b) d
  have hprev : 45≤k-1 := by omega
  have hlead : center (k-1)+23≤c := by
    simpa [c,show k-1+1=k by omega] using next_gap hprev
  have hC : 517≤c := center_ge (by omega)
  have hCprev : 517≤center (k-1) := center_ge hprev
  have hb : 0<b := by dsimp [b]; omega
  have hpast := center_eq (k-1)
  have hParity := parity_lt (k-1)
  have hshell := center_eq k
  have hnew := tr_succ k
  have hf' : f-b-2+2=f-b := by dsimp [b] at *; omega
  have hd' : d-1+1=d := by omega
  have test := first_cert ⟨parity k,parity_lt _⟩ s
    ⟨f-b-2,by dsimp [b] at *; omega⟩ ⟨d-1,by omega⟩
  change firstOutput (parity k) s (run (shellAdj (16+parity k)) (firstDone s) 34 12
    (firstStart s (f-b-2+2) (d-1+1))) at test
  rw [hf',hd'] at test
  change firstOutput (parity k) s (run (shellAdj (16+parity k)) (firstDone s) 34 12 st) at test
  cases hrun : run (shellAdj (16+parity k)) (firstDone s) 34 12 st with
  | none => rw [hrun] at test; exact False.elim test
  | some fin =>
    rw [hrun] at test
    let G := frontier fin s
    let P := tailSize fin s G
    let Z := fin.head/2
    change 8≤G ∧ G≤10 ∧ P<2 ∧ 7≤Z ∧ Z≤10 ∧ fin.head=slot (!s) Z ∧
      crossCase (parity k) s G P Z = true ∧ fin.seen=insert (slot (!s) Z) (mask s G P) at test
    obtain ⟨hG,hG',hP,hZ,hZ',hhead,hcase,hseen⟩ := test
    have low : filled n s b := fun r hr h => lane_fill hs _ hr (by dsimp [b] at *; omega)
    have hstart : represents n (enc b) (shellBg n b) st := (shell_view hb).2 (by
      constructor
      · change a n=dec (enc b (slot s (f-b-d)))
        rw [enc_slot hb,show b+(f-b-d)=f-d by dsimp [b] at *; omega]
        exact head
      · intro t r hr
        by_cases h : r<b
        · simp [h]
        · rcases signs s t with rfl | rfl
          · rw [hs r hr]
            simp [h,st,firstStart,mask_mem]
            omega
          · rw [ho r hr]
            simp [h,st,firstStart,mask_mem,tail]
            dsimp [b] at *
            omega)
    have small (q : Model) (hq : firstDone s q=false) (hqb : q.head<34)
        (i : ℕ) (hi : i<enc b 0) (hpass : allowed (enc b q.head) i) : used n i := by
      by_cases hz : i=0
      · exact hz ▸ used_zero n
      have rp : 0<radius i := by unfold radius; omega
      have rb : radius i<b := by unfold enc radius at *; omega
      have hside : side q.head=s := by simpa [firstDone] using hq
      have qpos : 0<b+q.head/2 := by omega
      rw [enc_side hb,hside,← index i (by omega)] at hpass
      rw [← index i (by omega)]
      rcases signs s (negative i) with h | h
      · rw [h]
        exact low _ rp rb
      · rw [h] at hpass ⊢
        change (dec (rank (!s) (radius i))-dec (rank s (b+q.head/2))).natAbs∈Tri at hpass
        rw [dist_other s qpos rp] at hpass
        apply lane_fill ho _ rp
        by_contra! hgi
        have hlt : b+q.head/2+radius i<tr k := by dsimp [b,c] at *; omega
        have hv : ∀ j, j<k → tr j < b+q.head/2+radius i := by
          intro j hj
          have hpr := tr_prev hj
          dsimp [b,c] at *
          omega
        have he := tr_unique hpass hv (hlt.trans (tr_mono (Nat.lt_succ_self k)))
        omega
    have hst : st.head<34 := by
      change slot s (f-b-d)<34
      have hB : f-b-d≤3 := by dsimp [b] at *; omega
      cases s <;> simp [slot] <;> omega
    obtain ⟨m,hm⟩ := shell_run (show 45≤k by omega) (b:=b) rfl (by decide : 34≤48)
      hst small hstart hrun
    have old : lane m s (b+G) (tail (b+G) P) := read_mask hb hm low (by
      intro r
      simp [hseen,mask_mem,slot_eq,Ne.symm (flip_ne s)])
    have new : lane m (!s) g (tail g p ∪ {b+Z}) := by
      intro r hr
      rw [(shell_view hb).1 hm |>.2 (!s) r hr]
      by_cases h : r<b
      · simp only [h,if_true,ho r hr,Set.mem_union,Set.mem_singleton_iff]
        have ne : r≠b+Z := by omega
        simp [ne]
      · simp only [h,if_false,hseen,Finset.mem_insert,mask_mem,slot_eq,flip_ne,true_and,
          false_and,or_false,Set.mem_union,tail,Set.mem_ofPred_eq,Set.mem_singleton_iff]
        dsimp [b,c] at *
        omega
    have after : a m=dec (rank (!s) (b+Z)) := by rw [hm.1,hhead,enc_slot hb]
    have old' : lane m (!(!s)) (b+G) (tail (b+G) P) := by simpa using old
    have big : g+p+16≤b+Z := by dsimp [b] at *; omega
    obtain ⟨j,F,D,hF,hF',hD,hj,hjs,hjo⟩ :=
      drain (show 20≤c by omega) (show 3≤g by omega) hp
        (show c-1≤b+Z ∧ b+Z≤c+2 by dsimp [b]; omega)
        (show c≤b+G by dsimp [b]; omega) big after new old'
    exact finish_shell (by omega : 45≤k) ⟨hF,hF'⟩ (by constructor <;> dsimp [b] <;> omega)
      (by constructor <;> dsimp [b] <;> omega) hP hD (by simpa [b,c] using hcase) hj hjs hjo

private theorem finished_next {k : ℕ} (hk : 45≤k) (done : Finished k) : Finished (k+1) := by
  obtain ⟨n,s,f,g,p,d,hf,hf',hg,hgp,hp,hd,head,hs,ho⟩ := done
  have gap := next_gap hk
  have hc := center_ge hk
  have ht := center_eq k
  have ht' := center_eq (k+1)
  have hp' := parity_lt k
  have safe (x y : ℕ) (hx : f-2≤x) (hx' : x≤center (k+1)-6) (hy : 0<y)
      (hy' : y≤center (k+1)-6) (triy : x+y∈Tri) : y<g ∨ y∈tail g p := by
    apply Or.inl
    by_contra! h
    obtain ⟨j,hj,hJeq⟩ := triy
    change x+y=tr j at hJeq
    have hupper : tr j < tr (k+1) := by omega
    have hle : j<k+1 := tr_mono.lt_iff_lt.mp hupper
    have hcontra := tr_mono.monotone (show j≤k by omega)
    omega
  obtain ⟨m,F,hF,hF',hmono,hm,hms,hmo⟩ :=
    sweep (L:=center (k+1)-6) (by omega) (by omega) hd head hs ho (by simp) safe
  exact enter_shell (k:=k+1) (by omega) ⟨hF,by omega⟩
    (by simpa using hg) (by simpa using hgp) hp hd hm hms hmo

private def bitMask (indices : List ℕ) : ℕ :=
  indices.foldr (fun i mask => 2^i ||| mask) 0

private theorem bitMask_test (indices : List ℕ) (i : ℕ) :
    (bitMask indices).testBit i = true ↔ i∈indices := by
  induction indices with
  | nil => simp [bitMask]
  | cons j rest ih =>
    change ((2^j ||| bitMask rest).testBit i = true) ↔ _
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    tauto

-- The initial trace covers both signs through 504, then the positive side through 518
-- together with the negative position -517.
private theorem initial_bits (i : ℕ) :
    used 1023 i ↔ i≤1008 ∨ (i≤1035 ∧ i%2=1) ∨ i=1034 := by
  let extra := (List.range 14).map (fun j => 1009+2*j)
  have he : i ∈ extra ↔ 1009 ≤ i ∧ i ≤ 1035 ∧ i % 2 = 1 := by
    dsimp [extra]
    simp only [List.mem_map,List.mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      omega
    · intro hi
      exact ⟨(i-1009)/2,by omega,by omega⟩
  have mask : WalkState.used state22 = ((2 : ℕ)^1009-1) ||| bitMask (1034::extra) := by
    decide +kernel
  unfold used
  rw [← verified_trace.2 i,mask,Nat.testBit_lor,Bool.or_eq_true,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq,bitMask_test,List.mem_cons,he]
  omega

private theorem initial : Finished 45 := by
  have pos : lane 1023 false 519 ∅ := by
    intro r hr
    simp [rank,initial_bits]
    omega
  have neg : lane 1023 true 505 {517} := by
    intro r hr
    simp only [rank,if_true,Nat.sub_zero,Set.mem_singleton_iff,initial_bits]
    omega
  have head : a 1023=dec (rank true (505-1)) := verified_trace.1.symm
  obtain ⟨m,F,hF,hF',hmono,hm,hms,hmo⟩ :=
    sweep (L:=511) (by decide) (by decide) (Or.inl rfl) head neg pos (by simp) (by
      intro x y _ _ _ hy _
      exact Or.inl (by omega))
  have C : center 45=517 := by decide
  have hmo' : lane m (!true) 519 (tail 519 0) := lane_change hmo (by simp [tail])
  exact finish_shell (k:=45) (by decide) (by omega) (by omega) (by omega)
    (p:=0) (by decide) (Or.inl rfl) (by decide) hm hms hmo'

private theorem all_stages {k : ℕ} (hk : 45≤k) : Finished k := by
  induction k, hk using Nat.le_induction with
  | base => exact initial
  | succ k hk ih => exact finished_next hk ih

private theorem positive_appears {m : ℤ} (hm : 0 < m) : ∃ n : ℕ, a n = m := by
  let r := m.toNat
  have eq : (r:ℤ)=m := Int.toNat_of_nonneg hm.le
  have rp : 0<r := by omega
  let k := r+46
  have hk : 45≤k := by dsimp [k]; omega
  have hr : r < center k-1 := by
    have lb : ∀ j : ℕ, j ≤ tr j := by
      intro j
      induction j with
      | zero => decide
      | succ j ih => rw [tr_succ]; omega
    have h := tr_succ (k-1)
    rw [show k-1+1=k by omega] at h
    have hr := lb (k-1)
    unfold center
    dsimp [k] at *
    omega
  obtain ⟨n,s,f,g,p,d,hf,hf',hg,hgp,hp,hd,head,hs,ho⟩ := all_stages hk
  have hitt : used n (rank false r) := by
    cases s
    · exact lane_fill hs _ rp (by omega)
    · exact lane_fill ho _ rp (by omega)
  unfold used at hitt
  rw [decode_rank false rp] at hitt
  exact history_hit n (by simpa [eq] using hitt)

end TriangularWalkProof

private theorem cofinite_zero32 : OMA.R_oeis_a383442_R1_H1_R1.H1 := by
  refine Set.finite_empty.subset ?_
  intro m hm
  obtain ⟨n, hn⟩ := TriangularWalkProof.positive_appears (m := m) (by have h := hm.1; omega)
  exact (hm.2.2 n hn).elim

private theorem triangolari : OMA.R_oeis_a383442_R1.H1 :=
  TriangularTailCoverage.triangular_from_power_tail 5 504 cofinite_zero32

theorem OMA.solution : OMA.R_oeis_a383442_R1_H1_R1.H2 := by
  refine Set.finite_empty.subset ?_
  intro m hm
  obtain ⟨n, hn⟩ := triangolari m
  exact (hm.2.2 n hn).elim
