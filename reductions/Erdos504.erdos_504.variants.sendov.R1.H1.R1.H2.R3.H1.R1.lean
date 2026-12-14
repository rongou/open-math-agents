import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3

/-!
Weighted Sendov configurations. A full sign word picks one ray from each antipodal pair.
At seven classes, give multiplicity two to the fourteen twisted cyclic shifts of the
all-negative word, and one to the shifts of the word with positive bits 2 and 3.
Every legal star of weight w lies in at least 4w of the 42 words. Word sets at distinct
centres are disjoint, so integrality gives total weight at most ten, even without primeness.

For larger alphabets a least-cardinality overfull subconfiguration has at most B+1 centres.
At B+1 every deletion must leave B unit weights. In particular every radius-one class
neighbourhood at every vertex is still hit after deleting any one other vertex (H1).
At smaller order one vertex has positive free rank, and all proper one-point deletions
of order at least two satisfy the bound (H2). Subconfigurations need not stay prime.

Credit: Sean Hiseman for the weighted model and prior finite computations;
@kokspudding for the directed-turn formalization.
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R1

def H1 : Prop :=
  ∀ {n N : ℕ}, 5 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)),
    let K := 2*n-1
    let B := 2^(n-1)+2^(n-3)
    let cd (a b : ℕ) := min ((a+K-b)%K) ((b+K-a)%K)
    let turn (a b : ℕ) := (b+2*K-a)%(2*K)
    let interval (lo hi a b c : ℕ) := lo ≤ a ∧ a ≤ hi ∧ lo ≤ b ∧ b ≤ hi ∧ lo ≤ c ∧ c ≤ hi
    (∀ x ∈ P, ∀ y ∈ P, d x y < 2*K) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x+K = d x y ∨ d x y+K = d y x) →
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      let a := turn (d x y) (d y z)
      let b := turn (d y z) (d z x)
      let c := turn (d z x) (d x y)
      interval 2 K a b c ∨ interval K (2*K-2) a b c) →
    P.card = B+1 →
    (∀ v ∈ P, ∀ i < K, ∀ x ∈ P, x ≠ v →
      ∃ y ∈ P, y ≠ v ∧ y ≠ x ∧ cd i (d v y%K) < 2) → False

def H2 : Prop :=
  ∀ {n N : ℕ}, 5 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)),
    let K := 2*n-1
    let B := 2^(n-1)+2^(n-3)
    let cd (a b : ℕ) := min ((a+K-b)%K) ((b+K-a)%K)
    let turn (a b : ℕ) := (b+2*K-a)%(2*K)
    let interval (lo hi a b c : ℕ) := lo ≤ a ∧ a ≤ hi ∧ lo ≤ b ∧ b ≤ hi ∧ lo ≤ c ∧ c ≤ hi
    (∀ x ∈ P, ∀ y ∈ P, d x y < 2*K) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x+K = d x y ∨ d x y+K = d y x) →
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      let a := turn (d x y) (d y z)
      let b := turn (d y z) (d z x)
      let c := turn (d z x) (d x y)
      interval 2 K a b c ∨ interval K (2*K-2) a b c) →
    let weight (U : Finset (Fin N)) (v : Fin N) :=
      2^((((Finset.range K).filter (fun i => ∀ w ∈ U, w ≠ v → 2 ≤ cd i (d v w%K))).powerset.filter
        (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ cd i j)).sup Finset.card)
    2 ≤ P.card → P.card ≤ B →
    (∃ v ∈ P, 1 < weight P v) →
    (∀ x ∈ P, 2 ≤ (P.erase x).card → ∑ v ∈ P.erase x, weight (P.erase x) v ≤ B) →
    ∑ v ∈ P, weight P v ≤ B

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
lemma local_check :
    ∃ C : Fin 42 → Finset ℕ,
    (∀ i k, k < 7 → ¬(k ∈ C i ∧ k+7 ∈ C i)) ∧
    ∀ D ∈ (Finset.range 14).powerset,
      (∀ a ∈ D, ∀ b ∈ D, (b+14-a)%14 < 6 ∨ 8 < (b+14-a)%14) →
      let cd (a b : ℕ) := min ((a+7-b)%7) ((b+7-a)%7)
      let free := (Finset.range 7).filter fun a => ∀ b ∈ D, 2 ≤ cd a (b%7)
      let rank := (free.powerset.filter (fun S => ∀ a ∈ S, ∀ b ∈ S, a≠b → 2 ≤ cd a b)).sup Finset.card
      4*2^rank ≤ (Finset.univ.filter (fun i => D ⊆ C i)).card
 := by
  let L : List (Finset ℕ) := [{7,8,9,10,11,12,13},
    {0,8,9,10,11,12,13},
    {0,1,9,10,11,12,13},
    {0,1,2,10,11,12,13},
    {0,1,2,3,11,12,13},
    {0,1,2,3,4,12,13},
    {0,1,2,3,4,5,13},
    {0,1,2,3,4,5,6},
    {7,1,2,3,4,5,6},
    {7,8,2,3,4,5,6},
    {7,8,9,3,4,5,6},
    {7,8,9,10,4,5,6},
    {7,8,9,10,11,5,6},
    {7,8,9,10,11,12,6},
    {7,8,9,10,11,12,13},
    {0,8,9,10,11,12,13},
    {0,1,9,10,11,12,13},
    {0,1,2,10,11,12,13},
    {0,1,2,3,11,12,13},
    {0,1,2,3,4,12,13},
    {0,1,2,3,4,5,13},
    {0,1,2,3,4,5,6},
    {7,1,2,3,4,5,6},
    {7,8,2,3,4,5,6},
    {7,8,9,3,4,5,6},
    {7,8,9,10,4,5,6},
    {7,8,9,10,11,5,6},
    {7,8,9,10,11,12,6},
    {7,8,2,3,11,12,13},
    {0,8,9,3,4,12,13},
    {0,1,9,10,4,5,13},
    {0,1,2,10,11,5,6},
    {7,1,2,3,11,12,6},
    {7,8,2,3,4,12,13},
    {0,8,9,3,4,5,13},
    {0,1,9,10,4,5,6},
    {7,1,2,10,11,5,6},
    {7,8,2,3,11,12,6},
    {7,8,9,3,4,12,13},
    {0,8,9,10,4,5,13},
    {0,1,9,10,11,5,6},
    {7,1,2,10,11,12,6}]
  let C (i : Fin 42) := L[i.val]?.getD ∅
  let sep (a b : ℕ) := (b+14-a)%14 < 6 ∨ 8 < (b+14-a)%14
  let good (D : Finset ℕ) := ∀ a ∈ D, ∀ b ∈ D, sep a b
  let high (A : Finset ℕ) := (Finset.Ico 7 14).filter (fun b => ∀ a ∈ A, sep a b)
  let valid (D : Finset ℕ) : Prop :=
    let cd (a b : ℕ) := min ((a+7-b)%7) ((b+7-a)%7)
    let free := (Finset.range 7).filter fun a => ∀ b ∈ D, 2 ≤ cd a (b%7)
    let rank := (free.powerset.filter (fun S => ∀ a ∈ S, ∀ b ∈ S, a≠b → 2 ≤ cd a b)).sup Finset.card
    4*2^rank ≤ (Finset.univ.filter (fun i => D ⊆ C i)).card
  have cert : ∀ A ∈ (Finset.range 7).powerset, good A →
      ∀ R ∈ (high A).powerset, good R → valid (A ∪ R) := by
    decide +kernel
  refine ⟨C,?_,?_⟩
  · intro i k hk
    have chk : ∀ i : Fin 42, ∀ k : Fin 7, ¬(k.val ∈ C i ∧ k.val+7 ∈ C i) := by decide +kernel
    exact chk i ⟨k,hk⟩
  · intro D hD hg
    let A := D.filter (· < 7)
    let R := D.filter (7 ≤ ·)
    have hA : A ⊆ D := Finset.filter_subset _ _
    have hR : R ⊆ D := Finset.filter_subset _ _
    have e : A ∪ R = D := by
      ext a
      by_cases h : a < 7
      · simp [A,R,h,Nat.not_le.mpr h]
      · simp [A,R,h,Nat.le_of_not_gt h]
    change valid D
    rw [← e]
    apply cert A (Finset.mem_powerset.mpr (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2))
      (fun a ha b hb => hg a (hA ha) b (hA hb)) R _ (fun a ha b hb => hg a (hR ha) b (hR hb))
    apply Finset.mem_powerset.mpr
    intro b hb
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hb).2,
      Finset.mem_range.mp (Finset.mem_powerset.mp hD (hR hb))⟩,fun a ha => hg a (hA ha) b (hR hb)⟩

lemma pack {N K m q : ℕ} (d : Fin N → Fin N → ℕ) (P : Finset (Fin N))
    (C : Fin m → Finset ℕ) (weight : Fin N → ℕ)
    (hr : ∀ x ∈ P, ∀ y ∈ P, d x y < 2*K)
    (hs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (hop : ∀ i k, k < K → ¬(k ∈ C i ∧ k+K ∈ C i))
    (hloc : ∀ v ∈ P, q * weight v ≤
      (Finset.univ.filter (fun i => (P.erase v).image (d v) ⊆ C i)).card) :
    q * (∑ v ∈ P, weight v) ≤ m := by
  let A (v : Fin N) := Finset.univ.filter (fun i => (P.erase v).image (d v) ⊆ C i)
  have dis : (P : Set (Fin N)).PairwiseDisjoint A := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have ax := (Finset.mem_filter.mp hi).2
    have ay := (Finset.mem_filter.mp hj).2
    have xy : d x y ∈ C i := ax (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hxy.symm,hy⟩))
    have yx : d y x ∈ C i := ay (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hxy,hx⟩))
    have h₁ := hr x hx y hy
    have h₂ := hr y hy x hx
    rcases hs x hx y hy hxy with h | h
    · exact hop i _ (by omega : d y x < K) ⟨yx,h.symm ▸ xy⟩
    · exact hop i _ (by omega : d x y < K) ⟨xy,h.symm ▸ yx⟩
  calc q * (∑ v ∈ P, weight v) = ∑ v ∈ P, q * weight v := Finset.mul_sum ..
       _ ≤ ∑ v ∈ P, (A v).card := Finset.sum_le_sum hloc
       _ = (P.biUnion A).card := (Finset.card_biUnion dis).symm
       _ ≤ m := by simpa using (Finset.card_le_univ (P.biUnion A))

lemma separated {N : ℕ} (d : Fin N → Fin N → ℕ) (P : Finset (Fin N))
    (hr : ∀ x ∈ P, ∀ y ∈ P, d x y < 14)
    (hs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + 7 = d x y ∨ d x y + 7 = d y x)
    (ht : ∀ x ∈ P, ∀ v ∈ P, ∀ y ∈ P, x ≠ v → v ≠ y → x ≠ y →
      2 ≤ (d v y + 14 - d x v)%14 ∧ (d v y + 14 - d x v)%14 ≤ 12)
    (v : Fin N) (hv : v ∈ P) :
    ∀ a ∈ (P.erase v).image (d v), ∀ b ∈ (P.erase v).image (d v),
      (b+14-a)%14 < 6 ∨ 8 < (b+14-a)%14 := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hxv,hxP⟩ := Finset.mem_erase.mp hx
  obtain ⟨hyv,hyP⟩ := Finset.mem_erase.mp hy
  by_cases h : x = y
  · subst y
    simp
  have t := ht x hxP v hv y hyP hxv hyv.symm h
  have r₁ := hr v hv x hxP
  have r₂ := hr v hv y hyP
  have r₃ := hr x hxP v hv
  rcases hs v hv x hxP hxv.symm with e | e <;> omega

lemma seven_classes {N : ℕ} (d : Fin N → Fin N → ℕ) (P : Finset (Fin N))
    (hr : ∀ x ∈ P, ∀ y ∈ P, d x y < 14)
    (hs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x+7 = d x y ∨ d x y+7 = d y x)
    (hturn : ∀ x ∈ P, ∀ v ∈ P, ∀ y ∈ P, x ≠ v → v ≠ y → x ≠ y →
      2 ≤ (d v y+14-d x v)%14 ∧ (d v y+14-d x v)%14 ≤ 12) :
    let cd (a b : ℕ) := min ((a+7-b)%7) ((b+7-a)%7)
    ∑ v ∈ P, 2^((((Finset.range 7).filter (fun a =>
      ∀ w ∈ P, w ≠ v → 2 ≤ cd a (d v w%7))).powerset.filter
      (fun X => ∀ i ∈ X, ∀ j ∈ X, i≠j → 2 ≤ cd i j)).sup Finset.card) ≤ 10 := by
  obtain ⟨C, hop, hc⟩ := local_check
  let cd (a b : ℕ) := min ((a+7-b)%7) ((b+7-a)%7)
  let weight (v : Fin N) := 2^((((Finset.range 7).filter (fun a =>
    ∀ w ∈ P, w ≠ v → 2 ≤ cd a (d v w%7))).powerset.filter
    (fun X => ∀ i ∈ X, ∀ j ∈ X, i≠j → 2 ≤ cd i j)).sup Finset.card)
  have result := pack (K := 7) (q := 4) d P C weight hr hs hop (by
    intro v hv
    let D := (P.erase v).image (d v)
    have hd : D ⊆ Finset.range 14 := by
      intro a ha
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_range.mpr (hr v hv w (Finset.mem_erase.mp hw).2)
    have e := hc D (Finset.mem_powerset.mpr hd) (separated d P hr hs hturn v hv)
    have eq : (Finset.range 7).filter (fun a => ∀ b ∈ D, 2 ≤ cd a (b%7)) =
        (Finset.range 7).filter (fun a => ∀ w ∈ P, w ≠ v → 2 ≤ cd a (d v w%7)) := by
      apply Finset.filter_congr
      intro a _
      constructor
      · intro h w hw hwv
        exact h _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hwv,hw⟩))
      · intro h b hb
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
        exact h w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1
    dsimp only at e
    change 4*2^(((_ : Finset ℕ).powerset.filter _).sup Finset.card) ≤ _ at e
    rw [show (Finset.range 7).filter (fun a => ∀ b ∈ D,
      2 ≤ min ((a+7-b%7)%7) ((b%7+7-a)%7)) = _ from eq] at e
    exact e)
  change (∑ v ∈ P, weight v) ≤ 10
  omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3.H1 := by
  intro boundary interior n N hn d P hP hr hs ht _hprime
  by_cases hn4 : n = 4
  · subst n
    have hturn : ∀ x ∈ P, ∀ v ∈ P, ∀ y ∈ P, x ≠ v → v ≠ y → x ≠ y →
        2 ≤ (d v y+14-d x v)%14 ∧ (d v y+14-d x v)%14 ≤ 12 := by
      intro x hx v hv y hy hxv hvy hxy
      rcases ht x hx v hv y hy hxv hvy hxy with e | e
      · exact ⟨e.1, le_trans e.2.1 (by decide : 7 ≤ 12)⟩
      · exact ⟨le_trans (by decide : 2 ≤ 7) e.1, by have := e.2.1; change _ + 2 ≤ 14 at this; omega⟩
    exact seven_classes d P hr hs hturn
  have hn5 : 5 ≤ n := by omega
  let K := 2*n-1
  let B := 2^(n-1)+2^(n-3)
  let cd (a b : ℕ) := min ((a+K-b)%K) ((b+K-a)%K)
  let free (U : Finset (Fin N)) (v : Fin N) := (Finset.range K).filter
    (fun i => ∀ w ∈ U, w ≠ v → 2 ≤ cd i (d v w%K))
  let pool (U : Finset (Fin N)) (v : Fin N) := (free U v).powerset.filter
    (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ cd i j)
  let weight (U : Finset (Fin N)) (v : Fin N) := 2^((pool U v).sup Finset.card)
  let W (U : Finset (Fin N)) := ∑ v ∈ U, weight U v
  have one (U : Finset (Fin N)) (v : Fin N) : 1 ≤ weight U v := Nat.one_le_two_pow
  have count (U : Finset (Fin N)) : U.card ≤ W U := by
    simpa [W] using (Finset.sum_le_sum (s := U) (fun v _ => one U v))
  have b2 : 2 ≤ B := by
    have a := Nat.one_le_two_pow (n := n-1)
    have b := Nat.one_le_two_pow (n := n-3)
    dsimp [B]; omega
  change W P ≤ B
  by_contra! hbad
  let candidates := P.powerset.filter (fun U => 2 ≤ U.card ∧ B < W U)
  have pm : P ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),hP,hbad⟩
  obtain ⟨U,hU,minimal⟩ := candidates.exists_min_image Finset.card ⟨P,pm⟩
  obtain ⟨hsub,u2,hu⟩ := Finset.mem_filter.mp hU
  have sub := Finset.mem_powerset.mp hsub
  have minimal' (S : Finset (Fin N)) (hsu : S ⊆ U) (hlt : S.card < U.card) (h2 : 2 ≤ S.card) :
      W S ≤ B := by
    by_contra! h
    have := minimal S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsu.trans sub),h2,h⟩)
    omega
  have bounded : U.card ≤ B+1 := by
    by_contra! h
    obtain ⟨S,hsu,sc⟩ := Finset.exists_subset_card_eq (le_of_lt h)
    have lower := count S
    have upper := minimal' S hsu (by omega) (by omega)
    omega
  have deletion (x : Fin N) (hx : x ∈ U) (h2 : 2 ≤ (U.erase x).card) : W (U.erase x) ≤ B :=
    minimal' _ (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem hx) h2
  have rangeU := fun x (hx : x ∈ U) y (hy : y ∈ U) => hr x (sub hx) y (sub hy)
  have swapU := fun x (hx : x ∈ U) y (hy : y ∈ U) => hs x (sub hx) y (sub hy)
  let turn (a b : ℕ) := (b+2*K-a)%(2*K)
  let interval (lo hi a b c : ℕ) := lo ≤ a ∧ a ≤ hi ∧ lo ≤ b ∧ b ≤ hi ∧ lo ≤ c ∧ c ≤ hi
  have turnU : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → y ≠ z → x ≠ z →
      let a := turn (d x y) (d y z)
      let b := turn (d y z) (d z x)
      let c := turn (d z x) (d x y)
      interval 2 K a b c ∨ interval K (2*K-2) a b c := by
    intro x hx y hy z hz hxy hyz hxz
    rcases ht x (sub hx) y (sub hy) z (sub hz) hxy hyz hxz with h | h
    · exact Or.inl h
    · right
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
      exact ⟨h1, Nat.le_sub_of_add_le h2, h3, Nat.le_sub_of_add_le h4,
        h5, Nat.le_sub_of_add_le h6⟩
  by_cases size : U.card = B+1
  · apply boundary hn5 d U rangeU swapU turnU size
    intro v hv i hi x hx hxv
    let S := U.erase x
    have vs : v ∈ S := Finset.mem_erase.mpr ⟨hxv.symm,hv⟩
    have sz : S.card = B := by simp [S, Finset.card_erase_of_mem hx, size]
    have ws := deletion x hx (by change 2 ≤ S.card; omega)
    by_contra! none
    have available : i ∈ free S v := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr hi, ?_⟩
      intro y hy hyv
      obtain ⟨hyx,hyU⟩ := Finset.mem_erase.mp hy
      exact none y hyU hyv hyx
    have single : {i} ∈ pool S v := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr available),by simp⟩
    have ir : 1 ≤ (pool S v).sup Finset.card := by simpa using
        (Finset.le_sup (f := Finset.card) single)
    have vw : 1 < weight S v := Nat.one_lt_pow (by omega) (by decide)
    have more := Finset.sum_lt_sum (fun y (_ : y ∈ S) => one S y) ⟨v,vs,vw⟩
    have : S.card < W S := by simpa [W] using more
    change W S ≤ B at ws
    omega
  · have ub : U.card ≤ B := by omega
    have rich : ∃ v ∈ U, 1 < weight U v := by
      by_contra! h
      have := Finset.sum_le_sum (fun v (hv : v ∈ U) => h v hv)
      have : W U ≤ U.card := by simpa [W] using this
      omega
    exact (not_lt_of_ge (interior hn5 d U rangeU swapU turnU u2 ub rich deletion)) hu

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R1
