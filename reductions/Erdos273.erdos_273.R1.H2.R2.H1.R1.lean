import OMAReductions.R_Erdos273_erdos_273_R1_H2_R2

/-!
# An uncoloured sieve for the residual half of Erdős 273

Credit: @Ethant35
Source: https://www.erdosproblems.com/273

Fix a pivot b equal to 3 or 5 and use its modulus to cover one class.
A modulus coprime to b can be shared by all other classes. A multiple
b*d only works in one class. The Chinese remainder theorem synchronizes
the shared offsets, so the remaining choices form a hypergraph on d.

The arithmetic step asks for an uncoloured multicover with a balanced
family of survivor rows. This excludes odd incidence submatrices with
two ones per row and column. Balance is a sufficient condition. The
number of hits per survivor is necessary even without balance.
The last section bounds the projected reciprocal mass independently of
the reduction hypotheses. For the first palette some prime p at least 13
must divide at least p moduli. For the other two the threshold is 19.
Every residue modulo this prime must occur on those moduli.

The second step is Berge's bicolouring theorem, Schrijver, Combinatorial
Optimization, (83.7). We derive the required multicolour case here
by maximizing the total number of colours seen, cf. Corollary 83.1c.
https://www.lamsade.dauphine.fr/~cornaz/Enseignement/M2_MODO/DATA/C8.PDF
-/

namespace OMA.R_Erdos273_erdos_273_R1_H2_R2_H1_R1

/-- A is the common sieve and B consists of the divided moduli.
It is enough to include the minimal distinct survivor rows in F. -/
def H1 : Prop :=
  ∃ (b : ℕ) (Q A B : Finset ℕ) (a r : ℕ → ℕ) (F : Finset (Finset ℕ)),
    ((b = 5 ∧ Q = {7,13,17,19,37,73,97,193,577}) ∨
      (b = 3 ∧ Q = insert 13 (({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ).erase 7))) ∧
    (∀ d ∈ A, ¬ b ∣ d ∧ 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ Q) ∧
    (∀ d ∈ B, 2 ≤ d ∧ (2*(b*d)+1).Prime ∧ 2*(b*d)+1 ∉ Q) ∧
    let hit (n : ℕ) := B.filter fun d => n ≡ r d [MOD d]
    let hole (n : ℕ) := ∀ d ∈ A, ¬ n ≡ a d [MOD d]
    (∀ n, hole n → ∃ e ∈ F, e ⊆ hit n) ∧
    (∀ e ∈ F, b-1 ≤ e.card ∧ ∃ n, hole n ∧ e = hit n) ∧
    ∀ G ⊆ F, ∀ U : Finset ℕ, G.card = U.card →
      (∀ e ∈ G, (e ∩ U).card = 2) →
      (∀ d ∈ U, (G.filter fun e => d ∈ e).card = 2) → Even U.card

/-- Berge's theorem for a balanced finite incidence matrix, with an
arbitrary choice of retained columns V. -/
def H2 : Prop :=
  ∀ F : Finset (Finset ℕ),
    (∀ G ⊆ F, ∀ U : Finset ℕ, G.card = U.card →
      (∀ e ∈ G, (e ∩ U).card = 2) →
      (∀ d ∈ U, (G.filter fun e => d ∈ e).card = 2) → Even U.card) →
    ∀ V : Set ℕ, ∃ f : ℕ → Bool, ∀ e ∈ F,
      ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x ∈ V → y ∈ V →
      ∀ t : Bool, ∃ z ∈ e, z ∈ V ∧ f z = t

section

private theorem image_count (e : Finset ℕ) (c d : ℕ → ℕ)
    (h : ∀ x ∈ e, ∀ y ∈ e, d x = d y → c x = c y) :
    (e.image c).card ≤ (e.image d).card := by
  apply Finset.card_le_card_of_surjOn (fun i => c (Function.invFunOn d (↑e) i))
  intro i hi
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  have h' := Function.invFunOn_pos (s := (↑e : Set ℕ)) (f := d) (b := d x) ⟨x,hx,rfl⟩
  exact ⟨d x, Finset.mem_image.mpr ⟨x,hx,rfl⟩, h _ h'.1 x hx h'.2⟩

/-- Recolouring two classes preserves every already-saturated edge.
Maximizing the sum over all edges forces all of them to be saturated. -/
theorem many_colours (two : H2) (F : Finset (Finset ℕ))
    (bal : ∀ G ⊆ F, ∀ U : Finset ℕ, G.card = U.card →
      (∀ e ∈ G, (e ∩ U).card = 2) →
      (∀ d ∈ U, (G.filter fun e => d ∈ e).card = 2) → Even U.card) (k : ℕ) (hk : 0 < k)
    (large : ∀ e ∈ F, k ≤ e.card) :
    ∃ c : ℕ → ℕ, ∀ e ∈ F, ∀ i < k, ∃ x ∈ e, c x = i := by
  classical
  let score (c : ℕ → ℕ) := ∑ e ∈ F, (e.image c).card
  let S : Set ℕ := {m | ∃ c : ℕ → ℕ, (∀ x, c x < k) ∧ score c = m}
  have ne : S.Nonempty := ⟨_, fun _ => 0, fun _ => hk, rfl⟩
  have bd : BddAbove S := by
    refine ⟨∑ e ∈ F, e.card, ?_⟩
    rintro _ ⟨c,_,rfl⟩
    exact Finset.sum_le_sum fun _ _ => Finset.card_image_le
  obtain ⟨c,hc,hmax⟩ := Nat.sSup_mem ne bd
  refine ⟨c, ?_⟩
  intro E hE i hi
  by_contra miss
  have hmiss : i ∉ E.image c := fun h => miss (Finset.mem_image.mp h)
  have lt : (E.image c).card < E.card := by
    have hs : E.image c ⊂ Finset.range k := by
      refine ⟨?_, fun sub => hmiss (sub (Finset.mem_range.mpr hi))⟩
      intro j hj
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (hc x)
    exact lt_of_lt_of_le (by simpa using Finset.card_lt_card hs) (large E hE)
  obtain ⟨x,hx,y,hy,hxy,heq⟩ := Finset.exists_ne_map_eq_of_card_image_lt lt
  let j := c x
  let V : Set ℕ := {z | c z = i ∨ c z = j}
  obtain ⟨f,hf⟩ := two F bal V
  let d (z : ℕ) := if z ∈ V then (if f z then i else j) else c z
  have hd : ∀ z, d z < k := by
    intro z
    unfold d
    split_ifs
    · exact hi
    · exact hc x
    · exact hc z
  have inside : ∀ z ∈ V, d z = i ∨ d z = j := by
    intro z hz
    simp only [d,if_pos hz]
    split <;> simp
  have outside : ∀ z ∉ V, d z = c z := by
    intro z hz
    exact if_neg hz
  have increase : ∀ e ∈ F, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → u ∈ V → v ∈ V →
      e.image c ⊆ e.image d ∧ i ∈ e.image d := by
    intro e he u hu v hv huv hU hV
    obtain ⟨p,hp,hpV,hp'⟩ := hf e he u hu v hv huv hU hV true
    obtain ⟨q,hq,hqV,hq'⟩ := hf e he u hu v hv huv hU hV false
    have pi : i ∈ e.image d := Finset.mem_image.mpr ⟨p,hp,by simp [d,hpV,hp']⟩
    have qj : j ∈ e.image d := Finset.mem_image.mpr ⟨q,hq,by simp [d,hqV,hq']⟩
    refine ⟨?_, pi⟩
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    by_cases h : w ∈ V
    · rcases h with h|h
      · exact h.symm ▸ pi
      · exact h.symm ▸ qj
    · exact Finset.mem_image.mpr ⟨w,hw,outside w h⟩
  have mono : ∀ e ∈ F, (e.image c).card ≤ (e.image d).card := by
    intro e he
    by_cases pair : ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ u ∈ V ∧ v ∈ V
    · obtain ⟨u,hu,v,hv,huv,hU,hV⟩ := pair
      exact Finset.card_le_card (increase e he u hu v hv huv hU hV).1
    apply image_count
    intro u hu v hv eq
    by_cases hU : u ∈ V
    · by_cases hV : v ∈ V
      · exact congrArg c (by by_contra ne'; exact pair ⟨u,hu,v,hv,ne',hU,hV⟩)
      · have dvc := eq.trans (outside v hV)
        exact False.elim (hV (dvc ▸ inside u hU : c v = i ∨ c v = j))
    · by_cases hV : v ∈ V
      · have duc := eq.symm.trans (outside u hU)
        exact False.elim (hU (duc ▸ inside v hV : c u = i ∨ c u = j))
      · exact (outside u hU).symm.trans (eq.trans (outside v hV))
  have good := increase E hE x hx y hy hxy (Or.inr rfl) (Or.inr heq.symm)
  have better : score c < score d :=
    Finset.sum_lt_sum mono ⟨E,hE,Finset.card_lt_card
      ⟨good.1,fun sub => hmiss (sub good.2)⟩⟩
  exact (not_lt.mpr ((le_csSup bd (show score d ∈ S from ⟨d,hd,rfl⟩)).trans_eq
    hmax.symm)) better

/-- A common shift changes the pivot coordinate by one while fixing A. -/
private theorem common_shift {b : ℕ} (hb : b.Prime) (A : Finset ℕ)
    (ha : ∀ d ∈ A, ¬ b ∣ d) :
    ∃ C : ℕ, C ≡ 1 [MOD b] ∧ ∀ d ∈ A, C ≡ 0 [MOD d] := by
  have cp : b.Coprime (∏ d ∈ A, d) := Nat.coprime_prod_right_iff.mpr
    fun d hd => hb.coprime_iff_not_dvd.mpr (ha d hd)
  obtain ⟨C,hC,hC'⟩ := Nat.chineseRemainder cp 1 0
  exact ⟨C,hC,fun d hd => hC'.of_dvd (Finset.dvd_prod_of_mem (fun n => n) hd)⟩

private theorem shift_off {C b : ℕ} (hC : C ≡ 1 [MOD b])
    (hb : 0 < b) (n : ℕ) (hn : ¬ n ≡ 0 [MOD b]) :
    ∃ i < b-1, ∃ t : ℕ, n + (i+1)*C = b*t := by
  have h0 : n%b ≠ 0 := fun h => hn (Nat.modEq_zero_iff_dvd.mpr
    (Nat.dvd_of_mod_eq_zero h))
  have hlt := Nat.mod_lt n hb
  let i := b - n%b - 1
  have eq : n%b + (i+1)*1 = b := by simp only [i,mul_one]; omega
  refine ⟨i,by unfold i; omega, Nat.modEq_zero_iff_dvd.mp ?_⟩
  apply ((Nat.mod_modEq n b).symm.add (hC.mul_left (i+1))).trans
  rw [eq]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)

private theorem undo_shift (m a j : ℕ) (hm : 0 < m) :
    a + (m-1)*j + j ≡ a [MOD m] := by
  have eq : a + (m-1)*j + j = a + m*j := by
    rw [add_assoc, ← Nat.succ_mul, show (m-1).succ = m by omega]
  rw [eq]
  exact (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right m j)).add_left a |>.trans (by rw [add_zero])

/-- Synchronize the free moduli by CRT. A divided modulus d of colour i
is lifted to b*d and assigned to the class n ≡ -(i+1) modulo b. -/
theorem lift_cover {b : ℕ} {Q A B : Finset ℕ} (a r c : ℕ → ℕ)
    (hb : b.Prime) (pivot : 3 ≤ b ∧ (2*b+1).Prime ∧ 2*b+1 ∉ Q)
    (ha : ∀ d ∈ A, ¬ b ∣ d ∧ 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ Q)
    (hr : ∀ d ∈ B, 2 ≤ d ∧ (2*(b*d)+1).Prime ∧ 2*(b*d)+1 ∉ Q)
    (cover : ∀ n : ℕ, (∃ d ∈ A, n ≡ a d [MOD d]) ∨
      ∀ i < b-1, ∃ d ∈ B, n ≡ r d [MOD d] ∧ c d = i) :
    ∃ (s : Finset ℕ) (w : ℕ → ℕ),
      (∀ d ∈ s, 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ Q) ∧
      ∀ n : ℕ, ∃ d ∈ s, n ≡ w d [MOD d] := by
  obtain ⟨C,hC,hfix⟩ := common_shift hb A fun d hd => (ha d hd).1
  let s := insert b (A ∪ B.image (fun d => b*d))
  let w (d : ℕ) := if d = b then 0 else if d ∈ A then b*a d
    else b*r (d/b) + (d-1)*((c (d/b)+1)*C)
  have hbig : ∀ d ∈ B, b < b*d := by
    intro d hd
    exact (mul_one b).symm.trans_lt (Nat.mul_lt_mul_of_pos_left (hr d hd).1 hb.pos)
  refine ⟨s,w,?_,?_⟩
  · intro d hd
    rcases Finset.mem_insert.mp hd with h|h
    · exact h.symm ▸ pivot
    rcases Finset.mem_union.mp h with h'|h'
    · exact (ha d h').2
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h'
    exact ⟨pivot.1.trans (hbig u hu).le,(hr u hu).2⟩
  intro n
  by_cases hp : n ≡ 0 [MOD b]
  · exact ⟨b,Finset.mem_insert_self _ _,by simpa only [w,if_pos rfl] using hp⟩
  obtain ⟨i,hi,t,ht⟩ := shift_off hC hb.pos n hp
  rcases cover t with ⟨d,hd,he⟩|h
  · have hne : d ≠ b := fun e => (ha d hd).1 (e.symm ▸ dvd_refl b)
    refine ⟨d,Finset.mem_insert_of_mem (Finset.mem_union_left _ hd),?_⟩
    simp only [w,if_neg hne,if_pos hd]
    have step : n + (i+1)*C ≡ n [MOD d] := by
      simpa using ((hfix d hd).mul_left (i+1)).add_left n
    exact step.symm.trans (ht.symm ▸ he.mul_left b)
  · obtain ⟨d,hd,he,hc⟩ := h i hi
    have ne : b*d ≠ b := (hbig d hd).ne'
    have na : b*d ∉ A := fun m => (ha _ m).1 (Nat.dvd_mul_right b d)
    refine ⟨b*d,Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨d,hd,rfl⟩)),?_⟩
    simp only [w,if_neg ne,if_neg na,Nat.mul_div_cancel_left _ hb.pos,hc]
    apply Nat.ModEq.add_right_cancel' ((i+1)*C)
    rw [ht]
    exact (he.mul_left' b).trans (undo_shift _ _ _ (hb.pos.trans (hbig d hd))).symm

private theorem coordinate {C b : ℕ} (hC : C ≡ 1 [MOD b])
    (u i t : ℕ) : u + (i+1)*C + b*t ≡ u + (i+1) [MOD b] := by
  have hz := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right b t)
  simpa only [mul_one, add_zero] using ((hC.mul_left (i+1)).add_left u).add hz

/-- Converse projection, with no balance assumption. The pivot need not
occur in the initial cover. Pick a representative of each nonempty
congruence fibre; cancellation recovers the offsets and the colours. -/
theorem project_cover {b : ℕ} {Q s : Finset ℕ} (w : ℕ → ℕ)
    (hb : b.Prime) (hs : ∀ d ∈ s, 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ Q)
    (hw : ∀ n : ℕ, ∃ d ∈ s, n ≡ w d [MOD d]) :
    ∃ (A B : Finset ℕ) (a r c : ℕ → ℕ),
      (∀ d ∈ A, ¬ b ∣ d ∧ 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ Q) ∧
      (∀ d ∈ B, 2 ≤ d ∧ (2*(b*d)+1).Prime ∧ 2*(b*d)+1 ∉ Q) ∧
      (∀ d ∈ A ∪ B, ∃ v ∈ s, d ∣ v) ∧
      ∀ t : ℕ, (∃ d ∈ A, t ≡ a d [MOD d]) ∨
        ∀ i < b-1, ∃ d ∈ B, t ≡ r d [MOD d] ∧ c d = i := by
  classical
  let A := s.filter fun d => ¬ b ∣ d
  let B := (s.filter fun d => b ∣ d ∧ d ≠ b).image fun d => d/b
  have free : ∀ d ∈ A, ¬ b ∣ d := fun _ hd => (Finset.mem_filter.mp hd).2
  obtain ⟨C,hC,hfix⟩ := common_shift hb A free
  let u := w b
  let P (d t : ℕ) := u + b*t ≡ w d [MOD d]
  let a (d : ℕ) := if h : ∃ t, P d t then h.choose else 0
  let R (d : ℕ) (z : ℕ × ℕ) :=
    z.1 < b-1 ∧ u + (z.1+1)*C + b*z.2 ≡ w (b*d) [MOD b*d]
  let pair (d : ℕ) := if h : ∃ z, R d z then h.choose else (0,0)
  refine ⟨A,B,a,fun d => (pair d).2,fun d => (pair d).1,?_,?_,?_,?_⟩
  · exact fun d hd => ⟨free d hd,hs d (Finset.mem_filter.mp hd).1⟩
  · intro d hd
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hm,hb',ne⟩ := Finset.mem_filter.mp hv
    have eq := Nat.mul_div_cancel' hb'
    rw [eq]
    have h3 := (hs v hm).1
    refine ⟨?_,(hs v hm).2⟩
    by_contra h
    have lo := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < v) hb') hb.pos
    have : v/b = 1 := by omega
    rw [this,mul_one] at eq
    exact ne eq.symm
  · intro d hd
    rcases Finset.mem_union.mp hd with h|h
    · exact ⟨d,(Finset.mem_filter.mp h).1,dvd_refl _⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hm,hb',_⟩ := Finset.mem_filter.mp hv
    exact ⟨v,hm,Nat.div_dvd_of_dvd hb'⟩
  intro t
  by_cases ok : ∃ d ∈ A, P d t
  · obtain ⟨d,hd,hit⟩ := ok
    have ex : ∃ z, P d z := ⟨t,hit⟩
    have hit' : P d (a d) := by simpa only [a,dif_pos ex] using ex.choose_spec
    left
    refine ⟨d,hd,Nat.ModEq.cancel_left_of_coprime
      (hb.coprime_iff_not_dvd.mpr (free d hd)).symm ?_⟩
    exact Nat.ModEq.add_left_cancel' u ((show u + b*t ≡ w d [MOD d] from hit).trans
      (Nat.ModEq.symm hit'))
  right
  intro i hi
  obtain ⟨v,hv,hit⟩ := hw (u + (i+1)*C + b*t)
  have divides : b ∣ v := by
    by_contra h
    have mem : v ∈ A := Finset.mem_filter.mpr ⟨hv,h⟩
    apply ok
    refine ⟨v,mem,?_⟩
    have f : u + (i+1)*C + b*t ≡ u + b*t [MOD v] := by
      simpa only [mul_zero,add_zero] using
        (((hfix v mem).mul_left (i+1)).add_left u).add_right (b*t)
    exact f.symm.trans hit
  have ne : v ≠ b := by
    rintro rfl
    have bad : u + (i+1) ≡ u + 0 [MOD v] :=
      (coordinate hC u i t).symm.trans (by simpa only [add_zero] using hit)
    have := (Nat.ModEq.add_left_cancel' u bad).eq_of_lt_of_lt (by omega) hb.pos
    omega
  have mem : v/b ∈ B := Finset.mem_image.mpr
    ⟨v,Finset.mem_filter.mpr ⟨hv,divides,ne⟩,rfl⟩
  have ex : ∃ z, R (v/b) z := by
    refine ⟨(i,t),hi,?_⟩
    simpa only [Nat.mul_div_cancel' divides] using hit
  have req : R (v/b) (pair (v/b)) := by
    simpa only [pair,dif_pos ex] using ex.choose_spec
  obtain ⟨lt,eq⟩ := req
  rw [Nat.mul_div_cancel' divides] at eq
  have m := eq.trans hit.symm
  have eqi : (pair (v/b)).1 = i := by
    have red := ((coordinate hC u _ _).symm.trans (m.of_dvd divides)).trans
      (coordinate hC u i t)
    have := (Nat.ModEq.add_left_cancel' u red).eq_of_lt_of_lt (by omega) (by omega)
    omega
  rw [eqi] at m
  refine ⟨v/b,mem,?_,eqi⟩
  apply Nat.ModEq.mul_left_cancel' hb.ne_zero
  rw [Nat.mul_div_cancel' divides]
  exact Nat.ModEq.add_left_cancel' _ m.symm

/-- Modulus 6 can be replaced by 3 when the second palette is used.
That palette already forbids 3, so this creates no collision. -/
theorem two_palettes {Q₀ s₀ : Finset ℕ} (w₀ : ℕ → ℕ)
    (hq : Q₀ = {7,13,17,19,37,73,97,193,577} ∨
      Q₀ = {7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} ∨
      Q₀ = insert 13 (({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ).erase 7))
    (hok : ∀ d ∈ s₀, 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ Q₀)
    (hc₀ : ∀ n : ℕ, ∃ d ∈ s₀, n ≡ w₀ d [MOD d]) :
    ∃ (b : ℕ) (Q s : Finset ℕ) (w : ℕ → ℕ),
      ((b = 5 ∧ Q = {7,13,17,19,37,73,97,193,577}) ∨
        (b = 3 ∧ Q = insert 13 (({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ).erase 7))) ∧
      (b = 5 → Q₀ = {7,13,17,19,37,73,97,193,577}) ∧
      (∀ d ∈ s, d = 3 ∨ d ∈ s₀) ∧
      (∀ d ∈ s, 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ Q) ∧
      ∀ n : ℕ, ∃ d ∈ s, n ≡ w d [MOD d] := by
  rcases hq with h|h|h
  · exact ⟨5,Q₀,s₀,w₀,Or.inl ⟨rfl,h⟩,fun _ => h,fun _ hd => Or.inr hd,hok,hc₀⟩
  · subst Q₀
    refine ⟨3,_,insert 3 (s₀.erase 6),fun n => if n = 3 then w₀ 6 else w₀ n,
      Or.inr ⟨rfl,rfl⟩,(by intro he; omega),?_,?_,?_⟩
    · intro d hd
      exact (Finset.mem_insert.mp hd).imp_right Finset.mem_of_mem_erase
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl|hd
      · decide
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hd
      obtain ⟨hlo,hp,hno⟩ := hok d hm
      refine ⟨hlo,hp,fun h => ?_⟩
      rcases Finset.mem_insert.mp h with h|h
      · omega
      · exact hno (Finset.mem_of_mem_erase h)
    intro n
    obtain ⟨d,hd,m⟩ := hc₀ n
    by_cases h : d = 6
    · subst d
      exact ⟨3,Finset.mem_insert_self _ _,m.of_dvd (by decide)⟩
    · have ne : d ≠ 3 := by
        intro bad
        subst d
        exact (hok 3 hd).2.2 (by decide)
      exact ⟨d,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h,hd⟩),
        by simpa only [if_neg ne] using m⟩
  · exact ⟨3,Q₀,s₀,w₀,Or.inr ⟨rfl,h⟩,(by intro he; omega),fun _ hd => Or.inr hd,hok,hc₀⟩

/-- Unconditional lower bound on every survivor row. It is legitimate
to discard a proposed pair of sieves as soon as a single row is short. -/
theorem survivor_bound {Q₀ s₀ : Finset ℕ} (w₀ : ℕ → ℕ)
    (hq : Q₀ = {7,13,17,19,37,73,97,193,577} ∨
      Q₀ = {7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} ∨
      Q₀ = insert 13 (({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ).erase 7))
    (hok : ∀ d ∈ s₀, 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ Q₀)
    (hc₀ : ∀ n : ℕ, ∃ d ∈ s₀, n ≡ w₀ d [MOD d]) :
    ∃ (b : ℕ) (Q A B : Finset ℕ) (a r : ℕ → ℕ),
      ((b = 5 ∧ Q = {7,13,17,19,37,73,97,193,577}) ∨
        (b = 3 ∧ Q = insert 13 (({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ).erase 7))) ∧
      (b = 5 → Q₀ = {7,13,17,19,37,73,97,193,577}) ∧
      (∀ d ∈ A ∪ B, ∃ v, (v = 3 ∨ v ∈ s₀) ∧ d ∣ v) ∧
      (∀ d ∈ A, ¬ b ∣ d ∧ 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ Q) ∧
      (∀ d ∈ B, 2 ≤ d ∧ (2*(b*d)+1).Prime ∧ 2*(b*d)+1 ∉ Q) ∧
      ∀ n : ℕ, (∀ d ∈ A, ¬ n ≡ a d [MOD d]) →
        b-1 ≤ (B.filter fun d => n ≡ r d [MOD d]).card := by
  obtain ⟨b,Q,s,w,hp,hq',hm,hs,hw⟩ := two_palettes w₀ hq hok hc₀
  have hb : b.Prime := by rcases hp with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  obtain ⟨A,B,a,r,c,ha,hr,sub,hc⟩ := project_cover w hb hs hw
  refine ⟨b,Q,A,B,a,r,hp,hq',?_,ha,hr,?_⟩
  · intro d hd
    obtain ⟨v,hv,dv⟩ := sub d hd
    exact ⟨v,hm v hv,dv⟩
  intro n hn
  rcases hc n with ⟨d,hd,m⟩|h
  · exact False.elim (hn d hd m)
  let E := B.filter fun d => n ≡ r d [MOD d]
  have sub : Finset.range (b-1) ⊆ E.image c := by
    intro i hi
    obtain ⟨d,hd,m,eq⟩ := h i (Finset.mem_range.mp hi)
    exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,m⟩,eq⟩
  exact (Finset.card_range (b-1)).symm.trans_le
    ((Finset.card_le_card sub).trans Finset.card_image_le)

/-- Finite Euler-product bound with unrestricted exponents. Close the set
downwards up to its maximum, then strip one copy of p from multiples of p. -/
theorem smooth_budget (P S : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (ok : ∀ d ∈ S, 0 < d ∧ ∀ q : ℕ, q.Prime → q ∣ d → q ∈ P) :
    (∑ d ∈ S, (1:ℚ)/d) ≤ ∏ p ∈ P, (p:ℚ)/(p-1:ℚ) := by
  classical
  induction P using Finset.induction_on generalizing S with
  | empty =>
    have sub : S ⊆ {1} := by
      intro d hd
      apply Finset.mem_singleton.mpr
      by_contra ne
      obtain ⟨q,hq,div⟩ := Nat.exists_prime_and_dvd ne
      exact Finset.notMem_empty q ((ok d hd).2 q hq div)
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (1:ℚ)/d)
      sub (fun _ _ _ => by positivity)
    simpa using h
  | @insert p P fresh ih =>
    have prime := hp p (Finset.mem_insert_self _ _)
    have pos : 1 < (p:ℚ) := by exact_mod_cast prime.one_lt
    let T := (Finset.range (S.sup id + 1)).filter fun d =>
      0 < d ∧ ∀ q : ℕ, q.Prime → q ∣ d → q ∈ insert p P
    have sub : S ⊆ T := fun d hd => Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hd)), ok d hd⟩
    let U := T.filter fun d => p ∣ d
    have rest : (∑ d ∈ T with ¬ p ∣ d, (1:ℚ)/d) ≤ ∏ q ∈ P, (q:ℚ)/(q-1:ℚ) := by
      apply ih _ (fun q hq => hp q (Finset.mem_insert_of_mem hq))
      intro d hd
      obtain ⟨ht,nd⟩ := Finset.mem_filter.mp hd
      obtain ⟨_,hd',hq⟩ := Finset.mem_filter.mp ht
      refine ⟨hd',fun q hq' dv => ?_⟩
      exact (Finset.mem_insert.mp (hq q hq' dv)).resolve_left (fun e => nd (e ▸ dv))
    have div : U.image (fun d => d / p) ⊆ T := by
      intro v hv
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨ht,dv⟩ := Finset.mem_filter.mp hd
      obtain ⟨hlt,hd',hpr⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.div_le_self d p).trans_lt
        (Finset.mem_range.mp hlt)), Nat.div_pos (Nat.le_of_dvd hd' dv) prime.pos,?_⟩
      intro q hq hqd
      exact hpr q hq (hqd.trans (Nat.div_dvd_of_dvd dv))
    have inj : Set.InjOn (fun d => d / p) (↑U : Set ℕ) := by
      intro a ha b hb eq
      have e := congrArg (fun x : ℕ => x*p) eq
      simpa only [Nat.div_mul_cancel (Finset.mem_filter.mp ha).2,
        Nat.div_mul_cancel (Finset.mem_filter.mp hb).2] using e
    have strip : (∑ d ∈ U, (1:ℚ)/d) ≤ (∑ d ∈ T, (1:ℚ)/d)/p := by
      rw [Finset.sum_div]
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg div (fun _ _ _ => by positivity))
      rw [Finset.sum_image inj]
      apply Finset.sum_le_sum
      intro d hd
      have h : ((d/p:ℕ):ℚ)*p = d := by
        exact_mod_cast Nat.div_mul_cancel (Finset.mem_filter.mp hd).2
      rw [div_div,h]
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    rw [Finset.prod_insert fresh,div_mul_eq_mul_div,le_div_iff₀ (by linarith : (0:ℚ) < p-1)]
    have eq := Finset.sum_filter_add_sum_filter_not T (fun d => p ∣ d) (fun d => (1:ℚ)/d)
    rw [le_div_iff₀ (by linarith : (0:ℚ) < p)] at strip
    change (∑ d ∈ U, (1:ℚ)/d) + _ = _ at eq
    nlinarith only [strip, mul_le_mul_of_nonneg_left rest (by linarith : (0:ℚ) ≤ p),
      congrArg (fun z : ℚ => p*z) eq]

private theorem count_class (M d v : ℕ) (hd : 0 < d) (dv : d ∣ M) :
    ((Finset.range M).filter fun n => n ≡ v [MOD d]).card ≤ M/d := by
  have eq : M/d*d = M := Nat.div_mul_cancel dv
  apply le_trans _ (Finset.card_range (M/d)).le
  apply Finset.card_le_card_of_injOn (fun n => n/d)
  · intro n hn
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr
      (eq.symm ▸ Finset.mem_range.mp (Finset.mem_filter.mp hn).1))
  · intro n hn m hm h
    have mod : n % d = m % d :=
      (Finset.mem_filter.mp hn).2.trans (Finset.mem_filter.mp hm).2.symm
    change n / d = m / d at h
    exact (Nat.mod_add_div n d).symm.trans (by rw [mod,h,Nat.mod_add_div])

private theorem count_hits (S : Finset ℕ) (a : ℕ → ℕ) (M : ℕ)
    (ok : ∀ d ∈ S, 0 < d ∧ d ∣ M) :
    (∑ n ∈ Finset.range M, ((S.filter fun d => n ≡ a d [MOD d]).card : ℚ)) ≤
      (M:ℚ) * (∑ d ∈ S, (1:ℚ)/d) := by
  simp_rw [← Finset.sum_boole]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨pos,dv⟩ := ok d hd
  rw [Finset.sum_boole]
  have eq : ((M/d:ℕ):ℚ)*d = M := by exact_mod_cast Nat.div_mul_cancel dv
  rw [← mul_div_assoc,mul_one,← eq, mul_div_cancel_right₀ _ (by exact_mod_cast pos.ne')]
  exact_mod_cast count_class M d (a d) pos dv

/-- The double or quadruple demand applies on the entire complement
of the shared sieve. Count incidences over a common full period. -/
theorem survivor_mass (A B : Finset ℕ) (a r : ℕ → ℕ) (k : ℕ)
    (ha : ∀ d ∈ A, 0 < d) (hb : ∀ d ∈ B, 0 < d)
    (cov : ∀ n : ℕ, (∀ d ∈ A, ¬ n ≡ a d [MOD d]) →
        k ≤ (B.filter fun d => n ≡ r d [MOD d]).card) :
    (k:ℚ) ≤ (k:ℚ)*(∑ d ∈ A, (1:ℚ)/d) + ∑ d ∈ B, (1:ℚ)/d := by
  let M := ∏ d ∈ A ∪ B, d
  have pos : (0:ℚ) < M := by
    exact_mod_cast (show 0 < M from Finset.prod_pos
      fun d hd => (Finset.mem_union.mp hd).elim (ha d) (hb d))
  have left := count_hits A a M fun d hd => ⟨ha d hd,
    Finset.dvd_prod_of_mem (fun v => v) (Finset.mem_union_left B hd)⟩
  have right := count_hits B r M fun d hd => ⟨hb d hd,
    Finset.dvd_prod_of_mem (fun v => v) (Finset.mem_union_right A hd)⟩
  apply le_of_mul_le_mul_left _ pos
  have pt : ∀ n ∈ Finset.range M, (k:ℚ) ≤
      k*((A.filter fun d => n ≡ a d [MOD d]).card:ℚ) +
      ((B.filter fun d => n ≡ r d [MOD d]).card:ℚ) := by
    intro n _
    by_cases h : ∃ d ∈ A, n ≡ a d [MOD d]
    · have lo : 1 ≤ (A.filter fun d => n ≡ a d [MOD d]).card :=
        Finset.card_pos.mpr (by obtain ⟨d,hd,m⟩ := h; exact ⟨d,Finset.mem_filter.mpr ⟨hd,m⟩⟩)
      exact le_add_of_le_of_nonneg
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast lo)) (by positivity)
    · push Not at h
      exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast cov n h)
  have all := Finset.sum_le_sum pt
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum] at all
  apply all.trans
  rw [mul_add,mul_left_comm (M:ℚ) (k:ℚ)]
  exact add_le_add (mul_le_mul_of_nonneg_left left (by positivity)) right

/-- Use integer lower bounds on the weight of inadmissible smooth
numbers. The finite list need not exhaust the excluded numbers. -/
private theorem remove_bad (P S : Finset ℕ) (valid : ℕ → Prop) (D : List ℕ) (m : ℕ)
    (hp : ∀ p ∈ P, p.Prime)
    (hs : ∀ d ∈ S, 0 < d ∧ valid d ∧ ∀ q : ℕ, q.Prime → q ∣ d → q ∈ P)
    (cert : D.Nodup ∧ (∀ d ∈ D, 0 < d ∧ d ∣ (∏ p ∈ P, p)^11 ∧ ¬ valid d) ∧
      (D.map fun d => 1000000/d).sum = m) :
    (∑ d ∈ S, (1:ℚ)/d) + (m:ℚ)/1000000 ≤ ∏ p ∈ P, (p:ℚ)/(p-1:ℚ) := by
  obtain ⟨nd,hex,heq⟩ := cert
  have disj : Disjoint S D.toFinset := Finset.disjoint_left.mpr fun d h g =>
    (hex d (List.mem_toFinset.mp g)).2.2 (hs d h).2.1
  have all : ∀ d ∈ S ∪ D.toFinset, 0 < d ∧ ∀ q : ℕ, q.Prime → q ∣ d → q ∈ P := by
    intro d hd
    rcases Finset.mem_union.mp hd with h|h
    · exact ⟨(hs d h).1,(hs d h).2.2⟩
    obtain ⟨pos,dv,_⟩ := hex d (List.mem_toFinset.mp h)
    refine ⟨pos,?_⟩
    intro q hq hdq
    rw [← Nat.primeFactors_prod hp]
    exact Nat.mem_primeFactors.mpr ⟨hq,hq.dvd_of_dvd_pow (hdq.trans dv),
      (Finset.prod_pos fun p h => (hp p h).pos).ne'⟩
  have h := smooth_budget P _ hp all
  rw [Finset.sum_union disj] at h
  apply le_trans _ h
  apply add_le_add_right
  have total : (∑ d ∈ D.toFinset, 1000000/d) = m := by
    rw [List.sum_toFinset _ nd]
    exact heq
  rw [← total,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro d hd
  have pos : (0:ℚ) < d := by exact_mod_cast (hex d (List.mem_toFinset.mp hd)).1
  rw [div_le_div_iff₀ (by norm_num) pos,one_mul]
  exact_mod_cast Nat.div_mul_le_self 1000000 d

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2600000 in
private theorem pool_5 (A B : Finset ℕ)
    (ha : ∀ d ∈ A, ¬ 5 ∣ d ∧ 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ ({7,13,17,19,37,73,97,193,577} : Finset ℕ))
    (hr : ∀ d ∈ B, 2 ≤ d ∧ (2*(5*d)+1).Prime ∧ 2*(5*d)+1 ∉ ({7,13,17,19,37,73,97,193,577} : Finset ℕ))
    (small : ∀ d ∈ A ∪ B, ∀ p : ℕ, p.Prime → p ∣ d → p < 13) :
    (4:ℚ)*(∑ d ∈ A, (1:ℚ)/d) + (∑ d ∈ B, (1:ℚ)/d) < 4 := by
  let Q : Finset ℕ := ({7,13,17,19,37,73,97,193,577} : Finset ℕ)
  let PA : Finset ℕ := {2,3,7,11}
  let DA : List ℕ := [1, 2, 3, 4, 6, 7, 8, 9, 12, 16, 18, 22, 24, 27, 28, 32, 36, 42, 48, 49, 64, 66, 72, 77, 84,
     88, 96, 108, 112, 121, 126, 132, 144, 147, 154, 162, 192, 196, 242, 252, 256, 264, 288,
     294, 297, 324, 343, 352, 392, 396, 432, 448, 462, 484, 486, 512, 528, 539, 567, 588, 594,
     616, 672, 693, 756, 768]
  have boundA := remove_bad PA A (fun d => 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ Q)
    DA 3353128 (by decide +kernel) (by
      intro d hd
      have hv := (ha d hd).2
      refine ⟨lt_of_lt_of_le (by decide) hv.1,hv,?_⟩
      intro p pp dv
      have h : ∀ q ∈ Finset.range 13, q.Prime → q ≠ 5 → q ∈ PA := by decide +kernel
      exact h p (Finset.mem_range.mpr
        (small d (Finset.mem_union_left _ hd) p pp dv)) pp (fun eq => (ha d hd).1 (eq ▸ dv))) (by decide +kernel)
  let PB : Finset ℕ := {2,3,5,7,11}
  let DB : List ℕ := [1, 2, 5, 8, 9, 11, 12, 14, 16, 20, 22, 30, 32, 35, 36, 44, 45, 48, 50, 55, 56, 72, 77, 80,
     84, 90, 96, 98, 100, 108, 110, 112, 121, 125, 126, 128, 135, 140, 144, 150, 154, 165,
     168, 175, 176, 189, 192]
  have boundB := remove_bad PB B (fun d => 2 ≤ d ∧ (2*(5*d)+1).Prime ∧ 2*(5*d)+1 ∉ Q)
    DB 2803343 (by decide +kernel) (by
      intro d hd
      have hv := hr d hd
      refine ⟨lt_of_lt_of_le (by decide) hv.1,hv,?_⟩
      intro p pp dv
      have h : ∀ q ∈ Finset.range 13, q.Prime → q ∈ PB := by decide +kernel
      exact h p (Finset.mem_range.mpr
        (small d (Finset.mem_union_right _ hd) p pp dv)) pp) (by decide +kernel)
  norm_num [PA,PB,Finset.prod_insert] at boundA boundB ⊢
  linarith only [boundA,boundB]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2600000 in
private theorem pool_3 (A B : Finset ℕ)
    (ha : ∀ d ∈ A, ¬ 3 ∣ d ∧ 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ insert 13 (({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ).erase 7))
    (hr : ∀ d ∈ B, 2 ≤ d ∧ (2*(3*d)+1).Prime ∧ 2*(3*d)+1 ∉ insert 13 (({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ).erase 7))
    (small : ∀ d ∈ A ∪ B, ∀ p : ℕ, p.Prime → p ∣ d → p < 19) :
    (2:ℚ)*(∑ d ∈ A, (1:ℚ)/d) + (∑ d ∈ B, (1:ℚ)/d) < 2 := by
  let Q : Finset ℕ := insert 13 (({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ).erase 7)
  let PA : Finset ℕ := {2,5,7,11,13,17}
  let DA : List ℕ := [1, 2, 4, 5, 7, 8, 10, 13, 14, 16, 17, 20, 22, 25, 28, 32, 34, 35, 40, 49, 52, 55, 56, 64, 70,
     77, 80, 85, 88, 91, 100, 104, 110, 112, 121, 130, 136, 140, 143, 154, 160, 169, 170, 175,
     182, 187, 196, 208, 220, 238, 242, 250, 256, 272, 275, 280, 286, 289, 325, 340, 343, 352,
     364, 374, 385, 392, 400, 416, 425, 442, 448, 484, 490, 500, 512, 520, 539, 544, 550, 560,
     572, 578, 595, 605, 616, 625, 637, 640, 676, 700, 715, 728, 748, 770, 784, 832, 845, 847,
     850, 875, 880, 884, 896, 910, 952, 968, 980, 1000, 1024, 1078, 1088, 1100, 1105, 1120,
     1144, 1156, 1183, 1210, 1225, 1232, 1250, 1280, 1300, 1309, 1352, 1360]
  have boundA := remove_bad PA A (fun d => 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ Q)
    DA 3306560 (by decide +kernel) (by
      intro d hd
      have hv := (ha d hd).2
      refine ⟨lt_of_lt_of_le (by decide) hv.1,hv,?_⟩
      intro p pp dv
      have h : ∀ q ∈ Finset.range 19, q.Prime → q ≠ 3 → q ∈ PA := by decide +kernel
      exact h p (Finset.mem_range.mpr
        (small d (Finset.mem_union_left _ hd) p pp dv)) pp (fun eq => (ha d hd).1 (eq ▸ dv))) (by decide +kernel)
  let PB : Finset ℕ := {2,3,5,7,11,13,17}
  let DB : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 20, 21, 22, 24, 28, 30, 34, 35, 36, 39, 40,
     42, 44, 45, 48, 49, 50, 54, 56, 60, 63, 64, 65, 70, 72, 75, 78, 80, 84, 85, 88, 90, 98,
     99, 104, 105, 108, 117, 119, 120, 126, 130, 132, 136, 140, 144, 150, 154, 160, 162, 168,
     169, 176, 180, 189, 196, 198, 204, 210, 224, 225, 231, 234, 240, 250, 252, 256, 260, 264,
     272, 273, 275, 280, 286, 288, 289, 294, 306, 308, 315, 320, 324, 330, 340, 343, 350, 351,
     360, 364, 374, 384, 392, 400, 405, 408, 416, 420, 429, 440, 442, 450, 459, 462, 468, 480,
     484, 490, 504, 507, 512, 525, 539, 540, 544, 546, 561, 567, 594, 600, 624, 625, 630, 640,
     650, 660, 663, 672]
  have boundB := remove_bad PB B (fun d => 2 ≤ d ∧ (2*(3*d)+1).Prime ∧ 2*(3*d)+1 ∉ Q)
    DB 4313280 (by decide +kernel) (by
      intro d hd
      have hv := hr d hd
      refine ⟨lt_of_lt_of_le (by decide) hv.1,hv,?_⟩
      intro p pp dv
      have h : ∀ q ∈ Finset.range 19, q.Prime → q ∈ PB := by decide +kernel
      exact h p (Finset.mem_range.mpr
        (small d (Finset.mem_union_right _ hd) p pp dv)) pp) (by decide +kernel)
  norm_num [PA,PB,Finset.prod_insert] at boundA boundB ⊢
  linarith only [boundA,boundB]

/-- A necessary prime-factor threshold for every original cover,
without any bound on the number of moduli or their exponents. -/
theorem large_factor {Q₀ s₀ : Finset ℕ} (w₀ : ℕ → ℕ)
    (hq : Q₀ = {7,13,17,19,37,73,97,193,577} ∨
      Q₀ = {7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} ∨
      Q₀ = insert 13 (({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ).erase 7))
    (hok : ∀ d ∈ s₀, 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ Q₀)
    (hc₀ : ∀ n : ℕ, ∃ d ∈ s₀, n ≡ w₀ d [MOD d]) :
    ∃ d ∈ s₀, ∃ p : ℕ, p.Prime ∧ p ∣ d ∧
      (if Q₀ = {7,13,17,19,37,73,97,193,577} then 13 else 19) ≤ p := by
  obtain ⟨b,Q,A,B,a,r,hp,hq',sub,ha,hr,cov⟩ := survivor_bound w₀ hq hok hc₀
  have mass := survivor_mass A B a r (b-1)
    (fun d hd => lt_of_lt_of_le (by decide) (ha d hd).2.1)
    (fun d hd => lt_of_lt_of_le (by decide) (hr d hd).1) cov
  by_contra miss
  have small : ∀ d ∈ A ∪ B, ∀ p : ℕ, p.Prime → p ∣ d →
      p < (if Q₀ = {7,13,17,19,37,73,97,193,577} then 13 else 19) := by
    intro d hd p pp dv
    obtain ⟨v,hv,dv'⟩ := sub d hd
    rcases hv with rfl|h
    · have := Nat.le_of_dvd (by decide : 0 < 3) (dv.trans dv')
      split <;> omega
    · exact lt_of_not_ge fun hle => miss ⟨v,h,p,pp,dv.trans dv',hle⟩
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [if_pos (hq' rfl)] at small
    have h := pool_5 A B ha hr small
    norm_num at mass h
    exact (not_lt.mpr mass) h
  · have small' : ∀ d ∈ A ∪ B, ∀ p : ℕ, p.Prime → p ∣ d → p < 19 := by
      intro d hd p pp dv
      have h := small d hd p pp dv
      split at h <;> omega
    have h := pool_3 A B ha hr small'
    norm_num at mass h
    exact (not_lt.mpr mass) h

/-- A large prime must occur on at least p distinct moduli, with every
residue modulo p represented. Otherwise CRT removes every multiple of p
from a minimal subcover in one step. -/
theorem large_spread {Q₀ s₀ : Finset ℕ} (w₀ : ℕ → ℕ)
    (hq : Q₀ = {7,13,17,19,37,73,97,193,577} ∨
      Q₀ = {7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} ∨
      Q₀ = insert 13 (({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ).erase 7))
    (hok : ∀ d ∈ s₀, 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ Q₀)
    (hc₀ : ∀ n : ℕ, ∃ d ∈ s₀, n ≡ w₀ d [MOD d]) :
    ∃ p : ℕ, p.Prime ∧ (if Q₀ = {7,13,17,19,37,73,97,193,577} then 13 else 19) ≤ p ∧
      p ≤ (s₀.filter fun d => p ∣ d).card ∧
      ∀ i < p, ∃ d ∈ s₀, p ∣ d ∧ w₀ d ≡ i [MOD p] := by
  classical
  let T := s₀.powerset.filter fun s => ∀ n : ℕ, ∃ d ∈ s, n ≡ w₀ d [MOD d]
  have ne : T.Nonempty := ⟨s₀,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.Subset.refl _),hc₀⟩⟩
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image T Finset.card ne
  obtain ⟨sub,cover⟩ := Finset.mem_filter.mp hs
  have incl := Finset.mem_powerset.mp sub
  obtain ⟨v,hv,p,pp,dv,lo⟩ := large_factor w₀ hq (fun d hd => hok d (incl hd)) cover
  have full : ∀ i < p, ∃ d ∈ s₀, p ∣ d ∧ w₀ d ≡ i [MOD p] := by
    intro i hi
    by_contra miss
    let U := s.filter fun d => ¬ p ∣ d
    have u : U ⊆ s := Finset.filter_subset _ _
    have lt : U.card < s.card := Finset.card_lt_card
      ⟨u, fun h => (Finset.mem_filter.mp (h hv)).2 dv⟩
    apply (not_le.mpr lt)
    apply hmin
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (u.trans incl),?_⟩
    intro n
    have cp : p.Coprime (∏ d ∈ U, d) := Nat.coprime_prod_right_iff.mpr fun d hd =>
      pp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hd).2
    obtain ⟨x,hx,hn⟩ := Nat.chineseRemainder cp i n
    obtain ⟨d,hd,m⟩ := cover x
    have hu : d ∈ U := Finset.mem_filter.mpr ⟨hd,fun h =>
      miss ⟨d,incl hd,h,(m.of_dvd h).symm.trans hx⟩⟩
    exact ⟨d,hu,(hn.of_dvd (Finset.dvd_prod_of_mem (fun t => t) hu)).symm.trans m⟩
  refine ⟨p,pp,lo,?_,full⟩
  have sub' : Finset.range p ⊆ (s₀.filter fun d => p ∣ d).image (fun d => w₀ d % p) := by
    intro i hi
    obtain ⟨d,hd,div,m⟩ := full i (Finset.mem_range.mp hi)
    exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,div⟩,
      (show w₀ d % p = i % p from m).trans (Nat.mod_eq_of_lt (Finset.mem_range.mp hi))⟩
  exact (Finset.card_range p).symm.trans_le
    ((Finset.card_le_card sub').trans Finset.card_image_le)

end

theorem main : H1 → H2 → OMA.R_Erdos273_erdos_273_R1_H2_R2.H1 := by
  rintro ⟨b,Q,A,B,a,r,F,hp,ha,hr,hrows,hsize,hbal⟩ two
  have hb : b.Prime ∧ 3 ≤ b ∧ (2*b+1).Prime ∧ 2*b+1 ∉ Q := by
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨c,hc⟩ := many_colours two F hbal (b-1) (by have := hb.2.1; omega)
    fun e he => (hsize e he).1
  have cover : ∀ n : ℕ, (∃ d ∈ A, n ≡ a d [MOD d]) ∨
      ∀ i < b-1, ∃ d ∈ B, n ≡ r d [MOD d] ∧ c d = i := by
    intro n
    by_cases h : ∀ d ∈ A, ¬ n ≡ a d [MOD d]
    · obtain ⟨e,he,le⟩ := hrows n h
      right
      intro i hi
      obtain ⟨d,hd,eq⟩ := hc e he i hi
      have hmem := Finset.mem_filter.mp (le hd)
      exact ⟨d,hmem.1,hmem.2,eq⟩
    · left
      push Not at h
      exact h
  obtain ⟨s,w,hs,hw⟩ := lift_cover a r c hb.1 hb.2 ha hr cover
  refine ⟨Q,s,w,?_,hs,hw⟩
  exact hp.elim (fun h => Or.inl h.2) fun h => Or.inr (Or.inr h.2)

end OMA.R_Erdos273_erdos_273_R1_H2_R2_H1_R1
