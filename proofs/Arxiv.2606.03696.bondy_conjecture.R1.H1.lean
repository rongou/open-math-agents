import OMAReductions.R_Arxiv_2606_03696_bondy_conjecture_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.2606.03696.bondy_conjecture.lean (author @zaileron)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_Arxiv_2606_03696_bondy_conjecture), followed by this step's proof.


/-! Degree-priced linkages and residual-path bounds for longest cycles.
The separator, cycle counts, and small cases are adapted from the repository
proofs of the one, two, three, and large_explicit variants. The incidence
count is adapted from the Round 17 shared-set certificate. -/
section

namespace OMA.BondyK

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}


lemma chain_sub {R : V → V → Prop} {l l₁ : List V} (h : l.IsChain R) (hs : l₁ <:+: l) :
    l₁.IsChain R := by
  obtain ⟨s, t, rfl⟩ := hs
  exact (List.isChain_append.mp (List.isChain_append.mp h).1).2.1


lemma chain_pre {R : V → V → Prop} {l l₁ : List V} (h : l.IsChain R) (hs : l₁ <+: l) :
    l₁.IsChain R := by
  obtain ⟨t, rfl⟩ := hs
  exact (List.isChain_append.mp h).1




def ABP (G : SimpleGraph V) (A B : Finset V) (l : List V) : Prop :=
  l.Nodup ∧ l.IsChain G.Adj ∧ (∃ a ∈ A, l.head? = some a) ∧ (∃ b ∈ B, l.getLast? = some b)




def Sep (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  ∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S

lemma getLast?_app_cons (p q : List V) (y : V) :
    (p ++ y :: q).getLast? = (y :: q).getLast? := by
  rw [List.getLast?_append, List.getLast?_cons]; rfl


lemma erase_loops {R : V → V → Prop} : ∀ l : List V, l.IsChain R →
    ∃ l' : List V, l'.Nodup ∧ l'.IsChain R ∧ l'.head? = l.head? ∧
      l'.getLast? = l.getLast? ∧ ∀ z ∈ l', z ∈ l
  | [], _ => ⟨[], List.nodup_nil, List.isChain_nil, rfl, rfl, fun _ h => h⟩
  | z :: t, h => by
    obtain ⟨t', hnd, hch, hhd, hlast, hsub⟩ := erase_loops t (List.isChain_cons.mp h).2
    by_cases hz : z ∈ t'
    · obtain ⟨u, w, rfl⟩ := List.append_of_mem hz
      have ht : t ≠ [] := by
        rintro rfl; exact absurd (hsub z (by simp)) (by simp)
      obtain ⟨c, hc⟩ : ∃ c, t.getLast? = some c := by
        cases h' : t.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h') ht
        | some c => exact ⟨c, rfl⟩
      refine ⟨z :: w, hnd.sublist (List.sublist_append_right u _), hch.right_of_append, rfl,
        ?_, ?_⟩
      · rw [getLast?_app_cons] at hlast
        rw [hlast, hc, List.getLast?_cons, hc]; rfl
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub a (by simp [ha]))
    · refine ⟨z :: t', List.nodup_cons.mpr ⟨hz, hnd⟩,
        hch.cons (fun y hy => (List.isChain_cons.mp h).1 y (by rw [← hhd]; exact hy)), rfl,
        by rw [List.getLast?_cons, List.getLast?_cons, hlast], ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub a ha)

lemma sep_chain {A B S : Finset V} (hS : Sep G A B S) {l : List V}
    (hch : l.IsChain G.Adj) (hA : ∃ a ∈ A, l.head? = some a)
    (hB : ∃ b ∈ B, l.getLast? = some b) : ∃ z ∈ l, z ∈ S := by
  obtain ⟨l', hnd, hch', hhd, hlast, hsub⟩ := erase_loops l hch
  obtain ⟨z, hz, hzS⟩ := hS l' ⟨hnd, hch', by rw [hhd]; exact hA, by rw [hlast]; exact hB⟩
  exact ⟨z, hsub z hz, hzS⟩

lemma abp_mono {H : SimpleGraph V} (hle : H ≤ G) {A B : Finset V} {l : List V}
    (h : ABP H A B l) : ABP G A B l :=
  ⟨h.1, h.2.1.imp (fun _ _ h => hle h), h.2.2⟩

lemma abp_reverse {A B : Finset V} {l : List V} (h : ABP G A B l) : ABP G B A l.reverse := by
  obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := h
  exact ⟨List.nodup_reverse.mpr hnd, List.isChain_reverse.mpr (hch.imp fun _ _ h => h.symm),
    ⟨b, hb, by simpa using hlb⟩, ⟨a, ha, by simpa using hha⟩⟩

lemma sep_reverse {A B S : Finset V} (h : Sep G A B S) : Sep G B A S := fun l hl => by
  obtain ⟨z, hz, hzS⟩ := h l.reverse (abp_reverse hl)
  exact ⟨z, List.mem_reverse.mp hz, hzS⟩

lemma exists_bad {R R' : V → V → Prop} : ∀ l : List V, l.IsChain R → ¬ l.IsChain R' →
    ∃ p u v q, l = p ++ u :: v :: q ∧ R u v ∧ ¬ R' u v
  | [], _, h' => absurd List.isChain_nil h'
  | [a], _, h' => absurd (List.isChain_singleton a) h'
  | a :: b :: t, h, h' => by
    rw [List.isChain_cons_cons] at h
    by_cases hab : R' a b
    · have : ¬ (b :: t).IsChain R' := fun hc => h' (List.isChain_cons_cons.mpr ⟨hab, hc⟩)
      obtain ⟨p, u, v, q, hl, h1, h2⟩ := exists_bad (b :: t) h.2 this
      exact ⟨a :: p, u, v, q, by rw [hl]; rfl, h1, h2⟩
    · exact ⟨[], a, b, t, rfl, h.1, hab⟩

lemma chain_del {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {l : List V} (hl : l.IsChain G.Adj) (hy : y ∉ l ∨ x ∉ l) : l.IsChain H.Adj :=
  hl.imp_of_mem_imp fun u v hu hv huv => (hH u v).mpr ⟨huv, fun he => by
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> tauto⟩

lemma nodup_aux {p q : List V} {a b : V} (h : (p ++ a :: b :: q).Nodup) : b ∉ p ++ [a] := by
  intro hb
  rw [List.nodup_append] at h
  rcases List.mem_append.mp hb with hb | hb
  · exact h.2.2 b hb b (by simp) rfl
  · have := List.nodup_cons.mp h.2.1
    simp at hb; subst hb; exact this.1 (by simp)

lemma nodup_aux2 {p q : List V} {a b : V} (h : (p ++ a :: b :: q).Nodup) : a ∉ b :: q :=
  (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1

lemma abp_of_prefix {A B : Finset V} {m l : List V} (hp : m <+: l) (hnd : l.Nodup)
    (hA : ∃ a ∈ A, l.head? = some a) (hch : m.IsChain G.Adj)
    (hB : ∃ b ∈ B, m.getLast? = some b) : ABP G A B m := by
  refine ⟨hnd.sublist hp.sublist, hch, ?_, hB⟩
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨b, -, hb⟩ := hB
  obtain ⟨a, ha, hha⟩ := hA
  cases m with
  | nil => simp at hb
  | cons c m => exact ⟨a, ha, by simpa using hha⟩

lemma sep_last {A X : Finset V} : Sep G A X X := fun l hl => by
  obtain ⟨b, hb, hlb⟩ := hl.2.2.2
  exact ⟨b, List.mem_of_getLast? hlb, hb⟩

lemma sep_of_pre {H : SimpleGraph V} {A B X T : Finset V}
    (hpre : ∀ l, ABP G A B l → ∃ m, m <+: l ∧ ABP H A X m) (hT : Sep H A X T) :
    Sep G A B T := fun l hl => by
  obtain ⟨m, hm, hmX⟩ := hpre l hl
  obtain ⟨z, hz, hzT⟩ := hT m hmX
  exact ⟨z, hm.subset hz, hzT⟩

lemma sep_of_suf {H : SimpleGraph V} {A B Y T : Finset V}
    (hsuf : ∀ l, ABP G A B l → ∃ m, m <:+ l ∧ ABP H Y B m) (hT : Sep H Y B T) :
    Sep G A B T := fun l hl => by
  obtain ⟨m, hm, hmX⟩ := hsuf l hl
  obtain ⟨z, hz, hzT⟩ := hT m hmX
  exact ⟨z, hm.subset hz, hzT⟩



lemma exists_first (P : V → Prop) : ∀ l : List V, (∃ z ∈ l, P z) →
    ∃ l1 z l2, l = l1 ++ z :: l2 ∧ P z ∧ ∀ w ∈ l1, ¬ P w
  | [], h => by simp at h
  | a :: t, h => by
    by_cases ha : P a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · obtain ⟨z, hz, hPz⟩ := h
      have : ∃ z ∈ t, P z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hPz ha
        · exact ⟨z, hz, hPz⟩
      obtain ⟨l1, z', l2, rfl, h1, h2⟩ := exists_first P t this
      exact ⟨a :: l1, z', l2, rfl, h1, by simp [ha]; exact h2⟩

lemma exists_last (P : V → Prop) (l : List V) (h : ∃ z ∈ l, P z) :
    ∃ l1 z l2, l = l1 ++ z :: l2 ∧ P z ∧ ∀ w ∈ l2, ¬ P w := by
  obtain ⟨l1, z, l2, hl, h1, h2⟩ := exists_first P l.reverse (by simpa using h)
  refine ⟨l2.reverse, z, l1.reverse, ?_, h1, by simpa using h2⟩
  rw [← List.reverse_reverse l, hl]; simp

lemma trim {A B : Finset V} {l : List V} (hl : ABP G A B l) :
    ∃ l', ABP G A B l' ∧ (∀ x ∈ l'.tail, x ∉ A) ∧ (∀ x ∈ l'.dropLast, x ∉ B) ∧
      ∀ x ∈ l', x ∈ l := by
  obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := hl
  obtain ⟨l1, b', l2, rfl, hb', hl1⟩ :=
    exists_first (· ∈ B) l ⟨b, List.mem_of_getLast? hlb, hb⟩
  have hmA : ∃ z ∈ l1 ++ [b'], z ∈ A := by
    refine ⟨a, ?_, ha⟩
    rcases l1 with _ | ⟨c, l1'⟩
    · simp at hha; simp [hha]
    · simp at hha; simp [hha]
  obtain ⟨m1, a', m2, hm, ha', hm2⟩ := exists_last (· ∈ A) (l1 ++ [b']) hmA
  have hL : l1 ++ b' :: l2 = m1 ++ (a' :: m2) ++ l2 := by
    rw [← hm]; simp
  have hinf : a' :: m2 <:+: l1 ++ b' :: l2 := ⟨m1, l2, hL.symm⟩
  refine ⟨a' :: m2, ⟨hnd.sublist hinf.sublist, chain_sub hch hinf, ⟨a', ha', rfl⟩,
    ⟨b', hb', ?_⟩⟩, hm2, ?_, fun z hz => hinf.subset hz⟩
  · rw [← getLast?_app_cons m1, ← hm]; simp
  · have : l1 = m1 ++ (a' :: m2).dropLast := by
      rw [← List.dropLast_append_cons, ← hm, List.dropLast_concat]
    intro z hz
    exact hl1 z (by rw [this]; exact List.mem_append_right _ hz)

lemma trim_family {A B : Finset V} {k : ℕ} {P : Fin k → List V} (hP : ∀ i, ABP G A B (P i))
    (hd : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j) :
    ∃ P' : Fin k → List V, (∀ i, ABP G A B (P' i) ∧ (∀ x ∈ (P' i).tail, x ∉ A) ∧
        (∀ x ∈ (P' i).dropLast, x ∉ B)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P' i, x ∉ P' j := by
  choose P' h1 h2 h3 h4 using fun i => trim (hP i)
  exact ⟨P', fun i => ⟨h1 i, h2 i, h3 i⟩,
    fun i j hij x hx hx' => hd i j hij x (h4 i x hx) (h4 j x hx')⟩



lemma base {A B : Finset V} {k : ℕ} (hE : ∀ u v, ¬ G.Adj u v)
    (hsep : ∀ S, Sep G A B S → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  have hk : k ≤ (A ∩ B).card := hsep _ (fun l hl => by
    obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := hl
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hha
    cases t with
    | nil =>
      simp at hlb
      exact ⟨a, by simp, Finset.mem_inter.mpr ⟨ha, by rw [hlb]; exact hb⟩⟩
    | cons c t => exact absurd (List.isChain_cons_cons.mp hch).1 (hE a c))
  let e := (A ∩ B).equivFin.symm
  refine ⟨fun i => [(e (Fin.castLE hk i)).1], fun i => ⟨List.nodup_singleton _,
    List.isChain_singleton _, ⟨_, (Finset.mem_inter.mp (e _).2).1, rfl⟩,
    ⟨_, (Finset.mem_inter.mp (e _).2).2, rfl⟩⟩, ?_⟩
  intro i j hij x hx hx'
  simp only [List.mem_singleton] at hx hx'
  exact hij (Fin.castLE_injective hk (e.injective (Subtype.ext (hx.symm.trans hx'))))



lemma pre {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {A B S : Finset V} (hSH : Sep H A B S) {q : List V} (hq : (y :: q).IsChain H.Adj)
    (hqB : ∃ b ∈ B, (y :: q).getLast? = some b) (hqS : ∀ z ∈ y :: q, z ∉ S)
    {l : List V} (hl : ABP G A B l) : ∃ m, m <+: l ∧ ABP H A (insert x S) m := by
  obtain ⟨hnd, hch, hA, hB⟩ := hl
  have key : ∀ l1, l1 <+: l → l1.IsChain H.Adj → (∃ z ∈ l1, z ∈ S) →
      ∃ m, m <+: l ∧ ABP H A (insert x S) m := by
    rintro l1 hp hc ⟨z, hz, hzS⟩
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hz
    have hp' : s ++ [z] <+: s ++ z :: t := ⟨t, by simp⟩
    exact ⟨s ++ [z], hp'.trans hp, abp_of_prefix (hp'.trans hp) hnd hA (chain_pre hc hp')
      ⟨z, Finset.mem_insert_of_mem hzS, by simp⟩⟩
  by_cases hl : l.IsChain H.Adj
  · exact key l (List.prefix_refl l) hl (sep_chain hSH hl hA hB)
  · obtain ⟨p, u, v, q', rfl, huv, hnuv⟩ := exists_bad l hch hl
    have he : s(u, v) = s(x, y) := by
      by_contra hne; exact hnuv ((hH u v).mpr ⟨huv, hne⟩)
    have hp : p ++ [u] <+: p ++ u :: v :: q' := ⟨v :: q', by simp⟩
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      exact ⟨p ++ [u], hp, abp_of_prefix hp hnd hA
        (chain_del hH (chain_pre hch hp) (Or.inl (nodup_aux hnd)))
        ⟨u, Finset.mem_insert_self _ _, by simp⟩⟩
    · subst h1 h2
      have hc : (p ++ [u]).IsChain H.Adj :=
        chain_del hH (chain_pre hch hp) (Or.inr (nodup_aux hnd))
      by_cases hm : ∃ z ∈ p ++ [u], z ∈ S
      · exact key _ hp hc hm
      · exfalso
        push Not at hm
        obtain ⟨z, hz, hzS⟩ := sep_chain hSH (l := p ++ u :: q)
          (List.isChain_split.mpr ⟨hc, hq⟩) (by simpa using hA)
          (by rw [getLast?_app_cons]; exact hqB)
        rcases List.mem_append.mp hz with hz | hz
        · exact hm z (List.mem_append_left _ hz) hzS
        · exact hqS z hz hzS

lemma suf {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {A B S : Finset V} (hSH : Sep H A B S) {p : List V} (hp : (p ++ [x]).IsChain H.Adj)
    (hpA : ∃ a ∈ A, (p ++ [x]).head? = some a) (hpS : ∀ z ∈ p ++ [x], z ∉ S)
    {l : List V} (hl : ABP G A B l) : ∃ m, m <:+ l ∧ ABP H (insert y S) B m := by
  have hH' : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(y, x) := by
    intro u v; rw [Sym2.eq_swap (a := y)]; exact hH u v
  have e : x :: p.reverse = (p ++ [x]).reverse := by simp
  obtain ⟨m, hm, hmA⟩ := pre (x := y) (y := x) (q := p.reverse) hH' (sep_reverse hSH)
    (by rw [e]; exact List.isChain_reverse.mpr (hp.imp fun _ _ h => h.symm))
    (by rw [e, List.getLast?_reverse]; exact hpA)
    (fun z hz => hpS z (by rw [e] at hz; simp at hz ⊢; tauto)) (abp_reverse hl)
  exact ⟨m.reverse, List.reverse_prefix.mp (by simpa using hm), by simpa using abp_reverse hmA⟩



lemma mem_tail_of {c d : List V} {v z : V} (hz : z ∈ d) : z ∈ (c ++ v :: d).tail := by
  cases c <;> simp [hz]

lemma glue {H : SimpleGraph V} (hle : H ≤ G) {x y : V} (hxy : G.Adj x y) {A B S : Finset V}
    (hx : x ∉ S) (hy : y ∉ S) (hSH : Sep H A B S) {k : ℕ} (hk : S.card + 1 = k)
    {P Q : Fin k → List V}
    (hP : ∀ i, ABP H A (insert x S) (P i) ∧ ∀ z ∈ (P i).dropLast, z ∉ insert x S)
    (hPd : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    (hQ : ∀ j, ABP H (insert y S) B (Q j) ∧ ∀ z ∈ (Q j).tail, z ∉ insert y S)
    (hQd : ∀ i j, i ≠ j → ∀ z ∈ Q i, z ∉ Q j) :
    ∃ R : Fin k → List V, (∀ i, ABP G A B (R i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ R i, z ∉ R j := by
  have hxy' : x ≠ y := G.ne_of_adj hxy
  choose lt hltX hlt using fun i => (hP i).1.2.2.2
  choose hd hhdY hhd using fun j => (hQ j).1.2.2.1
  have hPdec : ∀ i, ∃ a, P i = a ++ [lt i] := fun i => List.getLast?_eq_some_iff.mp (hlt i)
  have hQdec : ∀ j, ∃ d, Q j = hd j :: d := fun j => List.head?_eq_some_iff.mp (hhd j)
  have hltmem : ∀ i, lt i ∈ P i := fun i => List.mem_of_getLast? (hlt i)
  have hhdmem : ∀ j, hd j ∈ Q j := fun j => List.mem_of_head? (hhd j)
  have hPS : ∀ i, ∀ z ∈ P i, z ∈ S → z = lt i := by
    intro i z hz hzS
    obtain ⟨a, ha⟩ := hPdec i
    rw [ha] at hz
    rcases List.mem_append.mp hz with h | h
    · exact absurd (Finset.mem_insert_of_mem hzS)
        ((hP i).2 z (by rw [ha, List.dropLast_concat]; exact h))
    · simpa using h
  have hQS : ∀ j, ∀ z ∈ Q j, z ∈ S → z = hd j := by
    intro j z hz hzS
    obtain ⟨d, hd'⟩ := hQdec j
    rw [hd'] at hz
    rcases List.mem_cons.mp hz with h | h
    · exact h
    · exact absurd (Finset.mem_insert_of_mem hzS) ((hQ j).2 z (by rw [hd']; exact h))
  have meet : ∀ i j, ∀ v ∈ P i, v ∈ Q j → v ∈ S := by
    intro i j v hvP hvQ
    by_contra hvS
    obtain ⟨a, b, hab⟩ := List.append_of_mem hvP
    obtain ⟨c, d, hcd⟩ := List.append_of_mem hvQ
    have h1 : (a ++ [v]).IsChain H.Adj := chain_pre (hP i).1.2.1 ⟨b, by rw [hab]; simp⟩
    have h2 : (v :: d).IsChain H.Adj := (hQ j).1.2.1.suffix ⟨c, hcd.symm⟩
    obtain ⟨a0, ha0, hha0⟩ := (hP i).1.2.2.1
    obtain ⟨b0, hb0, hlb0⟩ := (hQ j).1.2.2.2
    obtain ⟨z, hz, hzS⟩ := sep_chain hSH (List.isChain_split.mpr ⟨h1, h2⟩)
      ⟨a0, ha0, by rw [hab] at hha0; simpa using hha0⟩
      ⟨b0, hb0, by rw [hcd, getLast?_app_cons] at hlb0; rw [getLast?_app_cons]; exact hlb0⟩
    rcases List.mem_append.mp hz with hz | hz
    · exact (hP i).2 z (by rw [hab, List.dropLast_append_cons]; exact List.mem_append_left _ hz)
        (Finset.mem_insert_of_mem hzS)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact hvS hzS
      · exact (hQ j).2 z (by rw [hcd]; exact mem_tail_of hz) (Finset.mem_insert_of_mem hzS)
  have hdinj : Function.Injective hd := by
    intro j j' h
    by_contra hne
    exact hQd j j' hne (hd j) (hhdmem j) (h ▸ hhdmem j')
  have hY : (insert y S).card = k := by rw [Finset.card_insert_of_notMem hy, hk]
  have hsurj : ∀ w ∈ insert y S, ∃ j, hd j = w := by
    have himg : Finset.univ.image hd = insert y S := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
        exact hhdY j
      · rw [Finset.card_image_of_injective _ hdinj, Finset.card_univ, Fintype.card_fin, hY]
    intro w hw
    rw [← himg] at hw
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hw
    exact ⟨j, hj⟩
  obtain ⟨f, hf⟩ : ∃ f : V → V, f = fun v => if v = x then y else v := ⟨_, rfl⟩
  have hfx : f x = y := by simp [hf]
  have hfS : ∀ v, v ≠ x → f v = v := by intro v hv; simp [hf, hv]
  have hltS : ∀ i, lt i ≠ x → lt i ∈ S := fun i h =>
    (Finset.mem_insert.mp (hltX i)).resolve_left h
  have hfY : ∀ i, f (lt i) ∈ insert y S := by
    intro i
    by_cases h : lt i = x
    · rw [h, hfx]; exact Finset.mem_insert_self _ _
    · rw [hfS _ h]; exact Finset.mem_insert_of_mem (hltS i h)
  choose σ hσ using fun i => hsurj _ (hfY i)
  have hσinj : Function.Injective σ := by
    intro i i' h
    have h1 : f (lt i) = f (lt i') := by rw [← hσ i, ← hσ i', h]
    have h2 : lt i = lt i' := by
      by_cases ha : lt i = x <;> by_cases hb : lt i' = x
      · rw [ha, hb]
      · rw [ha, hfx, hfS _ hb] at h1; exact absurd (h1 ▸ hltS i' hb) hy
      · rw [hb, hfx, hfS _ ha] at h1; exact absurd (h1.symm ▸ hltS i ha) hy
      · rwa [hfS _ ha, hfS _ hb] at h1
    by_contra hne
    exact hPd i i' hne _ (hltmem i) (h2 ▸ hltmem i')
  obtain ⟨R, hR⟩ : ∃ R : Fin k → List V, R = fun i =>
      if lt i = x then P i ++ Q (σ i) else P i ++ (Q (σ i)).tail := ⟨_, rfl⟩
  have memR : ∀ i z, z ∈ R i → z ∈ P i ∨ z ∈ Q (σ i) := by
    intro i z hz
    rw [hR] at hz
    simp only at hz
    split_ifs at hz
    · exact List.mem_append.mp hz
    · rcases List.mem_append.mp hz with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_tail h)
  have hRabp : ∀ i, ABP G A B (R i) := by
    intro i
    obtain ⟨a, ha⟩ := hPdec i
    obtain ⟨d, hd'⟩ := hQdec (σ i)
    have hPch : (P i).IsChain G.Adj := (hP i).1.2.1.imp fun _ _ h => hle h
    have hQch : (Q (σ i)).IsChain G.Adj := (hQ (σ i)).1.2.1.imp fun _ _ h => hle h
    have hPnd := (hP i).1.1
    have hQnd := (hQ (σ i)).1.1
    obtain ⟨a0, ha0, hha0⟩ := (hP i).1.2.2.1
    obtain ⟨b0, hb0, hlb0⟩ := (hQ (σ i)).1.2.2.2
    rw [ha] at hPch hPnd hha0
    rw [hd'] at hQch hQnd hlb0
    by_cases hx' : lt i = x
    · have hdy : hd (σ i) = y := by rw [hσ i, hx', hfx]
      have hRi : R i = a ++ [lt i] ++ hd (σ i) :: d := by
        rw [hR]; simp only [if_pos hx']; rw [ha, hd']
      rw [hRi]
      refine ⟨?_, ?_, ⟨a0, ha0, by simpa using hha0⟩,
        ⟨b0, hb0, by rw [getLast?_app_cons]; exact hlb0⟩⟩
      · rw [List.nodup_append]
        refine ⟨hPnd, hQnd, ?_⟩
        rintro z hz z' hz' rfl
        have hzS := meet i (σ i) z (by rw [ha]; exact hz) (by rw [hd']; exact hz')
        have := hPS i z (by rw [ha]; exact hz) hzS
        exact hx (by rw [← hx', ← this]; exact hzS)
      · refine hPch.append hQch ?_
        intro u hu w hw
        simp at hu hw
        rw [← hu, ← hw, hx', hdy]; exact hxy
    · have hdl : hd (σ i) = lt i := by rw [hσ i, hfS _ hx']
      have hRi : R i = a ++ lt i :: d := by
        rw [hR]; simp only [if_neg hx']; rw [ha, hd', hdl]; simp
      rw [hdl] at hQch hQnd hlb0
      rw [hRi]
      refine ⟨?_, List.isChain_split.mpr ⟨hPch, hQch⟩, ⟨a0, ha0, by simpa using hha0⟩,
        ⟨b0, hb0, by rw [getLast?_app_cons]; exact hlb0⟩⟩
      have e : a ++ lt i :: d = (a ++ [lt i]) ++ d := by simp
      rw [e, List.nodup_append]
      refine ⟨hPnd, (List.nodup_cons.mp hQnd).2, ?_⟩
      rintro z hz z' hz' rfl
      have hzQ : z ∈ Q (σ i) := by rw [hd', hdl]; exact List.mem_cons_of_mem _ hz'
      have hzS := meet i (σ i) z (by rw [ha]; exact hz) hzQ
      have := hQS (σ i) z hzQ hzS
      rw [hdl] at this
      exact (List.nodup_cons.mp hQnd).1 (this ▸ hz')
  refine ⟨R, hRabp, ?_⟩
  have cross : ∀ i i', i ≠ i' → ∀ z ∈ P i, z ∉ Q (σ i') := by
    intro i i' hii' z h1 h2
    have hzS := meet i (σ i') z h1 h2
    have e1 := hPS i z h1 hzS
    have e2 := hQS (σ i') z h2 hzS
    have hne : lt i ≠ x := fun h => hx (by rw [← h, ← e1]; exact hzS)
    have : hd (σ i) = hd (σ i') := by rw [hσ i, hfS _ hne, ← e1, e2]
    exact hii' (hσinj (hdinj this))
  intro i i' hii' z hz hz'
  rcases memR i z hz with h1 | h1 <;> rcases memR i' z hz' with h2 | h2
  · exact hPd i i' hii' z h1 h2
  · exact cross i i' hii' z h1 h2
  · exact cross i' i (Ne.symm hii') z h2 h1
  · exact hQd (σ i) (σ i') (fun h => hii' (hσinj h)) z h1 h2



lemma step {H : SimpleGraph V} {x y : V} (hle : H ≤ G) (hxy : G.Adj x y)
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    (ih : ∀ (A B : Finset V) (k : ℕ), (∀ S, Sep H A B S → k ≤ S.card) →
      ∃ P : Fin k → List V, (∀ i, ABP H A B (P i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    {A B : Finset V} {k : ℕ} (hsep : ∀ S, Sep G A B S → k ≤ S.card)
    {S : Finset V} (hSH : Sep H A B S) (hSk : S.card < k)
    {p q : List V} (hl0 : ABP G A B (p ++ x :: y :: q)) (hav : ∀ z ∈ p ++ x :: y :: q, z ∉ S) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j := by
  obtain ⟨hnd, hch, hA, hB⟩ := hl0
  have hx : x ∉ S := hav x (by simp)
  have hy : y ∉ S := hav y (by simp)
  have hp : p ++ [x] <+: p ++ x :: y :: q := ⟨y :: q, by simp⟩
  have hs : y :: q <:+ p ++ x :: y :: q := ⟨p ++ [x], by simp⟩
  have hpch : (p ++ [x]).IsChain H.Adj :=
    chain_del hH (chain_pre hch hp) (Or.inl (nodup_aux hnd))
  have hqch : (y :: q).IsChain H.Adj :=
    chain_del hH (hch.suffix hs) (Or.inr (nodup_aux2 hnd))
  have hpre : ∀ l, ABP G A B l → ∃ m, m <+: l ∧ ABP H A (insert x S) m := fun l hl =>
    pre hH hSH hqch (by rw [← getLast?_app_cons p]; simpa using hB)
      (fun z hz => hav z (by simp at hz ⊢; tauto)) hl
  have hsuf : ∀ l, ABP G A B l → ∃ m, m <:+ l ∧ ABP H (insert y S) B m := fun l hl =>
    suf hH hSH hpch (by simpa using hA) (fun z hz => hav z (by simp at hz ⊢; tauto)) hl
  have hXk : k ≤ (insert x S).card := hsep _ (sep_of_pre hpre sep_last)
  have hk : S.card + 1 = k := by rw [Finset.card_insert_of_notMem hx] at hXk; omega
  obtain ⟨P, hP, hPd⟩ := ih A (insert x S) k (fun T hT => hsep T (sep_of_pre hpre hT))
  obtain ⟨Q, hQ, hQd⟩ := ih (insert y S) B k (fun T hT => hsep T (sep_of_suf hsuf hT))
  obtain ⟨P', hP', hP'd⟩ := trim_family hP hPd
  obtain ⟨Q', hQ', hQ'd⟩ := trim_family hQ hQd
  exact glue hle hxy hx hy hSH hk (fun i => ⟨(hP' i).1, (hP' i).2.2⟩) hP'd
    (fun j => ⟨(hQ' j).1, (hQ' j).2.1⟩) hQ'd



theorem menger_aux (G : SimpleGraph V) : ∀ (A B : Finset V) (k : ℕ),
    (∀ S, Sep G A B S → k ≤ S.card) →
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  induction G using WellFoundedLT.induction with
  | _ G ih =>
  intro A B k hsep
  by_cases hE : ∃ x y, G.Adj x y
  swap
  · push Not at hE; exact base hE hsep
  obtain ⟨x, y, hxy⟩ := hE
  obtain ⟨H, hHdef⟩ : ∃ H, H = G.deleteEdges {s(x, y)} := ⟨_, rfl⟩
  have hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y) := by
    intro u v; rw [hHdef, deleteEdges_adj]; simp
  have hle : H ≤ G := hHdef ▸ deleteEdges_le _
  have hlt : H < G := lt_of_le_of_ne hle (fun h => ((hH x y).mp (by rw [h]; exact hxy)).2 rfl)
  by_cases hc : ∀ S, Sep H A B S → k ≤ S.card
  · obtain ⟨P, hP, hPd⟩ := ih H hlt A B k hc
    exact ⟨P, fun i => abp_mono hle (hP i), hPd⟩
  · push Not at hc
    obtain ⟨S, hSH, hSk⟩ := hc
    have hnG : ¬ Sep G A B S := fun h => absurd (hsep S h) (by omega)
    simp only [Sep, not_forall, not_exists, not_and] at hnG
    obtain ⟨l0, hl0, hav⟩ := hnG
    have hnH : ¬ l0.IsChain H.Adj := fun hc => by
      obtain ⟨z, hz, hzS⟩ := hSH l0 ⟨hl0.1, hc, hl0.2.2⟩; exact hav z hz hzS
    obtain ⟨p, u, v, q, rfl, huv, hnuv⟩ := exists_bad l0 hl0.2.1 hnH
    have he : s(u, v) = s(x, y) := by
      by_contra hne; exact hnuv ((hH u v).mpr ⟨huv, hne⟩)
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hl0 hav
    · exact step hle hxy hH (ih H hlt) hsep hSH hSk hl0 hav
    · exact step hle hxy.symm (fun a b => by rw [hH a b, Sym2.eq_swap (a := x) (b := y)])
        (ih H hlt) hsep hSH hSk hl0 hav


theorem menger [DecidableRel G.Adj] (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, (∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S) → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  exact menger_aux G A B k hsep


theorem menger_trim [DecidableRel G.Adj] (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, (∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S) → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i) ∧ (∀ x ∈ (P i).tail, x ∉ A) ∧
        (∀ x ∈ (P i).dropLast, x ∉ B)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  obtain ⟨P, hP, hPd⟩ := menger A B k hsep
  exact trim_family hP hPd





end OMA.BondyK

namespace OMA.CycleLinkage

open SimpleGraph Finset OMA.BondyK

variable {V : Type*} [DecidableEq V] [Fintype V] {m : ℕ}

private def terminalGraph (G : SimpleGraph V) (eligible : V → Fin m → Prop) :
    SimpleGraph (V ⊕ Fin m) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr j => eligible x j
    | .inr j, .inl x => eligible x j
    | .inr _, .inr _ => False
  symm := ⟨by rintro (x | i) (y | j) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (x | i) <;> first | exact G.loopless.irrefl x | exact id⟩

/-- With fewer than m deletions, a surviving terminal has index at least
the number of deleted original vertices. -/
private theorem freeTerminal (S : Finset (V ⊕ Fin m)) (hS : S.card < m) :
    ∃ j : Fin m, S.toLeft.card ≤ j.val ∧ Sum.inr j ∉ S := by
  have hcard := Finset.card_toLeft_add_card_toRight (u := S)
  let start : Fin m := ⟨S.toLeft.card, by omega⟩
  by_contra! h
  have sub : Ici start ⊆ S.toRight := by
    intro j hj
    exact mem_toRight.mpr (h j (show start ≤ j from mem_Ici.mp hj))
  have count := card_le_card sub
  simp [Fin.card_Ici, start] at count
  omega

variable {G : SimpleGraph V} {roots : Finset V}

/-- A path from a surviving root to an eligible tip avoiding each small cut. -/
def CutPaths (G : SimpleGraph V) (roots : Finset V) (eligible : V → Fin m → Prop) : Prop :=
  ∀ (S : Finset V) (j : Fin m), S.card ≤ j.val →
    ∃ (x y : V) (p : G.Walk x y), x ∈ roots ∧ eligible y j ∧
      ∀ z ∈ p.support, z ∉ S



private theorem terminalSep {eligible : V → Fin m → Prop} (h : CutPaths G roots eligible)
    (S : Finset (V ⊕ Fin m))
    (hsep : Sep (terminalGraph G eligible) (roots.map .inl)
      ((univ : Finset (Fin m)).map .inr) S) : m ≤ S.card := by
  classical
  by_contra! hsmall
  obtain ⟨j, hj, hsurv⟩ := freeTerminal S hsmall
  obtain ⟨x, y, p, hx, hy, havoid⟩ := h S.toLeft j hj
  let l : List (V ⊕ Fin m) := p.support.map Sum.inl
  have head : l.head? = some (.inl x) := by
    dsimp only [l]
    rw [← p.cons_tail_support]
    rfl
  have last : l.getLast? = some (.inl y) := by simp [l, List.getLast?_eq_some_getLast p.support_ne_nil]
  have chain : (l ++ [Sum.inr j]).IsChain (terminalGraph G eligible).Adj := by
    apply List.isChain_append.mpr
    refine ⟨(List.isChain_map _).mpr p.isChain_adj_support, .singleton _, ?_⟩
    intro a ha b hb
    simp [last, Option.mem_def] at ha
    simp [Option.mem_def] at hb
    subst a b
    exact hy
  obtain ⟨z, hz, hzS⟩ := sep_chain hsep chain
    ⟨Sum.inl x, mem_map.mpr ⟨x, hx, rfl⟩, by simp [List.head?_append, head]⟩
    ⟨Sum.inr j, mem_map.mpr ⟨j, mem_univ _, rfl⟩, by simp⟩
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact havoid w hw (mem_toLeft.mpr hzS)
  · exact hsurv ((List.mem_singleton.mp hz) ▸ hzS)


private theorem list_of_originals (l : List (V ⊕ Fin m))
    (h : ∀ j : Fin m, Sum.inr j ∉ l) : ∃ q : List V, l = q.map Sum.inl := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a t ih =>
    obtain ⟨q, rfl⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    cases a with
    | inl x => exact ⟨x :: q, rfl⟩
    | inr j => exact (h j List.mem_cons_self).elim

private theorem removeTerminal {eligible : V → Fin m → Prop} {l : List (V ⊕ Fin m)}
    (hp : ABP (terminalGraph G eligible) (roots.map .inl)
      ((univ : Finset (Fin m)).map .inr) l)
    (ht : ∀ z ∈ l.dropLast, z ∉ (univ : Finset (Fin m)).map .inr) :
    ∃ (x : V) (_ : x ∈ roots) (y : V) (j : Fin m) (p : G.Walk x y),
      p.IsPath ∧ eligible y j ∧ l = p.support.map Sum.inl ++ [Sum.inr j] := by
  obtain ⟨hnd, hc, ⟨_, hx, hh⟩, ⟨_, hj, hl⟩⟩ := hp
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hx
  obtain ⟨j, -, rfl⟩ := mem_map.mp hj
  obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.mp hl
  have originals (i : Fin m) : Sum.inr i ∉ l' := by
    intro hi
    exact ht _ (by simpa using hi) (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  obtain ⟨q, rfl⟩ := list_of_originals l' originals
  have hn : q ≠ [] := by rintro rfl; simp at hh
  have hfirst : q.head hn = x := by
    rw [List.head?_append, List.head?_map, List.head?_eq_some_head hn] at hh
    simpa using hh
  have hchain := List.isChain_append.mp hc
  have chain : q.IsChain G.Adj := (List.isChain_map (R := (terminalGraph G eligible).Adj) (Sum.inl : V → V ⊕ Fin m)).mp hchain.1
  have hcost : eligible (q.getLast hn) j :=
    hchain.2.2 (.inl (q.getLast hn)) (by simp [List.getLast?_eq_some_getLast hn])
      (.inr j) (by simp)
  have simple : q.Nodup := ((List.nodup_append.mp hnd).1).of_map _
  subst x
  refine ⟨_, by simpa using hx, _, j, .ofSupport q hn chain, ?_, hcost, ?_⟩
  · simpa [Walk.isPath_def] using simple
  · simp

/-- Nested degree cutoffs can be attained by one family of disjoint paths.
The graph of the returned walks is the original graph. -/
theorem simultaneousPaths (root : Fin m ↪ V) (eligible : V → Fin m → Prop)
    (cut : CutPaths G (univ.map root) eligible) :
    ∃ (σ : Equiv.Perm (Fin m)) (tip : Fin m → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      ∀ i, eligible (tip i) (σ i) := by
  classical
  obtain ⟨L, hL, separate⟩ := menger_trim (G := terminalGraph G eligible)
    ((univ.map root).map .inl) ((univ : Finset (Fin m)).map .inr) m (terminalSep cut)
  have unpack (i : Fin m) := removeTerminal (hL i).1 (hL i).2.2
  choose x hx y slot p hs he hl using unpack
  have idx (i : Fin m) : ∃ j : Fin m, x i = root j := by
    obtain ⟨j, -, h⟩ := mem_map.mp (hx i)
    exact ⟨j, h.symm⟩
  choose idx hi using idx
  have leftmem (i : Fin m) (z : V) (hz : z ∈ (p i).support) : Sum.inl z ∈ L i := by
    rw [hl]; exact List.mem_append_left _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
  have rightmem (i : Fin m) : Sum.inr (slot i) ∈ L i := by simp [hl i]
  have inj : Function.Injective idx := by
    intro i j hij
    by_contra hne
    apply separate i j hne _ (leftmem i _ (p i).start_mem_support)
    have ex : x i = x j := (hi i).trans ((congrArg root hij).trans (hi j).symm)
    exact ex ▸ leftmem j _ (p j).start_mem_support
  have inj' : Function.Injective slot := by
    intro i j hij
    by_contra hne
    exact separate i j hne _ (rightmem i) (hij ▸ rightmem j)
  let order := Equiv.ofBijective idx (Finite.injective_iff_bijective.mp inj)
  let rank := Equiv.ofBijective slot (Finite.injective_iff_bijective.mp inj')
  have start (i : Fin m) : x (order.symm i) = root i :=
    (hi _).trans (congrArg root (order.apply_symm_apply i))
  let arm (i : Fin m) := (p (order.symm i)).copy (start i) rfl
  refine ⟨order.symm.trans rank, fun i => y (order.symm i), arm, ?_, ?_, fun i => he _⟩
  · intro i
    simpa only [arm, Walk.isPath_def, Walk.support_copy] using (hs (order.symm i)).support_nodup
  · intro i j hne z hz hz'
    simp only [arm, Walk.support_copy] at hz hz'
    exact separate _ _ (fun h => hne (order.symm.injective h)) _ (leftmem _ _ hz) (leftmem _ _ hz')


/-- To check cuts it suffices to bound one degree on each possible union
of components meeting a surviving root. -/
theorem cutPaths_of_shores (root : Fin m ↪ V) (eligible : V → Fin m → Prop)
    (shore : ∀ (S W : Finset V) (j : Fin m), S.card ≤ j.val →
      m ≤ W.card + S.card → Disjoint W S →
      (∀ x ∈ W, ∀ y, G.Adj x y → y ∈ W ∨ y ∈ S) →
      ∃ y ∈ W, eligible y j) :
    CutPaths G (univ.map root) eligible := by
  classical
  intro S j hj
  let W := univ.filter fun y => ∃ (x : V) (p : G.Walk x y),
    x ∈ univ.map root ∧ ∀ z ∈ p.support, z ∉ S
  have mem (y : V) : y ∈ W ↔ ∃ (x : V) (p : G.Walk x y),
      x ∈ univ.map root ∧ ∀ z ∈ p.support, z ∉ S := by simp [W]
  have sub : univ.map root ⊆ W ∪ S := by
    intro x hx
    by_cases hs : x ∈ S
    · exact mem_union_right _ hs
    · exact mem_union_left _ ((mem x).mpr ⟨x, .nil, hx, by simpa using hs⟩)
  have sz : m ≤ W.card + S.card := by
    simpa using (card_le_card sub).trans (card_union_le W S)
  have sep : Disjoint W S := Finset.disjoint_left.mpr fun y hy => by
    obtain ⟨x, p, _, hp⟩ := (mem y).mp hy
    exact hp y p.end_mem_support
  have closed (x : V) (hx : x ∈ W) (y : V) (hxy : G.Adj x y) : y ∈ W ∨ y ∈ S := by
    by_cases hs : y ∈ S
    · exact Or.inr hs
    obtain ⟨v, p, hv, hp⟩ := (mem x).mp hx
    apply Or.inl
    refine (mem y).mpr ⟨v, p.concat hxy, hv, ?_⟩
    intro z hz
    have hz' : z ∈ p.support ∨ z = y := by simpa using hz
    exact hz'.elim (hp z) (fun e => e ▸ hs)
  obtain ⟨y, hy, he⟩ := shore S W j hj sz sep closed
  obtain ⟨x, p, hx, hp⟩ := (mem y).mp hy
  exact ⟨x, y, p, hx, he, hp⟩

private theorem degree_on_shore [DecidableRel G.Adj] {W S : Finset V} {x : V}
    (closed : ∀ y, G.Adj x y → y ∈ W ∨ y ∈ S) :
    G.degree x ≤ ((G.neighborFinset x) ∩ W).card + S.card := by
  have sub : G.neighborFinset x ⊆ (G.neighborFinset x ∩ W) ∪ S := by
    intro y hy
    rcases closed y ((G.mem_neighborFinset x y).mp hy) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hy, h⟩)
    · exact mem_union_right _ h
  simpa only [card_neighborFinset_eq_degree] using
    (card_le_card sub).trans (card_union_le _ _)

/-- The empty-core branch. Each induced subgraph contains a vertex of
internal degree at most d. All original-degree ceilings hold at once. -/
theorem degeneracy_linkage [DecidableRel G.Adj] (root : Fin m ↪ V) (d : ℕ)
    (peel : ∀ W : Finset V, W.Nonempty → ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ d) :
    ∃ (σ : Equiv.Perm (Fin m)) (tip : Fin m → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      ∀ i, G.degree (tip i) ≤ d + (σ i).val := by
  apply simultaneousPaths root (fun v j => G.degree v ≤ d + j.val)
  apply cutPaths_of_shores
  intro S W j hj size _ closed
  have hW : W.Nonempty := card_pos.mp (by have := j.isLt; omega)
  obtain ⟨x, hx, hdeg⟩ := peel W hW
  exact ⟨x, hx, (degree_on_shore (W := W) (S := S) (closed x hx)).trans (Nat.add_le_add hdeg hj)⟩


private theorem core_vertex [DecidableRel G.Adj] (A S W : Finset V) (a : ℕ)
    (hne : W.Nonempty) (hin : W ⊆ A) (hdis : Disjoint W S)
    (closed : ∀ x ∈ W, ∀ y, G.Adj x y → y ∈ W ∨ y ∈ S)
    (exterior : ∀ y ∉ A, ((G.neighborFinset y) ∩ A).card ≤ a) :
    ∃ x ∈ W, G.degree x + 1 ≤ a + max A.card S.card := by
  classical
  let Z := S \ A
  let E (x : V) := Z.bipartiteAbove G.Adj x
  obtain ⟨x, hx, hmin⟩ := W.exists_min_image (fun x => (E x).card) hne
  have bound (y : V) (hy : y ∈ Z) : (W.bipartiteBelow G.Adj y).card ≤ a := by
    apply (card_le_card _).trans (exterior y (mem_sdiff.mp hy).2)
    intro z hz
    obtain ⟨hzW, hzy⟩ := mem_filter.mp hz
    exact mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hzy.symm, hin hzW⟩
  have counted : W.card * (E x).card ≤ Z.card * a :=
    Finset.card_mul_le_card_mul G.Adj hmin bound
  have near : insert x (G.neighborFinset x) ⊆ W ∪ S := by
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact mem_union_left _ hx
    · exact mem_union.mpr (closed x hx y ((G.mem_neighborFinset x y).mp h))
  have next (T : Finset V) (hxT : x ∈ T) (inside : ∀ y ∈ W ∪ S, y ∈ A → y ∈ T) :
      G.degree x + 1 ≤ T.card + (E x).card := by
    have sub : insert x (G.neighborFinset x) ⊆ T ∪ E x := by
      intro y hy
      by_cases hyA : y ∈ A
      · exact mem_union_left _ (inside y (near hy) hyA)
      · have hxy : y ∈ G.neighborFinset x := (mem_insert.mp hy).resolve_left
          (fun h => hyA (h ▸ hin hx))
        have hyS := (mem_union.mp (near hy)).resolve_left (fun h => hyA (hin h))
        exact mem_union_right _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨hyS, hyA⟩, (G.mem_neighborFinset x y).mp hxy⟩)
    simpa [G.notMem_neighborFinset_self] using (card_le_card sub).trans (card_union_le _ _)
  have all := card_le_card near
  rw [card_union_of_disjoint hdis] at all
  simp only [card_insert_of_notMem (G.notMem_neighborFinset_self x),
    card_neighborFinset_eq_degree] at all
  have core := next A (hin hx) (fun _ _ h => h)
  have narrow := next (W ∪ (S ∩ A)) (mem_union_left _ hx) (by
    intro y hy hyA
    rcases mem_union.mp hy with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_inter.mpr ⟨h, hyA⟩))
  have narrowSize := card_union_le W (S ∩ A)
  have zsize : Z.card + (S ∩ A).card = S.card := card_sdiff_add_card_inter S A
  refine ⟨x, hx, ?_⟩
  have wpos := card_pos.mpr hne
  rcases le_or_gt W.card a with h | h
  · omega
  rcases le_or_gt Z.card W.card with hz | hz
  · have : (E x).card ≤ a := by
      exact Nat.le_of_mul_le_mul_left (counted.trans (Nat.mul_le_mul_right _ hz)) wpos
    omega
  · by_contra! hbad
    have key : S.card + a < W.card + (S ∩ A).card + (E x).card := by omega
    have grow : W.card * (S.card + a) < W.card * (W.card + (S ∩ A).card + (E x).card) :=
      Nat.mul_lt_mul_of_pos_left key wpos
    have even : 0 ≤ ((W.card : ℤ) - a) * ((Z.card : ℤ) - W.card) :=
      mul_nonneg (by omega) (by omega)
    zify at grow counted zsize
    rw [← zsize] at grow
    nlinarith only [grow, counted, even]

/-- The price ceilings when the peeling order leaves a core of order M. -/
def ceiling (m M a i : ℕ) : ℕ :=
  if i < m - M then a + i else max (a + i) (a + M - 1)

theorem core_linkage [DecidableRel G.Adj] (root : Fin m ↪ V) (A : Finset V) (a : ℕ)
    (peel : ∀ W : Finset V, ¬ W ⊆ A →
      ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ a)
    (exterior : ∀ y ∉ A, ((G.neighborFinset y) ∩ A).card ≤ a) :
    ∃ (σ : Equiv.Perm (Fin m)) (tip : Fin m → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      ∀ i, G.degree (tip i) ≤ ceiling m A.card a (σ i).val := by
  apply simultaneousPaths root (fun v j => G.degree v ≤ ceiling m A.card a j.val)
  apply cutPaths_of_shores
  intro S W j hs size dis closed
  by_cases h : W ⊆ A
  · have hW : W.Nonempty := card_pos.mp (by have := j.isLt; omega)
    obtain ⟨x, hx, hdeg⟩ := core_vertex A S W a hW h dis closed exterior
    have wc := card_le_card h
    refine ⟨x, hx, ?_⟩
    rw [ceiling, if_neg (by omega)]
    omega
  · obtain ⟨x, hx, hdeg⟩ := peel W h
    have b := (degree_on_shore (W := W) (S := S) (closed x hx)).trans (Nat.add_le_add hdeg hs)
    refine ⟨x, hx, ?_⟩
    unfold ceiling
    split <;> omega


private theorem sum_shift (d a : ℕ) :
    (∑ i ∈ range d, (a+i)) = d*a + ∑ i ∈ range d, i := by
  rw [Finset.sum_add_distrib (f := fun _ : ℕ => a) (g := fun i : ℕ => i)]
  simp

private theorem core_sum (m M a : ℕ) (hsize : M + a = m + 1)
    (ha : 2 ≤ a) (hgap : 2*a+1 ≤ m) :
    (∑ i ∈ range m, ceiling m M a i) + m/2 ≤ m*m := by
  let d := a - 1
  let b := M - d
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hb : 3 ≤ b := by dsimp [b, d]; omega
  have hM : M = d + b := by dsimp [b, d]; omega
  have hm : m = (d + b) + d := by dsimp [b, d]; omega
  have ha' : a = d + 1 := by dsimp [d]; omega
  have small (i : ℕ) (hi : i ∈ range d) : ceiling m M a i = a+i := by
    rw [ceiling, if_pos (by have := mem_range.mp hi; omega)]
  have middle (i : ℕ) (hi : i ∈ range b) : ceiling m M a (d+i) = m := by
    have hi' := mem_range.mp hi
    rw [ceiling, if_neg (by omega)]
    omega
  have large (i : ℕ) (_ : i ∈ range d) : ceiling m M a ((d+b)+i) = a+(d+b)+i := by
    rw [ceiling, if_neg (by omega)]
    omega
  have splitSum : (∑ i ∈ range m, ceiling m M a i) =
      ((∑ i ∈ range d, (a+i)) + (∑ _i ∈ range b, m)) +
      (∑ i ∈ range d, (a+(d+b)+i)) := by
    conv_lhs => arg 1; rw [hm]
    rw [sum_range_add, sum_range_add]
    rw [sum_congr rfl small, sum_congr rfl middle, sum_congr rfl large]
  rw [splitSum]
  simp only [sum_shift, sum_const, card_range, nsmul_eq_mul]
  have gauss := Finset.sum_range_id_mul_two d
  have sub : d-1+1=d := by omega
  have half : m/2 ≤ d+(b-2) := by omega
  have saved : (b-2) ≤ d*(b-2) := by simpa using Nat.mul_le_mul_right (b-2) hd
  have hb2 : b-2+2=b := by omega
  rw [ha', hm]
  rw [hm] at half
  zify at gauss sub half saved hb2 ⊢
  rw [show ((d-1 : ℕ) : ℤ) = d - 1 by omega] at gauss
  rw [show ((b-2 : ℕ) : ℤ) = b - 2 by omega] at half saved
  nlinarith only [gauss, half, saved]

private theorem empty_sum (m : ℕ) :
    (∑ i ∈ range m, (m/2 + i)) + m/2 ≤ m*m := by
  rw [sum_shift]
  by_cases hm : m=0
  · simp [hm]
  have gauss := Finset.sum_range_id_mul_two m
  have hfloor : m/2*2 ≤ m := by omega
  have hmul := Nat.mul_le_mul_left m hfloor
  have hsub : m-1+1=m := by omega
  zify at gauss hfloor hmul hsub ⊢
  rw [show ((m-1 : ℕ) : ℤ) = m - 1 by omega] at gauss
  nlinarith only [gauss, hfloor, hmul]

private theorem sum_ceiling {f : Fin m → ℕ} (σ : Equiv.Perm (Fin m)) (price : ℕ → ℕ)
    (h : ∀ i, f i ≤ price (σ i).val) :
    (∑ i, f i) ≤ ∑ j ∈ range m, price j := by
  calc
    (∑ i, f i) ≤ ∑ i : Fin m, price (σ i).val := sum_le_sum (fun i _ => h i)
    _ = ∑ i : Fin m, price i.val := Equiv.sum_comp σ (fun i : Fin m => price i.val)
    _ = ∑ j ∈ range m, price j := Fin.sum_univ_eq_sum_range _ _

/-- Either form of deletion order supplies all the arms from the prescribed
roots, priced in the original graph. -/
theorem priced_arms [DecidableRel G.Adj] (root : Fin m ↪ V)
    (structureBound :
      (∀ W : Finset V, W.Nonempty → ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ m/2) ∨
      ∃ (A : Finset V) (a : ℕ), A.card + a = m + 1 ∧ 2 ≤ a ∧ 2*a+1 ≤ m ∧
        (∀ W : Finset V, ¬ W ⊆ A →
          ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ a) ∧
        ∀ y ∉ A, ((G.neighborFinset y) ∩ A).card ≤ a) :
    ∃ (tip : Fin m → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      (∑ i, G.degree (tip i)) + m/2 ≤ m*m := by
  rcases structureBound with empty | ⟨A, a, size, ha, gap, peel, ext⟩
  · obtain ⟨σ, tip, arm, paths, sep, bounds⟩ := degeneracy_linkage root (m/2) empty
    exact ⟨tip, arm, paths, sep, (Nat.add_le_add_right
      (sum_ceiling σ (fun j => m/2+j) bounds) _).trans (empty_sum m)⟩
  · obtain ⟨σ, tip, arm, paths, sep, bounds⟩ := core_linkage root A a peel ext
    exact ⟨tip, arm, paths, sep, (Nat.add_le_add_right
      (sum_ceiling σ (ceiling m A.card a) bounds) _).trans (core_sum m A.card a size ha gap)⟩


section Peeling

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev inside (x : V) (W : Finset V) := ((G.neighborFinset x) ∩ W).card

private theorem inside_mono {W T : Finset V} (h : W ⊆ T) (x : V) :
    inside G x W ≤ inside G x T := card_le_card (inter_subset_inter_left h)

private def Dense (d : ℕ) (W : Finset V) : Prop := ∀ x ∈ W, d < inside G x W

/-- The union of all sets of minimum internal degree greater than d. -/
private noncomputable def kernel (d : ℕ) : Finset V := by
  classical
  exact univ.filter fun x => ∃ W : Finset V, x ∈ W ∧ Dense G d W

private theorem mem_kernel {x : V} {d : ℕ} :
    x ∈ kernel G d ↔ ∃ W : Finset V, x ∈ W ∧ Dense G d W := by
  classical
  simp [kernel]

private theorem kernel_dense (d : ℕ) : Dense G d (kernel G d) := by
  intro x hx
  obtain ⟨W, hx, hw⟩ := (mem_kernel G).mp hx
  have sub : W ⊆ kernel G d := fun y hy => (mem_kernel G).mpr ⟨W, hy, hw⟩
  exact (hw x hx).trans_le (inside_mono G sub x)

private theorem kernel_peel (d : ℕ) (W : Finset V) (hW : ¬ W ⊆ kernel G d) :
    ∃ x ∈ W, x ∉ kernel G d ∧ inside G x W ≤ d := by
  classical
  by_contra! neg
  let A := kernel G d
  have den : Dense G d (W ∪ A) := by
    intro x hx
    by_cases h : x ∈ A
    · exact (kernel_dense G d x h).trans_le (inside_mono G subset_union_right x)
    · have hxW := (mem_union.mp hx).resolve_right h
      exact (neg x hxW h).trans_le (inside_mono G subset_union_left x)
  apply hW
  intro x hx
  exact (mem_kernel G).mpr ⟨W ∪ A, mem_union_left _ hx, den⟩

private theorem exterior_degree (d : ℕ) {y : V} (h : y ∉ kernel G d) :
    inside G y (kernel G d) ≤ d := by
  obtain ⟨x, hx, hxa, hdeg⟩ := kernel_peel G d (insert y (kernel G d))
    (fun sub => h (sub (mem_insert_self ..)))
  have e := (mem_insert.mp hx).resolve_right hxa
  subst x
  exact (inside_mono G (subset_insert y _) _).trans hdeg

private theorem dense_order (d : ℕ) {A : Finset V} (ha : A.Nonempty) (dense : Dense G d A) :
    d+2 ≤ A.card := by
  obtain ⟨x, hx⟩ := ha
  have sub : G.neighborFinset x ∩ A ⊆ A.erase x := by
    intro y hy
    have he := mem_inter.mp hy
    exact mem_erase.mpr ⟨fun e => (G.notMem_neighborFinset_self x) (e ▸ he.1), he.2⟩
  have h := card_le_card sub
  rw [card_erase_of_mem hx] at h
  have hd := dense x hx
  change d < ((G.neighborFinset x) ∩ A).card at hd
  omega

/-- Saturation supplies a long path between the ends of every missing edge. -/
def SaturatedPaths (m : ℕ) : Prop :=
  ∀ x y : V, x ≠ y → ¬ G.Adj x y →
    ∃ p : G.Walk x y, p.IsPath ∧ m < p.support.length

/-- The endpoint inequality specialized to graphs of circumference at most m. -/
def EndpointBound (m : ℕ) : Prop :=
  ∀ (x y : V) (p : G.Walk x y), p.IsPath → m < p.support.length →
    inside G x p.support.toFinset + inside G y p.support.toFinset ≤ m

private theorem complete_between {m l r : ℕ} (paths : SaturatedPaths G m)
    (endpoint : EndpointBound G m) {A B : Finset V}
    (left : ∀ x ∈ A, l ≤ inside G x A) (right : ∀ y ∈ B, r ≤ inside G y B)
    (big : m < l+r) : ∀ x ∈ A, ∀ y ∈ B, x ≠ y → G.Adj x y := by
  classical
  intro x hx y hy hne
  by_contra missing
  obtain ⟨start, simple, long⟩ := paths x y hne missing
  let possible (n : ℕ) := ∃ (u : V) (_ : u ∈ A) (v : V) (_ : v ∈ B) (p : G.Walk u v),
    p.IsPath ∧ p.support.length = n
  let n := Nat.findGreatest possible (Fintype.card V)
  have witness : possible start.support.length := ⟨x, hx, y, hy, start, simple, rfl⟩
  have large : start.support.length ≤ n :=
    Nat.le_findGreatest simple.support_nodup.length_le_card witness
  obtain ⟨u, hu, v, hv, p, hp, plen⟩ :=
    Nat.findGreatest_spec (P := possible) simple.support_nodup.length_le_card witness
  have maxlen {s t : V} (hs : s ∈ A) (ht : t ∈ B) (q : G.Walk s t) (hq : q.IsPath) :
      q.support.length ≤ n := Nat.le_findGreatest hq.support_nodup.length_le_card
    (show possible q.support.length from ⟨s, hs, t, ht, q, hq, rfl⟩)
  have stopLeft {z : V} (hz : z ∈ A) (hadj : G.Adj u z) : z ∈ p.support := by
    by_contra h
    have b := maxlen hz hv (p.cons hadj.symm) ((Walk.cons_isPath_iff ..).mpr ⟨hp, h⟩)
    simp only [Walk.support_cons, List.length_cons] at b
    omega
  have stopRight {z : V} (hz : z ∈ B) (hadj : G.Adj v z) : z ∈ p.support := by
    by_contra h
    have b := maxlen hu hz (p.concat hadj) ((Walk.concat_isPath_iff ..).mpr ⟨hp, h⟩)
    rw [Walk.support_concat, List.length_append] at b
    simp only [List.length_singleton] at b
    omega
  have leftCount : inside G u A ≤ inside G u p.support.toFinset := by
    apply card_le_card
    intro z hz
    obtain ⟨hadj, hzA⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hadj, List.mem_toFinset.mpr
      (stopLeft hzA ((G.mem_neighborFinset u z).mp hadj))⟩
  have rightCount : inside G v B ≤ inside G v p.support.toFinset := by
    apply card_le_card
    intro z hz
    obtain ⟨hadj, hzB⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hadj, List.mem_toFinset.mpr
      (stopRight hzB ((G.mem_neighborFinset v z).mp hadj))⟩
  have bound := endpoint u v p hp (by omega)
  exact (Nat.not_lt_of_ge ((Nat.add_le_add ((left u hu).trans leftCount)
    ((right v hv).trans rightCount)).trans bound)) big


private theorem clique_neighbors {A : Finset V}
    (cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) {x : V} (hx : x ∈ A) :
    A.card-1 ≤ inside G x A := by
  rw [← card_erase_of_mem hx]
  apply card_le_card
  intro y hy
  obtain ⟨hne, hya⟩ := mem_erase.mp hy
  exact mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr (cl x hx y hya hne.symm), hya⟩

private theorem clique_order_le {A : Finset V} (bound : EndpointBound G m) (hm : 2 ≤ m)
    (cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) : A.card ≤ m := by
  classical
  by_contra! large
  have hn : A.toList ≠ [] := by
    intro h
    have eq := congrArg List.length h
    rw [length_toList, List.length_nil] at eq
    omega
  have chain : A.toList.IsChain G.Adj :=
    (A.nodup_toList.isChain).imp_of_mem_imp fun x y hx hy ne =>
      cl x (mem_toList.mp hx) y (mem_toList.mp hy) ne
  let p := Walk.ofSupport A.toList hn chain
  have supp : p.support = A.toList := Walk.support_ofSupport hn chain
  have path : p.IsPath := by rw [Walk.isPath_def, supp]; exact A.nodup_toList
  have hu := mem_toList.mp (supp ▸ p.start_mem_support)
  have hv := mem_toList.mp (supp ▸ p.end_mem_support)
  have b := bound _ _ p path (by simpa only [supp, length_toList] using large)
  rw [supp, toList_toFinset] at b
  have h₁ := clique_neighbors G cl hu
  have h₂ := clique_neighbors G cl hv
  omega

private theorem kernel_eq_of_complete {d e : ℕ} (he : e ≤ d)
    {A : Finset V} (hA : A = kernel G d) (size : d < A.card)
    (cross : ∀ x ∈ A, ∀ y ∈ kernel G e, x ≠ y → G.Adj x y) :
    kernel G e = A := by
  classical
  apply Subset.antisymm
  · intro y hy
    by_contra h
    have ex := exterior_degree G d (y := y) (hA ▸ h)
    have sub : A ⊆ G.neighborFinset y ∩ A := by
      intro x hx
      have hxy : x ≠ y := fun h' => h (h' ▸ hx)
      exact mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr (cross x hx y hy hxy).symm, hx⟩
    have b := card_le_card sub
    rw [← hA] at ex
    exact (Nat.not_lt_of_ge (b.trans ex)) size
  · intro x hx
    apply (mem_kernel G).mpr
    refine ⟨A, hx, fun y hy => ?_⟩
    rw [hA] at hy ⊢
    exact he.trans_lt (kernel_dense G d y hy)

/-- For a nonspanning cycle order m, saturation and the endpoint inequality
give one of the two deletion orders used by the linkage bound. -/
theorem peeling_dichotomy (hm : 4 ≤ m) (extra : m < Fintype.card V)
    (mindeg : ∀ x, 2 ≤ G.degree x) (saturated : SaturatedPaths G m)
    (endpoints : EndpointBound G m) :
    (∀ W : Finset V, W.Nonempty → ∃ x ∈ W, inside G x W ≤ m/2) ∨
    ∃ (A : Finset V) (a : ℕ), A.card + a = m + 1 ∧ 2 ≤ a ∧ 2*a+1 ≤ m ∧
      (∀ W : Finset V, ¬ W ⊆ A → ∃ x ∈ W, inside G x W ≤ a) ∧
      ∀ y ∉ A, inside G y A ≤ a := by
  classical
  let A := kernel G (m/2)
  by_cases ha : A.Nonempty
  swap
  · left
    intro W hw
    obtain ⟨x, hx, _, bound⟩ := kernel_peel G (m/2) W (fun sub => ha (hw.mono sub))
    exact ⟨x, hx, bound⟩
  have dense : Dense G (m/2) A := kernel_dense G _
  have low := dense_order G _ ha dense
  have cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y :=
    complete_between G saturated endpoints dense dense (by omega)
  have hi := clique_order_le G endpoints (by omega) cl
  let a := m+1-A.card
  have eqn : A.card + a = m+1 := by dsimp [a]; omega
  have small : a ≤ m/2 := by omega
  have cross : ∀ x ∈ A, ∀ y ∈ kernel G a, x ≠ y → G.Adj x y :=
    complete_between G saturated endpoints (fun _ hx => clique_neighbors G cl hx)
      (kernel_dense G a) (by omega)
  have eqcore : kernel G a = A := kernel_eq_of_complete G small rfl (by omega) cross
  have amin : 2 ≤ a := by
    by_contra! bad
    have allDense : Dense G a univ := by
      intro x _
      simpa [inside] using (show a < G.degree x by have := mindeg x; omega)
    have all : A = univ := eq_univ_of_forall fun x => eqcore ▸
      (mem_kernel G).mpr ⟨univ, mem_univ x, allDense⟩
    rw [all, card_univ] at hi
    omega
  right
  refine ⟨A, a, eqn, amin, by omega, ?_, ?_⟩
  · intro W h
    obtain ⟨x, hx, _, bound⟩ := kernel_peel G a W (eqcore ▸ h)
    exact ⟨x, hx, bound⟩
  · intro y hy
    rw [← eqcore] at hy ⊢
    exact exterior_degree G a hy

end Peeling

private def CycleLimit (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ (x : V) (c : G.Walk x x), c.IsCycle → c.length ≤ m

private theorem swap_cycle {x y : V} (p : G.Walk x y) (q : G.Walk y x)
    (h : (p.append q).IsCycle) : (q.append p).IsCycle := by
  have hn := h.three_le_length
  rw [Walk.length_append] at hn
  rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_append, Walk.tail_support_append] at h ⊢
  refine ⟨List.nodup_append_comm.mp h.1, ?_, List.nodup_append_comm.mp h.2.2⟩
  intro e
  have z := congrArg Walk.length e
  simp only [Walk.length_append, Walk.length_nil] at z
  omega

private theorem split_edge {x y : V} (w : G.Walk x y) (e : Sym2 V) (h : e ∈ w.edges) :
    ∃ (v z : V) (p : G.Walk x v) (h : G.Adj v z) (q : G.Walk z y),
      s(v,z) = e ∧ w = p.append (q.cons h) := by
  induction w with
  | nil => simp at h
  | @cons x u y g w ih =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x,u,.nil,g,w,rfl,rfl⟩
    · obtain ⟨v,z,p,f,q,eq,dec⟩ := ih h
      exact ⟨v,z,p.cons g,f,q,eq,congrArg (Walk.cons g) dec⟩

private theorem paths_of_maximal (X : SimpleGraph V)
    (hX : Maximal (fun H : SimpleGraph V => CycleLimit H m) X) : SaturatedPaths X m := by
  classical
  intro x y hne missing
  let H := X ⊔ edge x y
  have bad : ¬ CycleLimit H m := hX.not_prop_of_gt (X.lt_sup_edge x y hne missing)
  simp only [CycleLimit, not_forall, not_le] at bad
  obtain ⟨u, c, hc, long⟩ := bad
  have he : s(x,y) ∈ c.edges := by
    by_contra hxy
    have old (e : Sym2 V) (he : e ∈ c.edges) : e ∈ X.edgeSet := by
      have hh := c.edges_subset_edgeSet he
      rw [show H.edgeSet = X.edgeSet ∪ {s(x,y)} by simp only [H, edgeSet_sup, edgeSet_edge_of_ne hne]] at hh
      exact hh.resolve_right (fun eq => hxy (Set.mem_singleton_iff.mp eq ▸ he))
    have limit := hX.prop u (c.transfer X old) (hc.transfer old)
    rw [Walk.length_transfer] at limit
    omega
  obtain ⟨v,z,p,hvz,q,eq,rfl⟩ := split_edge c _ he
  have swapped := swap_cycle p (q.cons hvz) hc
  change (Walk.cons hvz (q.append p)).IsCycle at swapped
  have simple := ((q.append p).cons_isCycle_iff hvz).mp swapped
  have old (e : Sym2 V) (he : e ∈ (q.append p).edges) : e ∈ X.edgeSet := by
    have hh := (q.append p).edges_subset_edgeSet he
    rw [show H.edgeSet = X.edgeSet ∪ {s(x,y)} by simp only [H, edgeSet_sup, edgeSet_edge_of_ne hne]] at hh
    apply hh.resolve_right
    intro h
    have eb : e = s(v,z) := (Set.mem_singleton_iff.mp h).trans eq.symm
    exact simple.2 (eb ▸ he)
  let path := (q.append p).transfer X old
  have valid : path.IsPath := simple.1.transfer old
  have size : m < path.support.length := by
    simp only [Walk.length_append, Walk.length_cons] at long
    simp only [path, Walk.length_support, Walk.length_transfer, Walk.length_append]
    omega
  rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨path.reverse, valid.reverse, by simpa using size⟩
  · exact ⟨path, valid, size⟩

private theorem saturate (G : SimpleGraph V) (limit : CycleLimit G m) :
    ∃ X : SimpleGraph V, G ≤ X ∧ CycleLimit X m ∧ SaturatedPaths X m := by
  classical
  obtain ⟨X, sub, maximal⟩ := Finite.exists_le_maximal (p := fun H => CycleLimit H m) limit
  exact ⟨X, sub, maximal.prop, paths_of_maximal X maximal⟩


private theorem degree_floor (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (conn : G.IsKConnected k) (v : V) : k ≤ G.degree v := by
  classical
  by_contra! few
  let S := G.neighborFinset v
  have out : v ∉ S := G.notMem_neighborFinset_self v
  have size : S.card < k := few
  have hconn := conn.2 S size
  have cardlt : (insert v S).card < (univ : Finset V).card := by
    rw [card_insert_of_notMem out, card_univ]
    exact (Nat.succ_le_of_lt size).trans_lt conn.1
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card cardlt
  have yw : w ∉ S := fun h => hw (mem_insert_of_mem h)
  have ne : v ≠ w := fun e => hw (e ▸ mem_insert_self ..)
  obtain ⟨p⟩ := hconn.preconnected ⟨v,out⟩ ⟨w,yw⟩
  have start := p.adj_snd (p.not_nil_of_ne (fun e => ne (congrArg Subtype.val e)))
  exact p.snd.2 ((G.mem_neighborFinset v p.snd.val).mpr start)

private theorem conn_mono {G X : SimpleGraph V} (sub : G ≤ X) {k : ℕ}
    (conn : G.IsKConnected k) : X.IsKConnected k := by
  refine ⟨conn.1, fun S h => Connected.mono ?_ (conn.2 S h)⟩
  intro x y
  exact @sub x.val y.val

private theorem limit_of_longest (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (h : G.circumference = m) : CycleLimit G m := by
  intro v p hp
  rw [← h, circumference]
  apply le_csSup _ (show p.length ∈ G.cycleLengths from ⟨v, p, hp, rfl⟩)
  refine ⟨G.edgeFinset.card, ?_⟩
  rintro n ⟨z,w,hw,rfl⟩
  exact hw.isTrail.length_le_card_edgeFinset

/-- Once the path endpoint inequality is available for the saturated
supergraphs, the routes and the degree sum belong to the given block. -/
theorem arms_of_endpoint_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (root : Fin m ↪ V) (hm : 4 ≤ m) (longest : G.circumference = m)
    (conn : G.IsKConnected 2)
    (endpoint : ∀ (X : SimpleGraph V) [DecidableRel X.Adj], G ≤ X → X.IsKConnected 2 →
      (∀ z (c : X.Walk z z), c.IsCycle → c.length ≤ m) → EndpointBound X m) :
    ∃ (tip : Fin m → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      (∑ i, G.degree (tip i)) + m/2 ≤ m*m := by
  classical
  by_cases extra : m < Fintype.card V
  swap
  · refine ⟨root, fun _ => .nil, fun _ => Walk.IsPath.nil, ?_, ?_⟩
    · intro i j h z hz hz'
      simp only [Walk.support_nil, List.mem_singleton] at hz hz'
      exact h (root.injective (hz.symm.trans hz'))
    · have deg (i : Fin m) : G.degree (root i) ≤ m-1 := by
        have := G.degree_lt_card_verts (root i)
        omega
      have sum := Finset.sum_le_sum (s := univ) (fun i _ => deg i)
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at sum
      have hm' : m-1+1=m := by omega
      have equal := congrArg (fun i : ℕ => m*i) hm'
      simp only [Nat.mul_add, Nat.mul_one] at equal
      omega
  obtain ⟨X, sub, limit, saturated⟩ := saturate G (limit_of_longest G m longest)
  have cx := conn_mono sub conn
  have covers := peeling_dichotomy X hm extra (degree_floor X cx) saturated (endpoint X sub cx limit)
  have mono (x : V) (W : Finset V) : inside G x W ≤ inside X x W := by
    apply card_le_card
    intro y hy
    obtain ⟨hy, hw⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨(X.mem_neighborFinset x y).mpr (sub ((G.mem_neighborFinset x y).mp hy)), hw⟩
  apply priced_arms
  rcases covers with empty | ⟨A,a,size,ha,gap,peel,ext⟩
  · left
    intro W hw
    obtain ⟨x,hx,h⟩ := empty W hw
    exact ⟨x,hx,(mono ..).trans h⟩
  · right
    refine ⟨A,a,size,ha,gap,?_, fun y hy => (mono ..).trans (ext y hy)⟩
    intro W hw
    obtain ⟨x,hx,h⟩ := peel W hw
    exact ⟨x,hx,(mono ..).trans h⟩



end OMA.CycleLinkage

namespace OMA.CycleIncidence
open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V] {B : SimpleGraph V} [DecidableRel B.Adj]

/-- A certificate refers to walks in the input graph and covers each designated root. -/
structure Arms (B : SimpleGraph V) {m : ℕ} (root : Fin m → V) where
  tip : Fin m → V
  arm : ∀ i, B.Walk (root i) (tip i)
  paths : ∀ i, (arm i).IsPath
  separate : ∀ i j, i ≠ j → ∀ v, v ∈ (arm i).support → v ∉ (arm j).support

variable {m t : ℕ} {q : Fin m → V}

omit [DecidableEq V] [Fintype V] [DecidableRel B.Adj] in
theorem Arms.tip_injective (a : Arms B q) : Function.Injective a.tip := by
  intro i j h
  by_contra different
  exact a.separate i j different (a.tip i) (a.arm i).end_mem_support
    (h.symm ▸ (a.arm j).end_mem_support)

def Arms.reps (a : Arms B q) : Finset V := univ.image a.tip

omit [Fintype V] [DecidableRel B.Adj] in
theorem Arms.card_reps (a : Arms B q) : a.reps.card = m := by
  simp [Arms.reps,card_image_of_injective _ a.tip_injective]

omit [DecidableEq V] [Fintype V] [DecidableRel B.Adj] in
theorem Arms.all_roots_reserved (a : Arms B q) (i j : Fin m) (ne : i ≠ j) :
    q j ∉ (a.arm i).support :=
  a.separate j i ne.symm (q j) (a.arm j).start_mem_support

omit [DecidableEq V] [Fintype V] [DecidableRel B.Adj] in
theorem join_simple {s u v : V} {p : B.Walk s u} {d : B.Walk u v}
    (hp : p.IsPath) (hd : d.IsPath) (sep : p.support.Disjoint d.support.tail) :
    (p.append d).IsPath := by
  rw [SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support_append,List.nodup_append']
  exact ⟨hp.support_nodup, hd.support_nodup.tail, sep⟩

omit [DecidableEq V] [Fintype V] [DecidableRel B.Adj] in
/-- Turn two genuine arcs on the residual cycle into both bounds on the offset.
    The two separation hypotheses are precisely what first entry supplies. -/
theorem two_arc_offset {s z z' u : V} (prefixPath : B.Walk s z) (arm : B.Walk z' u)
    (arcs : Bool → B.Walk z z') (m j g : ℕ)
    (hp : prefixPath.IsPath) (ha : arm.IsPath) (hc : ∀ b, (arcs b).IsPath)
    (first : ∀ b, prefixPath.support.Disjoint (arcs b).support.tail)
    (last : ∀ b, (prefixPath.append (arcs b)).support.Disjoint arm.support.tail)
    (length₁ : (arcs true).length = j) (length₂ : (arcs false).length = m-j)
    (maximal : ∀ path : B.Walk s u, path.IsPath → path.length ≤ g) :
    j ≤ g ∧ m-j ≤ g := by
  have each (b : Bool) : (arcs b).length ≤ g := by
    have h := maximal _ (join_simple (join_simple hp (hc b) (first b)) ha (last b))
    simp only [SimpleGraph.Walk.length_append] at h
    omega
  exact ⟨length₁ ▸ each true,length₂ ▸ each false⟩

omit [Fintype V] in
/-- Vertices at nonexceptional offsets can appear only in a two-sided interval. -/
theorem interval_loss (R A : Finset V) (size : R.card=m) (g : ℕ)
    (half : m ≤ 2*g) (short : g < m) (offset : V → ℕ)
    (one : Set.InjOn offset (↑R : Set V))
    (compatible : ∀ v ∈ R, v ∈ A → offset v=0 ∨ (m-g ≤ offset v ∧ offset v ≤ g)) :
    2*(m-g-1) ≤ (R \ A).card := by
  let H := (R ∩ A).image offset
  have sub : H ⊆ insert 0 (Icc (m-g) g) := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    obtain ⟨hr,ha⟩ := mem_inter.mp hv
    rcases compatible v hr ha with he|he
    · simp [he]
    · exact mem_insert_of_mem (mem_Icc.mpr he)
  have sz : H.card = (R ∩ A).card :=
    card_image_of_injOn (fun _ hu _ hv eq => one (mem_inter.mp hu).1 (mem_inter.mp hv).1 eq)
  have h1 := card_le_card sub
  have h2 := card_insert_le 0 (Icc (m-g) g)
  rw [Nat.card_Icc] at h2
  have h3 := card_sdiff_add_card_inter R A
  omega

/-- Both comparisons use literally the same endpoint set and the same missing-edge count.
    Per-vertex data and interval compatibility are inputs to this finite double count. -/
theorem shared_count (a : Arms B q) (A : Fin t → Finset V)
    (charge : V → ℕ) (δ allowed loss : ℕ) (w : Fin t → ℕ)
    (bill : ∑ v ∈ a.reps, B.degree v ≤ allowed)
    (outside : ∑ v ∈ a.reps, charge v ≤ loss)
    (degree : ∀ v ∈ a.reps,
      δ ≤ B.degree v + charge v + ∑ i : Fin t, (if v ∈ A i then 1 else 0))
    (arc : ∀ i : Fin t, w i = 0 ∨ ∃ g offset,
      m ≤ 2*g ∧ g < m ∧ w i ≤ 2*(m-g-1) ∧
      Set.InjOn offset (↑a.reps : Set V) ∧
      ∀ v ∈ a.reps, v ∈ A i → offset v=0 ∨ (m-g ≤ offset v ∧ offset v ≤ g)) :
    let P := ∑ i : Fin t, (a.reps \ A i).card
    (∑ i : Fin t, w i) ≤ P ∧ P + m*δ ≤ t*m + allowed + loss := by
  dsimp only
  constructor
  · apply sum_le_sum
    intro i _
    rcases arc i with hz | ⟨g,e,hh,hs,hw,hi,hc⟩
    · simp [hz]
    · exact hw.trans (interval_loss a.reps (A i) a.card_reps g hh hs e hi hc)
  · have hd := sum_le_sum degree
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,a.card_reps,Nat.cast_id] at hd
    have both : (∑ i : Fin t, (a.reps \ A i).card) +
        (∑ v ∈ a.reps, ∑ i : Fin t, (if v ∈ A i then 1 else 0 : ℕ)) = t*m := by
      rw [Finset.sum_comm (s := a.reps), ← sum_add_distrib]
      have row (i : Fin t) : (a.reps \ A i).card +
          (∑ v ∈ a.reps, (if v ∈ A i then 1 else 0 : ℕ)) = m := by
        rw [Finset.sum_boole,Finset.filter_mem_eq_inter]
        simp only [Nat.cast_id,card_sdiff_add_card_inter,a.card_reps]
      simp_rw [row]
      simp
    omega



private theorem start_not_in_tail {x y : V} {p : B.Walk x y} (hp : p.IsPath) :
    x ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support] at h
  exact (List.nodup_cons.mp h).1

/-- Enter the union of the arms for the first time, then follow the arm
back to its root. The resulting simple path misses every other arm. -/
theorem first_entry (a : Arms B q) (connected : B.Preconnected) (hm : 0 < m) (w : V) :
    ∃ (i : Fin m) (p : B.Walk w (q i)), p.IsPath ∧
      ∀ j : Fin m, j ≠ i → ∀ z ∈ p.support, z ∉ (a.arm j).support := by
  classical
  let hit (y : V) := ∃ i, y ∈ (a.arm i).support
  let existsPath (n : ℕ) := ∃ (y : V) (p : B.Walk w y), hit y ∧ p.IsPath ∧ p.length=n
  let i₀ : Fin m := ⟨0, hm⟩
  obtain ⟨p₀⟩ := connected w (q i₀)
  obtain ⟨s, hs⟩ := p₀.toPath
  have existsLen : ∃ n, existsPath n :=
    ⟨s.length, q i₀, s, ⟨i₀, (a.arm i₀).start_mem_support⟩, hs, rfl⟩
  obtain ⟨y, p, ⟨i, hy⟩, hp, len⟩ := Nat.find_spec existsLen
  have first (z : V) (hz : z ∈ p.support) (hh : hit z) : z = y := by
    by_contra ne
    have less := p.length_takeUntil_lt_length hz ne
    have previous : existsPath (p.takeUntil z hz).length :=
      ⟨z, p.takeUntil z hz, hh, hp.takeUntil hz, rfl⟩
    exact (Nat.not_lt_of_ge (Nat.find_min' existsLen previous)) (len ▸ less)
  let back := ((a.arm i).takeUntil y hy).reverse
  have backPath : back.IsPath := ((a.paths i).takeUntil hy).reverse
  have backSub {z : V} (hz : z ∈ back.support) : z ∈ (a.arm i).support :=
    (a.arm i).support_takeUntil_subset_support hy (by simpa [back] using hz)
  have join : p.support.Disjoint back.support.tail := by
    intro z hz hz'
    have eq := first z hz ⟨i, backSub (List.mem_of_mem_tail hz')⟩
    exact start_not_in_tail backPath (eq ▸ hz')
  refine ⟨i, p.append back, join_simple hp backPath join, ?_⟩
  intro j ne z hz hzj
  rcases (p.mem_support_append_iff back).mp hz with h | h
  · have e := first z h ⟨j, hzj⟩
    exact a.separate i j ne.symm y hy (e ▸ hzj)
  · exact a.separate i j ne.symm z (backSub h) hzj

private theorem route_on_arc (a : Arms B q) {i j : Fin m} (ne : j ≠ i)
    {w : V} (p : B.Walk w (q i)) (hp : p.IsPath)
    (clear : ∀ j : Fin m, j ≠ i → ∀ z ∈ p.support, z ∉ (a.arm j).support)
    (arc : B.Walk (q i) (q j)) (simple : arc.IsPath)
    (roots : ∀ z ∈ arc.support, ∃ l, q l = z) :
    ∃ path : B.Walk w (a.tip j), path.IsPath ∧ arc.length ≤ path.length := by
  have join : p.support.Disjoint arc.support.tail := by
    intro z hz hz'
    obtain ⟨l, rfl⟩ := roots z (List.mem_of_mem_tail hz')
    by_cases e : l = i
    · subst l; exact start_not_in_tail simple hz'
    · exact clear l e _ hz (a.arm l).start_mem_support
  have join' : (p.append arc).support.Disjoint (a.arm j).support.tail := by
    intro z hz hz'
    rcases (p.mem_support_append_iff arc).mp hz with h | h
    · exact clear j ne _ h (List.mem_of_mem_tail hz')
    obtain ⟨l, rfl⟩ := roots z h
    by_cases e : l = j
    · subst l; exact start_not_in_tail (a.paths j) hz'
    · exact a.separate l j e _ (a.arm l).start_mem_support (List.mem_of_mem_tail hz')
  refine ⟨(p.append arc).append (a.arm j), join_simple (join_simple hp simple join) (a.paths j) join', ?_⟩
  simp only [Walk.length_append]
  omega


/-- For the given tip set, both arcs on the actual cycle can be used
after first entry. The offset map is obtained from a rotated cycle. -/
theorem cyclic_offsets (root : Fin m ↪ V) (a : Arms B root)
    {b : V} (C : B.Walk b b) (hC : C.IsCycle) (hc : C.length = m)
    (covers : ∀ v, v ∈ C.support ↔ ∃ i, root i = v)
    (connected : B.Preconnected) (w : V) (A : Finset V) (g : ℕ)
    (maximal : ∀ v ∈ A, ∀ p : B.Walk w v, p.IsPath → p.length ≤ g) :
    ∃ offset : V → ℕ, Set.InjOn offset (↑a.reps : Set V) ∧
      ∀ v ∈ a.reps, v ∈ A → offset v = 0 ∨ (m-g ≤ offset v ∧ offset v ≤ g) := by
  classical
  have hm : 0 < m := by have := hC.three_le_length; omega
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i, p, hp, clear⟩ := first_entry a connected hm w
  have on (j : Fin m) := (covers (root j)).mpr ⟨j,rfl⟩
  let D := C.rotate (root i) (on i)
  have hd : D.IsCycle := hC.rotate (on i)
  have inD (z : V) : z ∈ D.support ↔ ∃ i, root i=z :=
    (C.mem_support_rotate_iff (root i) (on i)).trans (covers z)
  have mem (j : Fin m) := (inD (root j)).mpr ⟨j,rfl⟩
  let index (j : Fin m) := (D.takeUntil (root j) (mem j)).length
  have atIndex (j : Fin m) : D.getVert (index j) = root j := Walk.getVert_length_takeUntil (mem j)
  have recover : ∀ j, Function.invFun a.tip (a.tip j) = j :=
    Function.leftInverse_invFun a.tip_injective
  let offset (z : V) := index (Function.invFun a.tip z)
  have pos (j : Fin m) : offset (a.tip j) = index j := by simp only [offset, recover]
  refine ⟨offset, ?_, ?_⟩
  · intro u hu v hv eq
    obtain ⟨j, _, rfl⟩ := mem_image.mp hu
    obtain ⟨l, _, rfl⟩ := mem_image.mp hv
    rw [pos, pos] at eq
    exact congrArg a.tip (root.injective ((atIndex j).symm.trans (eq ▸ atIndex l)))
  · intro z hz hzA
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    rw [pos]
    by_cases e : j=i
    · left; subst j; simp [index, Walk.takeUntil_first]
    right
    have ne : root i ≠ root j := fun h => e (root.injective h).symm
    let front := D.takeUntil (root j) (mem j)
    let rest := D.dropUntil (root j) (mem j)
    have eq : front.append rest = D := D.take_spec (mem j)
    have rear : rest.IsPath := Walk.IsCycle.isPath_of_append_right (Walk.not_nil_of_ne ne)
      (eq.symm ▸ hd)
    have extend (arc : B.Walk (root i) (root j)) (sa : arc.IsPath)
        (sub : ∀ z ∈ arc.support, z ∈ D.support) : arc.length ≤ g := by
      obtain ⟨s, hs, len⟩ := route_on_arc a e p hp clear arc sa (fun z h => (inD z).mp (sub z h))
      exact len.trans (maximal _ hzA s hs)
    have f := extend front (hd.isPath_takeUntil (mem j)) (D.support_takeUntil_subset_support (mem j))
    have r := extend rest.reverse rear.reverse (fun z hz => D.support_dropUntil_subset_support
      (mem j) (by simpa using hz))
    have len := congrArg Walk.length eq
    have total : D.length=m := (Walk.length_rotate ..).trans hc
    rw [Walk.length_append, total] at len
    rw [Walk.length_reverse] at r
    change index j ≤ g at f
    change index j + rest.length = m at len
    omega


/-- A pair of distinct vertices can occupy two tips of a full system of
arms from all cycle vertices. Other tips are unrestricted. -/
private theorem two_tips (root : Fin m ↪ V) (hm : 2 ≤ m) (conn : B.IsKConnected 2)
    {w x : V} (ne : w ≠ x) :
    ∃ a : Arms B root, w ∈ a.reps ∧ x ∈ a.reps := by
  classical
  let eligible (v : V) (j : Fin m) := 2 ≤ j.val ∨ v = w ∨ v = x
  have cut : OMA.CycleLinkage.CutPaths B (univ.map root) eligible := by
    intro S j size
    have diff : ¬ univ.map root ⊆ S := by
      intro sub
      have le := card_le_card sub
      simp at le
      have := j.isLt
      omega
    obtain ⟨z, hz, hs⟩ := Finset.not_subset.mp diff
    by_cases enough : 2 ≤ j.val
    · exact ⟨z,z,.nil,hz,Or.inl enough,by simpa using hs⟩
    have hS : S.card < 2 := by omega
    have smallconn := conn.2 S hS
    have existsEnd : ∃ y, y ∉ S ∧ (y=w ∨ y=x) := by
      by_cases hw : w ∈ S
      · refine ⟨x, ?_, Or.inr rfl⟩
        intro hx
        have le := card_le_card (show ({w,x}:Finset V) ⊆ S by
          intro v hv
          rcases mem_insert.mp hv with rfl | h
          · exact hw
          · exact (mem_singleton.mp h).symm ▸ hx)
        rw [card_pair ne] at le
        omega
      · exact ⟨w,hw,Or.inl rfl⟩
    obtain ⟨y, hy, he⟩ := existsEnd
    obtain ⟨p⟩ := smallconn.preconnected ⟨z,hs⟩ ⟨y,hy⟩
    refine ⟨_,_,p.map (Embedding.induce (G := B) ((S : Set V)ᶜ)).toHom,hz,Or.inr he,?_⟩
    intro t ht
    have inMap : t ∈ p.support.map (Embedding.induce (G := B) ((S : Set V)ᶜ)).toHom := by
      simpa only [← Walk.support_map] using ht
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp inMap
    exact u.2
  obtain ⟨σ,tip,p,path,sep,bounds⟩ := OMA.CycleLinkage.simultaneousPaths root eligible cut
  let a : Arms B root := ⟨tip,p,path,sep⟩
  let zero : Fin m := ⟨0,by omega⟩
  let one : Fin m := ⟨1,by omega⟩
  have hit (i : Fin m) (hi : i.val < 2) : tip (σ.symm i) = w ∨ tip (σ.symm i) = x := by
    have h := bounds (σ.symm i)
    change 2 ≤ (σ (σ.symm i)).val ∨ _ at h
    rw [σ.apply_symm_apply] at h
    exact h.resolve_left (by omega)
  have mem (i : Fin m) : tip i ∈ a.reps := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have distinct : tip (σ.symm zero) ≠ tip (σ.symm one) := by
    intro eq
    have same := σ.symm.injective (a.tip_injective eq)
    have impossible := congrArg Fin.val same
    exact Nat.zero_ne_one impossible
  refine ⟨a, ?_⟩
  rcases hit zero (by change 0 < 2; decide) with hz | hz <;> rcases hit one (by change 1 < 2; decide) with ho | ho
  · exact (distinct (hz.trans ho.symm)).elim
  · exact ⟨hz ▸ mem _, ho ▸ mem _⟩
  · exact ⟨ho ▸ mem _, hz ▸ mem _⟩
  · exact (distinct (hz.trans ho.symm)).elim

/-- Each arc between two distinct prescribed label vertices has a detour
using at least half the residual cycle, measured in internal edges. -/
theorem half_cycle (root : Fin m ↪ V) {b : V} (C : B.Walk b b) (cycle : C.IsCycle)
    (size : C.length=m) (covers : ∀ v, v ∈ C.support ↔ ∃ i, root i=v)
    (conn : B.IsKConnected 2) {w x : V} (ne : w ≠ x) (g : ℕ)
    (bound : ∀ p : B.Walk w x, p.IsPath → p.length ≤ g) : m ≤ 2*g := by
  classical
  obtain ⟨a, hw, hx⟩ := two_tips root (by have := cycle.three_le_length; omega) conn ne
  have pre : B.Preconnected := by
    intro v z
    have c := conn.2 ∅ (by simp)
    obtain ⟨p⟩ := c.preconnected ⟨v,by simp⟩ ⟨z,by simp⟩
    exact ⟨p.map (Embedding.induce _).toHom⟩
  obtain ⟨offset, inj, compat⟩ := cyclic_offsets root a C cycle size covers pre w {w,x} g (by
    intro v hv p hp
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · have hnil := Walk.isPath_iff_nil.mp hp
      cases hnil
      simp
    · exact bound p hp)
  have left := compat w hw (by simp)
  have right := compat x hx (by simp)
  have different : offset w ≠ offset x := fun h => ne (inj hw hx h)
  omega

/-- The same tips obey the lower missing-incidence bound for an actual
pair of labels. Distinct choices across the labels give the half-cycle
bound even when neither label contains a designated root. -/
theorem missing_for_labels (root : Fin m ↪ V) (a : Arms B root)
    {b : V} (C : B.Walk b b) (hC : C.IsCycle) (size : C.length=m)
    (covers : ∀ v, v ∈ C.support ↔ ∃ i, root i=v)
    (conn : B.IsKConnected 2) (A U : Finset V) (g : ℕ) (short : g < m)
    (distinct : ∃ w ∈ U, ∃ x ∈ A, w ≠ x)
    (bound : ∀ w ∈ U, ∀ x ∈ A, ∀ p : B.Walk w x, p.IsPath → p.length ≤ g) :
    2*(m-g-1) ≤ (a.reps \ A).card := by
  obtain ⟨w,hw,x,hx,ne⟩ := distinct
  have half := half_cycle root C hC size covers conn ne g (bound w hw x hx)
  have pre : B.Preconnected := by
    intro y z
    have c := conn.2 ∅ (by simp)
    obtain ⟨p⟩ := c.preconnected ⟨y,by simp⟩ ⟨z,by simp⟩
    exact ⟨p.map (Embedding.induce _).toHom⟩
  obtain ⟨offset, inj, compat⟩ := cyclic_offsets root a C hC size covers pre w A g (bound w hw)
  exact interval_loss _ _ a.card_reps g half short offset inj compat


/-- All rows use the tip set of the same linkage. The constructor supplies
the bill independently of the projected contact labels. -/
theorem shared_incidence_of_endpoint_bound (B : SimpleGraph V) [DecidableRel B.Adj]
    (root : Fin m ↪ V) (hm : 4 ≤ m) (longest : B.circumference = m)
    (connected : B.IsKConnected 2)
    (endpoint : ∀ (X : SimpleGraph V) [DecidableRel X.Adj], B ≤ X → X.IsKConnected 2 →
      (∀ z (c : X.Walk z z), c.IsCycle → c.length ≤ m) → OMA.CycleLinkage.EndpointBound X m) :
    ∃ a : Arms B root, (∑ v ∈ a.reps, B.degree v) + m/2 ≤ m*m ∧
      ∀ {t : ℕ} (A : Fin t → Finset V) (charge : V → ℕ) (δ loss : ℕ) (w : Fin t → ℕ),
        (∑ v ∈ a.reps, charge v ≤ loss) →
        (∀ v ∈ a.reps, δ ≤ B.degree v + charge v +
          ∑ i : Fin t, (if v ∈ A i then 1 else 0)) →
        (∀ i : Fin t, w i = 0 ∨ ∃ g offset,
          m ≤ 2*g ∧ g < m ∧ w i ≤ 2*(m-g-1) ∧
          Set.InjOn offset (↑a.reps : Set V) ∧ ∀ v ∈ a.reps, v ∈ A i →
            offset v=0 ∨ (m-g ≤ offset v ∧ offset v ≤ g)) →
        let P := ∑ i : Fin t, (a.reps \ A i).card
        (∑ i : Fin t, w i) ≤ P ∧ P + m*δ + m/2 ≤ t*m + m*m + loss := by
  obtain ⟨tip, p, path, separate, total⟩ :=
    OMA.CycleLinkage.arms_of_endpoint_bound B root hm longest connected endpoint
  let a : Arms B root := ⟨tip, p, path, separate⟩
  have bill : (∑ v ∈ a.reps, B.degree v) + m/2 ≤ m*m := by
    rw [Arms.reps, Finset.sum_image (fun _ _ _ _ h => a.tip_injective h)]
    exact total
  refine ⟨a, bill, ?_⟩
  intro t A charge δ loss w outside degree arcs
  obtain ⟨lo, hi⟩ := shared_count a A charge δ (∑ v ∈ a.reps, B.degree v) loss w
    le_rfl outside degree arcs
  exact ⟨lo, by omega⟩


/-- Embedding of all vertices of a cycle, with the repeated final vertex
removed. The cardinality is exactly the edge length of the cycle. -/
def cycleRoots {c : V} (Q : B.Walk c c) (cycle : Q.IsCycle) : Fin Q.length ↪ V :=
  ⟨fun j => Q.getVert j.val, fun i j h => Fin.ext (cycle.getVert_injOn'
    (by have := i.isLt; simp; omega) (by have := j.isLt; simp; omega) h)⟩

theorem cycleRoots_cover {c : V} (Q : B.Walk c c) (cycle : Q.IsCycle) (z : V) :
    z ∈ Q.support ↔ ∃ j, cycleRoots Q cycle j=z := by
  constructor
  · intro h
    obtain ⟨n, eq, le⟩ := Walk.mem_support_iff_exists_getVert.mp h
    rcases lt_or_eq_of_le le with lt | rfl
    · exact ⟨⟨n, lt⟩, eq⟩
    · refine ⟨⟨0, by have := cycle.three_le_length; omega⟩, ?_⟩
      change Q.getVert 0 = z
      simpa only [Walk.getVert_zero, Walk.getVert_length] using eq
  · rintro ⟨j,rfl⟩
    exact Q.getVert_mem_support _

/-- A single linkage on all vertices of Q works for every collection of
projected detour bounds and degree allowances. -/
theorem detour_incidence (B : SimpleGraph V) [DecidableRel B.Adj] {c : V} (Q : B.Walk c c)
    (cycle : Q.IsCycle) (hm : 4 ≤ Q.length) (longest : B.circumference = Q.length)
    (conn : B.IsKConnected 2)
    (endpoint : ∀ (X : SimpleGraph V) [DecidableRel X.Adj], B ≤ X → X.IsKConnected 2 →
      (∀ z (c : X.Walk z z), c.IsCycle → c.length ≤ Q.length) →
      OMA.CycleLinkage.EndpointBound X Q.length) :
    ∃ a : Arms B (cycleRoots Q cycle), (∑ v ∈ a.reps, B.degree v) + Q.length/2 ≤ Q.length^2 ∧
      ∀ {t : ℕ} (A U : Fin t → Finset V) (g : Fin t → ℕ) (charge : V → ℕ) (δ loss : ℕ),
        (∀ i, ∃ w ∈ U i, ∃ x ∈ A i, w ≠ x) →
        (∀ i, ∀ w ∈ U i, ∀ x ∈ A i, ∀ p : B.Walk w x, p.IsPath → p.length ≤ g i) →
        (∑ v ∈ a.reps, charge v ≤ loss) →
        (∀ v ∈ a.reps, δ ≤ B.degree v + charge v +
          ∑ i : Fin t, (if v ∈ A i then 1 else 0)) →
        let missing := ∑ i, (a.reps \ A i).card
        (∑ i, 2*(Q.length - g i - 1)) ≤ missing ∧
        missing + Q.length*δ + Q.length/2 ≤ t*Q.length + Q.length^2 + loss := by
  let root := cycleRoots Q cycle
  have cover := cycleRoots_cover Q cycle
  obtain ⟨a,bill,compare⟩ :=
    shared_incidence_of_endpoint_bound B root hm longest conn endpoint
  refine ⟨a, by simpa [pow_two] using bill, ?_⟩
  intro t A U g charge δ loss distinct bounds exterior degree
  have low := Finset.sum_le_sum (s := univ) (f := fun i => 2*(Q.length-g i-1))
    (g := fun i => (a.reps \ A i).card) (fun i _ => by
      by_cases short : g i < Q.length
      · exact missing_for_labels root a Q cycle rfl cover conn (A i) (U i) (g i) short
          (distinct i) (bounds i)
      · have : Q.length-g i-1=0 := by omega
        simp [this])
  have upper := (compare A charge δ loss (fun _ => 0) exterior degree (fun _ => .inl rfl)).2
  exact ⟨low, by simpa [pow_two] using upper⟩

end OMA.CycleIncidence


namespace OMA.BondyK

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def VL (G : SimpleGraph V) (H : Finset V) (P : List V) : Prop :=
  P.Nodup ∧ P.IsChain G.Adj ∧ ∀ z ∈ P, z ∈ H

section Helpers

theorem chain_glue {R : V → V → Prop} {A B : List V} {a : V} (hA : A.IsChain R)
    (hl : A.getLast? = some a) (hB : (a :: B).IsChain R) : (A ++ B).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hA, (List.isChain_cons.1 hB).2, ?_⟩
  intro x hx y hy
  rw [hl, Option.mem_def, Option.some.injEq] at hx
  subst hx
  exact (List.isChain_cons.1 hB).1 y hy

theorem getLast?_glue {A B : List V} {a : V} (hl : A.getLast? = some a) :
    (A ++ B).getLast? = (a :: B).getLast? := by
  rw [List.getLast?_append, List.getLast?_cons, hl]
  cases B.getLast? <;> rfl

theorem chain_rev {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

theorem chain_join {A B : List V} {a b : V} (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj)
    (ha : A.getLast? = some a) (hb : B.getLast? = some b) (hab : G.Adj a b) :
    (A ++ B.reverse).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨hA, chain_rev hB, ?_⟩
  intro x hx y hy
  rw [ha, Option.mem_def, Option.some.injEq] at hx
  rw [List.head?_reverse, hb, Option.mem_def, Option.some.injEq] at hy
  subst hx hy; exact hab

theorem getElem?_getD {Q : List V} {d : V} {i : ℕ} (hi : i < Q.length) :
    Q[i]? = some (Q.getD i d) := by
  rw [List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]

theorem getD_mem {Q : List V} {d : V} {i : ℕ} (hi : i < Q.length) : Q.getD i d ∈ Q := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem getD_inj {Q : List V} (hn : Q.Nodup) {d : V} {i j : ℕ} (hi : i < Q.length)
    (hj : j < Q.length) (h : Q.getD i d = Q.getD j d) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (hn.getElem_inj_iff).1 h

theorem take_succ_getD {Q : List V} {d : V} {i : ℕ} (hi : i < Q.length) :
    Q.take (i+1) = Q.take i ++ [Q.getD i d] := by
  rw [List.take_succ, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]; rfl

theorem drop_getD {Q : List V} {d : V} {i : ℕ} (hi : i < Q.length) :
    Q.drop i = Q.getD i d :: Q.drop (i+1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem _ _ hi]

theorem exists_getD {Q : List V} {d z : V} (hz : z ∈ Q) : ∃ i < Q.length, Q.getD i d = z := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩

theorem getLast?_take_getD {Q : List V} {d : V} {i : ℕ} (hi : i < Q.length) :
    (Q.take (i+1)).getLast? = some (Q.getD i d) := by
  rw [take_succ_getD (d := d) hi]; simp

structure Std (G : SimpleGraph V) (H : Finset V) (Q : List V) : Prop where
  vl : VL G H Q
  max : ∀ l, VL G H l → l.length ≤ Q.length

def CycB (G : SimpleGraph V) (H : Finset V) (L : ℕ) : Prop :=
  ∀ l, VL G H l → 3 ≤ l.length → (∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) → l.length ≤ L

def Off (H : Finset V) (Q M : List V) : Prop :=
  M.Nodup ∧ (∀ z ∈ M, z ∈ H) ∧ ∀ z ∈ M, z ∉ Q

variable {H : Finset V} {Q : List V}

theorem seg_le (hs : Std G H Q) (d : V) {s t : ℕ} (hst : s < t) (ht : t < Q.length)
    {M : List V} (hM : Off H Q M)
    (hch : (Q.getD s d :: (M ++ [Q.getD t d])).IsChain G.Adj) : s + 1 + M.length ≤ t := by
  obtain ⟨hQn, hQc, hQH⟩ := hs.vl
  obtain ⟨hMn, hMH, hMQ⟩ := hM
  have hs' : s < Q.length := by omega
  have e1 : Q.drop t = Q.getD t d :: Q.drop (t+1) := drop_getD ht
  have c1 : (Q.take (s+1) ++ (M ++ [Q.getD t d])).IsChain G.Adj :=
    chain_glue (hQc.take _) (getLast?_take_getD hs') hch
  have hl2 : (Q.take (s+1) ++ (M ++ [Q.getD t d])).getLast? = some (Q.getD t d) := by simp
  have c3 : (Q.getD t d :: Q.drop (t+1)).IsChain G.Adj := by rw [← e1]; exact hQc.drop t
  have c2 := chain_glue c1 hl2 c3
  have hY : VL G H (Q.take (s+1) ++ (M ++ Q.drop t)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨hQn.sublist (List.take_sublist _ _),
        ⟨hMn, hQn.sublist (List.drop_sublist _ _), ?_⟩, ?_⟩
      · intro a ha b hb hab; subst hab; exact hMQ a ha (List.mem_of_mem_drop hb)
      · intro a ha b hb hab; subst hab
        rcases List.mem_append.1 hb with hb | hb
        · exact hMQ a hb (List.mem_of_mem_take ha)
        · exact List.disjoint_take_drop hQn (by omega) ha hb
    · rw [e1]; simpa using c2
    · intro z hz
      simp only [List.mem_append] at hz
      rcases hz with hz | hz | hz
      · exact hQH z (List.mem_of_mem_take hz)
      · exact hMH z hz
      · exact hQH z (List.mem_of_mem_drop hz)
  have := hs.max _ hY
  simp only [List.length_append, List.length_take, List.length_drop] at this
  omega

theorem ext_le (hs : Std G H Q) (d : V) {j : ℕ} (hj : j < Q.length) {M : List V}
    (hM : Off H Q M) (hch : (Q.getD j d :: M).IsChain G.Adj) :
    j + 1 + M.length ≤ Q.length := by
  obtain ⟨hQn, hQc, hQH⟩ := hs.vl
  obtain ⟨hMn, hMH, hMQ⟩ := hM
  have hY : VL G H (Q.take (j+1) ++ M) := by
    refine ⟨?_, chain_glue (hQc.take _) (getLast?_take_getD hj) hch, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hQn.sublist (List.take_sublist _ _), hMn, ?_⟩
      intro a ha b hb hab; subst hab; exact hMQ a hb (List.mem_of_mem_take ha)
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hQH z (List.mem_of_mem_take hz)
      · exact hMH z hz
  have := hs.max _ hY
  simp only [List.length_append, List.length_take] at this
  omega

theorem ext_le' (hs : Std G H Q) (d : V) {j : ℕ} (hj : j < Q.length) {M : List V}
    (hM : Off H Q M) (hch : (M ++ [Q.getD j d]).IsChain G.Adj) : M.length ≤ j := by
  obtain ⟨hQn, hQc, hQH⟩ := hs.vl
  obtain ⟨hMn, hMH, hMQ⟩ := hM
  have e1 : Q.drop j = Q.getD j d :: Q.drop (j+1) := drop_getD hj
  have c3 : (Q.getD j d :: Q.drop (j+1)).IsChain G.Adj := by rw [← e1]; exact hQc.drop j
  have c2 := chain_glue hch (by simp) c3
  have hY : VL G H (M ++ Q.drop j) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hMn, hQn.sublist (List.drop_sublist _ _), ?_⟩
      intro a ha b hb hab; subst hab; exact hMQ a ha (List.mem_of_mem_drop hb)
    · rw [e1]; simpa using c2
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hMH z hz
      · exact hQH z (List.mem_of_mem_drop hz)
  have := hs.max _ hY
  simp only [List.length_append, List.length_drop] at this
  omega

theorem cyc_le (hs : Std G H Q) {L : ℕ} (hc : CycB G H L) (d : V) {a b : ℕ} (hab : a ≤ b)
    (hb : b < Q.length) {M : List V} (hM : Off H Q M)
    (hch : (Q.getD b d :: (M ++ [Q.getD a d])).IsChain G.Adj)
    (h3 : 3 ≤ b + 1 - a + M.length) : b + 1 - a + M.length ≤ L := by
  obtain ⟨hQn, hQc, hQH⟩ := hs.vl
  obtain ⟨hMn, hMH, hMQ⟩ := hM
  have hseg_len : ((Q.take (b+1)).drop a).length = b + 1 - a := by
    simp only [List.length_drop, List.length_take]; omega
  have hseg_head : ((Q.take (b+1)).drop a).head? = some (Q.getD a d) := by
    rw [List.head?_drop, List.getElem?_take_of_lt (by omega), getElem?_getD (by omega)]
  have hseg_last : ((Q.take (b+1)).drop a).getLast? = some (Q.getD b d) := by
    rw [List.getLast?_drop, if_neg (by simp only [List.length_take]; omega),
      getLast?_take_getD hb]
  have hseg_mem : ∀ z ∈ (Q.take (b+1)).drop a, z ∈ Q := fun z hz =>
    List.mem_of_mem_take (List.mem_of_mem_drop hz)
  have hch' : ((Q.getD b d :: M) ++ [Q.getD a d]).IsChain G.Adj := by simpa using hch
  obtain ⟨hbM, -, hclose⟩ := List.isChain_append.1 hch'
  have hY : VL G H ((Q.take (b+1)).drop a ++ M) := by
    refine ⟨?_, chain_glue ((hQc.take _).drop _) hseg_last hbM, ?_⟩
    · rw [List.nodup_append]
      refine ⟨(hQn.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _), hMn, ?_⟩
      intro x hx y hy hxy; subst hxy; exact hMQ x hy (hseg_mem x hx)
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hQH z (hseg_mem z hz)
      · exact hMH z hz
  have := hc _ hY (by simp only [List.length_append, hseg_len]; omega) (by
    rw [getLast?_glue hseg_last, List.head?_append, hseg_head]
    intro x hx y hy
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact hclose x hx _ (by simp))
  simpa only [List.length_append, hseg_len] using this

theorem slot_count (P : Finset (ℤ × ℕ)) (lo hi : ℤ)
    (h1 : ∀ x ∈ P, lo ≤ x.1 - x.2 ∧ x.1 + x.2 + 1 ≤ hi)
    (h2 : ∀ x ∈ P, ∀ y ∈ P, x.1 < y.1 → x.1 + x.2 + 1 < y.1 - y.2) :
    2 * P.card ≤ (hi + 1 - lo).toNat := by
  have hc : (P ×ˢ (Finset.univ : Finset Bool)).card = 2 * P.card := by
    simp [Finset.card_product, mul_comm]
  rw [← hc, ← Int.card_Icc]
  apply Finset.card_le_card_of_injOn
    (fun xb : (ℤ × ℕ) × Bool => if xb.2 then xb.1.1 + xb.1.2 + 1 else xb.1.1 - xb.1.2)
  · intro xb hxb
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hxb
    have := h1 _ hxb.1
    simp only [Finset.coe_Icc, Set.mem_Icc]
    split_ifs <;> omega
  · rintro ⟨⟨a, s⟩, b⟩ hxb ⟨⟨a', s'⟩, b'⟩ hyb hxy
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.coe_univ,
      Set.mem_univ, and_true] at hxb hyb
    have h12 := h2 _ hxb _ hyb
    have h21 := h2 _ hyb _ hxb
    simp only at h12 h21 hxy
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at hxy <;>
      simp only [Prod.mk.injEq, and_true, and_false, reduceCtorEq] <;> omega

def Sys (G : SimpleGraph V) (H : Finset V) (Q : List V) (d : V) (T : ℕ → List V) : Prop :=
  (∀ i < Q.length, Off H Q (T i)) ∧ (∀ i < Q.length, (Q.getD i d :: T i).IsChain G.Adj) ∧
  (∀ i < Q.length, ∀ j < Q.length, i ≠ j → ∀ z ∈ T i, z ∉ T j)

def wt (l : List V) : ℕ := l.length + if l = [] then 0 else 1

def mu (p : ℕ) (T : ℕ → List V) : ℕ := ∑ i ∈ Finset.range p, wt (T i)

def MaxSys (G : SimpleGraph V) (H : Finset V) (Q : List V) (d : V) (T : ℕ → List V) : Prop :=
  Sys G H Q d T ∧ ∀ T', Sys G H Q d T' → mu Q.length T' ≤ mu Q.length T

theorem wt_of_ne_nil {l : List V} (h : l ≠ []) : wt l = l.length + 1 := by simp [wt, h]

theorem wt_le (l : List V) : wt l ≤ l.length + 1 := by unfold wt; split_ifs <;> omega

theorem exists_maxSys (G : SimpleGraph V) (H : Finset V) (Q : List V) (d : V) :
    ∃ T, MaxSys G H Q d T := by
  classical
  have hb : ∀ T, Sys G H Q d T → mu Q.length T ≤ Q.length * (Fintype.card V + 1) := by
    intro T hT
    unfold mu
    calc _ ≤ ∑ i ∈ Finset.range Q.length, (Fintype.card V + 1) :=
          Finset.sum_le_sum fun i hi => by
            have := (hT.1 i (Finset.mem_range.1 hi)).1.length_le_card
            have := wt_le (T i)
            omega
      _ = _ := by simp
  let P : ℕ → Prop := fun n => ∃ T, Sys G H Q d T ∧ mu Q.length T = n
  have h0 : P 0 := ⟨fun _ => [], ⟨fun i _ => ⟨List.nodup_nil, by simp, by simp⟩,
    fun i _ => by simp, by simp⟩, by simp [mu, wt]⟩
  obtain ⟨T, hT, hTn⟩ := Nat.findGreatest_spec (P := P)
    (Nat.zero_le (Q.length * (Fintype.card V + 1))) h0
  refine ⟨T, hT, fun T' hT' => ?_⟩
  rw [hTn]
  exact Nat.le_findGreatest (hb T' hT') ⟨T', hT', rfl⟩

theorem mu_change1 {p i : ℕ} (hi : i < p) {T T' : ℕ → List V}
    (h : ∀ k < p, k ≠ i → T' k = T k) : mu p T' + wt (T i) = mu p T + wt (T' i) := by
  unfold mu
  have hm : i ∈ Finset.range p := Finset.mem_range.2 hi
  rw [← Finset.sum_erase_add _ _ hm, ← Finset.sum_erase_add _ (fun k => wt (T k)) hm]
  have : ∑ k ∈ (Finset.range p).erase i, wt (T' k) = ∑ k ∈ (Finset.range p).erase i, wt (T k) :=
    Finset.sum_congr rfl (fun k hk => by
      rw [h k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)])
  rw [this]; ring

theorem mu_change2 {p i j : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) {T T' : ℕ → List V}
    (h : ∀ k < p, k ≠ i → k ≠ j → T' k = T k) :
    mu p T' + wt (T i) + wt (T j) = mu p T + wt (T' i) + wt (T' j) := by
  have h1 := mu_change1 hi (T := T) (T' := Function.update T i (T' i))
    (fun k _ hk => by simp [Function.update_of_ne hk])
  have h2 := mu_change1 hj (T := Function.update T i (T' i)) (T' := T') (fun k hk hkj => by
    by_cases hki : k = i
    · subst hki; simp
    · simp [Function.update_of_ne hki, h k hk hki hkj])
  simp only [Function.update_self, Function.update_of_ne (Ne.symm hij)] at h1 h2
  omega

variable {d : V} {T : ℕ → List V}

theorem max_ext (hm : MaxSys G H Q d T) {i : ℕ} (hi : i < Q.length) {w : V} (hwH : w ∈ H)
    (hwQ : w ∉ Q) (hwT : ∀ j < Q.length, w ∉ T j) {z : V}
    (hz : (Q.getD i d :: T i).getLast? = some z) (hzw : G.Adj z w) : False := by
  obtain ⟨⟨hoff, hch, hdis⟩, hmx⟩ := hm
  let T' := Function.update T i (T i ++ [w])
  have hT' : Sys G H Q d T' := by
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk l hl hkl y hy => ?_⟩
    · by_cases hki : k = i
      · subst hki; simp only [T', Function.update_self]
        obtain ⟨h1, h2, h3⟩ := hoff k hk
        refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨h1, List.nodup_singleton w, ?_⟩
          intro a ha b hb hab
          rw [List.mem_singleton] at hb; subst hb; subst hab; exact hwT k hk ha
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact h2 x hx
          · rw [List.mem_singleton] at hx; subst hx; exact hwH
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact h3 x hx
          · rw [List.mem_singleton] at hx; subst hx; exact hwQ
      · simp only [T', Function.update_of_ne hki]; exact hoff k hk
    · by_cases hki : k = i
      · subst hki; simp only [T', Function.update_self]
        have : (Q.getD k d :: (T k ++ [w])) = (Q.getD k d :: T k) ++ [w] := rfl
        rw [this, List.isChain_append]
        refine ⟨hch k hk, List.isChain_singleton w, ?_⟩
        intro x hx y hy
        rw [hz, Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx hy; exact hzw
      · simp only [T', Function.update_of_ne hki]; exact hch k hk
    · by_cases hki : k = i
      · subst hki
        have hli : l ≠ k := Ne.symm hkl
        simp only [T', Function.update_self, Function.update_of_ne hli] at hy ⊢
        rcases List.mem_append.1 hy with hy | hy
        · exact hdis k hk l hl hkl y hy
        · rw [List.mem_singleton] at hy; subst hy; exact hwT l hl
      · by_cases hli : l = i
        · subst hli
          simp only [T', Function.update_self, Function.update_of_ne hki] at hy ⊢
          intro hy'
          rcases List.mem_append.1 hy' with hy' | hy'
          · exact hdis k hk l hl hkl y hy hy'
          · rw [List.mem_singleton] at hy'; subst hy'; exact hwT k hk hy
        · simp only [T', Function.update_of_ne hki, Function.update_of_ne hli] at hy ⊢
          exact hdis k hk l hl hkl y hy
  have h1 := mu_change1 hi (T := T) (T' := T') (fun k _ hk => by
    simp [T', Function.update_of_ne hk])
  have h2 := hmx T' hT'
  have hw1 : wt (T' i) = (T i).length + 2 := by
    simp only [T', Function.update_self]
    rw [wt_of_ne_nil (by simp)]; simp
  have hw2 := wt_le (T i)
  omega

theorem max_cut (hm : MaxSys G H Q d T) {i j k : ℕ} (hi : i < Q.length) (hj : j < Q.length)
    (hTi : T i = []) (hk : 1 ≤ k) {y : V} (hy : (T j)[k]? = some y)
    (hiy : G.Adj (Q.getD i d) y) : False := by
  obtain ⟨⟨hoff, hch, hdis⟩, hmx⟩ := hm
  obtain ⟨hkl, hky⟩ := List.getElem?_eq_some_iff.1 hy
  have hij : i ≠ j := by rintro rfl; simp [hTi] at hkl
  obtain ⟨hjn, hjH, hjQ⟩ := hoff j hj
  have hdk : (T j).drop k = y :: (T j).drop (k+1) := by rw [List.drop_eq_getElem_cons hkl, hky]
  let T' := Function.update (Function.update T j ((T j).take k)) i ((T j).drop k)
  have eTi : T' i = (T j).drop k := by simp [T']
  have eTj : T' j = (T j).take k := by simp [T', Function.update_of_ne (Ne.symm hij)]
  have eTm : ∀ m, m ≠ i → m ≠ j → T' m = T m := fun m hmi hmj => by
    simp [T', Function.update_of_ne hmi, Function.update_of_ne hmj]
  have mem' : ∀ m z, z ∈ T' m → (m = i ∧ z ∈ (T j).drop k) ∨ (m = j ∧ z ∈ (T j).take k) ∨
      (m ≠ i ∧ m ≠ j ∧ z ∈ T m) := by
    intro m z hz
    by_cases hmi : m = i
    · subst hmi; rw [eTi] at hz; exact Or.inl ⟨rfl, hz⟩
    · by_cases hmj : m = j
      · subst hmj; rw [eTj] at hz; exact Or.inr (Or.inl ⟨rfl, hz⟩)
      · rw [eTm m hmi hmj] at hz; exact Or.inr (Or.inr ⟨hmi, hmj, hz⟩)
  have hT' : Sys G H Q d T' := by
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm l hl hml z hz hz' => ?_⟩
    · by_cases hmi : m = i
      · subst hmi; rw [eTi]
        exact ⟨hjn.sublist (List.drop_sublist _ _), fun z hz => hjH z (List.mem_of_mem_drop hz),
          fun z hz => hjQ z (List.mem_of_mem_drop hz)⟩
      · by_cases hmj : m = j
        · subst hmj; rw [eTj]
          exact ⟨hjn.sublist (List.take_sublist _ _),
            fun z hz => hjH z (List.mem_of_mem_take hz),
            fun z hz => hjQ z (List.mem_of_mem_take hz)⟩
        · rw [eTm m hmi hmj]; exact hoff m hm
    · by_cases hmi : m = i
      · subst hmi; rw [eTi, hdk, List.isChain_cons_cons]
        refine ⟨hiy, ?_⟩
        rw [← hdk]; exact (List.isChain_cons.1 (hch j hj)).2.drop k
      · by_cases hmj : m = j
        · subst hmj; rw [eTj]
          have := (hch m hj).take (k+1)
          simpa using this
        · rw [eTm m hmi hmj]; exact hch m hm
    · have hTk : ∀ a b, a ∈ (T j).take k → b ∈ (T j).drop k → a ≠ b := by
        intro a b ha hb hab; subst hab; exact List.disjoint_take_drop hjn le_rfl ha hb
      rcases mem' m z hz with ⟨hm1, h1⟩ | ⟨hm1, h1⟩ | ⟨hmi, hmj, h1⟩ <;>
        rcases mem' l z hz' with ⟨hl1, h2⟩ | ⟨hl1, h2⟩ | ⟨hli, hlj, h2⟩
      · exact hml (hm1.trans hl1.symm)
      · exact hTk z z h2 h1 rfl
      · exact hdis j hj l hl (Ne.symm hlj) z (List.mem_of_mem_drop h1) h2
      · exact hTk z z h1 h2 rfl
      · exact hml (hm1.trans hl1.symm)
      · exact hdis j hj l hl (Ne.symm hlj) z (List.mem_of_mem_take h1) h2
      · exact hdis m hm j hj hmj z h1 (List.mem_of_mem_drop h2)
      · exact hdis m hm j hj hmj z h1 (List.mem_of_mem_take h2)
      · exact hdis m hm l hl hml z h1 h2
  have h1 := mu_change2 hi hj hij (T := T) (T' := T') (fun m _ hmi hmj => eTm m hmi hmj)
  have h2 := hmx T' hT'
  have w0 : wt (T i) = 0 := by rw [hTi]; rfl
  have w1 : wt (T j) = (T j).length + 1 := wt_of_ne_nil (List.ne_nil_of_length_pos (by omega))
  have w2 : wt ((T j).drop k) = (T j).length - k + 1 := by
    rw [wt_of_ne_nil (by rw [hdk]; simp)]; simp
  have w3 : wt ((T j).take k) = k + 1 := by
    rw [wt_of_ne_nil (List.ne_nil_of_length_pos (by simp; omega))]; simp; omega
  rw [eTi, eTj] at h1
  omega

theorem nbr_v (hm : MaxSys G H Q d T) {i : ℕ} (hi : i < Q.length) (hTi : T i = []) {w : V}
    (hwH : w ∈ H) (hw : G.Adj (Q.getD i d) w) :
    w ∈ Q ∨ ∃ j < Q.length, (T j).head? = some w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hwQ, hwh⟩ := hcon
  have hwT : ∀ j < Q.length, w ∉ T j := by
    intro j hj hwj
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hwj
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact hwh j hj (by rw [List.head?_eq_getElem?]; exact hk)
    · exact max_cut hm hi hj hTi hk1 hk hw
  exact max_ext hm hi hwH hwQ hwT (z := Q.getD i d) (by simp [hTi]) hw

theorem nbr_u (hm : MaxSys G H Q d T) {i : ℕ} (hi : i < Q.length) {w : V} (hwH : w ∈ H)
    {z : V} (hz : (Q.getD i d :: T i).getLast? = some z) (hw : G.Adj z w) :
    w ∈ Q ∨ ∃ j < Q.length, w ∈ T j := by
  by_contra hcon
  push Not at hcon
  exact max_ext hm hi hwH hcon.1 hcon.2 hz hw

theorem getLast?_cons_ne {a : V} {l : List V} (h : l ≠ []) : (a :: l).getLast? = l.getLast? := by
  rw [List.getLast?_cons, List.getLast?_eq_some_getLast h]; rfl

theorem getLast?_append_ne {l l' : List V} (h : l' ≠ []) : (l ++ l').getLast? = l'.getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast h]; rfl

theorem getLast_take_succ {a : V} {l : List V} {k : ℕ} {w : V} (hk : l[k]? = some w) :
    (a :: l.take (k+1)).getLast? = some w := by
  rw [List.getLast?_cons, List.getLast?_take]; simp [hk]

structure Pend (G : SimpleGraph V) (H : Finset V) (Q : List V) (d : V) (j : ℕ) (A : List V)
    (y : V) : Prop where
  off : Off H Q A
  ch : (Q.getD j d :: A).IsChain G.Adj
  last : (Q.getD j d :: A).getLast? = some y

theorem off_append {A B : List V} (hA : Off H Q A) (hB : Off H Q B) (hAB : ∀ z ∈ A, z ∉ B) :
    Off H Q (A ++ B) := by
  refine ⟨List.nodup_append.2 ⟨hA.1, hB.1, fun a ha b hb hab => hAB a ha (hab ▸ hb)⟩,
    fun z hz => ?_, fun z hz => ?_⟩
  · rcases List.mem_append.1 hz with hz | hz
    exacts [hA.2.1 z hz, hB.2.1 z hz]
  · rcases List.mem_append.1 hz with hz | hz
    exacts [hA.2.2 z hz, hB.2.2 z hz]

theorem off_reverse {A : List V} (hA : Off H Q A) : Off H Q A.reverse :=
  ⟨List.nodup_reverse.2 hA.1, fun z hz => hA.2.1 z (List.mem_reverse.1 hz),
    fun z hz => hA.2.2 z (List.mem_reverse.1 hz)⟩

theorem off_sub {A B : List V} (hA : Off H Q A) (h : B.Sublist A) : Off H Q B :=
  ⟨hA.1.sublist h, fun z hz => hA.2.1 z (h.subset hz), fun z hz => hA.2.2 z (h.subset hz)⟩

theorem pend_snoc {j : ℕ} {A : List V} {x u : V} (hP : Pend G H Q d j A x) (hxu : G.Adj x u)
    (huH : u ∈ H) (huQ : u ∉ Q) (huA : u ∉ A) : Pend G H Q d j (A ++ [u]) u := by
  refine ⟨off_append hP.off ⟨List.nodup_singleton u, by simpa using huH, by simpa using huQ⟩
    (fun z hz hz' => by rw [List.mem_singleton] at hz'; subst hz'; exact huA hz), ?_,
    by rw [getLast?_cons_ne (by simp)]; simp⟩
  have := chain_join hP.ch (List.isChain_singleton u) hP.last (by simp) hxu
  simpa using this

theorem pend_take {j : ℕ} {A : List V} (hA : Off H Q A) (hch : (Q.getD j d :: A).IsChain G.Adj)
    (t : ℕ) : Pend G H Q d j (A.take t)
      ((Q.getD j d :: A.take t).getLast (List.cons_ne_nil _ _)) :=
  ⟨off_sub hA (List.take_sublist _ _), by have := hch.take (t+1); simpa using this,
    List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩

theorem pend_hi (hs : Std G H Q) {j : ℕ} (hj : j < Q.length) {A : List V} {x : V}
    (hP : Pend G H Q d j A x) : j + 1 + A.length ≤ Q.length :=
  ext_le hs d hj hP.off hP.ch

theorem pend_lo (hs : Std G H Q) {j : ℕ} (hj : j < Q.length) {A : List V} {x : V}
    (hP : Pend G H Q d j A x) : A.length ≤ j := by
  have := ext_le' hs d hj (off_reverse hP.off) (by have := chain_rev hP.ch; simpa using this)
  simpa using this

theorem join_le (hs : Std G H Q) {a b : ℕ} (hab : a < b) (hb : b < Q.length) {A B : List V}
    {x y : V} (hA : Pend G H Q d a A x) (hB : Pend G H Q d b B y) (hxy : G.Adj x y)
    (hAB : ∀ z ∈ A, z ∉ B) : a + 1 + (A.length + B.length) ≤ b := by
  have := seg_le hs d hab hb (M := A ++ B.reverse)
    (off_append hA.off (off_reverse hB.off) (fun z hz hz' => hAB z hz (List.mem_reverse.1 hz')))
    (by have := chain_join hA.ch hB.ch hA.last hB.last hxy; simpa using this)
  simpa using this

theorem join_cyc (hs : Std G H Q) {L : ℕ} (hc : CycB G H L) {a b : ℕ} (hab : a < b)
    (hb : b < Q.length) {A B : List V} {x y : V} (hA : Pend G H Q d a A x)
    (hB : Pend G H Q d b B y) (hxy : G.Adj x y) (hAB : ∀ z ∈ A, z ∉ B)
    (h1 : 1 ≤ A.length + B.length) : b + 1 - a + (A.length + B.length) ≤ L := by
  have := cyc_le hs hc d hab.le hb (M := B ++ A.reverse)
    (off_append hB.off (off_reverse hA.off) (fun z hz hz' => hAB z (List.mem_reverse.1 hz') hz))
    (by have := chain_join hB.ch hA.ch hB.last hA.last hxy.symm; simpa using this)
    (by simp only [List.length_append, List.length_reverse]; omega)
  simp only [List.length_append, List.length_reverse] at this; omega

theorem chord_le (hs : Std G H Q) {L : ℕ} (hc : CycB G H L) {i : ℕ} (hi : i < Q.length)
    {A : List V} {u y : V} (hP : Pend G H Q d i A u) {t : ℕ} (ht : t + 2 ≤ A.length)
    (hy : (Q.getD i d :: A.take t).getLast? = some y) (huy : G.Adj u y) :
    A.length + 1 - t ≤ L := by
  obtain ⟨hQn, hQc, hQH⟩ := hs.vl
  obtain ⟨hAn, hAH, hAQ⟩ := hP.off
  have he : Q.getD i d :: A = (Q.getD i d :: A.take t) ++ A.drop t := by simp
  have hch := hP.ch
  rw [he, List.isChain_append] at hch
  obtain ⟨-, hc2, hlink⟩ := hch
  have hymem : y ∈ Q.getD i d :: A.take t := List.mem_of_getLast? hy
  have hdn : A.drop t ≠ [] := by
    intro h; rw [List.drop_eq_nil_iff] at h; omega
  have hnd : (Q.getD i d :: A).Nodup := List.nodup_cons.2 ⟨fun h => hAQ _ h (getD_mem hi), hAn⟩
  rw [he, List.nodup_append] at hnd
  have hyd : y ∉ A.drop t := fun h => hnd.2.2 y hymem y h rfl
  have hyH : y ∈ H := by
    rcases List.mem_cons.1 hymem with h | h
    · rw [h]; exact hQH _ (getD_mem hi)
    · exact hAH y (List.mem_of_mem_take h)
  have hC : VL G H (y :: A.drop t) := by
    refine ⟨List.nodup_cons.2 ⟨hyd, hAn.sublist (List.drop_sublist _ _)⟩, ?_, ?_⟩
    · rw [List.isChain_cons]; exact ⟨fun z hz => hlink y (Option.mem_def.2 hy) z hz, hc2⟩
    · intro z hz
      rcases List.mem_cons.1 hz with h | h
      · rw [h]; exact hyH
      · exact hAH z (List.mem_of_mem_drop h)
  have hlast : (y :: A.drop t).getLast? = some u := by
    rw [getLast?_cons_ne hdn, ← getLast?_append_ne hdn (l := Q.getD i d :: A.take t), ← he]
    exact hP.last
  have := hc _ hC (by simp only [List.length_cons, List.length_drop]; omega) (by
    rw [hlast]; intro x hx z hz
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hz
    subst hx hz; exact huy)
  simp only [List.length_cons, List.length_drop] at this; omega

variable [DecidableRel G.Adj]

def nQ (G : SimpleGraph V) [DecidableRel G.Adj] (Q : List V) (d : V) (z : V) : ℕ :=
  ((Finset.range Q.length).filter (fun t => G.Adj z (Q.getD t d))).card

theorem deg_q (hs : Std G H Q) {L : ℕ} (hL : 2 ≤ L) (hc : CycB G H L) (d : V) {l : ℕ}
    (hl : l < Q.length) :
    nQ G Q d (Q.getD l d) ≤ Q.length - 1 ∧ nQ G Q d (Q.getD l d) ≤ 2 * L - 2 := by
  have h0 : Off H Q ([] : List V) := ⟨List.nodup_nil, by simp, by simp⟩
  constructor
  · calc _ ≤ ((Finset.range Q.length).erase l).card := Finset.card_le_card (fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_range] at ht
          refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_range.2 ht.1⟩
          subst h; exact G.irrefl ht.2)
      _ = _ := by rw [Finset.card_erase_of_mem (Finset.mem_range.2 hl), Finset.card_range]
  · calc _ ≤ ((Finset.Icc (l + 1 - L) (l + L - 1)).erase l).card :=
          Finset.card_le_card (fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_range] at ht
          obtain ⟨ht1, ht2⟩ := ht
          have hne : t ≠ l := by rintro rfl; exact G.irrefl ht2
          refine Finset.mem_erase.2 ⟨hne, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
          · by_contra hlt
            have := cyc_le hs hc d (a := t) (b := l) (by omega) hl h0
              (by simpa [List.isChain_cons_cons] using ht2) (by simp only [List.length_nil]; omega)
            simp only [List.length_nil] at this; omega
          · by_contra hlt
            have := cyc_le hs hc d (a := l) (b := t) (by omega) ht1 h0
              (by simpa [List.isChain_cons_cons] using ht2.symm)
              (by simp only [List.length_nil]; omega)
            simp only [List.length_nil] at this; omega)
      _ ≤ _ := by
          rw [Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨by omega, by omega⟩), Nat.card_Icc]
          omega

theorem deg_x (hs : Std G H Q) {L : ℕ} (hL : 2 ≤ L) (hc : CycB G H L) (d : V) {x : V}
    (hxH : x ∈ H) (hxQ : x ∉ Q) : 2 * nQ G Q d x ≤ Q.length - 1 ∧ nQ G Q d x ≤ L - 1 := by
  have hx : Off H Q [x] := ⟨List.nodup_singleton x, by simpa using hxH, by simpa using hxQ⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (Finset.range Q.length).filter (fun t => G.Adj x (Q.getD t d)) :=
    ⟨_, rfl⟩
  have hn : nQ G Q d x = S.card := by rw [hS]; rfl
  have hmem : ∀ s ∈ S, s < Q.length ∧ G.Adj x (Q.getD s d) := by
    intro s hsS; rw [hS] at hsS; simpa using hsS
  have hlo : ∀ s ∈ S, 1 ≤ s := by
    intro s hsS
    obtain ⟨hsp, hadj⟩ := hmem s hsS
    have := ext_le' hs d hsp hx (by simpa [List.isChain_cons_cons] using hadj)
    simpa using this
  have hhi : ∀ s ∈ S, s + 2 ≤ Q.length := by
    intro s hsS
    obtain ⟨hsp, hadj⟩ := hmem s hsS
    have := ext_le hs d hsp hx (by simpa [List.isChain_cons_cons] using hadj.symm)
    simp only [List.length_singleton] at this; omega
  have hgap : ∀ s ∈ S, ∀ s' ∈ S, s < s' → s + 2 ≤ s' := by
    intro s hsS s' hs'S hss'
    obtain ⟨hsp, hadj⟩ := hmem s hsS
    obtain ⟨hsp', hadj'⟩ := hmem s' hs'S
    have := seg_le hs d hss' hsp' hx (by simpa [List.isChain_cons_cons] using ⟨hadj.symm, hadj'⟩)
    simp only [List.length_singleton] at this; omega
  rw [hn]
  constructor
  · have hinj : Function.Injective (fun s : ℕ => ((s : ℤ), (0 : ℕ))) := by
      intro a b h; simp only [Prod.mk.injEq, Nat.cast_inj, and_true] at h; exact h
    have := slot_count (S.image (fun s : ℕ => ((s : ℤ), (0 : ℕ)))) 1 (Q.length - 1)
      (fun y hy => by
        obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.1 hy
        have := hlo s hsS; have := hhi s hsS
        simp only [Nat.cast_zero]; omega)
      (fun y hy z hz hyz => by
        obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨s', hs'S, rfl⟩ := Finset.mem_image.1 hz
        simp only [Nat.cast_zero] at hyz ⊢
        have := hgap s hsS s' hs'S (by omega)
        omega)
    rw [Finset.card_image_of_injective _ hinj] at this
    omega
  · rcases S.eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    · calc S.card ≤ (Finset.Icc (S.min' hne) (S.min' hne + L - 2)).card :=
            Finset.card_le_card (fun s hsS => by
              have h1 := Finset.min'_le S s hsS
              refine Finset.mem_Icc.2 ⟨h1, ?_⟩
              rcases Nat.eq_or_lt_of_le h1 with h | h
              · rw [← h]; omega
              · obtain ⟨hsp, hadj⟩ := hmem s hsS
                obtain ⟨hsp0, hadj0⟩ := hmem _ (S.min'_mem hne)
                have := cyc_le hs hc d (a := S.min' hne) (b := s) h1 hsp hx
                  (by simpa [List.isChain_cons_cons] using ⟨hadj.symm, hadj0⟩)
                  (by simp only [List.length_singleton]; omega)
                simp only [List.length_singleton] at this; omega)
        _ ≤ _ := by rw [Nat.card_Icc]; omega

theorem deg_u (hs : Std G H Q) {L : ℕ} (hL : 2 ≤ L) (hc : CycB G H L) (hm : MaxSys G H Q d T)
    {i : ℕ} (hi : i < Q.length) (hTi : T i ≠ []) {u : V}
    (hu : (Q.getD i d :: T i).getLast? = some u) :
    2 * (H.filter (G.Adj u)).card ≤ Q.length - 1 ∧ (H.filter (G.Adj u)).card ≤ L - 1 := by
  obtain ⟨hoff, hch, hdis⟩ := hm.1
  have hPi : Pend G H Q d i (T i) u := ⟨hoff i hi, hch i hi, hu⟩
  have huT : u ∈ T i := by
    have hu' := hu
    rw [getLast?_cons_ne hTi, List.getLast?_eq_some_getLast hTi, Option.some.injEq] at hu'
    rw [← hu']; exact List.getLast_mem hTi
  have huH : u ∈ H := (hoff i hi).2.1 u huT
  have huQ : u ∉ Q := (hoff i hi).2.2 u huT
  have hr : 1 ≤ (T i).length := List.length_pos_of_ne_nil hTi
  have hir := pend_hi hs hi hPi
  have hri := pend_lo hs hi hPi
  let g : ℕ → ℕ → V := fun j t => (Q.getD j d :: (T j).take t).getLast (List.cons_ne_nil _ _)
  have hPg : ∀ j < Q.length, ∀ t, Pend G H Q d j ((T j).take t) (g j t) :=
    fun j hj t => pend_take (hoff j hj) (hch j hj) t
  let P := ((Finset.range Q.length) ×ˢ (Finset.range (Fintype.card V + 1))).filter
    (fun jt => jt.2 ≤ (T jt.1).length ∧ G.Adj u (g jt.1 jt.2))
  have hPm : ∀ jt ∈ P, jt.1 < Q.length ∧ jt.2 ≤ (T jt.1).length ∧ G.Adj u (g jt.1 jt.2) := by
    intro jt hjt
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjt
    exact ⟨hjt.1.1, hjt.2⟩
  have hA : (H.filter (G.Adj u)).card ≤ P.card := by
    refine le_trans (Finset.card_le_card (t := P.image (fun jt => g jt.1 jt.2)) ?_)
      Finset.card_image_le
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_image]
    rcases nbr_u hm hi hw.1 hu hw.2 with hwQ | ⟨j, hj, hwj⟩
    · obtain ⟨j, hj, rfl⟩ := exists_getD (d := d) hwQ
      have hg0 : g j 0 = Q.getD j d := by simp [g]
      refine ⟨(j, 0), ?_, hg0⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hj, by omega⟩, Nat.zero_le _, by rw [hg0]; exact hw.2⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hwj
      have hkl : k < (T j).length := (List.getElem?_eq_some_iff.1 hk).1
      have hlen := (hoff j hj).1.length_le_card
      have hgw : g j (k+1) = w := by
        have h1 := getLast_take_succ (a := Q.getD j d) hk
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at h1
        exact h1
      refine ⟨(j, k+1), ?_, hgw⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hj, by omega⟩, by omega, by rw [hgw]; exact hw.2⟩
  let Pon := P.filter (fun jt => jt.1 = i)
  let Pup := P.filter (fun jt => i < jt.1)
  let Pdn := P.filter (fun jt => jt.1 < i)
  have hB : P.card ≤ Pon.card + Pup.card + Pdn.card := by
    calc P.card ≤ (Pon ∪ Pup ∪ Pdn).card := Finset.card_le_card (fun x hx => by
          simp only [Pon, Pup, Pdn, Finset.mem_union, Finset.mem_filter]
          rcases lt_trichotomy x.1 i with h | h | h
          · exact Or.inr ⟨hx, h⟩
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inl (Or.inr ⟨hx, h⟩))
      _ ≤ _ := by
          have := Finset.card_union_le (Pon ∪ Pup) Pdn
          have := Finset.card_union_le Pon Pup
          omega
  have hon : Pon.card ≤ (T i).length ∧ Pon.card ≤ L - 1 := by
    have key : ∀ jt ∈ Pon, jt.1 = i ∧ jt.2 < (T i).length ∧ (T i).length + 1 ≤ jt.2 + L := by
      intro jt hjt
      simp only [Pon, Finset.mem_filter] at hjt
      obtain ⟨hjtP, hji⟩ := hjt
      obtain ⟨-, ht, hadj⟩ := hPm jt hjtP
      rw [hji] at ht hadj
      have hlt : jt.2 < (T i).length := by
        rcases Nat.lt_or_ge jt.2 (T i).length with h | h
        · exact h
        · exfalso
          have he : jt.2 = (T i).length := le_antisymm ht h
          have h1 := (hPg i hi jt.2).last
          rw [he, List.take_length, hu, Option.some.injEq] at h1
          rw [he, ← h1] at hadj
          exact G.irrefl hadj
      refine ⟨hji, hlt, ?_⟩
      by_cases h2 : jt.2 + 2 ≤ (T i).length
      · have := chord_le hs hc hi hPi h2 (hPg i hi jt.2).last hadj; omega
      · omega
    have inj : Set.InjOn Prod.snd (Pon : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      have := (key x hx).1; have := (key y hy).1
      exact Prod.ext (by omega) hxy
    constructor
    · calc Pon.card ≤ (Finset.range (T i).length).card :=
            Finset.card_le_card_of_injOn Prod.snd (fun x hx => Finset.mem_coe.2
              (Finset.mem_range.2 (key x (Finset.mem_coe.1 hx)).2.1)) inj
        _ = _ := Finset.card_range _
    · calc Pon.card ≤ (Finset.Ico ((T i).length + 1 - L) (T i).length).card :=
            Finset.card_le_card_of_injOn Prod.snd (fun x hx => by
              have := key x (Finset.mem_coe.1 hx)
              rw [Finset.mem_coe, Finset.mem_Ico]; omega) inj
        _ ≤ _ := by rw [Nat.card_Ico]; omega
  have hgam : ∀ x ∈ P, ∀ y ∈ P, x.1 ≠ i → y.1 ≠ i → x.1 < y.1 →
      x.1 + 1 + (x.2 + 1 + y.2) ≤ y.1 := by
    intro x hx y hy hxi hyi hxy
    obtain ⟨hxj, hxt, hxa⟩ := hPm x hx
    obtain ⟨hyj, hyt, hya⟩ := hPm y hy
    have hPx := hPg x.1 hxj x.2
    have hPy := hPg y.1 hyj y.2
    have hux : u ∉ (T x.1).take x.2 := fun h =>
      hdis i hi x.1 hxj (Ne.symm hxi) u huT (List.mem_of_mem_take h)
    have hPx' := pend_snoc hPx hxa.symm huH huQ hux
    have hdisj : ∀ z ∈ (T x.1).take x.2 ++ [u], z ∉ (T y.1).take y.2 := by
      intro z hz hz'
      rcases List.mem_append.1 hz with hz | hz
      · exact hdis x.1 hxj y.1 hyj (by omega) z (List.mem_of_mem_take hz)
          (List.mem_of_mem_take hz')
      · rw [List.mem_singleton] at hz; subst hz
        exact hdis i hi y.1 hyj (Ne.symm hyi) _ huT (List.mem_of_mem_take hz')
    have := join_le hs hxy hyj hPx' hPy hya hdisj
    simp only [List.length_append, List.length_singleton, List.length_take] at this
    omega
  have hupf : ∀ jt ∈ Pup, (i:ℤ) + (T i).length + 1 ≤ jt.1 - jt.2 ∧
      (jt.1:ℤ) + jt.2 + 1 ≤ Q.length - 1 ∧ (jt.1:ℤ) + jt.2 + 1 ≤ i + L - (T i).length := by
    intro jt hjt
    simp only [Pup, Finset.mem_filter] at hjt
    obtain ⟨hjtP, hij⟩ := hjt
    obtain ⟨hj, ht, hadj⟩ := hPm jt hjtP
    have hPj := hPg jt.1 hj jt.2
    have hlen : ((T jt.1).take jt.2).length = jt.2 := by simp; omega
    have hdisj : ∀ z ∈ T i, z ∉ (T jt.1).take jt.2 := fun z hz hz' =>
      hdis i hi jt.1 hj (by omega) z hz (List.mem_of_mem_take hz')
    have h1 := join_le hs hij hj hPi hPj hadj hdisj
    have huS : u ∉ (T jt.1).take jt.2 := hdisj u huT
    have h2 := pend_hi hs hj (pend_snoc hPj hadj.symm huH huQ huS)
    have h3 := join_cyc hs hc hij hj hPi hPj hadj hdisj (by omega)
    simp only [List.length_append, List.length_singleton, hlen] at h1 h2 h3
    omega
  have hdnf : ∀ jt ∈ Pdn, (jt.1:ℤ) + jt.2 + (T i).length + 1 ≤ i ∧ (jt.2:ℤ) + 1 ≤ jt.1 ∧
      (i:ℤ) - jt.1 + 1 + jt.2 + (T i).length ≤ L := by
    intro jt hjt
    simp only [Pdn, Finset.mem_filter] at hjt
    obtain ⟨hjtP, hji⟩ := hjt
    obtain ⟨hj, ht, hadj⟩ := hPm jt hjtP
    have hPj := hPg jt.1 hj jt.2
    have hlen : ((T jt.1).take jt.2).length = jt.2 := by simp; omega
    have hdisj : ∀ z ∈ (T jt.1).take jt.2, z ∉ T i := fun z hz hz' =>
      hdis jt.1 hj i hi (by omega) z (List.mem_of_mem_take hz) hz'
    have h1 := join_le hs hji hi hPj hPi hadj.symm hdisj
    have huS : u ∉ (T jt.1).take jt.2 := fun h => hdisj u h huT
    have h2 := pend_lo hs hj (pend_snoc hPj hadj.symm huH huQ huS)
    have h3 := join_cyc hs hc hji hi hPj hPi hadj.symm hdisj (by omega)
    simp only [List.length_append, List.length_singleton, hlen] at h1 h2 h3
    omega
  obtain ⟨Iu, hIu⟩ : ∃ s : Finset (ℤ × ℕ), s = Pup.image (fun jt => ((jt.1 : ℤ), jt.2)) :=
    ⟨_, rfl⟩
  have hIuc : Iu.card = Pup.card := by
    rw [hIu]
    exact Finset.card_image_of_injective _ (fun a b h => by
      simp only [Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext h.1 h.2)
  have hIu2 : ∀ x ∈ Iu, ∀ y ∈ Iu, x.1 < y.1 → x.1 + x.2 + 1 < y.1 - y.2 := by
    intro x hx y hy hxy
    rw [hIu] at hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    simp only [Pup, Finset.mem_filter] at ha hb
    simp only at hxy ⊢
    have := hgam a ha.1 b hb.1 (by omega) (by omega) (by omega)
    omega
  have hupA := slot_count Iu (i + (T i).length + 1) (Q.length - 1) (fun x hx => by
      rw [hIu] at hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have := hupf a ha; simp only; omega) hIu2
  have hupB := slot_count Iu (i + (T i).length + 1) (i + L - (T i).length) (fun x hx => by
      rw [hIu] at hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have := hupf a ha; simp only; omega) hIu2
  obtain ⟨Id, hId⟩ : ∃ s : Finset (ℤ × ℕ), s = Pdn.image (fun jt => (-(jt.1 : ℤ), jt.2)) :=
    ⟨_, rfl⟩
  have hIdc : Id.card = Pdn.card := by
    rw [hId]
    exact Finset.card_image_of_injective _ (fun a b h => by
      simp only [Prod.mk.injEq, neg_inj, Nat.cast_inj] at h; exact Prod.ext h.1 h.2)
  have hId2 : ∀ x ∈ Id, ∀ y ∈ Id, x.1 < y.1 → x.1 + x.2 + 1 < y.1 - y.2 := by
    intro x hx y hy hxy
    rw [hId] at hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    simp only [Pdn, Finset.mem_filter] at ha hb
    simp only at hxy ⊢
    have := hgam b hb.1 a ha.1 (by omega) (by omega) (by omega)
    omega
  have hdnA := slot_count Id (-(i:ℤ) + (T i).length + 1) 0 (fun x hx => by
      rw [hId] at hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have := hdnf a ha; simp only; omega) hId2
  have hdnB := slot_count Id (-(i:ℤ) + (T i).length + 1) (L - i - (T i).length) (fun x hx => by
      rw [hId] at hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have := hdnf a ha; simp only; omega) hId2
  rw [hIuc] at hupA hupB
  rw [hIdc] at hdnA hdnB
  have hdeg := hA.trans hB
  omega

theorem headD_mem {l : List V} (h : l ≠ []) (d : V) : l.headD d ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => simp

theorem sum_bound (hm : MaxSys G H Q d T) (m : ℕ)
    (hA : ∀ i < Q.length, T i = [] → nQ G Q d (Q.getD i d) ≤ m)
    (hB : ∀ i < Q.length, T i ≠ [] → nQ G Q d ((T i).headD d) +
      (H.filter (G.Adj ((Q.getD i d :: T i).getLast (List.cons_ne_nil _ _)))).card ≤ m) :
    ∑ i ∈ Finset.range Q.length,
      (H.filter (G.Adj ((Q.getD i d :: T i).getLast (List.cons_ne_nil _ _)))).card ≤
      Q.length * m := by
  let Fu : ℕ → ℕ := fun i =>
    (H.filter (G.Adj ((Q.getD i d :: T i).getLast (List.cons_ne_nil _ _)))).card
  let c : ℕ → ℕ := fun i => ((Finset.range Q.length).filter
    (fun j => T j ≠ [] ∧ G.Adj (Q.getD i d) ((T j).headD d))).card
  let Cc : ℕ → ℕ := fun i => if T i = [] then c i else 0
  let D : ℕ → ℕ := fun i => if T i = [] then 0 else nQ G Q d ((T i).headD d)
  have step1 : ∀ i < Q.length, T i = [] → Fu i ≤ nQ G Q d (Q.getD i d) + c i := by
    intro i hi hTi
    have hu : (Q.getD i d :: T i).getLast (List.cons_ne_nil _ _) = Q.getD i d := by
      simp [hTi]
    simp only [Fu, hu]
    calc _ ≤ (((Finset.range Q.length).filter (fun t => G.Adj (Q.getD i d) (Q.getD t d))).image
              (fun t => Q.getD t d) ∪ ((Finset.range Q.length).filter
              (fun j => T j ≠ [] ∧ G.Adj (Q.getD i d) ((T j).headD d))).image
              (fun j => (T j).headD d)).card := Finset.card_le_card (fun w hw => by
            rw [Finset.mem_filter] at hw
            rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
            rcases nbr_v hm hi hTi hw.1 hw.2 with hwQ | ⟨j, hj, hwj⟩
            · obtain ⟨t, ht, rfl⟩ := exists_getD (d := d) hwQ
              exact Or.inl ⟨t, Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, hw.2⟩, rfl⟩
            · have hne : T j ≠ [] := by intro h; rw [h] at hwj; simp at hwj
              have hx : (T j).headD d = w := by
                cases hT : T j with
                | nil => exact absurd hT hne
                | cons a l => rw [hT] at hwj; simpa using hwj
              refine Or.inr ⟨j, ?_, hx⟩
              simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨hj, hne, by rw [hx]; exact hw.2⟩)
      _ ≤ _ := (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le
              Finset.card_image_le)
  have step2 : ∑ i ∈ Finset.range Q.length, Cc i ≤ ∑ i ∈ Finset.range Q.length, D i := by
    calc ∑ i ∈ Finset.range Q.length, Cc i ≤ ∑ i ∈ Finset.range Q.length, c i :=
          Finset.sum_le_sum (fun i _ => by simp only [Cc]; split_ifs <;> omega)
      _ = ∑ i ∈ Finset.range Q.length, ∑ j ∈ Finset.range Q.length,
            if T j ≠ [] ∧ G.Adj (Q.getD i d) ((T j).headD d) then 1 else 0 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [c, Finset.card_filter]
      _ = ∑ j ∈ Finset.range Q.length, ∑ i ∈ Finset.range Q.length,
            if T j ≠ [] ∧ G.Adj (Q.getD i d) ((T j).headD d) then 1 else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [D]
          by_cases hTj : T j = []
          · simp [hTj]
          · simp only [hTj, if_false, ne_eq, not_false_eq_true, true_and]
            rw [nQ, Finset.card_filter]
            exact Finset.sum_congr rfl (fun i _ => by
              split_ifs with h1 h2 h2
              · rfl
              · exact absurd h1.symm h2
              · exact absurd h2.symm h1
              · rfl)
  have step3 : ∀ i ∈ Finset.range Q.length, Fu i + D i ≤ m + Cc i := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    simp only [D, Cc]
    by_cases hTi : T i = []
    · simp only [hTi, if_true]
      have := step1 i hi' hTi
      have := hA i hi' hTi
      omega
    · simp only [hTi, if_false]
      have := hB i hi' hTi
      simp only [Fu]; omega
  have h3 := Finset.sum_le_sum step3
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul] at h3
  have : ∑ i ∈ Finset.range Q.length, Fu i ≤ Q.length * m := by omega
  exact this

end Helpers

theorem residual [DecidableRel G.Adj] (H : Finset V) (Q : List V) (hQ : VL G H Q) (hQ1 : Q ≠ [])
    (hmax : ∀ l, VL G H l → l.length ≤ Q.length) (L : ℕ) (hL : 2 ≤ L)
    (hcyc : ∀ l, VL G H l → 3 ≤ l.length → (∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) →
      l.length ≤ L) :
    ∃ (R : ℕ → List V) (u : ℕ → V),
      (∀ i < Q.length, VL G H (R i) ∧ (R i).head? = Q[i]? ∧ (R i).getLast? = some (u i) ∧
          ∀ x ∈ R i, x ∈ Q → Q[i]? = some x) ∧
      (∀ i < Q.length, ∀ j < Q.length, i ≠ j → ∀ x ∈ R i, x ∉ R j) ∧
      (∑ i ∈ Finset.range Q.length, (H.filter (G.Adj (u i))).card) ≤ Q.length * (Q.length - 1) ∧
      (∑ i ∈ Finset.range Q.length, (H.filter (G.Adj (u i))).card) ≤ Q.length * (2 * L - 2) := by
  have hs : Std G H Q := ⟨hQ, hmax⟩
  have hc : CycB G H L := hcyc
  obtain ⟨d⟩ : Nonempty V := ⟨Q.head hQ1⟩
  obtain ⟨T, hm⟩ := exists_maxSys G H Q d
  obtain ⟨hoff, hch, hdis⟩ := hm.1
  have hu : ∀ i, (Q.getD i d :: T i).getLast? =
      some ((Q.getD i d :: T i).getLast (List.cons_ne_nil _ _)) :=
    fun i => List.getLast?_eq_some_getLast _
  have hBx : ∀ i < Q.length, T i ≠ [] →
      2 * nQ G Q d ((T i).headD d) ≤ Q.length - 1 ∧ nQ G Q d ((T i).headD d) ≤ L - 1 :=
    fun i hi hTi => deg_x hs hL hc d ((hoff i hi).2.1 _ (headD_mem hTi d))
      ((hoff i hi).2.2 _ (headD_mem hTi d))
  refine ⟨fun i => Q.getD i d :: T i,
    fun i => (Q.getD i d :: T i).getLast (List.cons_ne_nil _ _), ?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨⟨List.nodup_cons.2 ⟨fun h => (hoff i hi).2.2 _ h (getD_mem hi), (hoff i hi).1⟩,
      hch i hi, fun z hz => ?_⟩, ?_, hu i, fun x hx hxQ => ?_⟩
    · rcases List.mem_cons.1 hz with h | h
      · rw [h]; exact hQ.2.2 _ (getD_mem hi)
      · exact (hoff i hi).2.1 z h
    · rw [List.head?_cons]; exact (getElem?_getD hi).symm
    · rcases List.mem_cons.1 hx with h | h
      · rw [h]; exact getElem?_getD hi
      · exact absurd hxQ ((hoff i hi).2.2 x h)
  · intro i hi j hj hij x hxi hxj
    simp only at hxi hxj
    rcases List.mem_cons.1 hxi with h1 | h1 <;> rcases List.mem_cons.1 hxj with h2 | h2
    · exact hij (getD_inj hQ.1 hi hj (h1.symm.trans h2))
    · exact (hoff j hj).2.2 x h2 (h1 ▸ getD_mem hi)
    · exact (hoff i hi).2.2 x h1 (h2 ▸ getD_mem hj)
    · exact hdis i hi j hj hij x h1 h2
  · refine sum_bound hm _ (fun i hi _ => (deg_q hs hL hc d hi).1) (fun i hi hTi => ?_)
    have h1 := hBx i hi hTi
    have h2 := deg_u hs hL hc hm hi hTi (hu i)
    omega
  · refine sum_bound hm _ (fun i hi _ => (deg_q hs hL hc d hi).2) (fun i hi hTi => ?_)
    have h1 := hBx i hi hTi
    have h2 := deg_u hs hL hc hm hi hTi (hu i)
    omega

def CL (G : SimpleGraph V) (l : List V) : Prop :=
  l.IsChain G.Adj ∧ ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y

lemma walk_of_chain : ∀ (l : List V) (x : V), (x :: l).IsChain G.Adj →
    ∃ y, ∃ p : G.Walk x y, p.support = x :: l ∧ (x :: l).getLast? = some y
  | [], x, _ => ⟨x, Walk.nil, rfl, rfl⟩
  | z :: l, x, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨y, p, hp, hl⟩ := walk_of_chain l z h.2
    exact ⟨y, Walk.cons h.1 p, by simp [hp], by simpa using hl⟩

lemma start_edge {u v w : V} (p : G.Walk u v) (hp : p.IsPath) (h : s(u, w) ∈ p.edges) :
    w = p.getVert 1 := by
  cases p with
  | nil => simp at h
  | @cons _ x _ hadj q =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rw [Walk.cons_isPath_iff] at hp
    rcases h with h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · simp [h2]
      · exact absurd h1 (G.ne_of_adj hadj)
    · exact absurd (q.fst_mem_support_of_mem_edges h) hp.2

lemma cycle_of_CL (l : List V) (hnd : l.Nodup) (hc : CL G l) (h3 : 3 ≤ l.length) :
    ∃ a, ∃ w : G.Walk a a, w.IsCycle ∧ w.length = l.length := by
  obtain _ | ⟨x, t⟩ := l
  · simp at h3
  obtain ⟨y, p, hp, hl⟩ := walk_of_chain t x hc.1
  have hyx : G.Adj y x := hc.2 y hl x rfl
  have hpath : p.IsPath := Walk.IsPath.mk' (by rw [hp]; exact hnd)
  have hlen : p.length + 1 = (x :: t).length := by
    rw [← hp, Walk.length_support]
  refine ⟨y, Walk.cons hyx p, ?_, by simp [hlen]⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨hpath, fun he => ?_⟩
  rw [Sym2.eq_swap] at he
  have h1 := start_edge p hpath he
  have hy : p.getVert p.length = y := p.getVert_length
  have := hpath.getVert_injOn (show 1 ∈ {i | i ≤ p.length} by simp; omega)
    (show p.length ∈ {i | i ≤ p.length} by simp) (by rw [hy, ← h1])
  omega

lemma cycle_length_le {a : V} (w : G.Walk a a) (hw : w.IsCycle) : w.length ≤ Fintype.card V := by
  have h1 := hw.support_nodup
  have h2 : w.support.tail.length = w.length := by
    rw [List.length_tail, Walk.length_support]; simp
  rw [← h2]
  exact h1.length_le_card

lemma le_circumference [DecidableRel G.Adj] {a : V} (w : G.Walk a a) (hw : w.IsCycle) :
    w.length ≤ G.circumference := by
  apply le_csSup
  · exact ⟨Fintype.card V, by rintro m ⟨b, w', hw', rfl⟩; exact cycle_length_le w' hw'⟩
  · exact ⟨a, w, hw, rfl⟩

structure Cy (G : SimpleGraph V) (c : ℕ) (f : ℕ → V) : Prop where
  three : 3 ≤ c
  per : ∀ t, f (t + c) = f t
  adj : ∀ t, G.Adj (f t) (f (t + 1))
  inj : ∀ i j, i < c → j < c → f i = f j → i = j
  long : ∀ l : List V, l.Nodup → CL G l → l.length ≤ c

variable {c : ℕ} {f : ℕ → V}

lemma Cy.mod (hD : Cy G c f) (t : ℕ) : f t = f (t % c) := by
  conv_lhs => rw [← Nat.mod_add_div t c]
  induction t / c with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hD.per, ih]

lemma Cy.per' (hD : Cy G c f) (t k : ℕ) : f (t + c * k) = f t := by
  rw [hD.mod, Nat.add_mul_mod_self_left, ← hD.mod]

lemma Cy.eq_iff (hD : Cy G c f) (i j : ℕ) : f i = f j ↔ i % c = j % c := by
  have hc : 0 < c := by have := hD.three; omega
  constructor
  · intro h
    rw [hD.mod i, hD.mod j] at h
    exact hD.inj _ _ (Nat.mod_lt _ hc) (Nat.mod_lt _ hc) h
  · intro h
    rw [hD.mod i, hD.mod j, h]

lemma Cy.ne_of_window (hD : Cy G c f) {b i j : ℕ} (hi1 : b ≤ i) (hi2 : i < b + c) (hj1 : b ≤ j)
    (hj2 : j < b + c) (hij : i ≠ j) : f i ≠ f j := by
  intro h
  rw [hD.eq_iff] at h
  have hc : 0 < c := by have := hD.three; omega
  rcases Nat.lt_or_ge i j with hl | hl
  · have : (j - i) % c = 0 := by
      have := Nat.sub_mod_eq_zero_of_mod_eq h.symm
      exact this
    have h1 : 0 < j - i := by omega
    have h2 : j - i < c := by omega
    rw [Nat.mod_eq_of_lt h2] at this
    omega
  · have : (i - j) % c = 0 := Nat.sub_mod_eq_zero_of_mod_eq h
    have h1 : 0 < i - j := by omega
    have h2 : i - j < c := by omega
    rw [Nat.mod_eq_of_lt h2] at this
    omega

def up (f : ℕ → V) (s k : ℕ) : List V := (List.range' s k).map f

def dn (f : ℕ → V) (s k : ℕ) : List V := ((List.range' s k).map f).reverse

lemma chain_up (hD : Cy G c f) (s k : ℕ) : (up f s k).IsChain G.Adj := by
  induction k generalizing s with
  | zero => simp [up]
  | succ k ih =>
    cases k with
    | zero => simp [up]
    | succ k =>
      have := ih (s + 1)
      simp only [up, List.range'_succ, List.map_cons] at this ⊢
      exact List.IsChain.cons_cons (hD.adj s) this

lemma chain_dn (hD : Cy G c f) (s k : ℕ) : (dn f s k).IsChain G.Adj := by
  unfold dn
  rw [List.isChain_reverse]
  exact (chain_up hD s k).imp (fun _ _ h => h.symm)

@[simp] lemma up_length (s k : ℕ) : (up f s k).length = k := by simp [up]
@[simp] lemma dn_length (s k : ℕ) : (dn f s k).length = k := by simp [dn]

lemma up_head (s k : ℕ) : (up f s (k + 1)).head? = some (f s) := by
  simp [up, List.range'_succ]
lemma up_last (s k : ℕ) : (up f s (k + 1)).getLast? = some (f (s + k)) := by
  simp [up, List.getLast?_map, List.getLast?_range']
lemma dn_head (s k : ℕ) : (dn f s (k + 1)).head? = some (f (s + k)) := by
  simp [dn, List.head?_reverse, List.getLast?_map, List.getLast?_range']
lemma dn_last (s k : ℕ) : (dn f s (k + 1)).getLast? = some (f s) := by
  simp [dn, List.getLast?_reverse, List.range'_succ]

lemma mem_up {s k : ℕ} {x : V} : x ∈ up f s k ↔ ∃ i, s ≤ i ∧ i < s + k ∧ f i = x := by
  simp only [up, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨i, h1, h2, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩; exact ⟨i, ⟨h1, h2⟩, rfl⟩

lemma mem_dn {s k : ℕ} {x : V} : x ∈ dn f s k ↔ ∃ i, s ≤ i ∧ i < s + k ∧ f i = x := by
  rw [dn, List.mem_reverse]; exact mem_up

lemma nodup_up (hD : Cy G c f) {s k : ℕ} (hk : k ≤ c) : (up f s k).Nodup := by
  unfold up
  rw [List.nodup_map_iff_inj_on List.nodup_range']
  intro i hi j hj hij
  simp only [List.mem_range'_1] at hi hj
  by_contra hne
  exact hD.ne_of_window (b := s) (by omega) (by omega) (by omega) (by omega) hne hij

lemma nodup_dn (hD : Cy G c f) {s k : ℕ} (hk : k ≤ c) : (dn f s k).Nodup := by
  rw [dn, List.nodup_reverse]; exact nodup_up hD hk

lemma nodup_map_window (hD : Cy G c f) (I : List ℕ) (b : ℕ) (hI : ∀ i ∈ I, b ≤ i ∧ i < b + c)
    (hnd : I.Nodup) : (I.map f).Nodup := by
  rw [List.nodup_map_iff_inj_on hnd]
  intro i hi j hj hij
  by_contra hne
  exact hD.ne_of_window (hI i hi).1 (hI i hi).2 (hI j hj).1 (hI j hj).2 hne hij

lemma reroute (hD : Cy G c f) (l O : List V) (I : List ℕ) (b : ℕ) (hperm : l.Perm (O ++ I.map f))
    (hcl : CL G l) (hO : O.Nodup) (hOff : ∀ x ∈ O, ∀ t, f t ≠ x)
    (hI : ∀ i ∈ I, b ≤ i ∧ i < b + c) (hInd : I.Nodup) : O.length + I.length ≤ c := by
  have hnd : l.Nodup := by
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hO, nodup_map_window hD I b hI hInd, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    exact hOff x hx i hxy.symm
  have := hD.long l hnd hcl
  rw [hperm.length_eq, List.length_append, List.length_map] at this
  exact this

structure OffL (G : SimpleGraph V) (f : ℕ → V) (X : List V) : Prop where
  ne : X ≠ []
  nd : X.Nodup
  ch : X.IsChain G.Adj
  off : ∀ x ∈ X, ∀ t, f t ≠ x

lemma up_succ_eq (s k : ℕ) : up f s (k + 1) = up f s k ++ [f (s + k)] := by
  simp [up, List.range'_concat]

lemma R1 (hD : Cy G c f) {X : List V} (hX : OffL G f X) {b j : ℕ} (hj : 1 ≤ j) (hjc : j ≤ c)
    (h1 : ∀ z ∈ X.head?, G.Adj (f b) z) (h2 : ∀ z ∈ X.getLast?, G.Adj z (f (b + j))) :
    X.length + 1 ≤ j := by
  obtain ⟨k, hk⟩ : ∃ k, c - j = k := ⟨_, rfl⟩
  have key := reroute hD (X ++ up f (b + j) (k + 1)) X (List.range' (b + j) (k + 1)) (b + 1)
    (by simp [up]) ?_ hX.nd hX.off ?_ List.nodup_range'
  · simp at key; omega
  · refine ⟨List.IsChain.append hX.ch (chain_up hD _ _) ?_, ?_⟩
    · intro x hx y hy
      rw [up_head] at hy; cases hy; exact h2 x hx
    · intro x hx y hy
      rw [List.getLast?_append, up_last] at hx
      simp at hx; subst hx
      have hb : f (b + j + k) = f b := by
        rw [show b + j + k = b + c by omega, hD.per]
      rw [hb]
      rw [List.head?_append] at hy
      obtain ⟨x0, l0, hx0⟩ := List.ne_nil_iff_exists_cons.mp hX.ne
      rw [hx0] at hy h1; simp at hy h1; subst hy; exact h1
  · intro i hi; simp at hi; omega

lemma OffL.head (hX : OffL G f X) : ∃ x0, X.head? = some x0 := by
  obtain ⟨x0, l0, rfl⟩ := List.ne_nil_iff_exists_cons.mp hX.ne
  exact ⟨x0, rfl⟩

lemma closing_aux {l : List V} {X : List V} (hX : OffL G f X) {v : V}
    (hl : l.getLast? = some v) (h1 : ∀ z ∈ X.head?, G.Adj v z) :
    ∀ x ∈ (X ++ l).getLast?, ∀ y ∈ (X ++ l).head?, G.Adj x y := by
  intro x hx y hy
  rw [List.getLast?_append, hl] at hx
  simp at hx; subst hx
  obtain ⟨x0, hx0⟩ := hX.head
  rw [List.head?_append, hx0] at hy
  simp at hy; subst hy
  exact h1 _ hx0

lemma R3 (hD : Cy G c f) {X : List V} (hX : OffL G f X) {b j p q : ℕ} (hj : 1 ≤ j)
    (hjp : j + 1 ≤ p) (hpq : p < q) (hqc : q ≤ c)
    (h1 : ∀ z ∈ X.head?, G.Adj (f b) z) (h2 : ∀ z ∈ X.getLast?, G.Adj z (f (b + j)))
    (h3 : G.Adj (f (b + 1)) (f (b + p))) (h4 : G.Adj (f (b + j + 1)) (f (b + q))) :
    X.length + p + 1 ≤ q := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, p - (j' + 1) = d + 1 := ⟨p - j' - 2, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, c - q = k := ⟨_, rfl⟩
  have key := reroute hD
    (X ++ (dn f (b + 1) (j' + 1) ++ (dn f (b + j' + 1 + 1) (d + 1) ++ up f (b + q) (k + 1)))) X
    ((List.range' (b + 1) (j' + 1)).reverse ++ ((List.range' (b + j' + 1 + 1) (d + 1)).reverse
      ++ List.range' (b + q) (k + 1))) (b + 1)
    (by simp [up, dn, List.map_reverse]) ?_ hX.nd hX.off ?_ ?_
  · simp at key; omega
  · have hbc : f (b + q + k) = f b := by rw [show b + q + k = b + c by omega, hD.per]
    refine ⟨?_, closing_aux hX (by simp [up_last, hbc]) h1⟩
    refine List.IsChain.append hX.ch ?_ ?_
    · refine List.IsChain.append (chain_dn hD _ _) ?_ ?_
      · refine List.IsChain.append (chain_dn hD _ _) (chain_up hD _ _) ?_
        intro x hx y hy
        rw [dn_last] at hx; rw [up_head] at hy; cases hx; cases hy
        exact h4
      · intro x hx y hy
        rw [dn_last] at hx; cases hx
        rw [List.head?_append, dn_head] at hy; simp at hy; subst hy
        rw [show b + j' + 1 + 1 + d = b + p by omega]; exact h3
    · intro x hx y hy
      rw [List.head?_append, dn_head] at hy; simp at hy; subst hy
      rw [show b + 1 + j' = b + (j' + 1) by omega]; exact h2 x hx
  · intro i hi; simp at hi; omega
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_range'_1,
      List.mem_append]
    refine ⟨List.nodup_range', ⟨List.nodup_range', List.nodup_range', ?_⟩, ?_⟩
    · intro a ha b' hb'; omega
    · intro a ha b' hb'; omega

lemma R4 (hD : Cy G c f) {X : List V} (hX : OffL G f X) {b j q : ℕ} (hj : 1 ≤ j)
    (hjq : j < q) (hqc : q ≤ c)
    (h1 : ∀ z ∈ X.head?, G.Adj (f b) z) (h2 : ∀ z ∈ X.getLast?, G.Adj z (f (b + j)))
    (h3 : G.Adj (f (b + 1)) (f (b + q))) :
    X.length + j + 1 ≤ q := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, c - q = k := ⟨_, rfl⟩
  have key := reroute hD
    (X ++ (dn f (b + 1) (j' + 1) ++ up f (b + q) (k + 1))) X
    ((List.range' (b + 1) (j' + 1)).reverse ++ List.range' (b + q) (k + 1)) (b + 1)
    (by simp [up, dn, List.map_reverse]) ?_ hX.nd hX.off ?_ ?_
  · simp at key; omega
  · have hbc : f (b + q + k) = f b := by rw [show b + q + k = b + c by omega, hD.per]
    refine ⟨?_, closing_aux hX (by simp [up_last, hbc]) h1⟩
    refine List.IsChain.append hX.ch ?_ ?_
    · refine List.IsChain.append (chain_dn hD _ _) (chain_up hD _ _) ?_
      intro x hx y hy
      rw [dn_last] at hx; rw [up_head] at hy; cases hx; cases hy
      exact h3
    · intro x hx y hy
      rw [List.head?_append, dn_head] at hy; simp at hy; subst hy
      rw [show b + 1 + j' = b + (j' + 1) by omega]; exact h2 x hx
  · intro i hi; simp at hi; omega
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_range'_1]
    refine ⟨List.nodup_range', List.nodup_range', ?_⟩
    intro a ha b' hb'; omega

lemma R22 (hD : Cy G c f) {X : List V} (hX : OffL G f X) {r : V} (hr : ∀ t, f t ≠ r)
    (hrX : r ∉ X) {b j : ℕ} (hj : 1 ≤ j) (hjc : j + 1 ≤ c)
    (h1 : ∀ z ∈ X.head?, G.Adj (f b) z) (h2 : ∀ z ∈ X.getLast?, G.Adj z (f (b + j)))
    (h3 : G.Adj (f (b + 1)) r) (h4 : G.Adj r (f (b + j + 1))) : False := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, c - (j' + 1) - 1 = k := ⟨_, rfl⟩
  have key := reroute hD
    (X ++ (dn f (b + 1) (j' + 1) ++ (r :: up f (b + j' + 1 + 1) (k + 1)))) (X ++ [r])
    ((List.range' (b + 1) (j' + 1)).reverse ++ List.range' (b + j' + 1 + 1) (k + 1)) (b + 1)
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp at key; omega
  · simp only [up, dn, List.map_append, List.map_reverse, List.append_assoc]
    refine List.Perm.append_left X ?_
    simp only [List.singleton_append]
    exact List.perm_middle
  · have hbc : f (b + j' + 1 + 1 + k) = f b := by
      rw [show b + j' + 1 + 1 + k = b + c by omega, hD.per]
    have hl : (r :: up f (b + j' + 1 + 1) (k + 1)).getLast? = some (f b) := by
      rw [List.getLast?_cons, up_last]; simp [hbc]
    refine ⟨?_, closing_aux hX (by rw [List.getLast?_append, hl]; simp) h1⟩
    refine List.IsChain.append hX.ch ?_ ?_
    · refine List.IsChain.append (chain_dn hD _ _) ?_ ?_
      · rw [List.isChain_cons]
        refine ⟨?_, chain_up hD _ _⟩
        intro y hy; rw [up_head] at hy; cases hy; exact h4
      · intro x hx y hy
        rw [dn_last] at hx; cases hx; simp at hy; subst hy; exact h3
    · intro x hx y hy
      rw [List.head?_append, dn_head] at hy; simp at hy; subst hy
      rw [show b + 1 + j' = b + (j' + 1) by omega]; exact h2 x hx
  · rw [List.nodup_append]
    refine ⟨hX.nd, List.nodup_singleton r, ?_⟩
    intro x hx y hy hxy; simp at hy; subst hy; subst hxy; exact hrX hx
  · intro x hx t; simp at hx; rcases hx with hx | rfl
    · exact hX.off x hx t
    · exact hr t
  · intro i hi; simp at hi; omega
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_range'_1]
    refine ⟨List.nodup_range', List.nodup_range', ?_⟩
    intro a ha b' hb'; omega

def PH (G : SimpleGraph V) (f : ℕ → V) (x y : V) (K : ℕ) : Prop :=
  ∃ X : List V, OffL G f X ∧ K ≤ X.length ∧ (∀ z ∈ X.head?, G.Adj x z) ∧
    (∀ z ∈ X.getLast?, G.Adj z y)

lemma PH.symm {x y : V} {K : ℕ} (h : PH G f x y K) : PH G f y x K := by
  obtain ⟨X, hX, hK, h1, h2⟩ := h
  refine ⟨X.reverse, ⟨by simpa using hX.ne, List.nodup_reverse.mpr hX.nd, ?_, ?_⟩, by simpa, ?_, ?_⟩
  · rw [List.isChain_reverse]; exact hX.ch.imp (fun _ _ h => h.symm)
  · intro x hx; exact hX.off x (List.mem_reverse.mp hx)
  · intro z hz; rw [List.head?_reverse] at hz; exact (h2 z hz).symm
  · intro z hz; rw [List.getLast?_reverse] at hz; exact (h1 z hz).symm

lemma PH.mono {x y : V} {K K' : ℕ} (h : PH G f x y K) (hK : K' ≤ K) : PH G f x y K' := by
  obtain ⟨X, hX, hk, h1, h2⟩ := h; exact ⟨X, hX, by omega, h1, h2⟩

lemma Cy.shift (hD : Cy G c f) {s t : ℕ} (h : s = t + c) : f s = f t := by
  rw [h, hD.per]

def HP (G : SimpleGraph V) (H : Finset V) (x y : V) (X : List V) : Prop :=
  X.Nodup ∧ X.IsChain G.Adj ∧ (∀ z ∈ X, z ∈ H) ∧ X.head? = some x ∧ X.getLast? = some y

structure Comp (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) : Prop where
  off : ∀ x ∈ H, ∀ t, f t ≠ x
  cl : ∀ x ∈ H, ∀ y, G.Adj x y → y ∈ H ∨ ∃ t, f t = y
  conn : ∀ x ∈ H, ∀ y ∈ H, ∃ X, HP G H x y X

variable {H : Finset V}

lemma HP.offL (hC : Comp G f H) {x y : V} {X : List V} (h : HP G H x y X) : OffL G f X :=
  ⟨by rintro rfl; simp [HP] at h, h.1, h.2.1, fun z hz => hC.off z (h.2.2.1 z hz)⟩

lemma HP.two_le {x y : V} {X : List V} (h : HP G H x y X) (hxy : x ≠ y) : 2 ≤ X.length := by
  obtain ⟨-, -, -, h1, h2⟩ := h
  match X, h1, h2 with
  | [a], h1, h2 => simp at h1 h2; exact absurd (h1.symm.trans h2) hxy
  | a :: b :: l, _, _ => simp

lemma ph_of (hC : Comp G f H) {a b z z' : V} (hz : z ∈ H) (hz' : z' ∈ H) (ha : G.Adj a z)
    (hb : G.Adj b z') : PH G f a b 1 := by
  obtain ⟨X, hX⟩ := hC.conn z hz z' hz'
  exact ⟨X, hX.offL hC, by have := (hX.offL hC).ne; exact List.length_pos_iff.mpr this,
    by intro w hw; rw [hX.2.2.2.1] at hw; cases hw; exact ha,
    by intro w hw; rw [hX.2.2.2.2] at hw; cases hw; exact hb.symm⟩

lemma ph_two (hC : Comp G f H) {a b z z' : V} (hz : z ∈ H) (hz' : z' ∈ H) (hzz : z ≠ z')
    (ha : G.Adj a z) (hb : G.Adj b z') : PH G f a b 2 := by
  obtain ⟨X, hX⟩ := hC.conn z hz z' hz'
  exact ⟨X, hX.offL hC, hX.two_le hzz,
    by intro w hw; rw [hX.2.2.2.1] at hw; cases hw; exact ha,
    by intro w hw; rw [hX.2.2.2.2] at hw; cases hw; exact hb.symm⟩

def Att (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) (s : ℕ) : Prop := ∃ z ∈ H, G.Adj (f s) z

lemma G1 (hD : Cy G c f) (hC : Comp G f H) {s : ℕ} (hs : Att G f H s) :
    ∀ z ∈ H, ¬ G.Adj (f (s + 1)) z := by
  intro z hz hadj
  obtain ⟨z0, hz0, ha⟩ := hs
  obtain ⟨X, hX, hK, h1, h2⟩ := ph_of hC hz0 hz ha hadj
  have := R1 hD hX (b := s) (j := 1) le_rfl (by have := hD.three; omega) h1 h2
  omega

lemma G2 (hD : Cy G c f) (hC : Comp G f H) {s j : ℕ} (hs : Att G f H s)
    (hsj : Att G f H (s + j)) (hj : 1 ≤ j) (hjc : j < c) :
    ¬ G.Adj (f (s + 1)) (f (s + j + 1)) := by
  intro hadj
  obtain ⟨z, hz, hsz⟩ := hs
  rcases Nat.lt_or_ge (j + 1) c with h | h
  · obtain ⟨z', hz', hsz'⟩ := hsj
    obtain ⟨X, hX, hK, h1, h2⟩ := ph_of hC hz hz' hsz hsz'
    have := R3 hD hX (b := s) (j := j) (p := j + 1) (q := j + 2) hj le_rfl (by omega) (by omega)
      h1 h2 (by simpa [Nat.add_assoc] using hadj) (by rw [Nat.add_assoc]; exact (hD.adj _))
    omega
  · have : f (s + j + 1) = f s := hD.shift (by omega)
    exact G1 hD hC hsj z hz (by rw [this]; exact hsz)

lemma G3 (hD : Cy G c f) (hC : Comp G f H) {s j : ℕ} (hs : Att G f H s)
    (hsj : Att G f H (s + j)) (hj : 1 ≤ j) (hjc : j < c) {r : V} (hrH : r ∉ H)
    (hrC : ∀ t, f t ≠ r) (h3 : G.Adj (f (s + 1)) r) (h4 : G.Adj r (f (s + j + 1))) : False := by
  obtain ⟨z, hz, hsz⟩ := hs
  obtain ⟨z', hz', hsz'⟩ := hsj
  obtain ⟨X, hX⟩ := hC.conn z hz z' hz'
  exact R22 hD (hX.offL hC) hrC (fun h => hrH (hX.2.2.1 r h)) (b := s) (j := j) hj (by omega)
    (by intro w hw; rw [hX.2.2.2.1] at hw; cases hw; exact hsz)
    (by intro w hw; rw [hX.2.2.2.2] at hw; cases hw; exact hsz'.symm) h3 h4

lemma att_shift (hD : Cy G c f) {s t : ℕ} (h : s = t + c) (ht : Att G f H t) : Att G f H s := by
  obtain ⟨z, hz, h⟩ := ht; exact ⟨z, hz, by rw [hD.shift (by omega : s = t + c)]; exact h⟩

lemma split_Ioc (P : ℕ → Prop) [DecidablePred P] {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    ((Finset.Ioc a d).filter P).card =
      ((Finset.Ioc a b).filter P).card + ((Finset.Ioc b d).filter P).card := by
  simp only [Finset.card_filter]
  exact (Finset.sum_Ioc_consecutive _ hab hbd).symm

lemma Cy.exists_window (hD : Cy G c f) (b t : ℕ) : ∃ t', b < t' ∧ t' ≤ b + c ∧ f t' = f t := by
  have hc : 0 < c := by have := hD.three; omega
  set m := t + c * (b + 1) - (b + 1)
  have hm : b + 1 ≤ t + c * (b + 1) := by nlinarith
  refine ⟨b + 1 + m % c, by omega, by have := Nat.mod_lt m hc; omega, ?_⟩
  have e1 : f (b + 1 + m % c + c * (m / c)) = f (b + 1 + m % c) := hD.per' _ _
  have e2 : b + 1 + m % c + c * (m / c) = t + c * (b + 1) := by
    have := Nat.mod_add_div m c; omega
  rw [← e1, e2, hD.per']

lemma Cy.mem_cset (hD : Cy G c f) (t : ℕ) : f t ∈ (Finset.range c).image f := by
  obtain ⟨t', h1, h2, h3⟩ := hD.exists_window 0 t
  rw [Finset.mem_image]
  refine ⟨t' % c, Finset.mem_range.mpr (Nat.mod_lt _ (by have := hD.three; omega)), ?_⟩
  rw [← hD.mod, h3]

lemma card_on_cycle [DecidableRel G.Adj] (hD : Cy G c f) (b : ℕ) (x : V) :
    ((Finset.Ioc b (b + c)).filter (fun t => G.Adj x (f t))).card =
      ((G.neighborFinset x).filter (· ∈ (Finset.range c).image f)).card := by
  have hinj : Set.InjOn f ((Finset.Ioc b (b + c)).filter (fun t => G.Adj x (f t))) := by
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hi hj
    by_contra hne
    exact hD.ne_of_window (b := b + 1) (by omega) (by omega) (by omega) (by omega) hne hij
  rw [← Finset.card_image_of_injOn hinj]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc, mem_neighborFinset]
  constructor
  · rintro ⟨t, ⟨-, h⟩, rfl⟩; exact ⟨h, Finset.mem_image.mp (hD.mem_cset t)⟩
  · rintro ⟨h, hy⟩
    obtain ⟨t, -, rfl⟩ := hy
    obtain ⟨t', h1, h2, h3⟩ := hD.exists_window b t
    exact ⟨t', ⟨⟨h1, h2⟩, by rw [h3]; exact h⟩, h3⟩

lemma card_cset (hD : Cy G c f) : ((Finset.range c).image f).card = c := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact hD.inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij

lemma VL.length_le {P : List V} (h : VL G H P) : P.length ≤ H.card := by
  rw [← List.toFinset_card_of_nodup h.1]
  exact Finset.card_le_card (fun z hz => h.2.2 z (List.mem_toFinset.mp hz))

lemma exists_headmax {x : V} (hx : x ∈ H) :
    ∃ v Q, VL G H (v :: Q) ∧ ∀ u ∈ H, G.Adj v u → u ∈ v :: Q := by
  suffices ∀ k, ∀ v Q, VL G H (v :: Q) → H.card - (v :: Q).length ≤ k →
      ∃ v' Q', VL G H (v' :: Q') ∧ ∀ u ∈ H, G.Adj v' u → u ∈ v' :: Q' from
    this _ x [] ⟨List.nodup_singleton x, List.isChain_singleton x, by simpa using hx⟩ le_rfl
  intro k
  induction k with
  | zero =>
    intro v Q hP hk
    refine ⟨v, Q, hP, fun u hu huv => ?_⟩
    by_contra hn
    have : VL G H (u :: v :: Q) := ⟨List.nodup_cons.mpr ⟨hn, hP.1⟩,
      List.IsChain.cons_cons huv.symm hP.2.1, by
        intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact hu
        · exact hP.2.2 z hz⟩
    have := this.length_le; simp at this hk; omega
  | succ k ih =>
    intro v Q hP hk
    by_cases hmax : ∀ u ∈ H, G.Adj v u → u ∈ v :: Q
    · exact ⟨v, Q, hP, hmax⟩
    · push Not at hmax
      obtain ⟨u, hu, huv, hn⟩ := hmax
      exact ih u (v :: Q) ⟨List.nodup_cons.mpr ⟨hn, hP.1⟩, List.IsChain.cons_cons huv.symm hP.2.1, by
        intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact hu
        · exact hP.2.2 z hz⟩ (by simp at hk ⊢; omega)

lemma HP.three_le {x y : V} {X : List V} (h : HP G H x y X) (hxy : ¬ G.Adj x y) (hne : x ≠ y) :
    3 ≤ X.length := by
  obtain ⟨-, hch, -, h1, h2⟩ := h
  match X, hch, h1, h2 with
  | [a], _, h1, h2 => simp at h1 h2; exact absurd (h1.symm.trans h2) hne
  | [a, b], hch, h1, h2 =>
    simp at h1 h2; subst h1; subst h2
    exact absurd (List.isChain_cons_cons.mp hch).1 hxy
  | a :: b :: d :: l, _, _, _ => simp

lemma HP_of_VL {P : List V} (h : VL G H P) {x y : V} (hx : P.head? = some x)
    (hy : P.getLast? = some y) : HP G H x y P := ⟨h.1, h.2.1, h.2.2, hx, hy⟩

section count

variable [DecidableRel G.Adj]

def cn (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (x : V) (a b : ℕ) : Finset ℕ :=
  (Finset.Ioc a b).filter (fun t => G.Adj x (f t))

lemma cn_split (x : V) {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    (cn G f x a d).card = (cn G f x a b).card + (cn G f x b d).card :=
  split_Ioc (fun t => G.Adj x (f t)) hab hbd

def sh (q m i : ℕ) : ℕ := if i ≤ m then m - i else m + q - i

lemma sh_le {q m i : ℕ} (hm : m < q) (hi : i < q) : sh q m i ≤ q - 1 := by
  unfold sh; split_ifs <;> omega

lemma sh_eq_zero {q m i : ℕ} (hi : i < q) (h : sh q m i = 0) : i = m ∨ m < i ∧ False := by
  unfold sh at h; split_ifs at h with h1
  · left; omega
  · omega

lemma sh_inj {q m i j : ℕ} (hm : m < q) (hi : i < q) (hj : j < q) (h : sh q m i = sh q m j) :
    i = j := by
  unfold sh at h; split_ifs at h <;> omega

def bp (c : ℕ) (s : ℕ → ℕ) (m i : ℕ) : ℕ := if i ≤ m then s i + c else s i

lemma arc_bound (hD : Cy G c f) (hC : Comp G f H) {q m : ℕ} (hm : m < q) {s : ℕ → ℕ}
    (hs : ∀ i j, i < j → j ≤ q → s i < s j) (hq : s q = s 0 + c)
    (hatt : ∀ i < q, Att G f H (s i))
    (hph : ∀ i < q, ∀ j < q, i < j → PH G f (f (s i)) (f (s j)) (q - 1)) :
    (∑ i ∈ Finset.range q, (cn G f (f (s i + 1)) (s m) (s (m + 1))).card) + s m + 2 ≤
      s (m + 1) + q := by
  have hs0 : ∀ i, i ≤ q → s 0 ≤ s i := by
    intro i hi; rcases Nat.eq_zero_or_pos i with rfl | h
    · exact le_rfl
    · exact (hs 0 i h hi).le
  have hsq : ∀ i, i < q → s i < s 0 + c := by intro i hi; rw [← hq]; exact hs i q hi le_rfl
  have hmm : s m < s (m + 1) := hs m (m + 1) (by omega) (by omega)
  set img : ℕ → Finset ℕ := fun i => (cn G f (f (s i + 1)) (s m) (s (m + 1))).image
    (· + sh q m i) with himg
  have hcard : ∀ i, (img i).card = (cn G f (f (s i + 1)) (s m) (s (m + 1))).card := by
    intro i; exact Finset.card_image_of_injective _ (add_left_injective _)
  have hsub : ∀ i ∈ Finset.range q, img i ⊆ Finset.Ioc (s m + 1) (s (m + 1) + q - 1) := by
    intro i hi y hy
    rw [Finset.mem_range] at hi
    simp only [himg, Finset.mem_image, cn, Finset.mem_filter, Finset.mem_Ioc] at hy
    obtain ⟨t, ⟨⟨ht1, ht2⟩, hadj⟩, rfl⟩ := hy
    have hle := sh_le hm hi
    rw [Finset.mem_Ioc]
    refine ⟨?_, by omega⟩
    by_cases h0 : sh q m i = 0
    · rcases sh_eq_zero hi h0 with rfl | ⟨-, hf⟩
      · rw [h0, Nat.add_zero]
        rcases Nat.lt_or_ge (s i + 1) t with h | h
        · exact h
        · exfalso; have : t = s i + 1 := by omega
          subst this; exact G.irrefl hadj
      · exact hf.elim
    · omega
  have hdisj : ∀ i ∈ (Finset.range q : Set ℕ), ∀ j ∈ (Finset.range q : Set ℕ), i ≠ j →
      Disjoint (img i) (img j) := by
    have key : ∀ i j, i < q → j < q → sh q m i < sh q m j → ∀ t t', s m < t → t ≤ s (m + 1) →
        s m < t' → t' ≤ s (m + 1) → G.Adj (f (s i + 1)) (f t) → G.Adj (f (s j + 1)) (f t') →
        t + sh q m i = t' + sh q m j → False := by
      intro i j hi hj hlt t t' ht1 ht2 ht1' ht2' ha ha' heq
      have hlei := sh_le hm hi
      have hlej := sh_le hm hj
      set bi := bp c s m i with hbi
      set bj := bp c s m j with hbj
      have fbi : f bi = f (s i) := by
        simp only [hbi, bp]; split_ifs
        · exact hD.shift rfl
        · rfl
      have fbj : f bj = f (s j) := by
        simp only [hbj, bp]; split_ifs
        · exact hD.shift rfl
        · rfl
      have fbi1 : f (bi + 1) = f (s i + 1) := by
        simp only [hbi, bp]; split_ifs
        · exact hD.shift (by omega)
        · rfl
      have fbj1 : f (bj + 1) = f (s j + 1) := by
        simp only [hbj, bp]; split_ifs
        · exact hD.shift (by omega)
        · rfl
      have hord : bj < bi := by
        have hsij : ∀ a b, a < b → b < q → s a < s b := fun a b h hb => hs a b h (by omega)
        simp only [hbi, hbj, bp]
        unfold sh at hlt
        by_cases hi' : i ≤ m <;> by_cases hj' : j ≤ m <;>
          simp only [hi', hj', if_true, if_false] at hlt ⊢
        · have := hsij j i (by omega) hi; omega
        · have := hsq j hj; have := hs0 i (by omega); omega
        · omega
        · have := hsij j i (by omega) hi; omega
      have hbi_le : bi ≤ s m + c := by
        simp only [hbi, bp]; split_ifs with h
        · rcases Nat.lt_or_ge i m with h' | h'
          · have := hs i m h' (by omega); omega
          · have : i = m := by omega
            subst this; omega
        · have := hsq i hi; have := hs0 m (by omega); omega
      have ht_le : t ≤ bj := by
        simp only [hbj, bp]; split_ifs with h
        · have := hs0 j (by omega)
          have : s (m + 1) ≤ s q := by
            rcases Nat.lt_or_ge (m + 1) q with h' | h'
            · exact (hs _ _ h' le_rfl).le
            · rw [show m + 1 = q by omega]
          omega
        · have : s (m + 1) ≤ s j := by
            rcases Nat.lt_or_ge (m + 1) j with h' | h'
            · exact (hs _ _ h' (by omega)).le
            · rw [show m + 1 = j by omega]
          omega
      have hX : PH G f (f bj) (f bi) (q - 1) := by
        rw [fbi, fbj]
        rcases Nat.lt_or_ge i j with h | h
        · exact (hph i hi j hj h).symm
        · have hne : i ≠ j := fun h' => by subst h'; omega
          exact hph j hj i hi (by omega)
      obtain ⟨X, hXo, hXl, h1, h2⟩ := hX
      have := R3 hD hXo (b := bj) (j := bi - bj) (p := t' + c - bj) (q := t + c - bj)
        (by omega) (by omega) (by omega) (by omega) h1
        (by rw [show bj + (bi - bj) = bi by omega]; exact h2)
        (by rw [fbj1, show bj + (t' + c - bj) = t' + c by omega, hD.shift rfl]; exact ha')
        (by rw [show bj + (bi - bj) + 1 = bi + 1 by omega, fbi1,
              show bj + (t + c - bj) = t + c by omega, hD.shift rfl]; exact ha)
      omega
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [himg, Finset.mem_image, cn, Finset.mem_filter, Finset.mem_Ioc] at hy hy'
    obtain ⟨t, ⟨⟨ht1, ht2⟩, ha⟩, rfl⟩ := hy
    obtain ⟨t', ⟨⟨ht1', ht2'⟩, ha'⟩, heq⟩ := hy'
    rcases Nat.lt_trichotomy (sh q m i) (sh q m j) with h | h | h
    · exact key i j hi hj h t t' ht1 ht2 ht1' ht2' ha ha' heq.symm
    · exact hij (sh_inj hm hi hj h)
    · exact key j i hj hi h t' t ht1' ht2' ht1 ht2 ha' ha heq
  have hU := Finset.card_biUnion (s := Finset.range q) (t := img) hdisj
  have hU2 := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)
  rw [Nat.card_Ioc] at hU2
  simp only [hcard] at hU
  omega

lemma succ_count (hD : Cy G c f) (hC : Comp G f H) {q : ℕ} (hq1 : 1 ≤ q) {s : ℕ → ℕ}
    (hs : ∀ i j, i < j → j ≤ q → s i < s j) (hq : s q = s 0 + c)
    (hatt : ∀ i < q, Att G f H (s i))
    (hph : ∀ i < q, ∀ j < q, i < j → PH G f (f (s i)) (f (s j)) (q - 1)) :
    (∑ i ∈ Finset.range q, (cn G f (f (s i + 1)) (s 0) (s 0 + c)).card) + 2 * q ≤ c + q * q := by
  have hmono : ∀ m, m ≤ q → s 0 ≤ s m := by
    intro m hm; rcases Nat.eq_zero_or_pos m with rfl | h
    · exact le_rfl
    · exact (hs 0 m h hm).le
  have hsplit : ∀ x M, M ≤ q → (cn G f x (s 0) (s M)).card =
      ∑ m ∈ Finset.range M, (cn G f x (s m) (s (m + 1))).card := by
    intro x M
    induction M with
    | zero => intro _; simp [cn]
    | succ M ih =>
      intro hM
      rw [Finset.sum_range_succ, ← ih (by omega)]
      exact cn_split x (hmono M (by omega)) (hs M (M + 1) (by omega) hM).le
  have h1 : ∀ i, (cn G f (f (s i + 1)) (s 0) (s 0 + c)).card =
      ∑ m ∈ Finset.range q, (cn G f (f (s i + 1)) (s m) (s (m + 1))).card := by
    intro i; rw [← hq]; exact hsplit _ q le_rfl
  simp only [h1]
  rw [Finset.sum_comm]
  have harc : ∀ m ∈ Finset.range q,
      (∑ i ∈ Finset.range q, (cn G f (f (s i + 1)) (s m) (s (m + 1))).card) + s m + 2 ≤
        s (m + 1) + q := fun m hm =>
    arc_bound hD hC (Finset.mem_range.mp hm) hs hq hatt hph
  have hsum := Finset.sum_le_sum harc
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have htel : ∑ m ∈ Finset.range q, s (m + 1) = (∑ m ∈ Finset.range q, s m) + s q - s 0 := by
    have e1 := Finset.sum_range_succ' (fun m => s m) q
    have e2 := Finset.sum_range_succ (fun m => s m) q
    omega
  have h0 : s 0 ≤ (∑ m ∈ Finset.range q, s m) := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Finset.sum_range_succ']; omega
  rw [htel, hq] at hsum
  have : (∑ m ∈ Finset.range q, s m) + (s 0 + c) - s 0 = (∑ m ∈ Finset.range q, s m) + c := by
    omega
  rw [this] at hsum
  nlinarith

end count

section degsum

variable [DecidableRel G.Adj]

def Rest (c : ℕ) (f : ℕ → V) (H : Finset V) : Finset V :=
  Finset.univ.filter (fun y => y ∉ (Finset.range c).image f ∧ y ∉ H)

lemma offCs (hC : Comp G f H) : ∀ y ∈ H, y ∉ (Finset.range c).image f := by
  intro y hy hyC
  obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hyC
  exact hC.off y hy t ht

lemma deg_split (hC : Comp G f H) (x : V) : G.degree x =
    ((G.neighborFinset x).filter (· ∈ (Finset.range c).image f)).card +
      ((G.neighborFinset x).filter (· ∈ H)).card +
      ((G.neighborFinset x).filter (· ∈ Rest c f H)).card := by
  set Cs := (Finset.range c).image f with hCs
  rw [← card_neighborFinset_eq_degree,
    ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset x) (· ∈ Cs)]
  have : ((G.neighborFinset x).filter (fun a => ¬ a ∈ Cs)) =
      ((G.neighborFinset x).filter (· ∈ H)) ∪ ((G.neighborFinset x).filter (· ∈ Rest c f H)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_union, Rest, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; by_cases hy : y ∈ H
      · exact Or.inl ⟨h1, hy⟩
      · exact Or.inr ⟨h1, h2, hy⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
      · exact ⟨h1, offCs hC y h2⟩
      · exact ⟨h1, h2⟩
  rw [this, Finset.card_union_of_disjoint, Nat.add_assoc]
  rw [Finset.disjoint_left]
  intro y h1 h2
  simp only [Finset.mem_filter, Rest, Finset.mem_univ, true_and] at h1 h2
  exact h2.2.2 h1.2

lemma n_split (hD : Cy G c f) (hC : Comp G f H) :
    Fintype.card V = c + H.card + (Rest c f H).card := by
  set Cs := (Finset.range c).image f with hCs
  have hcs : Cs.card = c := card_cset hD
  have : (Finset.univ : Finset V) = Cs ∪ H ∪ Rest c f H := by
    ext y; simp only [Finset.mem_univ, Finset.mem_union, Rest, Finset.mem_filter, true_iff]
    tauto
  have hu : Fintype.card V = (Cs ∪ H ∪ Rest c f H).card := by rw [← this, Finset.card_univ]
  rw [hu, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, hcs]
  · rw [Finset.disjoint_left]; intro y h1 h2; exact offCs hC y h2 h1
  · rw [Finset.disjoint_left]; intro y h1 h2
    simp only [Rest, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rcases Finset.mem_union.mp h1 with h | h
    · exact h2.1 h
    · exact h2.2 h

lemma succ_deg (hD : Cy G c f) (hC : Comp G f H) {q : ℕ} (hq1 : 1 ≤ q) {s : ℕ → ℕ}
    (hs : ∀ i j, i < j → j ≤ q → s i < s j) (hq : s q = s 0 + c)
    (hatt : ∀ i < q, Att G f H (s i))
    (hph : ∀ i < q, ∀ j < q, i < j → PH G f (f (s i)) (f (s j)) (q - 1)) :
    (∑ i ∈ Finset.range q, G.degree (f (s i + 1))) + 2 * q + H.card ≤
      Fintype.card V + q * q := by
  have hSC := succ_count hD hC hq1 hs hq hatt hph
  have hsq : ∀ i, i < q → s i < s 0 + c := by intro i hi; rw [← hq]; exact hs i q hi le_rfl
  have hs0 : ∀ i, i ≤ q → s 0 ≤ s i := by
    intro i hi; rcases Nat.eq_zero_or_pos i with rfl | h
    · exact le_rfl
    · exact (hs 0 i h hi).le
  have hCpart : ∀ i, ((G.neighborFinset (f (s i + 1))).filter
      (· ∈ (Finset.range c).image f)).card = (cn G f (f (s i + 1)) (s 0) (s 0 + c)).card := by
    intro i; rw [← card_on_cycle hD (s 0)]; rfl
  have sH : ∀ i < q, ((G.neighborFinset (f (s i + 1))).filter (· ∈ H)).card = 0 := by
    intro i hi
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyH
    exact G1 hD hC (hatt i hi) y hyH ((mem_neighborFinset _ _ _).mp hy)
  have hdisj : ∀ i ∈ (Finset.range q : Set ℕ), ∀ j ∈ (Finset.range q : Set ℕ), i ≠ j →
      Disjoint ((G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H))
        ((G.neighborFinset (f (s j + 1))).filter (· ∈ Rest c f H)) := by
    have key : ∀ i j, i < j → j < q → Disjoint
        ((G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H))
        ((G.neighborFinset (f (s j + 1))).filter (· ∈ Rest c f H)) := by
      intro i j hij hj
      have hlt := hs i j hij (by omega)
      have hjc := hsq j hj
      have hi0 := hs0 i (by omega)
      rw [Finset.disjoint_left]
      intro y h1 h2
      simp only [Finset.mem_filter, mem_neighborFinset, Rest, Finset.mem_univ, true_and] at h1 h2
      have hatj : Att G f H (s i + (s j - s i)) := by
        rw [show s i + (s j - s i) = s j by omega]; exact hatt j hj
      refine G3 hD hC (hatt i (by omega)) hatj (by omega) (by omega) h1.2.2
        (fun t ht => h1.2.1 (ht ▸ hD.mem_cset t)) h1.1 ?_
      rw [show s i + (s j - s i) + 1 = s j + 1 by omega]; exact h2.1.symm
    intro i hi j hj hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j h (by simpa using hj)
    · exact (key j i h (by simpa using hi)).symm
  have hR := Finset.card_biUnion (s := Finset.range q)
    (t := fun i => (G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H)) hdisj
  have hR2 : ((Finset.range q).biUnion
      (fun i => (G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H))).card ≤
      (Rest c f H).card := by
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_biUnion, Finset.mem_filter] at hy
    obtain ⟨_, _, _, h⟩ := hy; exact h
  have hdeg : ∀ i ∈ Finset.range q, G.degree (f (s i + 1)) =
      (cn G f (f (s i + 1)) (s 0) (s 0 + c)).card +
        ((G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H)).card := by
    intro i hi
    rw [deg_split hC, hCpart, sH i (Finset.mem_range.mp hi), Nat.add_zero]
  rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib]
  have hn := n_split hD hC
  omega

lemma vert_deg (hD : Cy G c f) (hC : Comp G f H) {v : V} (hv : v ∈ H) {q : ℕ} {s : ℕ → ℕ}
    (hN : ∀ t, G.Adj v (f t) → ∃ i < q, f t = f (s i)) :
    G.degree v + 1 ≤ H.card + q := by
  have hvR : ((G.neighborFinset v).filter (· ∈ Rest c f H)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyR
    simp only [Rest, Finset.mem_filter, Finset.mem_univ, true_and] at hyR
    rcases hC.cl v hv y ((mem_neighborFinset _ _ _).mp hy) with h | ⟨t, rfl⟩
    · exact hyR.2 h
    · exact hyR.1 (hD.mem_cset t)
  have hvH : ((G.neighborFinset v).filter (· ∈ H)).card + 1 ≤ H.card := by
    have : (G.neighborFinset v).filter (· ∈ H) ⊆ H.erase v := by
      intro y hy
      simp only [Finset.mem_filter, mem_neighborFinset] at hy
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hy.1).symm, hy.2⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem hv] at this
    have : 1 ≤ H.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have hvC : ((G.neighborFinset v).filter (· ∈ (Finset.range c).image f)).card ≤ q := by
    have : (G.neighborFinset v).filter (· ∈ (Finset.range c).image f) ⊆
        (Finset.range q).image (fun i => f (s i)) := by
      intro y hy
      simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_image, Finset.mem_range] at hy
      obtain ⟨hadj, t, -, rfl⟩ := hy
      obtain ⟨i, hi, he⟩ := hN t hadj
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, he.symm⟩
    exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
  rw [deg_split hC, hvR]
  omega

end degsum

section link

variable [DecidableRel G.Adj]

structure Link (G : SimpleGraph V) (H : Finset V) (Q : List V) (R : ℕ → List V) (u : ℕ → V) :
    Prop where
  vl : VL G H Q
  r : ∀ i < Q.length, VL G H (R i) ∧ (R i).head? = Q[i]? ∧ (R i).getLast? = some (u i) ∧
    ∀ x ∈ R i, x ∈ Q → Q[i]? = some x
  disj : ∀ i < Q.length, ∀ j < Q.length, i ≠ j → ∀ x ∈ R i, x ∉ R j

lemma decomp (Q : List V) {a b : ℕ} (hab : a < b) (hb : b < Q.length) :
    ∃ Q1 M Q2, Q = Q1 ++ Q[a] :: (M ++ Q[b] :: Q2) ∧ M.length = b - a - 1 := by
  refine ⟨Q.take a, (Q.drop (a + 1)).take (b - a - 1), Q.drop (b + 1), ?_, ?_⟩
  · have e1 : Q.drop a = Q[a] :: Q.drop (a + 1) := List.drop_eq_getElem_cons (by omega)
    have e2 : (Q.drop (a + 1)).drop (b - a - 1) = Q[b] :: Q.drop (b + 1) := by
      rw [List.drop_drop, show a + 1 + (b - a - 1) = b by omega]
      exact List.drop_eq_getElem_cons hb
    calc Q = Q.take a ++ Q.drop a := (List.take_append_drop a Q).symm
      _ = Q.take a ++ Q[a] :: ((Q.drop (a + 1)).take (b - a - 1) ++
          (Q.drop (a + 1)).drop (b - a - 1)) := by rw [e1, List.take_append_drop]
      _ = _ := by rw [e2]
  · simp only [List.length_take, List.length_drop]; omega

lemma getLast?_cons_of {a x : V} {M : List V} (h : M.getLast? = some x) :
    (a :: M).getLast? = some x := by
  cases M with
  | nil => simp at h
  | cons m M' => rw [List.getLast?_cons_cons]; exact h

lemma ph_link (hC : Comp G f H) {Q : List V} {R : ℕ → List V} {u : ℕ → V}
    (hL : Link G H Q R u) {a b : ℕ} (hab : a < b) (hb : b < Q.length) {x y : V}
    (hx : G.Adj (u a) x) (hy : G.Adj (u b) y) : PH G f x y (b - a + 1) := by
  obtain ⟨Q1, M, Q2, hQ, hM⟩ := decomp Q hab hb
  obtain ⟨qa, hqa⟩ : ∃ qa, qa = Q[a] := ⟨_, rfl⟩
  obtain ⟨qb, hqb⟩ : ∃ qb, qb = Q[b] := ⟨_, rfl⟩
  rw [← hqa, ← hqb] at hQ
  have gqa : Q[a]? = some qa := by rw [hqa]; exact List.getElem?_eq_getElem _
  have gqb : Q[b]? = some qb := by rw [hqb]; exact List.getElem?_eq_getElem _
  obtain ⟨hRa, hRah, hRal, hRaQ⟩ := hL.r a (by omega)
  obtain ⟨hRb, hRbh, hRbl, hRbQ⟩ := hL.r b hb
  rw [gqa] at hRah hRaQ
  rw [gqb] at hRbh hRbQ
  have hdis := hL.disj a (by omega) b hb (by omega)
  obtain ⟨hQn, hQc, hQH⟩ := hL.vl
  rw [hQ] at hQn hQc hQH
  have hinf : (qa :: (M ++ [qb])) <:+: Q1 ++ qa :: (M ++ qb :: Q2) :=
    ⟨Q1, Q2, by simp⟩
  have hch : (qa :: (M ++ [qb])).IsChain G.Adj := chain_sub hQc hinf
  have hnd : (qa :: (M ++ [qb])).Nodup := hQn.sublist hinf.sublist
  have hMQ : ∀ z ∈ M, z ∈ Q := by
    intro z hz; rw [hQ]; simp [hz]
  have hMH : ∀ z ∈ M, z ∈ H := fun z hz => hQH z (by simp [hz])
  have hqaM : qa ∉ M := by
    intro h; exact (List.nodup_cons.mp hnd).1 (List.mem_append_left _ h)
  have hqbM : qb ∉ M := by
    intro h
    have := (List.nodup_cons.mp hnd).2
    rw [List.nodup_append] at this
    exact this.2.2 qb h qb (by simp) rfl
  have hMnd : M.Nodup := ((List.nodup_cons.mp hnd).2).sublist (List.sublist_append_left _ _)
  have hRane : R a ≠ [] := by intro h; rw [h] at hRah; simp at hRah
  refine ⟨(R a).reverse ++ (M ++ R b), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hRane]
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hRa.1, ⟨hMnd, hRb.1, ?_⟩, ?_⟩
    · intro z hz w hw hzw; subst hzw
      have := hRbQ z hw (hMQ z hz)
      exact hqbM (by cases this; exact hz)
    · intro z hz w hw hzw; subst hzw
      rw [List.mem_reverse] at hz
      rcases List.mem_append.mp hw with hw | hw
      · have := hRaQ z hz (hMQ z hw); cases this; exact hqaM hw
      · exact hdis z hz hw
  · rw [List.isChain_append, List.isChain_append]
    refine ⟨List.isChain_reverse.mpr (hRa.2.1.imp (fun _ _ h => h.symm)), ⟨?_, hRb.2.1, ?_⟩, ?_⟩
    · exact chain_sub hch ⟨[qa], [qb], by simp⟩
    · intro z hz w hw
      rw [hRbh] at hw; cases hw
      have h2 : ((qa :: M) ++ [qb]).IsChain G.Adj := by simpa using hch
      rw [List.isChain_append] at h2
      exact h2.2.2 z (getLast?_cons_of hz) qb (by simp)
    · intro z hz w hw
      rw [List.getLast?_reverse, hRah] at hz; cases hz
      have h1 := (List.isChain_cons.mp hch).1
      apply h1
      cases M with
      | nil => simp at hw ⊢; rw [hRbh] at hw; simpa using hw
      | cons m M' => simpa using hw
  · intro z hz t ht
    rcases List.mem_append.mp hz with hz | hz
    · exact hC.off z (hRa.2.2 z (List.mem_reverse.mp hz)) t ht
    · rcases List.mem_append.mp hz with hz | hz
      · exact hC.off z (hMH z hz) t ht
      · exact hC.off z (hRb.2.2 z hz) t ht
  · have h1 : 1 ≤ (R a).length := List.length_pos_iff.mpr hRane
    have h2 : 1 ≤ (R b).length := List.length_pos_iff.mpr (by intro h; rw [h] at hRbh; simp at hRbh)
    simp only [List.length_append, List.length_reverse]; omega
  · intro z hz
    have : ((R a).reverse ++ (M ++ R b)).head? = some (u a) := by
      rw [List.head?_append, List.head?_reverse, hRal]; rfl
    rw [this] at hz; cases hz; exact hx.symm
  · intro z hz
    have : ((R a).reverse ++ (M ++ R b)).getLast? = some (u b) := by
      rw [List.getLast?_append, List.getLast?_append, hRbl]; rfl
    rw [this] at hz; cases hz; exact hy

def Sx (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (u : ℕ → V) (p t : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun i => G.Adj (u i) (f t))

lemma gap (hD : Cy G c f) (hC : Comp G f H) {Q : List V} {R : ℕ → List V} {u : ℕ → V}
    (hL : Link G H Q R u) {x y : ℕ} (hxy : x < y) (hyc : y ≤ x + c)
    (hA : (Sx G f u Q.length x).Nonempty) (hB : (Sx G f u Q.length y).Nonempty) :
    (Sx G f u Q.length x).card + (Sx G f u Q.length y).card + 2 ≤ 2 * (y - x) := by
  set A := Sx G f u Q.length x with hAdef
  set B := Sx G f u Q.length y with hBdef
  have memA : ∀ i ∈ A, i < Q.length ∧ G.Adj (u i) (f x) := by
    intro i hi; simpa [hAdef, Sx] using hi
  have memB : ∀ i ∈ B, i < Q.length ∧ G.Adj (u i) (f y) := by
    intro i hi; simpa [hBdef, Sx] using hi
  have useR : ∀ K, PH G f (f x) (f y) K → K + 1 ≤ y - x := by
    intro K ⟨X, hX, hK, h1, h2⟩
    have := R1 hD hX (b := x) (j := y - x) (by omega) (by omega) h1
      (by rw [show x + (y - x) = y by omega]; exact h2)
    omega
  have pair : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → (a < b → b - a + 2 ≤ y - x) ∧ (b < a → a - b + 2 ≤ y - x) := by
    intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := memA a ha
    obtain ⟨hb1, hb2⟩ := memB b hb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := useR _ (ph_link hC hL h hb1 ha2 hb2); omega
    · have := useR _ (ph_link hC hL h ha1 hb2 ha2).symm; omega
  set a1 := A.min' hA
  set a2 := A.max' hA
  set b1 := B.min' hB
  set b2 := B.max' hB
  have ha1 : a1 ∈ A := A.min'_mem hA
  have ha2 : a2 ∈ A := A.max'_mem hA
  have hb1 : b1 ∈ B := B.min'_mem hB
  have hb2 : b2 ∈ B := B.max'_mem hB
  have hcA : A.card ≤ a2 + 1 - a1 := by
    have : A ⊆ Finset.Icc a1 a2 := fun i hi =>
      Finset.mem_Icc.mpr ⟨A.min'_le i hi, A.le_max' i hi⟩
    have := Finset.card_le_card this; rwa [Nat.card_Icc] at this
  have hcB : B.card ≤ b2 + 1 - b1 := by
    have : B ⊆ Finset.Icc b1 b2 := fun i hi =>
      Finset.mem_Icc.mpr ⟨B.min'_le i hi, B.le_max' i hi⟩
    have := Finset.card_le_card this; rwa [Nat.card_Icc] at this
  have o1 : a1 ≤ a2 := A.min'_le a2 ha2
  have o2 : b1 ≤ b2 := B.min'_le b2 hb2
  by_cases e1 : a1 = b2
  · by_cases e2 : a2 = b1
    · -- all four coincide: single indices
      have hA1 : A.card ≤ 1 := by omega
      have hB1 : B.card ≤ 1 := by omega
      obtain ⟨hi1, hi2⟩ := memA a1 ha1
      obtain ⟨-, hi3⟩ := memB b2 hb2
      rw [← e1] at hi3
      have : 2 ≤ y - x := by
        have := useR 1 ⟨[u a1], ⟨by simp, by simp, by simp, fun z hz t ht => ?_⟩, by simp,
          by intro z hz; simp at hz; subst hz; exact hi2.symm,
          by intro z hz; simp at hz; subst hz; exact hi3⟩
        · omega
        · simp at hz; subst hz
          obtain ⟨hR, hRh, hRl, -⟩ := hL.r a1 hi1
          exact hC.off _ (hR.2.2 _ (List.mem_of_getLast? hRl)) t ht
      omega
    · have := pair a2 ha2 b1 hb1 e2; omega
  · by_cases e2 : a2 = b1
    · have := pair a1 ha1 b2 hb2 e1; omega
    · have := pair a1 ha1 b2 hb2 e1; have := pair a2 ha2 b1 hb1 e2; omega

def Wp (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (f : ℕ → V) (u : ℕ → V) (p : ℕ) :
    Finset ℕ :=
  (Finset.Ioc 0 c).filter (fun t => (Sx G f u p t).Nonempty)

lemma Sx_per (hD : Cy G c f) (u : ℕ → V) (p t : ℕ) : Sx G f u p (t + c) = Sx G f u p t := by
  simp only [Sx, hD.per]

lemma e_eq (u : ℕ → V) (p : ℕ) :
    (∑ i ∈ Finset.range p, (cn G f (u i) 0 c).card) = ∑ t ∈ Wp G c f u p, (Sx G f u p t).card := by
  have : (∑ i ∈ Finset.range p, (cn G f (u i) 0 c).card) =
      ∑ t ∈ Finset.Ioc 0 c, (Sx G f u p t).card := by
    simp only [cn, Finset.card_filter, Sx]
    exact Finset.sum_comm
  rw [this, Wp, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  split_ifs with h
  · rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; rfl

lemma L20 (hD : Cy G c f) (hC : Comp G f H) {Q : List V} {R : ℕ → List V} {u : ℕ → V}
    (hL : Link G H Q R u) (h2 : 2 ≤ (Wp G c f u Q.length).card) :
    (∑ i ∈ Finset.range Q.length, (cn G f (u i) 0 c).card) + (Wp G c f u Q.length).card ≤ c := by
  set p := Q.length with hp
  set W := Wp G c f u p with hW
  set d : ℕ → ℕ := fun t => (Sx G f u p t).card with hd
  have s1 := e_eq (G := G) (f := f) (c := c) u p
  obtain ⟨N, hN⟩ : ∃ N, W.card = N := ⟨_, rfl⟩
  have hN0 : 0 < N := by omega
  set τ := W.orderEmbOfFin hN with hτ
  set g : ℕ → ℕ := fun j => if h : j < N then τ ⟨j, h⟩ else τ ⟨0, hN0⟩ + c with hg
  have gW : ∀ j (h : j < N), g j ∈ W := by
    intro j h; simp only [hg, dif_pos h]; exact W.orderEmbOfFin_mem hN _
  have Wmem : ∀ t ∈ W, 0 < t ∧ t ≤ c ∧ (Sx G f u p t).Nonempty := by
    intro t ht; simp only [hW, Wp, Finset.mem_filter, Finset.mem_Ioc] at ht; exact ⟨ht.1.1, ht.1.2, ht.2⟩
  have gmono : ∀ i j, i < j → j < N → g i < g j := by
    intro i j hij hj
    simp only [hg, dif_pos hj, dif_pos (show i < N by omega)]
    exact τ.lt_iff_lt.mpr (by simp [Fin.lt_def]; omega)
  have gN : g N = g 0 + c := by simp [hg, dif_pos hN0]
  have s2 : ∑ t ∈ W, d t = ∑ j ∈ Finset.range N, d (g j) := by
    have himg : (Finset.range N).image g = W := by
      ext t; simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact gW j hj
      · intro ht
        have : t ∈ Set.range τ := by rw [hτ, Finset.range_orderEmbOfFin]; exact ht
        obtain ⟨⟨j, hj⟩, rfl⟩ := this
        exact ⟨j, hj, by simp [hg, dif_pos hj]⟩
    rw [← himg, Finset.sum_image]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd hij (gmono i j h hj).ne
    · exact h
    · exact absurd hij (gmono j i h hi).ne'
  have hgap : ∀ j < N, d (g j) + d (g (j + 1)) + 2 + 2 * g j ≤ 2 * g (j + 1) := by
    intro j hj
    obtain ⟨hx0, hxc, hxS⟩ := Wmem _ (gW j hj)
    rcases Nat.lt_or_ge (j + 1) N with h | h
    · obtain ⟨hy0, hyc, hyS⟩ := Wmem _ (gW (j + 1) h)
      have hlt := gmono j (j + 1) (by omega) h
      have := gap hD hC hL hlt (by omega) hxS hyS
      rw [← hp] at this
      simp only [hd]; omega
    · have hjN : j + 1 = N := by omega
      rw [hjN, gN]
      obtain ⟨h00, h0c, h0S⟩ := Wmem _ (gW 0 hN0)
      have hlt : g 0 < g j := gmono 0 j (by omega) hj
      have hS : (Sx G f u p (g 0 + c)).Nonempty := by rw [Sx_per hD]; exact h0S
      have := gap hD hC hL (x := g j) (y := g 0 + c) (by omega) (by omega) hxS hS
      rw [← hp] at this
      have e : d (g 0 + c) = d (g 0) := by simp only [hd]; rw [Sx_per hD]
      simp only [hd] at this e ⊢; omega
  have hsum := Finset.sum_le_sum (fun j (hj : j ∈ Finset.range N) => hgap j (Finset.mem_range.mp hj))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.mul_sum] at hsum
  have t1 := Finset.sum_range_succ' (fun j => g j) N
  have t2 := Finset.sum_range_succ (fun j => g j) N
  have t3 := Finset.sum_range_succ' (fun j => d (g j)) N
  have t4 := Finset.sum_range_succ (fun j => d (g j)) N
  have e : d (g N) = d (g 0) := by rw [gN]; simp only [hd]; rw [Sx_per hD]
  rw [s1, s2, ← hN]
  rw [hN]
  omega

end link

lemma ar1 (k p δ m e w c n : ℕ) (hk : 1 ≤ k) (hp : k ≤ p)
    (he : p * δ ≤ e + p * m) (hw : e ≤ p * w) (hc : e + w ≤ c) (hn : c + p ≤ n)
    (hkn : n + k * (k - 1) ≤ (k + 1) * δ)
    (hm : (p + k ≤ δ + 1 ∧ m + 1 ≤ p) ∨ (δ + 1 ≤ p + k ∧ m + k ≤ δ)) : False := by
  have hp0 : 0 < p := by omega
  have h1 : (p + 1) * e ≤ p * c := by nlinarith
  have hmd : m < δ := by rcases hm with ⟨h0, h⟩ | ⟨h0, h⟩ <;> omega
  have h2 : (p + 1) * (δ - m) ≤ c := by
    have : p * ((p + 1) * (δ - m)) ≤ p * c := by
      have : p * (δ - m) ≤ e := by
        have : p * (δ - m) + p * m = p * δ := by rw [← Nat.mul_add, Nat.sub_add_cancel hmd.le]
        omega
      nlinarith
    exact Nat.le_of_mul_le_mul_left this hp0
  have hk1 : k * (k - 1) + k = k * k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; simp; ring
  zify [hmd.le, hk] at h2 hn hkn hp hm
  rcases hm with ⟨small, price⟩ | ⟨large, price⟩
  · nlinarith [mul_nonneg (show (0:ℤ) ≤ p-k by linarith)
        (show (0:ℤ) ≤ δ+1-p-k by linarith),
      mul_nonneg (show (0:ℤ) ≤ p+1 by positivity) (show (0:ℤ) ≤ p-1-m by linarith)]
  · nlinarith [mul_nonneg (show (0:ℤ) ≤ p+1 by positivity) (show (0:ℤ) ≤ δ-k-m by linarith),
      mul_nonneg (show (0:ℤ) ≤ k+1 by positivity) (show (0:ℤ) ≤ p+k-δ-1 by linarith)]

section resid

variable [DecidableRel G.Adj]

lemma rest_zero (hD : Cy G c f) (hC : Comp G f H) {x : V} (hx : x ∈ H) :
    ((G.neighborFinset x).filter (· ∈ Rest c f H)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y hy hyR
  simp only [Rest, Finset.mem_filter, Finset.mem_univ, true_and] at hyR
  rcases hC.cl x hx y ((mem_neighborFinset _ _ _).mp hy) with h | ⟨t, rfl⟩
  · exact hyR.2 h
  · exact hyR.1 (hD.mem_cset t)

lemma degH_eq (x : V) : ((G.neighborFinset x).filter (· ∈ H)).card = (H.filter (G.Adj x)).card := by
  congr 1; ext y; simp [mem_neighborFinset, and_comm]

lemma deg_H (hD : Cy G c f) (hC : Comp G f H) {x : V} (hx : x ∈ H) :
    G.degree x = (cn G f x 0 c).card + (H.filter (G.Adj x)).card := by
  rw [deg_split hC, rest_zero hD hC hx, degH_eq (H := H) x, Nat.add_zero]
  congr 1
  rw [← card_on_cycle hD 0, Nat.zero_add]; rfl

lemma resid_contra (hD : Cy G c f) (hC : Comp G f H) {δ k : ℕ} (hδ : ∀ x, δ ≤ G.degree x)
    (hk : 2 ≤ k) (hkn : Fintype.card V + k * (k - 1) ≤ (k + 1) * δ)
    {Q : List V} {R : ℕ → List V} {u : ℕ → V} (hL : Link G H Q R u) (hpk : k ≤ Q.length)
    {m : ℕ} (hsum : ∑ i ∈ Finset.range Q.length, (H.filter (G.Adj (u i))).card ≤ Q.length * m)
    (hm : (Q.length + k ≤ δ + 1 ∧ m + 1 ≤ Q.length) ∨ (δ + 1 ≤ Q.length + k ∧ m + k ≤ δ)) :
    False := by
  set p := Q.length with hp
  have uH : ∀ i < p, u i ∈ H := by
    intro i hi
    obtain ⟨hR, -, hRl, -⟩ := hL.r i hi
    exact hR.2.2 _ (List.mem_of_getLast? hRl)
  set e := ∑ i ∈ Finset.range p, (cn G f (u i) 0 c).card with he_def
  have he : p * δ ≤ e + p * m := by
    have : ∑ i ∈ Finset.range p, δ ≤ ∑ i ∈ Finset.range p,
        ((cn G f (u i) 0 c).card + (H.filter (G.Adj (u i))).card) :=
      Finset.sum_le_sum (fun i hi => by
        rw [← deg_H hD hC (uH i (Finset.mem_range.mp hi))]; exact hδ _)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega
  set W := Wp G c f u p with hW
  have hw : e ≤ p * W.card := by
    rw [he_def, e_eq, hW]
    calc ∑ t ∈ Wp G c f u p, (Sx G f u p t).card ≤ ∑ t ∈ Wp G c f u p, p :=
          Finset.sum_le_sum (fun t _ => by
            calc (Sx G f u p t).card ≤ (Finset.range p).card := Finset.card_filter_le _ _
              _ = p := Finset.card_range p)
      _ = p * (Wp G c f u p).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hp0 : 0 < p := by omega
  have hc : e + W.card ≤ c := by
    by_cases h2 : 2 ≤ W.card
    · exact L20 hD hC hL h2
    · exfalso
      have : p * δ ≤ p * (1 + m) := by
        have : e ≤ p := by have : p * W.card ≤ p * 1 := Nat.mul_le_mul_left _ (by omega); omega
        rw [Nat.mul_add]; omega
      have := Nat.le_of_mul_le_mul_left this hp0
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hn : c + p ≤ Fintype.card V := by
    have := n_split hD hC
    have := hL.vl.length_le
    omega
  exact ar1 k p δ m e W.card c (Fintype.card V) (by omega) hpk he hw hc hn hkn hm

end resid

section linked

variable [DecidableRel G.Adj]

def KSep (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.card + 1 ≤ k → ∀ X : Finset V, (∀ a ∈ X, a ∉ S) →
    (∀ a ∈ X, ∀ b, G.Adj a b → b ∉ S → b ∈ X) → X.Nonempty → ∀ y, y ∉ S → y ∉ X → False

lemma mem_cset_iff (hD : Cy G c f) (y : V) : y ∈ (Finset.range c).image f ↔ ∃ t, f t = y := by
  constructor
  · intro h; obtain ⟨t, -, ht⟩ := Finset.mem_image.mp h; exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩; exact hD.mem_cset t

lemma k_le_c (hD : Cy G c f) (hC : Comp G f H) {k : ℕ} (hK : KSep G k) (hH : H.Nonempty) :
    k ≤ c := by
  set A := ((Finset.range c).image f).filter (fun y => ∃ z ∈ H, G.Adj y z) with hA
  by_contra hlt
  push Not at hlt
  have hAc : A.card ≤ c := (Finset.card_filter_le _ _).trans (card_cset hD).le
  have hclos : ∀ a ∈ H, ∀ b, G.Adj a b → b ∉ A → b ∈ H := by
    intro a ha b hab hbA
    rcases hC.cl a ha b hab with h | ⟨t, rfl⟩
    · exact h
    · exact absurd (Finset.mem_filter.mpr ⟨hD.mem_cset t, a, ha, hab.symm⟩) hbA
  have hHA : ∀ a ∈ H, a ∉ A := by
    intro a ha haA
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp (Finset.mem_filter.mp haA).1
    exact hC.off a ha t ht
  by_cases hne : A.Nonempty
  · obtain ⟨y, hy⟩ := hne
    obtain ⟨hyC, z, hz, hyz⟩ := Finset.mem_filter.mp hy
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hyC
    refine hK A (by omega) H hHA hclos hH (f (t + 1)) ?_ ?_
    · intro h
      obtain ⟨-, z', hz', h'⟩ := Finset.mem_filter.mp h
      exact G1 hD hC ⟨z, hz, hyz⟩ z' hz' h'
    · intro h; exact hC.off _ h (t + 1) rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine hK A (by rw [hne]; simp; omega) H hHA hclos hH (f 0) ?_ ?_
    · rw [hne]; simp
    · intro h; exact hC.off _ h 0 rfl

lemma chain_in_H (hC : Comp G f H) : ∀ l : List V, l.IsChain G.Adj → (∀ x ∈ l.head?, x ∈ H) →
    (∀ x ∈ l, ∀ t, f t ≠ x) → ∀ x ∈ l, x ∈ H
  | [], _, _, _ => by simp
  | [a], _, h1, _ => by simpa using h1
  | a :: b :: l, hch, h1, hoff => by
    have ha : a ∈ H := h1 a rfl
    rw [List.isChain_cons_cons] at hch
    have hb : b ∈ H := by
      rcases hC.cl a ha b hch.1 with h | ⟨t, ht⟩
      · exact h
      · exact absurd ht (hoff b (by simp) t)
    have := chain_in_H hC (b :: l) hch.2 (by simpa using hb)
      (fun x hx => hoff x (List.mem_cons_of_mem a hx))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact this x hx

lemma sep_ge (hD : Cy G c f) (hC : Comp G f H) {k : ℕ} (hK : KSep G k) {D : Finset V}
    (hDH : D ⊆ H) (hDk : k + 1 ≤ D.card) (S : Finset V)
    (hS : ∀ l, ABP G D ((Finset.range c).image f) l → ∃ x ∈ l, x ∈ S) : k ≤ S.card := by
  by_contra hlt
  push Not at hlt
  have hH : H.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < D.card by omega); exact ⟨x, hDH hx⟩
  have hkc := k_le_c hD hC hK hH
  obtain ⟨d0, hd0D, hd0S⟩ : ∃ d ∈ D, d ∉ S := by
    by_contra h; push Not at h
    have := Finset.card_le_card (show D ⊆ S from h); omega
  obtain ⟨y, hyC, hyS⟩ : ∃ y ∈ (Finset.range c).image f, y ∉ S := by
    by_contra h; push Not at h
    have := Finset.card_le_card (show (Finset.range c).image f ⊆ S from h)
    rw [card_cset hD] at this; omega
  classical
  set X : Finset V := Finset.univ.filter (fun z => ∃ hz : z ∉ S, ∃ d, ∃ hd : d ∉ S, d ∈ D ∧
    (G.induce ((S : Set V)ᶜ)).Reachable ⟨d, hd⟩ ⟨z, hz⟩) with hX
  have memX : ∀ z, z ∈ X ↔ ∃ hz : z ∉ S, ∃ d, ∃ hd : d ∉ S, d ∈ D ∧
      (G.induce ((S : Set V)ᶜ)).Reachable ⟨d, hd⟩ ⟨z, hz⟩ := by
    intro z; simp [hX]
  refine hK S (by omega) X (fun a ha => ((memX a).mp ha).1) ?_ ⟨d0, (memX d0).mpr
    ⟨hd0S, d0, hd0S, hd0D, Reachable.refl _⟩⟩ y hyS ?_
  · intro a ha b hab hbS
    obtain ⟨haS, d, hdS, hdD, hr⟩ := (memX a).mp ha
    exact (memX b).mpr ⟨hbS, d, hdS, hdD, hr.trans (Adj.reachable (G := G.induce ((S : Set V)ᶜ))
      (u := ⟨a, haS⟩) (v := ⟨b, hbS⟩) hab)⟩
  · intro hy
    obtain ⟨hyS', d, hdS, hdD, hr⟩ := (memX y).mp hy
    obtain ⟨w⟩ := hr
    obtain ⟨p, hp⟩ := w.toPath
    obtain ⟨x, hx, hxS⟩ := hS (p.support.map Subtype.val) ⟨hp.support_nodup.map Subtype.val_injective,
      (List.isChain_map Subtype.val).mpr p.isChain_adj_support,
      ⟨d, hdD, by rw [Walk.support_eq_cons, List.map_cons, List.head?_cons]⟩,
      ⟨y, hyC, by rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
        Walk.getLast_support]; rfl⟩⟩
    obtain ⟨x', -, rfl⟩ := List.mem_map.mp hx
    exact x'.2 hxS

lemma path_parts (hD : Cy G c f) (hC : Comp G f H) {D : Finset V} (hDH : D ⊆ H) {l : List V}
    (hl : ABP G D ((Finset.range c).image f) l ∧ (∀ x ∈ l.tail, x ∉ D) ∧
      (∀ x ∈ l.dropLast, x ∉ (Finset.range c).image f)) :
    ∃ d a w M, l = M ++ [a] ∧ M.head? = some d ∧ M.getLast? = some w ∧ d ∈ D ∧
      (∃ t, f t = a) ∧ G.Adj w a ∧ (∀ x ∈ M, x ∈ H) ∧ (∀ x ∈ M.tail, x ∉ D) ∧ M.Nodup ∧
      M.IsChain G.Adj := by
  obtain ⟨⟨hnd, hch, ⟨d, hd, hdh⟩, ⟨a, ha, hal⟩⟩, htl, hdl⟩ := hl
  have hne : l ≠ [] := by intro h; rw [h] at hdh; simp at hdh
  have hsplit : l = l.dropLast ++ [a] := by
    have h := List.dropLast_append_getLast hne
    rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq] at hal
    rw [← hal]; exact h.symm
  set M := l.dropLast with hM
  have hMne : M ≠ [] := by
    intro h
    rw [h] at hsplit; rw [hsplit] at hdh; simp at hdh; subst hdh
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp ha
    exact hC.off _ (hDH hd) t ht
  have hMh : M.head? = some d := by
    rw [hsplit, List.head?_append] at hdh
    obtain ⟨m, M', hm⟩ := List.ne_nil_iff_exists_cons.mp hMne
    rw [hm] at hdh ⊢; simpa using hdh
  obtain ⟨w, hw⟩ : ∃ w, M.getLast? = some w := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hMne); exact ⟨w, hw⟩
  rw [hsplit] at hnd hch
  have hMch : M.IsChain G.Adj := (List.isChain_append.mp hch).1
  have hwa : G.Adj w a := (List.isChain_append.mp hch).2.2 w hw a rfl
  have hMoff : ∀ x ∈ M, ∀ t, f t ≠ x := by
    intro x hx t ht; exact hdl x hx (by rw [← ht]; exact hD.mem_cset t)
  refine ⟨d, a, w, M, hsplit, hMh, hw, hd, (mem_cset_iff hD a).mp ha, hwa,
    chain_in_H hC M hMch (by rw [hMh]; intro x hx; cases hx; exact hDH hd) hMoff, ?_,
    (List.nodup_append.mp hnd).1, hMch⟩
  intro x hx
  apply htl
  rw [hsplit]
  obtain ⟨m, M', hm⟩ := List.ne_nil_iff_exists_cons.mp hMne
  rw [hm] at hx ⊢; simp only [List.tail_cons] at hx; simp [hx]

lemma getLast?_tail_append {X M : List V} {d : V} (hX : X.tail ≠ []) (hXl : X.getLast? = some d)
    (hMh : M.head? = some d) : (X.tail ++ M.tail).getLast? = M.getLast? := by
  obtain ⟨m, M', rfl⟩ : ∃ m M', M = m :: M' := by
    cases M with
    | nil => simp at hMh
    | cons m M' => exact ⟨m, M', rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at hMh; subst hMh
  cases M' with
  | nil =>
    simp only [List.tail_cons, List.append_nil, List.getLast?_singleton]
    obtain ⟨x, X', rfl⟩ : ∃ x X', X = x :: X' := by
      cases X with
      | nil => simp at hX
      | cons x X' => exact ⟨x, X', rfl⟩
    simp only [List.tail_cons] at hX ⊢
    rw [List.getLast?_cons, List.getLast?_eq_getLast_of_ne_nil hX] at hXl
    rw [List.getLast?_eq_getLast_of_ne_nil hX]; simpa using hXl
  | cons m' M'' =>
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.tail_cons, List.getLast?_cons_cons]

lemma ends_linked (hC : Comp G f H) {D : Finset V} (hDH : D ⊆ H) {k : ℕ}
    {di dj wi wj ai aj : V} {Mi Mj X : List V}
    (hMih : Mi.head? = some di) (hMil : Mi.getLast? = some wi) (hMjh : Mj.head? = some dj)
    (hMjl : Mj.getLast? = some wj) (hwi : G.Adj wi ai) (hwj : G.Adj wj aj)
    (hMiH : ∀ x ∈ Mi, x ∈ H) (hMjH : ∀ x ∈ Mj, x ∈ H) (hMiD : ∀ x ∈ Mi.tail, x ∉ D)
    (hMjD : ∀ x ∈ Mj.tail, x ∉ D) (hMin : Mi.Nodup) (hMjn : Mj.Nodup) (hMic : Mi.IsChain G.Adj)
    (hMjc : Mj.IsChain G.Adj) (hdisj : ∀ x ∈ Mi, x ∉ Mj)
    (hX : HP G D di dj X) (hXk : k ≤ X.length) (hdd : di ≠ dj) :
    PH G f ai aj k := by
  obtain ⟨hXn, hXc, hXD, hXh, hXl⟩ := hX
  obtain ⟨x0, X', rfl⟩ : ∃ x0 X', X = x0 :: X' := by
    cases X with
    | nil => simp at hXh
    | cons x X' => exact ⟨x, X', rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at hXh; subst hXh
  have hX'ne : X' ≠ [] := by
    intro h; subst h; simp at hXl; exact hdd hXl
  obtain ⟨m0, Mj', rfl⟩ : ∃ m0 Mj', Mj = m0 :: Mj' := by
    cases Mj with
    | nil => simp at hMjh
    | cons m Mj' => exact ⟨m, Mj', rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at hMjh; subst hMjh
  have hdiMi : ∀ x ∈ Mi, x ∈ D → x = x0 := by
    intro x hx hxD
    obtain ⟨m, Mi', rfl⟩ : ∃ m Mi', Mi = m :: Mi' := by
      cases Mi with
      | nil => simp at hx
      | cons m Mi' => exact ⟨m, Mi', rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hMih; subst hMih
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact absurd hxD (hMiD x hx)
  refine ⟨Mi.reverse ++ (X' ++ Mj'), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hX'ne]
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hMin, ⟨(List.nodup_cons.mp hXn).2, (List.nodup_cons.mp hMjn).2,
      ?_⟩, ?_⟩
    · intro x hx y hy hxy; subst hxy; exact hMjD x hy (hXD x (by simp [hx]))
    · intro x hx y hy hxy; subst hxy
      rw [List.mem_reverse] at hx
      rcases List.mem_append.mp hy with hy | hy
      · have := hdiMi x hx (hXD x (by simp [hy])); subst this
        exact (List.nodup_cons.mp hXn).1 hy
      · exact hdisj x hx (List.mem_cons_of_mem _ hy)
  · rw [List.isChain_append, List.isChain_append]
    refine ⟨List.isChain_reverse.mpr (hMic.imp (fun _ _ h => h.symm)),
      ⟨(List.isChain_cons.mp hXc).2, (List.isChain_cons.mp hMjc).2, ?_⟩, ?_⟩
    · intro x hx y hy
      have : x = m0 := by
        rw [List.getLast?_cons, List.getLast?_eq_getLast_of_ne_nil hX'ne] at hXl
        rw [List.getLast?_eq_getLast_of_ne_nil hX'ne] at hx; simp at hXl hx; rw [← hx, hXl]
      subst this
      exact (List.isChain_cons.mp hMjc).1 y hy
    · intro x hx y hy
      rw [List.getLast?_reverse, hMih] at hx; cases hx
      rw [List.head?_append] at hy
      obtain ⟨x1, X'', rfl⟩ := List.ne_nil_iff_exists_cons.mp hX'ne
      simp at hy; subst hy
      exact (List.isChain_cons.mp hXc).1 _ rfl
  · intro x hx t ht
    rcases List.mem_append.mp hx with hx | hx
    · exact hC.off x (hMiH x (List.mem_reverse.mp hx)) t ht
    · rcases List.mem_append.mp hx with hx | hx
      · exact hC.off x (hDH (hXD x (by simp [hx]))) t ht
      · exact hC.off x (hMjH x (by simp [hx])) t ht
  · simp only [List.length_append, List.length_reverse, List.length_cons] at hXk ⊢
    have : 1 ≤ Mi.length := List.length_pos_iff.mpr (by intro h; rw [h] at hMih; simp at hMih)
    omega
  · intro z hz
    rw [List.head?_append, List.head?_reverse, hMil] at hz; cases hz; exact hwi.symm
  · intro z hz
    have e := getLast?_tail_append (X := x0 :: X') (M := m0 :: Mj') (d := m0)
      (by simpa using hX'ne) hXl rfl
    simp only [List.tail_cons] at e
    rw [List.getLast?_append_of_ne_nil _ (by simp [hX'ne]), e, hMjl] at hz
    cases hz; exact hwj

lemma sort_pos {q c : ℕ} (hq : 1 ≤ q) (t : Fin q → ℕ) (ht : Function.Injective t)
    (htc : ∀ i, t i < c) :
    ∃ s : ℕ → ℕ, (∀ i j, i < j → j ≤ q → s i < s j) ∧ s q = s 0 + c ∧
      (∀ j < q, ∃ i, s j = t i) ∧ ∀ i, ∃ j < q, s j = t i := by
  set T := Finset.univ.image t with hT
  have hTc : T.card = q := by rw [hT, Finset.card_image_of_injective _ ht]; simp
  set τ := T.orderEmbOfFin hTc
  refine ⟨fun j => if h : j < q then τ ⟨j, h⟩ else τ ⟨0, hq⟩ + c, ?_,
    by simp only []; rw [dif_neg (lt_irrefl q), dif_pos (show 0 < q by omega)], ?_, ?_⟩
  · intro i j hij hj
    have hi : i < q := by omega
    simp only [dif_pos hi]
    by_cases hjq : j < q
    · simp only [dif_pos hjq]; exact τ.lt_iff_lt.mpr (by simp [Fin.lt_def]; omega)
    · simp only [dif_neg hjq]
      have hm : τ ⟨i, hi⟩ ∈ T := T.orderEmbOfFin_mem hTc ⟨i, hi⟩
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hm
      have := htc a; rw [ha] at this; omega
  · intro j hj
    simp only [dif_pos hj]
    have hm : τ ⟨j, hj⟩ ∈ T := T.orderEmbOfFin_mem hTc ⟨j, hj⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hm
    exact ⟨a, ha.symm⟩
  · intro i
    have : t i ∈ Set.range τ := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp))
    obtain ⟨⟨j, hj⟩, hji⟩ := this
    exact ⟨j, hj, by simp only [dif_pos hj]; exact hji⟩

lemma ends_sorted (hD : Cy G c f) (hC : Comp G f H) {k : ℕ} {D : Finset V} (hDH : D ⊆ H)
    (hDl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∃ X, HP G D x y X ∧ k ≤ X.length) {q : ℕ} (hq : 1 ≤ q)
    (P : Fin q → List V)
    (hP : ∀ i, ABP G D ((Finset.range c).image f) (P i) ∧ (∀ x ∈ (P i).tail, x ∉ D) ∧
      (∀ x ∈ (P i).dropLast, x ∉ (Finset.range c).image f))
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j) :
    ∃ s : ℕ → ℕ, (∀ i j, i < j → j ≤ q → s i < s j) ∧ s q = s 0 + c ∧
      (∀ j < q, Att G f H (s j)) ∧ (∀ i < q, ∀ j < q, i < j → PH G f (f (s i)) (f (s j)) k) ∧
      (∀ i, ∃ j < q, (P i).getLast? = some (f (s j))) := by
  have hc : 0 < c := by have := hD.three; omega
  choose d a w M hPM hMh hMl hdD hat hwa hMH hMD hMn hMc using
    fun i => path_parts hD hC hDH (hP i)
  choose tt htt using hat
  set t' : Fin q → ℕ := fun i => tt i % c with ht'
  have ft' : ∀ i, f (t' i) = a i := by intro i; simp only [ht']; rw [← hD.mod, htt]
  have aP : ∀ i, a i ∈ P i := by intro i; rw [hPM i]; simp
  have dP : ∀ i, d i ∈ P i := by
    intro i; rw [hPM i]; exact List.mem_append_left _ (List.mem_of_head? (hMh i))
  have wM : ∀ i, w i ∈ M i := fun i => List.mem_of_getLast? (hMl i)
  have tinj : Function.Injective t' := by
    intro i j hij
    by_contra hne
    have : a i = a j := by rw [← ft', ← ft', hij]
    exact hdisj i j hne _ (aP i) (this ▸ aP j)
  obtain ⟨s, hs, hsq, hs1, hs2⟩ := sort_pos hq t' tinj (fun i => Nat.mod_lt _ hc)
  refine ⟨s, hs, hsq, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi⟩ := hs1 j hj
    exact ⟨w i, hMH i _ (wM i), by rw [hi, ft']; exact (hwa i).symm⟩
  · intro i hi j hj hij
    obtain ⟨α, hα⟩ := hs1 i hi
    obtain ⟨β, hβ⟩ := hs1 j hj
    have hne : α ≠ β := by
      intro h; subst h; have := hs i j hij (by omega); omega
    have hdd : d α ≠ d β := fun h => hdisj α β hne _ (dP α) (h ▸ dP β)
    obtain ⟨X, hX, hXk⟩ := hDl _ (hdD α) _ (hdD β) hdd
    have hdM : ∀ x ∈ M α, x ∉ M β := by
      intro x hx hx'
      exact hdisj α β hne x (by rw [hPM α]; exact List.mem_append_left _ hx)
        (by rw [hPM β]; exact List.mem_append_left _ hx')
    rw [hα, hβ, ft', ft']
    exact ends_linked hC hDH (hMh α) (hMl α) (hMh β) (hMl β) (hwa α) (hwa β) (hMH α) (hMH β)
      (hMD α) (hMD β) (hMn α) (hMn β) (hMc α) (hMc β) hdM hX hXk hdd
  · intro i
    obtain ⟨j, hj, hji⟩ := hs2 i
    exact ⟨j, hj, by rw [hPM i, List.getLast?_concat, hji, ft']⟩

lemma linked_contra (hD : Cy G c f) (hC : Comp G f H) {δ k : ℕ} (hδ : ∀ x, δ ≤ G.degree x)
    (hk : 1 ≤ k) (hkn : Fintype.card V + k * (k - 1) ≤ (k + 1) * δ) (hK : KSep G k)
    {D : Finset V} (hDH : D ⊆ H) (hDk : k + 1 ≤ D.card)
    (hDl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∃ X, HP G D x y X ∧ k ≤ X.length) : False := by
  set Cs := (Finset.range c).image f with hCs
  have hsepk := sep_ge hD hC hK hDH hDk
  have hHD : D.card ≤ H.card := Finset.card_le_card hDH
  have hk1 : k * (k - 1) + k = k * k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; simp; ring
  by_cases h : ∀ S : Finset V, (∀ l, ABP G D Cs l → ∃ x ∈ l, x ∈ S) → k + 1 ≤ S.card
  · obtain ⟨P, hP, hdisj⟩ := menger_trim D Cs (k + 1) h
    obtain ⟨s, hs, hsq, hatt, hph, -⟩ := ends_sorted hD hC hDH hDl (by omega) P hP hdisj
    have := succ_deg hD hC (q := k + 1) (by omega) hs hsq hatt
      (fun i hi j hj hij => by simpa using hph i hi j hj hij)
    have hsum : (k + 1) * δ ≤ ∑ i ∈ Finset.range (k + 1), G.degree (f (s i + 1)) := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range (k + 1)) => hδ (f (s i + 1)))
      simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using this
    have e : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    omega
  · push Not at h
    obtain ⟨S, hS, hSk⟩ := h
    have hSc : S.card = k := le_antisymm (by omega) (hsepk S hS)
    obtain ⟨P, hP, hdisj⟩ := menger_trim D Cs k (fun S' hS' => hsepk S' hS')
    obtain ⟨s, hs, hsq, hatt, hph, hend⟩ := ends_sorted hD hC hDH hDl hk P hP hdisj
    have hmeet : ∀ i, ∃ x ∈ P i, x ∈ S := fun i => hS _ (hP i).1
    choose σ hσP hσS using hmeet
    have σinj : Function.Injective σ := by
      intro i j hij; by_contra hne; exact hdisj i j hne _ (hσP i) (hij ▸ hσP j)
    have himg : Finset.univ.image σ = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hσS i
      · rw [Finset.card_image_of_injective _ σinj, hSc]; simp
    have onP : ∀ x ∈ S, ∃ i, x ∈ P i := by
      intro x hx; rw [← himg] at hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, hσP i⟩
    obtain ⟨v, hvD, hvS⟩ : ∃ v ∈ D, v ∉ S := by
      by_contra h'; push Not at h'
      have := Finset.card_le_card (show D ⊆ S from h'); omega
    have hvH := hDH hvD
    have hN : ∀ t, G.Adj v (f t) → ∃ j < k, f t = f (s j) := by
      intro t hvt
      have hl : ABP G D Cs [v, f t] := ⟨by simp; intro h; exact hC.off v hvH t h.symm,
        by simp [hvt], ⟨v, hvD, rfl⟩, ⟨f t, hD.mem_cset t, rfl⟩⟩
      obtain ⟨x, hx, hxS⟩ := hS _ hl
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact absurd hxS hvS
      · obtain ⟨i, hi⟩ := onP _ hxS
        obtain ⟨j, hj, hjl⟩ := hend i
        refine ⟨j, hj, ?_⟩
        have hne : P i ≠ [] := by intro h; rw [h] at hi; simp at hi
        have hsplit := List.dropLast_append_getLast hne
        rw [← hsplit] at hi
        rcases List.mem_append.mp hi with h1 | h1
        · exact absurd (hD.mem_cset t) ((hP i).2.2 _ h1)
        · simp at h1
          rw [List.getLast?_eq_getLast_of_ne_nil hne] at hjl
          simp at hjl; rw [h1, hjl]
    have hv := vert_deg hD hC hvH hN
    have hsd := succ_deg hD hC (q := k) hk hs hsq hatt
      (fun i hi j hj hij => (hph i hi j hj hij).mono (by omega))
    have hsum : k * δ ≤ ∑ i ∈ Finset.range k, G.degree (f (s i + 1)) := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range k) => hδ (f (s i + 1)))
      simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using this
    have hvd := hδ v
    have e : (k + 1) * δ = k * δ + δ := by ring
    omega

end linked

section cyc

lemma HP.reverse' {D : Finset V} {x y : V} {X : List V} (h : HP G D x y X) : HP G D y x X.reverse :=
  ⟨List.nodup_reverse.mpr h.1, List.isChain_reverse.mpr (h.2.1.imp (fun _ _ h => h.symm)),
    fun z hz => h.2.2.1 z (List.mem_reverse.mp hz), by rw [List.head?_reverse]; exact h.2.2.2.2,
    by rw [List.getLast?_reverse]; exact h.2.2.2.1⟩

lemma arcs {l : List V} (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hcl : ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    HP G l.toFinset l[i] l[j] ((l.drop i).take (j - i + 1)) ∧
      HP G l.toFinset l[j] l[i] (l.drop j ++ l.take (i + 1)) := by
  have hi : i < l.length := by omega
  constructor
  · refine ⟨(hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _),
      chain_sub (chain_sub hch (List.drop_suffix _ _).isInfix) (List.take_prefix _ _).isInfix,
      fun z hz => List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hz)), ?_, ?_⟩
    · rw [List.drop_eq_getElem_cons hi, List.take_succ_cons]; rfl
    · rw [List.getLast?_eq_getElem?]
      simp only [List.length_take, List.length_drop, List.getElem?_take, List.getElem?_drop]
      rw [show min (j - i + 1) (l.length - i) = j - i + 1 by omega]
      rw [if_pos (by omega), show i + (j - i + 1 - 1) = j by omega]
      exact List.getElem?_eq_getElem hj
  · have hdj : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd.sublist (List.drop_sublist _ _), hnd.sublist (List.take_sublist _ _), ?_⟩
      intro a ha b hb hab; subst hab
      have := List.disjoint_take_drop hnd (show i + 1 ≤ j by omega)
      exact this hb ha
    · rw [List.isChain_append]
      refine ⟨chain_sub hch (List.drop_suffix _ _).isInfix, chain_sub hch (List.take_prefix _ _).isInfix, ?_⟩
      intro a ha b hb
      have hne : l ≠ [] := by intro h; rw [h] at hj; simp at hj
      rw [List.getLast?_drop, if_neg (by omega)] at ha
      rw [List.head?_take, if_neg (by omega)] at hb
      exact hcl a ha b hb
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_toFinset.mpr (List.mem_of_mem_drop hz)
      · exact List.mem_toFinset.mpr (List.mem_of_mem_take hz)
    · rw [List.head?_append, hdj]; simp
    · rw [List.getLast?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by simp; omega)),
        List.getLast?_eq_getElem?]
      simp only [List.length_take, List.getElem?_take]
      rw [show min (i + 1) l.length = i + 1 by omega, if_pos (by omega),
        show i + 1 - 1 = i by omega]
      exact List.getElem?_eq_getElem hi

lemma cyc_linked {H : Finset V} {k : ℕ} {l : List V} (hl : VL G H l)
    (hcl : ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) (hL : 2 * k ≤ l.length + 2) :
    ∀ x ∈ l.toFinset, ∀ y ∈ l.toFinset, x ≠ y → ∃ X, HP G l.toFinset x y X ∧ k ≤ X.length := by
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
  have hij : i ≠ j := by intro h; subst h; exact hxy rfl
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · obtain ⟨h1, h2⟩ := arcs hl.1 hl.2.1 hcl h hj
    by_cases hlen : k ≤ j - i + 1
    · refine ⟨_, h1, ?_⟩
      simp only [List.length_take, List.length_drop]; omega
    · refine ⟨_, h2.reverse', ?_⟩
      simp only [List.length_reverse, List.length_append, List.length_drop, List.length_take]
      omega
  · obtain ⟨h1, h2⟩ := arcs hl.1 hl.2.1 hcl h hi
    by_cases hlen : k ≤ i - j + 1
    · refine ⟨_, h1.reverse', ?_⟩
      simp only [List.length_reverse, List.length_take, List.length_drop]; omega
    · refine ⟨_, h2, ?_⟩
      simp only [List.length_append, List.length_drop, List.length_take]; omega

end cyc

section main

variable [DecidableRel G.Adj]

theorem coreK (hD : Cy G c f) (hC : Comp G f H) {δ k : ℕ} (hδ : ∀ x, δ ≤ G.degree x)
    (hk : 4 ≤ k) (hkn : Fintype.card V + k * (k - 1) ≤ (k + 1) * δ)
    (hdense : 5*k ≤ δ+8) (hK : KSep G k) {P : List V} (hP : VL G H P)
    (hPk : k ≤ P.length) : False := by
  classical
  set pm := Nat.findGreatest (fun m => ∃ l, VL G H l ∧ l.length = m) H.card with hpm
  obtain ⟨Q, hQ, hQl⟩ : ∃ l, VL G H l ∧ l.length = pm :=
    Nat.findGreatest_spec (P := fun m => ∃ l, VL G H l ∧ l.length = m) hP.length_le ⟨P, hP, rfl⟩
  have hmax : ∀ l, VL G H l → l.length ≤ Q.length := by
    intro l hl; rw [hQl]; exact Nat.le_findGreatest hl.length_le ⟨l, hl, rfl⟩
  have hpk : k ≤ Q.length := (hPk.trans (hmax P hP))
  have hQ1 : Q ≠ [] := by intro h; rw [h] at hpk; simp at hpk; omega
  have hHc : Q.length ≤ H.card := hQ.length_le
  by_cases hcy : ∃ l, VL G H l ∧ (∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) ∧
      3 ≤ l.length ∧ 2 * k ≤ l.length + 2
  · obtain ⟨l, hl, hcl, h3, h2k⟩ := hcy
    have card := List.toFinset_card_of_nodup hl.1
    exact linked_contra hD hC hδ (by omega) hkn hK (D := l.toFinset)
      (fun z hz => hl.2.2 z (List.mem_toFinset.mp hz)) (by omega) (cyc_linked hl hcl h2k)
  · push Not at hcy
    obtain ⟨R, u, hr, hdisj, shorter, degreeSum⟩ := residual H Q hQ hQ1 hmax (2*k-3) (by omega)
      (by intro l hl h3 hcl; have := hcy l hl hcl h3; omega)
    have linked : Link G H Q R u := ⟨hQ, hr, hdisj⟩
    by_cases short : Q.length + k ≤ δ+1
    · exact resid_contra hD hC hδ (by omega) hkn linked hpk shorter
        (Or.inl ⟨short, by omega⟩)
    · exact resid_contra hD hC hδ (by omega) hkn linked hpk degreeSum
        (Or.inr ⟨by omega, by omega⟩)

end main

section glue

variable [DecidableRel G.Adj]

def cyc {a : V} (C : G.Walk a a) : ℕ → V := fun t => C.getVert (t % C.length)

lemma cy_of {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference) :
    Cy G C.length (cyc C) := by
  have hc := hC.three_le_length
  refine ⟨hc, fun t => by simp [cyc], fun t => ?_, fun i j hi hj h => ?_, fun l hnd hcl => ?_⟩
  · simp only [cyc]
    have hlt : t % C.length < C.length := Nat.mod_lt _ (by omega)
    have hm : (t + 1) % C.length = (t % C.length + 1) % C.length := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < C.length by omega)]
    rw [hm]
    by_cases h : t % C.length + 1 < C.length
    · rw [Nat.mod_eq_of_lt h]; exact C.adj_getVert_succ hlt
    · have h' : t % C.length + 1 = C.length := by omega
      rw [h', Nat.mod_self, Walk.getVert_zero]
      have := C.adj_getVert_succ hlt
      rwa [h', Walk.getVert_length] at this
  · simp only [cyc, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    exact hC.getVert_injOn' (by simp; omega) (by simp; omega) h
  · by_cases h3 : l.length < 3
    · omega
    · obtain ⟨b, w, hw, hwl⟩ := cycle_of_CL l hnd hcl (by omega)
      rw [← hwl, hlong]; exact le_circumference w hw

lemma mem_support_cyc {a : V} (C : G.Walk a a) (hC : C.IsCycle) (y : V) :
    y ∈ C.support ↔ ∃ t, cyc C t = y := by
  have hc := hC.three_le_length
  constructor
  · intro hy
    obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    rcases Nat.lt_or_ge n C.length with h | h
    · exact ⟨n, by simp [cyc, Nat.mod_eq_of_lt h, hn]⟩
    · refine ⟨0, ?_⟩
      have : n = C.length := by omega
      subst this
      simp [cyc, ← hn, Walk.getVert_length]
  · rintro ⟨t, rfl⟩; exact Walk.getVert_mem_support _ _

lemma reach_mem {s : Set V} {x y : s} (w : (G.induce s).Walk x y) {z : s} (hz : z ∈ w.support) :
    (G.induce s).Reachable x z := ⟨w.takeUntil z hz⟩

open Arxiv.«2606.03696» in
theorem mainK {k : ℕ} (hk : 4 ≤ k) (hn : 5*k ≤ G.minDegree+8)
    (hG : IsKConnected G k)
    (hd : ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v)
    (hP : P.IsPath) : P.support.length + 1 ≤ k := by
  by_contra hlt
  push Not at hlt
  have hD := cy_of C hC hlong
  have hsupp := mem_support_cyc C hC
  have mem_s : ∀ y, y ∈ offWalk C ↔ y ∉ C.support := fun y => Iff.rfl
  classical
  obtain ⟨H, hH⟩ : ∃ H : Finset V, H = Finset.univ.filter
      (fun y => ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩) := ⟨_, rfl⟩
  have memH : ∀ y, y ∈ H ↔ ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩ := by
    intro y; simp [hH]
  have hComp : Comp G (cyc C) H := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx t ht
      obtain ⟨hxs, -⟩ := (memH x).mp hx
      exact (mem_s x).mp hxs ((hsupp x).mpr ⟨t, ht⟩)
    · intro x hx y hxy
      obtain ⟨hxs, hr⟩ := (memH x).mp hx
      by_cases hy : y ∈ C.support
      · exact Or.inr ((hsupp y).mp hy)
      · left
        have hys : y ∈ offWalk C := (mem_s y).mpr hy
        exact (memH y).mpr ⟨hys, hr.trans (Adj.reachable (G := G.induce (offWalk C))
          (u := ⟨x, hxs⟩) (v := ⟨y, hys⟩) hxy)⟩
    · intro x hx y hy
      obtain ⟨hxs, hrx⟩ := (memH x).mp hx
      obtain ⟨hys, hry⟩ := (memH y).mp hy
      obtain ⟨w⟩ := hrx.symm.trans hry
      obtain ⟨p, hp⟩ := w.toPath
      refine ⟨p.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
      · exact hp.support_nodup.map Subtype.val_injective
      · exact (List.isChain_map Subtype.val).mpr p.isChain_adj_support
      · intro z hz
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
        exact (memH z').mpr ⟨z'.2, hrx.trans (reach_mem p hz')⟩
      · rw [Walk.support_eq_cons, List.map_cons, List.head?_cons]
      · rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
          Walk.getLast_support]; rfl
  have hVL : VL G H (P.support.map Subtype.val) := by
    refine ⟨hP.support_nodup.map Subtype.val_injective,
      (List.isChain_map Subtype.val).mpr P.isChain_adj_support, ?_⟩
    intro z hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
    exact (memH z').mpr ⟨z'.2, reach_mem P hz'⟩
  have hKs : KSep G k := by
    intro S hS X hXS hXcl hXne y hyS hyX
    obtain ⟨x, hx⟩ := hXne
    have hconn := hG.2 S (by omega)
    obtain ⟨w⟩ := hconn.preconnected ⟨x, hXS x hx⟩ ⟨y, hyS⟩
    have key : ∀ (p q : ((S : Set V)ᶜ : Set V)) (w : (G.induce ((S : Set V)ᶜ)).Walk p q),
        p.1 ∈ X → q.1 ∈ X := by
      intro p q w
      induction w with
      | nil => exact id
      | @cons p0 p1 q h w ih =>
        intro hp
        exact ih (hXcl _ hp _ h (fun h' => p1.2 h'))
    exact hyX (key _ _ w hx)
  have hkn : Fintype.card V + k * (k - 1) ≤ (k + 1) * G.minDegree := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)).mp hd
    have h2 : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    rw [h2] at h1
    have h' : ((Fintype.card V + k * (k - 1) : ℕ) : ℝ) ≤ (((k + 1) * G.minDegree : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h'
  exact coreK hD hComp (fun x => G.minDegree_le_degree x) hk hkn hn hKs hVL
    (by rw [List.length_map]; omega)

end glue

end OMA.BondyK


end

section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}

private theorem crossing_length {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (hm : 2 ≤ m) (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m)
    {i j : ℕ} (ij : i ≤ j) (hj : j < p.length)
    (blue : G.Adj (p.support.getD i x) y)
    (red : G.Adj x (p.support.getD (j+1) x)) :
    p.support.length - j + i ≤ m := by
  let l := p.support
  have len : l.length = p.length + 1 := p.length_support
  have hi : i < l.length := by omega
  have hj' : j+1 < l.length := by omega
  let a := l.take (i+1)
  let b := l.drop (j+1)
  have ha : a.getLast? = some (l.getD i x) := getLast?_take_getD hi
  have hb : b.getLast? = some y := by
    rw [List.getLast?_drop, if_neg (by omega : ¬l.length ≤ j+1)]
    exact List.getLast?_eq_some_getLast (p.support_ne_nil) |>.trans (by rw [Walk.getLast_support])
  have headA : a.head? = some x := by
    simp only [a, List.head?_take, Nat.add_one_ne_zero, if_false]
    change p.support.head? = some x
    rw [← p.cons_tail_support]; rfl
  have headB : b.head? = some (l.getD (j+1) x) := by
    simp only [b, List.head?_drop]
    exact getElem?_getD hj'
  have lengthEq : (a ++ b.reverse).length = p.support.length - j + i := by
    simp only [a,b,List.length_append,List.length_reverse,List.length_take,List.length_drop]
    change min (i+1) l.length + (l.length - (j+1)) = l.length - j + i
    omega
  by_cases large : 3 ≤ (a ++ b.reverse).length
  · have nd := hp.support_nodup
    have dis := List.disjoint_take_drop nd (show i+1 ≤ j+1 by omega)
    have simple : (a ++ b.reverse).Nodup := by
      rw [List.nodup_append]
      exact ⟨nd.sublist (List.take_sublist ..), List.nodup_reverse.mpr (nd.sublist (List.drop_sublist ..)),
        fun u hu v hv eq => dis hu (eq ▸ List.mem_reverse.mp hv)⟩
    have chain := p.isChain_adj_support
    have circ : CL G (a ++ b.reverse) := by
      refine ⟨chain_join (chain.take _) (chain.drop _) ha hb blue, ?_⟩
      intro u hu v hv
      rw [List.getLast?_append, List.getLast?_reverse, headB] at hu
      rw [List.head?_append, headA] at hv
      change some (l.getD (j+1) x) = some u at hu
      change some x = some v at hv
      rw [← Option.some.inj hu, ← Option.some.inj hv]
      exact red.symm
    obtain ⟨z,c,cycle,eq⟩ := cycle_of_CL _ simple circ large
    simpa only [eq,lengthEq] using limit z c cycle
  · omega

/-- If a blue position precedes a red position, the two endpoint degrees
on the path fit in the circumference. The cut positions exclude the
uncoloured gap between a consecutive blue and red. -/
theorem endpoint_of_crossing [DecidableRel G.Adj] (hm : 2 ≤ m)
    (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (large : m < p.support.length)
    (crossing : ∃ i j, i ≤ j ∧ j < p.length ∧ G.Adj (p.support.getD i x) y ∧
      G.Adj x (p.support.getD (j+1) x)) :
    (G.neighborFinset x ∩ p.support.toFinset).card +
      (G.neighborFinset y ∩ p.support.toFinset).card ≤ m := by
  classical
  let l := p.support
  let R := (range p.length).filter (fun j => G.Adj x (l.getD (j+1) x))
  let B := (range p.length).filter (fun i => G.Adj (l.getD i x) y)
  have len : l.length = p.length + 1 := p.length_support
  have hR {j} : j ∈ R ↔ j < p.length ∧ G.Adj x (l.getD (j+1) x) := by simp [R]
  have hB {i} : i ∈ B ↔ i < p.length ∧ G.Adj (l.getD i x) y := by simp [B]
  have xcount : (G.neighborFinset x ∩ l.toFinset).card ≤ R.card := by
    apply le_trans (card_le_card (t := R.image (fun j => l.getD (j+1) x)) ?_) card_image_le
    intro v h
    obtain ⟨adj,mem⟩ := mem_inter.mp h
    obtain ⟨j,hj,hv⟩ := exists_getD (d := x) (List.mem_toFinset.mp mem)
    have h0 : l.getD 0 x = x := by change p.support.getD 0 x = x; rw [← p.cons_tail_support]; rfl
    have nz : j ≠ 0 := by rintro rfl; exact (G.mem_neighborFinset .. |>.mp adj).ne (h0.symm.trans hv)
    have e : j-1+1=j := by omega
    exact mem_image.mpr ⟨j-1,hR.mpr ⟨by omega,by rw [e,hv]; exact (G.mem_neighborFinset ..).mp adj⟩,by rwa [e]⟩
  have ycount : (G.neighborFinset y ∩ l.toFinset).card ≤ B.card := by
    apply le_trans (card_le_card (t := B.image (fun i => l.getD i x)) ?_) card_image_le
    intro v h
    obtain ⟨adj,mem⟩ := mem_inter.mp h
    obtain ⟨i,hi,hv⟩ := exists_getD (d := x) (List.mem_toFinset.mp mem)
    have last : l.getD p.length x = y := by
      rw [List.getD_eq_getElem _ _ (by omega), ← p.getVert_eq_support_getElem (le_refl _)]
      exact p.getVert_length
    have ne : i ≠ p.length := by
      rintro rfl
      exact (G.mem_neighborFinset .. |>.mp adj).ne (last.symm.trans hv)
    exact mem_image.mpr ⟨i,hB.mpr ⟨by omega, by rw [hv]; exact ((G.mem_neighborFinset ..).mp adj).symm⟩,hv⟩
  have dis : Disjoint R B := disjoint_left.mpr (by
    intro j hr hb
    have le := crossing_length p hp hm limit (le_refl j) (hR.mp hr).1 (hB.mp hb).2 (hR.mp hr).2
    have lt : j < p.support.length := by have := (hR.mp hr).1; rw [Walk.length_support]; omega
    omega)
  obtain ⟨i,j,hij,hj,hblue,hred⟩ := crossing
  have hiB : i ∈ B := hB.mpr ⟨by omega,hblue⟩
  have hjR : j ∈ R := hR.mpr ⟨hj,hred⟩
  let rights := R.filter (i ≤ ·)
  have jr : j ∈ rights := mem_filter.mpr ⟨hjR,hij⟩
  let r := rights.min' ⟨_,jr⟩
  have rmem : r ∈ rights := min'_mem .. 
  obtain ⟨rR,hir⟩ := mem_filter.mp rmem
  let lefts := B.filter (· ≤ r)
  have il : i ∈ lefts := mem_filter.mpr ⟨hiB,hir⟩
  let b := lefts.max' ⟨_,il⟩
  have bmem : b ∈ lefts := max'_mem ..
  obtain ⟨bB,hbr⟩ := mem_filter.mp bmem
  have hib : i ≤ b := le_max' _ _ il
  have sub : R ∪ B ⊆ range (b+1) ∪ Ico r p.length := by
    intro k hk
    by_cases low : k ≤ b
    · exact mem_union_left _ (mem_range.mpr (by omega))
    apply mem_union_right
    rcases mem_union.mp hk with h | h
    · exact mem_Ico.mpr ⟨min'_le _ _ (mem_filter.mpr ⟨h,by omega⟩ : k ∈ rights), (hR.mp h).1⟩
    · have high : r < k := by
        by_contra! e
        exact low (le_max' _ _ (mem_filter.mpr ⟨h,e⟩ : k ∈ lefts))
      exact mem_Ico.mpr ⟨high.le,(hB.mp h).1⟩
  have cells := (card_le_card sub).trans (card_union_le ..)
  rw [card_union_of_disjoint dis, card_range, Nat.card_Ico] at cells
  have bound := crossing_length p hp hm limit hbr (hR.mp rR).1 (hB.mp bB).2 (hR.mp rR).2
  have hr := (hR.mp rR).1
  change (G.neighborFinset x ∩ l.toFinset).card + (G.neighborFinset y ∩ l.toFinset).card ≤ m
  rw [Walk.length_support] at bound
  omega

end OMA.CycleLinkage
end

section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Project a walk through a vertex identification, omitting collapsed steps. -/
private theorem project_walk {W : Type*} (f : V → W) {u v : V} (p : G.Walk u v) :
    ∃ q : (G.map f).Walk (f u) (f v), ∀ z ∈ q.support, ∃ w ∈ p.support, f w = z := by
  classical
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons x y v e p ih =>
    obtain ⟨q,hq⟩ := ih
    by_cases eq : f x = f y
    · refine ⟨q.copy eq.symm rfl, ?_⟩
      intro z hz
      rw [Walk.support_copy] at hz
      obtain ⟨w,hw,rfl⟩ := hq z hz
      exact ⟨w,List.mem_cons_of_mem _ hw,rfl⟩
    · refine ⟨q.cons (map_adj_apply' e eq), ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨x, List.mem_cons_self, rfl⟩
      obtain ⟨w,hw,rfl⟩ := hq z hz
      exact ⟨w,List.mem_cons_of_mem _ hw,rfl⟩

private theorem meets_separator {T U S : Finset V} (sep : Sep G T U S)
    {x y : V} (hx : x ∈ T) (hy : y ∈ U) (p : G.Walk x y) :
    ∃ w ∈ p.support, w ∈ S := by
  apply sep_chain sep p.isChain_adj_support
  · refine ⟨x,hx,?_⟩
    rw [← p.cons_tail_support]; rfl
  · exact ⟨y,hy,(List.getLast?_eq_some_getLast p.support_ne_nil).trans (by rw [Walk.getLast_support])⟩

/-- Collapse each of two disjoint terminal regions to a vertex. Menger in
the image gives two disjoint connectors, with one end in each of the two
specified classes on both sides. The middle walk survives deletion of
either collapsed region. -/
theorem anchored_connectors (conn : G.IsKConnected 2)
    (L R : Finset V) (apart : Disjoint L R) {x y a b : V} (hx : x ∈ L) (hy : y ∈ R)
    (mid : G.Walk a b) (outside : ∀ z ∈ mid.support, z ∉ L ∧ z ∉ R) :
    let f := fun v => if v ∈ L then x else if v ∈ R then y else v
    ∃ P : Fin 2 → List V, (∀ i, ABP (G.map f) {x,a} {y,b} (P i) ∧
      (∀ z ∈ (P i).tail, z ∉ ({x,a}:Finset V)) ∧
      (∀ z ∈ (P i).dropLast, z ∉ ({y,b}:Finset V))) ∧
      ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j := by
  classical
  intro f
  apply menger_trim
  intro S sep
  by_contra! small
  have fy : f y = y := by simp [f,(show y ∉ L from fun h => disjoint_left.mp apart h hy),hy]
  have fx : f x = x := by simp [f,hx]
  have fixed (z : V) (hz : z ∈ mid.support) : f z = z := by
    obtain ⟨hl,hr⟩ := outside z hz
    simp [f,hl,hr]
  by_cases port : x ∈ S ∨ y ∈ S
  · obtain ⟨q,hq⟩ := project_walk f mid
    have ha := fixed a mid.start_mem_support
    have hb := fixed b mid.end_mem_support
    obtain ⟨z,hz,hs⟩ := meets_separator sep (by simp [ha] : f a ∈ ({x,a}:Finset V))
      (by simp [hb] : f b ∈ ({y,b}:Finset V)) q
    obtain ⟨w,hw,rfl⟩ := hq z hz
    rw [fixed w hw] at hs
    obtain ⟨hl,hr⟩ := outside w hw
    have same {v} (hv : v ∈ S) : w=v := by
      by_contra ne
      have n := card_le_card (show ({w,v}:Finset V) ⊆ S by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
      rw [card_pair ne] at n
      omega
    rcases port with h | h
    · exact hl (same h ▸ hx)
    · exact hr (same h ▸ hy)
  · push Not at port
    obtain ⟨p⟩ := (conn.2 S small).preconnected ⟨x,port.1⟩ ⟨y,port.2⟩
    let w := p.map (Embedding.induce (G := G) ((S:Set V)ᶜ)).toHom
    obtain ⟨q,hq⟩ := project_walk f w
    obtain ⟨z,hz,hs⟩ := meets_separator sep (by change f x ∈ ({x,a}:Finset V); simp [fx])
      (by change f y ∈ ({y,b}:Finset V); simp [fy]) q
    obtain ⟨v,hv,rfl⟩ := hq z hz
    have clear : v ∉ S := by
      change v ∈ (p.map _).support at hv
      rw [Walk.support_map] at hv
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
      exact z.2
    by_cases hl : v ∈ L
    · exact port.1 (by simpa [f,hl] using hs)
    by_cases hr : v ∈ R
    · exact port.2 (by simpa [f,hl,hr] using hs)
    exact clear (by simpa [f,hl,hr] using hs)

private theorem lift_chain {W : Type*} (f : V → W) :
    ∀ l : List W, l.IsChain (G.map f).Adj →
      (∀ z ∈ l, ∃ w, f w = z) →
      (∀ z ∈ l.tail.dropLast, ∀ u v, f u = z → f v = z → u = v) →
      ∃ q : List V, q.IsChain G.Adj ∧ q.map f = l
  | [],_,_,_ => ⟨[], List.isChain_nil,rfl⟩
  | [z],_,image,_ => by
    obtain ⟨w,hw⟩ := image z (by simp)
    exact ⟨[w],List.isChain_singleton _,by simp [hw]⟩
  | [x,y],chain,_,_ => by
    have adj := (List.isChain_cons_cons.mp chain).1
    obtain ⟨_,u,v,e,rfl,rfl⟩ := (map_adj' f G x y).mp adj
    exact ⟨[u,v],by simpa using e,rfl⟩
  | x :: y :: z :: t,chain,image,one => by
    obtain ⟨adj,rest⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨q,hq,mapq⟩ := lift_chain f (y::z::t) rest
      (fun v hv => image v (List.mem_cons_of_mem _ hv))
      (fun v hv => one v (List.mem_cons_of_mem y hv))
    obtain ⟨_,u,v,e,hu,hv⟩ := (map_adj' f G x y).mp adj
    cases q with
    | nil => simp at mapq
    | cons w q =>
      have e1 := (List.cons.inj mapq).1
      have vy := one y (by simp) v w hv e1
      exact ⟨u::w::q,List.isChain_cons_cons.mpr ⟨vy ▸ e,hq⟩,by rw [List.map_cons,mapq,hu]⟩

/-- Two internally trimmed disjoint paths in the original graph, meeting
the prescribed inner boundary vertex on each side. The other endpoints
can be chosen anywhere in their respective terminal regions. -/
theorem anchored_paths (conn : G.IsKConnected 2)
    (L R : Finset V) (apart : Disjoint L R) {x y a b : V} (hx : x ∈ L) (hy : y ∈ R)
    (mid : G.Walk a b) (outside : ∀ z ∈ mid.support, z ∉ L ∧ z ∉ R) :
    ∃ P : Fin 2 → List V,
      (∀ i, ABP G (insert a L) (insert b R) (P i) ∧
        (∀ z ∈ (P i).tail, z ∉ insert a L) ∧ (∀ z ∈ (P i).dropLast, z ∉ insert b R)) ∧
      (∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j) ∧
      (∃ i, (P i).head? = some a) ∧ (∃ i, (P i).getLast? = some b) := by
  classical
  let f := fun v => if v ∈ L then x else if v ∈ R then y else v
  have ha := outside a mid.start_mem_support
  have hb := outside b mid.end_mem_support
  have noY : y ∉ L := fun h => disjoint_left.mp apart h hy
  have xy : x ≠ y := fun eq => noY (eq ▸ hx)
  have one {z w : V} (hz : z ≠ x) (hz' : z ≠ y) (eq : f w=z) : w=z := by
    dsimp [f] at eq
    split_ifs at eq with h h
    · exact (hz eq.symm).elim
    · exact (hz' eq.symm).elim
    · exact eq
  have left {v} : f v ∈ ({x,a}:Finset V) ↔ v ∈ insert a L := by
    by_cases hl : v ∈ L
    · simp [f,hl]
    by_cases hr : v ∈ R
    · have va : v ≠ a := fun eq => ha.2 (eq ▸ hr)
      have ya : y ≠ a := fun eq => ha.2 (eq ▸ hy)
      simp [f,hl,hr,xy.symm,va,ya]
    · have vx : v ≠ x := fun eq => hl (eq ▸ hx)
      simp [f,hl,hr,vx]
  have right {v} : f v ∈ ({y,b}:Finset V) ↔ v ∈ insert b R := by
    by_cases hl : v ∈ L
    · have vr : v ∉ R := fun h => disjoint_left.mp apart hl h
      have vb : v ≠ b := fun eq => hb.1 (eq ▸ hl)
      have xb : x ≠ b := fun eq => hb.1 (eq ▸ hx)
      simp [f,hl,vr,xy,vb,xb]
    by_cases hr : v ∈ R
    · simp [f,hl,hr]
    · have vy : v ≠ y := fun eq => hr (eq ▸ hy)
      simp [f,hl,hr,vy]
  obtain ⟨Q,props,dis⟩ := anchored_connectors conn L R apart hx hy mid outside
  have hq (i : Fin 2) : ABP (G.map f) {x,a} {y,b} (Q i) := (props i).1
  have lift (i : Fin 2) : ∃ p : List V, p.IsChain G.Adj ∧ p.map f = Q i := by
    apply lift_chain f _ (hq i).2.1
    · intro z hz
      by_cases far : z=x ∨ z=y
      · rcases far with eq | eq
        · exact ⟨x,by simp [f,hx,eq]⟩
        · exact ⟨y,by simp [f,noY,hy,eq]⟩
      by_cases interior : z ∈ (Q i).tail
      · obtain ⟨u,hu⟩ := (hq i).2.2.1
        obtain ⟨hu,head⟩ := hu
        obtain ⟨t,eq⟩ := List.head?_eq_some_iff.mp head
        have ch := (hq i).2.1
        rw [eq] at ch interior
        have step : ∀ t : List V, ∀ u, (u::t).IsChain (G.map f).Adj →
            ∀ z ∈ t, ∃ w, f w = z := by
          intro t
          induction t with
          | nil => simp
          | cons v t ih =>
            intro u chain z hz
            obtain ⟨adj,rest⟩ := List.isChain_cons_cons.mp chain
            rcases List.mem_cons.mp hz with rfl | hz
            · obtain ⟨_,u',v',_,_,e⟩ := (map_adj' f G u z).mp adj
              exact ⟨v',e⟩
            · exact ih v rest z hz
        exact step t u ch z interior
      · obtain ⟨u,hu,head⟩ := (hq i).2.2.1
        obtain ⟨t,eq⟩ := List.head?_eq_some_iff.mp head
        rw [eq] at hz interior
        have same := (List.mem_cons.mp hz).resolve_right interior
        subst z
        rcases mem_insert.mp hu with eu | hu
        · exact ⟨x,by simp [f,hx,eu]⟩
        · have e := mem_singleton.mp hu
          exact ⟨a,by simp [f,ha,e]⟩
    · intro z hz u v hu hv
      have lt := (props i).2.1 z (List.mem_of_mem_dropLast hz)
      have rt := (props i).2.2 z (by
        have h : (Q i).tail.dropLast = (Q i).dropLast.tail := by
          cases Q i with
          | nil => rfl
          | cons z t => cases t <;> rfl
        exact List.mem_of_mem_tail (h ▸ hz))
      have nx : z ≠ x := fun e => lt (e ▸ mem_insert_self ..)
      have ny : z ≠ y := fun e => rt (e ▸ mem_insert_self ..)
      exact (one nx ny hu).trans (one nx ny hv).symm
  choose P ch mapP using lift
  have toQ {i z} (h : z ∈ P i) : f z ∈ Q i := mapP i ▸ List.mem_map_of_mem h
  have path (i) : ABP G (insert a L) (insert b R) (P i) := by
    obtain ⟨nd,_,⟨u,hu,head⟩,⟨v,hv,last⟩⟩ := hq i
    rw [← mapP i,List.head?_map] at head
    rw [← mapP i,List.getLast?_map] at last
    obtain ⟨u',head',eq⟩ := Option.map_eq_some_iff.mp head
    obtain ⟨v',last',eq'⟩ := Option.map_eq_some_iff.mp last
    exact ⟨List.Nodup.of_map f (mapP i ▸ nd),ch i,⟨u',left.mp (eq ▸ hu),head'⟩,
      ⟨v',right.mp (eq' ▸ hv),last'⟩⟩
  have disP (i j) (ne : i ≠ j) (z) (hi : z ∈ P i) (hj : z ∈ P j) : False :=
    dis i j ne _ (toQ hi) (toQ hj)
  refine ⟨P,fun i => ⟨path i,?_,?_⟩,disP,?_,?_⟩
  · intro z hz h
    apply (props i).2.1 (f z) _ (left.mpr h)
    rw [← mapP i, ← List.map_tail]
    exact List.mem_map_of_mem hz
  · intro z hz h
    apply (props i).2.2 (f z) _ (right.mpr h)
    rw [← mapP i, ← List.map_dropLast]
    exact List.mem_map_of_mem hz
  · by_contra! neg
    have all (i : Fin 2) : x ∈ Q i := by
      obtain ⟨v,h,head⟩ := (path i).2.2.1
      have vl := (mem_insert.mp h).resolve_left (fun e => neg i (e ▸ head))
      have := toQ (List.mem_of_head? head)
      simpa [f,vl] using this
    exact dis 0 1 (by decide) x (all 0) (all 1)
  · by_contra! neg
    have all (i : Fin 2) : y ∈ Q i := by
      obtain ⟨v,h,last⟩ := (path i).2.2.2
      have vr := (mem_insert.mp h).resolve_left (fun e => neg i (e ▸ last))
      have nl : v ∉ L := fun hl => disjoint_left.mp apart hl vr
      have := toQ (List.mem_of_getLast? last)
      simpa [f,nl,vr] using this
    exact dis 0 1 (by decide) y (all 0) (all 1)

end OMA.CycleLinkage
end

section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem walk_with_support {l : List V} (chain : l.IsChain G.Adj)
    {x y : V} (head : l.head? = some x) (last : l.getLast? = some y) :
    ∃ w : G.Walk x y, w.support = l := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp head
  obtain ⟨v,w,hw,hv⟩ := walk_of_chain t x chain
  rw [last] at hv
  cases Option.some.inj hv
  exact ⟨w,hw⟩

/-- Reroute a terminal interval from any vertex other than its last
vertex. Only nonneighbours of its first vertex are skipped. -/
theorem interval_spokes {l : List V} {x a u : V} (simple : l.Nodup)
    (chain : l.IsChain G.Adj) (head : l.head? = some x) (last : l.getLast? = some a)
    (spoke : G.Adj x a) (hu : u ∈ l) (ne : u ≠ a) :
    ∃ w : G.Walk u a, w.IsPath ∧ (∀ z ∈ w.support, z ∈ l) ∧ x ∈ w.support ∧
      ∀ z ∈ l, G.Adj x z → z ∈ w.support := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hu
  have eq : s ++ u::t = (s ++ [u]) ++ t := by simp
  have ht : t ≠ [] := by
    intro e
    rw [e] at last
    simp at last
    exact ne last
  have endT : t.getLast? = some a := by
    rw [eq,List.getLast?_append_of_ne_nil _ ht] at last
    exact last
  obtain ⟨d,v,e,split,adj,skip⟩ := exists_first (G.Adj x) t
    ⟨a,List.mem_of_getLast? endT,spoke⟩
  let left := s ++ [u]
  let right := v :: e
  have parts : s ++ u::t = left ++ (d ++ right) := by simp [left,right,split]
  rw [parts] at simple chain head last
  obtain ⟨ndL,_,dis⟩ := List.nodup_append.mp simple
  have ndR := (List.nodup_append.mp (List.nodup_append.mp simple).2.1).2.1
  have nr : right ≠ [] := List.cons_ne_nil v e
  have nl : left ≠ [] := by simp [left]
  have hl : left.head? = some x := by
    rwa [List.head?_append_of_ne_nil _ nl] at head
  have hr : right.getLast? = some a := by
    rwa [List.getLast?_append_of_ne_nil _ (by simp [right]),List.getLast?_append_of_ne_nil _ nr] at last
  let route := left.reverse ++ right
  have rchain : route.IsChain G.Adj := by
    refine List.isChain_append.mpr ⟨chain_rev chain.left_of_append,
      chain.right_of_append.right_of_append,?_⟩
    intro z hz w hw
    rw [List.getLast?_reverse,hl] at hz
    change some v = some w at hw
    rwa [← Option.some.inj hz, ← Option.some.inj hw]
  have rnd : route.Nodup := List.nodup_append.mpr
    ⟨List.nodup_reverse.mpr ndL,ndR,fun z hz w hw eq => dis z (List.mem_reverse.mp hz)
      w (List.mem_append_right d hw) eq⟩
  have rh : route.head? = some u := by simp [route,left,List.head?_append,List.head?_reverse]
  have rt : route.getLast? = some a := by simpa [route,List.getLast?_append_of_ne_nil _ nr] using hr
  obtain ⟨w,hw⟩ := walk_with_support rchain rh rt
  refine ⟨w,Walk.IsPath.mk' (hw ▸ rnd),?_,?_,?_⟩
  · intro z hz
    rw [hw] at hz
    rw [parts]
    rcases List.mem_append.mp hz with h | h
    · exact List.mem_append_left _ (List.mem_reverse.mp h)
    · exact List.mem_append_right _ (List.mem_append_right _ h)
  · rw [hw]; exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_of_head? hl))
  · intro z hz hadj
    rw [parts] at hz
    rw [hw]
    rcases List.mem_append.mp hz with h | h
    · exact List.mem_append_left _ (List.mem_reverse.mpr h)
    rcases List.mem_append.mp h with h | h
    · exact (skip z h hadj).elim
    · exact List.mem_append_right _ h

theorem interval_priced [DecidableRel G.Adj] {S : Finset V} {l : List V} {x a u : V}
    (simple : l.Nodup) (chain : l.IsChain G.Adj) (head : l.head? = some x)
    (last : l.getLast? = some a) (spoke : G.Adj x a) (hu : u ∈ l) (ne : u ≠ a)
    (covers : ∀ z ∈ S, G.Adj x z → z ∈ l) :
    ∃ w : G.Walk u a, w.IsPath ∧ (∀ z ∈ w.support, z ∈ l) ∧
      (G.neighborFinset x ∩ S).card ≤ w.length := by
  obtain ⟨w,hw,hsub,hx,neighbors⟩ := interval_spokes simple chain head last spoke hu ne
  refine ⟨w,hw,hsub,?_⟩
  have sub : insert x (G.neighborFinset x ∩ S) ⊆ w.support.toFinset := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact List.mem_toFinset.mpr hx
    obtain ⟨adj,mem⟩ := mem_inter.mp hz
    have hadj := (G.mem_neighborFinset ..).mp adj
    exact List.mem_toFinset.mpr (neighbors z (covers z mem hadj) hadj)
  have c := card_le_card sub
  rw [card_insert_of_notMem (by simp),List.toFinset_card_of_nodup hw.support_nodup,
    Walk.length_support] at c
  omega

private theorem start_clear {u v : V} {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  have nd := hp.support_nodup
  rw [← p.cons_tail_support] at nd
  exact (List.nodup_cons.mp nd).1

/-- Close two interval paths with two disjoint connectors. The intervals
may meet at the junction of a trivial connector. -/
theorem connector_cycle_bound {s a b t : V} (left : G.Walk s a) (inner : G.Walk a b)
    (right : G.Walk b t) (outer : G.Walk s t) (hl : left.IsPath) (hi : inner.IsPath)
    (hr : right.IsPath) (ho : outer.IsPath) (A B : Finset V)
    (inA : ∀ z ∈ left.support, z ∈ A) (inB : ∀ z ∈ right.support, z ∈ B)
    (ia : ∀ z ∈ inner.support, z ∈ A → z=a) (ib : ∀ z ∈ inner.support, z ∈ B → z=b)
    (oa : ∀ z ∈ outer.support, z ∈ A → z=s) (ob : ∀ z ∈ outer.support, z ∈ B → z=t)
    (apart : outer.support.Disjoint inner.support) (overlap : ∀ z ∈ A, z ∈ B → z=b)
    {m : ℕ} (hm : 2 ≤ m) (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m) :
    left.length + right.length ≤ m := by
  by_contra! bad
  have li := OMA.CycleIncidence.join_simple hl hi (by
    intro z hz hz'
    exact start_clear hi (ia z (List.mem_of_mem_tail hz') (inA z hz) ▸ hz'))
  have lir := OMA.CycleIncidence.join_simple li hr (by
    intro z hz hz'
    have hB := inB z (List.mem_of_mem_tail hz')
    rcases (left.mem_support_append_iff inner).mp hz with h | h
    · exact start_clear hr (overlap z (inA z h) hB ▸ hz')
    · exact start_clear hr (ib z h hB ▸ hz'))
  let long := (left.append inner).append right
  have dis : long.support.tail.Disjoint outer.reverse.support.tail := by
    intro z hz hz'
    have hOuter : z ∈ outer.support := by simpa using List.mem_of_mem_tail hz'
    have h := List.mem_of_mem_tail hz
    rcases ((left.append inner).mem_support_append_iff right).mp h with h | h
    · rcases (left.mem_support_append_iff inner).mp h with h | h
      · have eq := oa z hOuter (inA z h)
        subst z
        exact start_clear (p := long) lir hz
      · exact apart hOuter h
    · exact start_clear ho.reverse (ob z hOuter (inB z h) ▸ hz')
  have big : 1 < long.length := by dsimp [long]; simp only [Walk.length_append]; omega
  have cycle := lir.isCycle_append ho.reverse dis (Or.inl big)
  have bound := limit _ _ cycle
  simp only [Walk.length_append,Walk.length_reverse] at bound
  omega

end OMA.CycleLinkage
end

section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}

/-- Price the two interval paths on opposite sides of a central segment.
If the boundary vertices coincide the connector at that vertex is trivial. -/
theorem separated_bound (conn : G.IsKConnected 2) (hm : 2 ≤ m)
    (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m)
    (L R : Finset V) (apart : Disjoint L R) {x y a b : V} (hx : x ∈ L) (hy : y ∈ R)
    (mid : G.Walk a b) (outside : ∀ z ∈ mid.support, z ∉ L ∧ z ∉ R)
    {dx dy : ℕ}
    (left : ∀ u ∈ L, ∃ p : G.Walk u a, p.IsPath ∧ (∀ z ∈ p.support, z ∈ insert a L) ∧ dx ≤ p.length)
    (right : ∀ v ∈ R, ∃ p : G.Walk v b, p.IsPath ∧ (∀ z ∈ p.support, z ∈ insert b R) ∧ dy ≤ p.length) :
    dx + dy ≤ m := by
  obtain ⟨P,props,dis,⟨i,hi⟩,⟨j,hj⟩⟩ := anchored_paths conn L R apart hx hy mid outside
  have ha := outside a mid.start_mem_support
  have hb := outside b mid.end_mem_support
  let o : Fin 2 := if i=0 then 1 else 0
  have ne : o ≠ i := by fin_cases i <;> decide
  have ij : j=i ∨ j=o := by fin_cases i <;> fin_cases j <;> decide
  have realize (k : Fin 2) :
      ∃ s t, ∃ w : G.Walk s t, w.support = P k ∧ w.IsPath ∧ s ∈ insert a L ∧ t ∈ insert b R ∧
        (P k).head? = some s ∧ (P k).getLast? = some t ∧
        (∀ z ∈ w.support, z ∈ insert a L → z=s) ∧
        (∀ z ∈ w.support, z ∈ insert b R → z=t) := by
    obtain ⟨⟨nd,chain,⟨s,hs,head⟩,⟨t,ht,last⟩⟩,ta,db⟩ := props k
    obtain ⟨w,hw⟩ := walk_with_support chain head last
    refine ⟨s,t,w,hw,Walk.IsPath.mk' (hw ▸ nd),hs,ht,head,last,?_,?_⟩
    · intro z hz hzA
      rw [hw] at hz
      obtain ⟨l,eq⟩ := List.head?_eq_some_iff.mp head
      rw [eq] at hz ta
      exact (List.mem_cons.mp hz).resolve_right (fun h => ta z h hzA)
    · intro z hz hzB
      rw [hw] at hz
      obtain ⟨l,eq⟩ := List.getLast?_eq_some_iff.mp last
      rw [eq,List.dropLast_concat] at db
      rw [eq,List.mem_append,List.mem_singleton] at hz
      exact hz.resolve_left (fun h => db z h hzB)
  obtain ⟨s₁,t₁,p₁,ep₁,hp₁,hs₁,ht₁,head₁,last₁,ia,ib⟩ := realize i
  obtain ⟨s₀,t₀,p₀,ep₀,hp₀,hs₀,ht₀,head₀,last₀,oa,ob⟩ := realize o
  have sa := Option.some.inj (head₁.symm.trans hi)
  subst s₁
  have apartP : p₀.support.Disjoint p₁.support := by rw [ep₀,ep₁]; exact dis o i ne
  have ns : s₀ ≠ a := fun e => apartP p₀.start_mem_support (e ▸ p₁.start_mem_support)
  have nt : t₀ ≠ t₁ := fun e => apartP p₀.end_mem_support (e ▸ p₁.end_mem_support)
  obtain ⟨lp,hl,lA,dl⟩ := left s₀ ((mem_insert.mp hs₀).resolve_left ns)
  have endB : t₁=b ∨ t₀=b := by
    rcases ij with rfl | rfl
    · exact Or.inl (Option.some.inj (last₁.symm.trans hj))
    · exact Or.inr (Option.some.inj (last₀.symm.trans hj))
  obtain ⟨rp,hr,rB,dr⟩ : ∃ rp : G.Walk t₁ t₀, rp.IsPath ∧
      (∀ z ∈ rp.support, z ∈ insert b R) ∧ dy ≤ rp.length := by
    rcases endB with e | e
    · subst t₁
      obtain ⟨r,hr,hB,hL⟩ := right t₀ ((mem_insert.mp ht₀).resolve_left nt)
      exact ⟨r.reverse,hr.reverse,by simpa using hB,by simpa using hL⟩
    · subst t₀
      exact right t₁ ((mem_insert.mp ht₁).resolve_left nt.symm)
  have overlap (z) (hA : z ∈ insert a L) (hB : z ∈ insert b R) : z=t₁ := by
    rcases mem_insert.mp hA with e | h
    · subst z
      exact ib a p₁.start_mem_support hB
    rcases mem_insert.mp hB with e | h'
    · exact (hb.1 (e ▸ h)).elim
    · exact (disjoint_left.mp apart h h').elim
  exact (Nat.add_le_add dl dr).trans (connector_cycle_bound lp p₁ rp p₀ hl hp₁ hr hp₀
    (insert a L) (insert b R) lA rB ia ib oa ob apartP overlap hm limit)

/-- The terminal intervals in an ordered path-neighbourhood configuration. -/
theorem endpoint_of_split [DecidableRel G.Adj] (conn : G.IsKConnected 2) (hm : 2 ≤ m)
    (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m)
    {x y a b : V} (p : G.Walk x y) (hp : p.IsPath) (L M R : List V)
    (eq : p.support = L ++ M ++ R) (leftHead : L.head? = some x)
    (rightLast : R.getLast? = some y) (first : M.head? = some a) (last : M.getLast? = some b)
    (xa : G.Adj x a) (yb : G.Adj y b)
    (xNeighbors : ∀ z ∈ p.support, G.Adj x z → z ∈ L ++ [a])
    (yNeighbors : ∀ z ∈ p.support, G.Adj y z → z ∈ R.reverse ++ [b]) :
    (G.neighborFinset x ∩ p.support.toFinset).card +
      (G.neighborFinset y ∩ p.support.toFinset).card ≤ m := by
  have simple := hp.support_nodup
  have chain := p.isChain_adj_support
  rw [eq] at simple chain
  have midSimple := (List.nodup_append.mp (List.nodup_append.mp simple).1).2.1
  have midChain := chain.left_of_append.right_of_append
  obtain ⟨mid,em⟩ := walk_with_support midChain first last
  have outside (z) (hz : z ∈ mid.support) : z ∉ L.toFinset ∧ z ∉ R.toFinset := by
    rw [em] at hz
    exact ⟨fun hl => (List.nodup_append.mp (List.nodup_append.mp simple).1).2.2
      z (List.mem_toFinset.mp hl) z hz rfl,
      fun hr => (List.nodup_append.mp simple).2.2 z (List.mem_append_right _ hz)
        z (List.mem_toFinset.mp hr) rfl⟩
  have apart : Disjoint L.toFinset R.toFinset := disjoint_left.mpr fun z hl hr =>
    (List.nodup_append.mp simple).2.2 z (List.mem_append_left _ (List.mem_toFinset.mp hl))
      z (List.mem_toFinset.mp hr) rfl
  apply separated_bound conn hm limit L.toFinset R.toFinset apart
    (List.mem_toFinset.mpr (List.mem_of_head? leftHead))
    (List.mem_toFinset.mpr (List.mem_of_getLast? rightLast)) mid outside
  · intro u hu
    obtain ⟨t,hM⟩ := List.head?_eq_some_iff.mp first
    have pre : L ++ [a] <+: L ++ M ++ R := ⟨t ++ R,by simp [hM]⟩
    have hd : (L ++ [a]).head? = some x := by simp [List.head?_append,leftHead]
    obtain ⟨w,hw,sub,deg⟩ := interval_priced (G := G) (simple.sublist pre.sublist)
      (chain_pre chain pre) hd (by simp) xa (List.mem_append_left [a] (List.mem_toFinset.mp hu))
      (fun e => (outside a mid.start_mem_support).1 (e ▸ hu))
      (fun z hz hadj => xNeighbors z (List.mem_toFinset.mp hz) hadj)
    exact ⟨w,hw,fun z hz => by simpa [or_comm] using sub z hz,deg⟩
  · intro v hv
    obtain ⟨t,hM⟩ := List.getLast?_eq_some_iff.mp last
    have suf : b :: R <:+ L ++ M ++ R := ⟨L ++ t,by simp [hM,List.append_assoc]⟩
    have nd := List.nodup_reverse.mpr (simple.sublist suf.sublist)
    have ch := chain_rev (chain_sub chain suf.isInfix)
    have hd : (R.reverse ++ [b]).head? = some y := by
      simp [List.head?_append,List.head?_reverse,rightLast]
    obtain ⟨w,hw,sub,deg⟩ := interval_priced (G := G) (by simpa using nd) (by simpa using ch)
      hd (by simp) yb (List.mem_append_left [b] (List.mem_reverse.mpr (List.mem_toFinset.mp hv)))
      (fun e => (outside b mid.end_mem_support).2 (e ▸ hv))
      (fun z hz hadj => yNeighbors z (List.mem_toFinset.mp hz) hadj)
    exact ⟨w,hw,fun z hz => by simpa [or_comm] using sub z hz,deg⟩

end OMA.CycleLinkage
end

section
open SimpleGraph Finset OMA.BondyK

namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}

/-- The two terminal neighbourhoods of a simple path in a two-connected
graph with bounded circumference satisfy the Pósa–Kopylov inequality. -/
theorem endpoint_bound [DecidableRel G.Adj] (conn : G.IsKConnected 2) (hm : 2 ≤ m)
    (limit : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ m) : EndpointBound G m := by
  classical
  intro x y p hp large
  let l := p.support
  let f := fun i => l.getD i x
  have len : l.length = p.length+1 := p.length_support
  have plen : 2 ≤ p.length := by rw [Walk.length_support] at large; omega
  have atIndex (i : ℕ) (h : i ≤ p.length) : f i = p.getVert i := by
    change p.support.getD i x = _
    rw [List.getD_eq_getElem _ _ (by rw [Walk.length_support]; omega), ← p.getVert_eq_support_getElem h]
  have head : l.head? = some x := by change p.support.head? = some x; rw [← p.cons_tail_support]; rfl
  have last : l.getLast? = some y :=
    (List.getLast?_eq_some_getLast p.support_ne_nil).trans (by rw [Walk.getLast_support])
  have f0 : f 0 = x := (atIndex 0 (by omega)).trans p.getVert_zero
  have fn : f p.length = y := (atIndex _ le_rfl).trans p.getVert_length
  let X := (range l.length).filter (fun i => G.Adj x (f i))
  let Y := (range l.length).filter (fun i => G.Adj y (f i))
  have inX {i} : i ∈ X ↔ i < l.length ∧ G.Adj x (f i) := by simp [X]
  have inY {i} : i ∈ Y ↔ i < l.length ∧ G.Adj y (f i) := by simp [Y]
  have firstStep : 1 ∈ X := inX.mpr ⟨by omega,by
    rw [← f0,atIndex _ (by omega),atIndex _ (by omega)]
    exact p.adj_getVert_succ (by omega)⟩
  have lastStep : p.length-1 ∈ Y := inY.mpr ⟨by omega,by
    rw [atIndex _ (by omega)]
    have e := p.adj_getVert_succ (show p.length-1 < p.length by omega)
    rw [show p.length-1+1=p.length by omega] at e
    simpa only [p.getVert_length] using e.symm⟩
  let a := X.max' ⟨_,firstStep⟩
  let b := Y.min' ⟨_,lastStep⟩
  have ax : a ∈ X := max'_mem ..
  have by' : b ∈ Y := min'_mem ..
  obtain ⟨an,xa⟩ := inX.mp ax
  obtain ⟨bn,yb⟩ := inY.mp by'
  have a0 : 0 < a := le_max' _ _ firstStep
  have bl : b < p.length := (min'_le _ _ lastStep).trans_lt (by omega)
  by_cases cross : b < a
  · apply endpoint_of_crossing hm limit p hp large
    refine ⟨b,a-1,by omega,by omega,yb.symm,?_⟩
    rwa [show a-1+1=a by omega]
  have ab : a ≤ b := by omega
  let L := l.take a
  let M := (l.drop a).take (b-a+1)
  let R := l.drop (b+1)
  have eq : p.support = L ++ M ++ R := by
    change l = l.take a ++ (l.drop a).take (b-a+1) ++ l.drop (b+1)
    rw [List.append_assoc,show b+1=a+(b-a+1) by omega,← List.drop_drop,
      List.take_append_drop,List.take_append_drop]
  have hL : L.head? = some x := by simp [L,List.head?_take,Nat.ne_of_gt a0,head]
  have hR : R.getLast? = some y := by
    rw [List.getLast?_drop,if_neg (by omega : ¬l.length ≤ b+1)]
    exact last
  have hM : M.head? = some (f a) := by
    simp only [M,List.head?_take,Nat.add_one_ne_zero,if_false,List.head?_drop]
    exact getElem?_getD an
  have eM : M.getLast? = some (f b) := by
    rw [List.getLast?_eq_getElem?]
    simp only [M,List.length_take,List.length_drop,List.getElem?_take,List.getElem?_drop]
    rw [show min (b-a+1) (l.length-a)=b-a+1 by omega,if_pos (by omega),
      show a + (b-a+1-1) = b by omega]
    exact getElem?_getD bn
  apply endpoint_of_split conn hm limit p hp L M R eq hL hR hM eM xa yb
  · intro z hz adj
    obtain ⟨i,hi,ei⟩ := exists_getD (d := x) hz
    change i < l.length at hi
    change f i = z at ei
    have ix : i ∈ X := inX.mpr ⟨hi,by rwa [ei]⟩
    have le : i ≤ a := le_max' _ _ ix
    change z ∈ l.take a ++ [l.getD a x]
    rw [← take_succ_getD an]
    have bound : i < (l.take (a+1)).length := by simp; omega
    have mem := List.getElem_mem (l := l.take (a+1)) bound
    rw [List.getElem_take,← List.getD_eq_getElem (d := x)] at mem
    exact ei ▸ mem
  · intro z hz adj
    obtain ⟨i,hi,ei⟩ := exists_getD (d := x) hz
    change i < l.length at hi
    change f i = z at ei
    have iy : i ∈ Y := inY.mpr ⟨hi,by rwa [ei]⟩
    have le : b ≤ i := min'_le _ _ iy
    have bound : i-b < (l.drop b).length := by simp; omega
    have mem := List.getElem_mem (l := l.drop b) bound
    rw [List.getElem_drop,← List.getD_eq_getElem (d := x),show b+(i-b)=i by omega] at mem
    have mem : z ∈ l.drop b := ei ▸ mem
    rw [drop_getD (d := x) bn] at mem
    simpa [R,f,List.mem_append,or_comm] using mem

end OMA.CycleLinkage
end

section
open SimpleGraph Finset

namespace OMA.CycleIncidence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Round 17 on an arbitrary longest cycle of a two-connected block.
The linkage is chosen once, before the labels and the charges. -/
theorem block_incidence (B : SimpleGraph V) [DecidableRel B.Adj] {v : V} (Q : B.Walk v v)
    (cycle : Q.IsCycle) (hm : 4 ≤ Q.length) (longest : B.circumference = Q.length)
    (conn : B.IsKConnected 2) :
    ∃ a : Arms B (cycleRoots Q cycle), (∑ v ∈ a.reps, B.degree v) ≤ Q.length^2 ∧
      ∀ {t : ℕ} (A U : Fin t → Finset V) (g : Fin t → ℕ) (charge : V → ℕ) (δ loss : ℕ),
        (∀ i, ∃ w ∈ U i, ∃ x ∈ A i, w ≠ x) →
        (∀ i, ∀ w ∈ U i, ∀ x ∈ A i, ∀ p : B.Walk w x, p.IsPath → p.length ≤ g i) →
        (∑ v ∈ a.reps, charge v ≤ loss) →
        (∀ v ∈ a.reps, δ ≤ B.degree v + charge v +
          ∑ i : Fin t, (if v ∈ A i then 1 else 0)) →
        let missing := ∑ i, (a.reps \ A i).card
        (∑ i, 2*(Q.length - g i - 1)) ≤ missing ∧
        missing + Q.length*δ ≤ t*Q.length + Q.length^2 + loss := by
  obtain ⟨a,bill,rows⟩ := detour_incidence B Q cycle hm longest conn
    (fun X _ _ connected cap => OMA.CycleLinkage.endpoint_bound connected (by omega) cap)
  refine ⟨a,by omega,?_⟩
  intro t A U g charge δ loss dist bounds cost degrees
  obtain ⟨lo,hi⟩ := rows A U g charge δ loss dist bounds cost degrees
  exact ⟨lo,by omega⟩

/-- Order contradiction in the long-block regime. Each retained transition
is priced by its own path bound. Both incidence rows use the same tips. -/
theorem long_block_order (B : SimpleGraph V) [DecidableRel B.Adj] {v : V} (Q : B.Walk v v)
    (cycle : Q.IsCycle) (longest : B.circumference = Q.length) (conn : B.IsKConnected 2)
    {k t δ c n r s : ℕ} (hk : 4 ≤ k) (km : k ≤ Q.length) (kt : k ≤ t)
    (long : δ+1 ≤ Q.length+k) (A U : Fin t → Finset V) (g : Fin t → ℕ)
    (distinct : ∀ i, ∃ w ∈ U i, ∃ x ∈ A i, w ≠ x)
    (bounds : ∀ i, ∀ w ∈ U i, ∀ x ∈ A i, ∀ p : B.Walk w x, p.IsPath → p.length ≤ g i)
    (charges : ∀ T : Finset V, ∃ charge : V → ℕ, (∑ z ∈ T, charge z) ≤ r+s ∧
      ∀ z ∈ T, δ ≤ B.degree z + charge z + ∑ i, (if z ∈ A i then 1 else 0))
    (arcs : (∑ i, (g i + 2)) + 2*s ≤ c) (order : c + Fintype.card V + r ≤ n)
    (fan : ∀ i, Fintype.card V*(δ+2) ≤ Fintype.card V*(g i+2+t)+r+s) :
    (k+1)*δ < n+k*(k-1) := by
  classical
  let m := Q.length
  let b := Fintype.card V
  let L := fun i => g i+2
  let short := univ.filter (fun i => L i < k)
  have mcard : m ≤ b := by
    have le := cycle.support_nodup.length_le_card
    rw [List.length_tail,Walk.length_support] at le
    simpa [m,b] using le
  have sk {i} : i ∈ short ↔ L i < k := by simp [short]
  change δ+1 ≤ m+k at long
  change k ≤ m at km
  change (∑ i, L i) + 2*s ≤ c at arcs
  change c+b+r ≤ n at order
  change ∀ i, b*(δ+2) ≤ b*(L i+t)+r+s at fan
  by_cases few : short.card ≤ k
  · obtain ⟨K,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ short) few
      (by simpa using kt : k ≤ (univ : Finset (Fin t)).card)
    have hpart := sum_le_sum (s := K) (fun i _ => fan i)
    have hrest := sum_le_sum (s := univ \ K) (f := fun _ => k) (g := L) (fun i hi => by
      have h : i ∉ short := fun h => (mem_sdiff.mp hi).2 (sub h)
      exact le_of_not_gt (fun h' => h (sk.mpr h')))
    simp only [sum_const,size,nsmul_eq_mul,Nat.cast_id,Nat.mul_add,sum_add_distrib,
      ← Finset.mul_sum] at hpart
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset (subset_univ K),
      card_univ,Fintype.card_fin,size] at hrest
    have split := sum_sdiff (f := L) (subset_univ K)
    have hkb : k ≤ b := km.trans mcard
    have hkr := Nat.mul_le_mul_right r hkb
    have hks := Nat.mul_le_mul_right s hkb
    have pos : b*(δ+1) ≤ b*(b+k) := Nat.mul_le_mul_left _ (by omega)
    have hr := Nat.mul_le_mul_left b hrest
    have up := Nat.mul_le_mul_left b (show (∑ i, L i)+2*s+b+r ≤ n by omega)
    have tk : t-k+k=t := by omega
    have kk : k-1+1=k := by omega
    by_contra! fail
    have fail' := Nat.mul_le_mul_left b fail
    have bpos : 0 < b := by omega
    nlinarith only [hpart, hr, up, fail', hkr, hks, pos, bpos,
      congrArg (b*·) split, congrArg (fun z => b*k*z) tk,
      congrArg (fun z => b*k*z) kk]
  · obtain ⟨a,_,compare⟩ := block_incidence B Q cycle (by omega : 4 ≤ m) longest conn
    obtain ⟨charge,hcost,hdeg⟩ := charges a.reps
    obtain ⟨low,upper⟩ := compare A U g charge δ (r+s) distinct bounds hcost hdeg
    let P := ∑ i, (a.reps \ A i).card
    let D := ∑ i, (k-L i)
    change (∑ i, 2*(m-g i-1)) ≤ P at low
    change P+m*δ ≤ t*m+m^2+(r+s) at upper
    have per (i) : (if i ∈ short then 2*(m-k+1) else 0) + 2*(k-L i) ≤ 2*(m-g i-1) := by
      by_cases h : i ∈ short
      · have := sk.mp h
        dsimp [L] at *
        rw [if_pos h]; omega
      · have : k ≤ L i := le_of_not_gt (fun e => h (sk.mpr e))
        simp [h,Nat.sub_eq_zero_of_le this]
    have count := (sum_le_sum (s := univ) (fun i _ => per i)).trans low
    simp only [sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
      sum_const,nsmul_eq_mul,Nat.cast_id] at count
    have row : short.card*(2*(m-k+1)) + 2*D ≤ P := by dsimp [D]; nlinarith only [count]
    have cap := sum_le_sum (s := univ) (f := fun _ => k) (g := fun i => L i+(k-L i))
      (fun i _ => by omega)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,sum_add_distrib] at cap
    change t*k ≤ (∑ i,L i) + D at cap
    have Jt : short.card ≤ t := by simpa using card_le_card (subset_univ short)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < short.card by omega)
    obtain ⟨w,hw,x,hx,ne⟩ := distinct i
    have half := half_cycle (cycleRoots Q cycle) Q cycle rfl (cycleRoots_cover Q cycle) conn ne (g i)
      (bounds i w hw x hx)
    have le2 : m ≤ 2*k := by have si := sk.mp hi; change g i + 2 < k at si; change m ≤ 2*g i at half; omega
    have len : t*k+2*s+b+r ≤ n+D := by omega
    have h1 := Int.mul_nonneg (show (0:ℤ) ≤ 2*k-m by omega)
      (show (0:ℤ) ≤ (t:ℤ)-δ+m-2 by omega)
    have h2 := Int.mul_nonneg (show (0:ℤ) ≤ (m:ℤ)-k+1 by omega)
      (show (0:ℤ) ≤ (short.card:ℤ)-k-1 by omega)
    have km' : k ≤ m := km
    have kk : 1 ≤ k := by omega
    zify [km',kk] at row upper len ⊢
    nlinarith only [h1,h2,row,upper,len,show (m:ℤ) ≤ b by exact_mod_cast mcard,
      show (δ:ℤ)+1 ≤ m+k by exact_mod_cast long,
      show (0:ℤ) ≤ r by positivity,show (0:ℤ) ≤ s by positivity]

end OMA.CycleIncidence
end

section
open SimpleGraph Finset OMA.BondyK
namespace OMA.CycleLinkage
variable {V : Type*} [DecidableEq V] [Fintype V] {m : ℕ} {G : SimpleGraph V}

private theorem core_sum_order (m M a : ℕ) (hsize : M + a = m + 1)
    (ha : 2 ≤ a) (hgap : 2*a+1 ≤ m) :
    (∑ i ∈ range m, ceiling m M a i) + m ≤ m*m+3 := by
  let d := a - 1
  let b := M - d
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hb : 3 ≤ b := by dsimp [b, d]; omega
  have hM : M = d + b := by dsimp [b, d]; omega
  have hm : m = (d + b) + d := by dsimp [b, d]; omega
  have ha' : a = d + 1 := by dsimp [d]; omega
  have small (i : ℕ) (hi : i ∈ range d) : ceiling m M a i = a+i := by
    rw [ceiling, if_pos (by have := mem_range.mp hi; omega)]
  have middle (i : ℕ) (hi : i ∈ range b) : ceiling m M a (d+i) = m := by
    have hi' := mem_range.mp hi
    rw [ceiling, if_neg (by omega)]
    omega
  have large (i : ℕ) (_ : i ∈ range d) : ceiling m M a ((d+b)+i) = a+(d+b)+i := by
    rw [ceiling, if_neg (by omega)]
    omega
  have splitSum : (∑ i ∈ range m, ceiling m M a i) =
      ((∑ i ∈ range d, (a+i)) + (∑ _i ∈ range b, m)) +
      (∑ i ∈ range d, (a+(d+b)+i)) := by
    conv_lhs => arg 1; rw [hm]
    rw [sum_range_add, sum_range_add]
    rw [sum_congr rfl small, sum_congr rfl middle, sum_congr rfl large]
  rw [splitSum]
  simp only [sum_shift, sum_const, card_range, nsmul_eq_mul]
  have gauss := Finset.sum_range_id_mul_two d
  have sub : d-1+1=d := by omega
  have saving : 0 ≤ ((d:ℤ)-1)*((b:ℤ)-3) := mul_nonneg (by omega) (by omega)
  rw [ha',hm]
  zify at gauss ⊢
  rw [show ((d-1:ℕ):ℤ) = d-1 by omega] at gauss
  nlinarith only [gauss,saving]

private theorem clamp_last {f : Fin m → ℕ} (σ : Equiv.Perm (Fin m)) (price : ℕ → ℕ)
    (hm : 0 < m) {b : ℕ} (h : ∀ i, f i ≤ price (σ i).val) (bound : ∀ i, f i < b) :
    (∑ i, f i) + price (m-1) + 1 ≤ (∑ j ∈ range m, price j) + b := by
  let j : Fin m := ⟨m-1,by omega⟩
  let i := σ.symm j
  have eq : σ i = j := σ.apply_symm_apply j
  have le := sum_le_sum (s := univ.erase i) (fun k _ => h k)
  have lf := sum_erase_add (s := univ) (a := i) f (mem_univ i)
  have rt := sum_erase_add (s := univ) (a := i) (fun k => price (σ k).val) (mem_univ i)
  rw [Equiv.sum_comp σ (fun k : Fin m => price k.val),Fin.sum_univ_eq_sum_range,eq] at rt
  have bi := bound i
  change _ + price (m-1) = _ at rt
  omega

private theorem priced_by_order (hm : 4 ≤ m) (extra : m < Fintype.card V) [DecidableRel G.Adj] (root : Fin m ↪ V)
    (structureBound :
      (∀ W : Finset V, W.Nonempty → ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ m/2) ∨
      ∃ (A : Finset V) (a : ℕ), A.card + a = m + 1 ∧ 2 ≤ a ∧ 2*a+1 ≤ m ∧
        (∀ W : Finset V, ¬ W ⊆ A →
          ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ a) ∧
        ∀ y ∉ A, ((G.neighborFinset y) ∩ A).card ≤ a) :
    ∃ (tip : Fin m → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      (∑ i, G.degree (tip i)) + 3*m ≤ m*m + 2*Fintype.card V := by
  rcases structureBound with empty | ⟨A, a, size, ha, gap, peel, ext⟩
  · obtain ⟨σ, tip, arm, paths, sep, bounds⟩ := degeneracy_linkage root (m/2) empty
    refine ⟨tip,arm,paths,sep,?_⟩
    have limit := clamp_last σ (fun j => m/2+j) (by omega) bounds (fun i => G.degree_lt_card_verts (tip i))
    have total := empty_sum m
    omega
  · obtain ⟨σ,tip,arm,paths,sep,bounds⟩ := core_linkage root A a peel ext
    refine ⟨tip,arm,paths,sep,?_⟩
    have lim := clamp_last σ (ceiling m A.card a) (by omega) bounds (fun i => G.degree_lt_card_verts (tip i))
    have total := core_sum_order m A.card a size ha gap
    have last : ceiling m A.card a (m-1) = a+(m-1) := by
      rw [ceiling,if_neg (by omega)]
      omega
    rw [last] at lim
    omega

/-- If a path exceeds the circumference bound, maximizing its order makes both
full endpoint degrees available in the endpoint inequality. -/
theorem circumference_ge_four (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.IsKConnected 2)
    {x y : V} (p : G.Walk x y) (path : p.IsPath) (four : 4 ≤ p.support.length)
    (cap : ∀ v (q : G.Walk v v), q.IsCycle → q.length ≤ 3) : False := by
  classical
  let possible (n : ℕ) := ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ w.support.length=n
  let n := Nat.findGreatest possible (Fintype.card V)
  have witness : possible p.support.length := ⟨x,y,p,path,rfl⟩
  obtain ⟨u,v,w,hw,len⟩ := Nat.findGreatest_spec (P := possible) path.support_nodup.length_le_card witness
  have big : 4≤n := four.trans (Nat.le_findGreatest path.support_nodup.length_le_card witness)
  have on {a b} (q : G.Walk a b) (hq : q.IsPath) (long : q.support.length=n) :
      G.neighborFinset a ⊆ q.support.toFinset := by
    intro z hz
    by_contra! missing
    have away : z ∉ q.support := by simpa using missing
    let r := q.cons ((G.mem_neighborFinset a z).mp hz).symm
    have hr : r.IsPath := by
      change (q.cons _).IsPath
      rw [Walk.cons_isPath_iff]; exact ⟨hq,away⟩
    have bound : r.support.length ≤ n := Nat.le_findGreatest hr.support_nodup.length_le_card
      (show possible _ from ⟨_,_,r,hr,rfl⟩)
    change (_::q.support).length ≤ n at bound
    simp [long] at bound
  have left := on w hw len
  have right := on w.reverse hw.reverse (by simpa using len)
  simp only [Walk.support_reverse,List.toFinset_reverse] at right
  have sum := endpoint_bound conn (by decide : 2≤3) cap u v w hw (by omega)
  change ((G.neighborFinset u) ∩ w.support.toFinset).card +
    ((G.neighborFinset v) ∩ w.support.toFinset).card ≤ 3 at sum
  rw [inter_eq_left.mpr left,inter_eq_left.mpr right,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at sum
  have := degree_floor G conn u
  have := degree_floor G conn v
  omega

/-- Transfer the endpoint peeling bounds from an edge-maximal supergraph to
the original graph at any prescribed upper bound on cycle length. -/
theorem deletion_orders (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (hm : 4 ≤ m) (extra : m < Fintype.card V) (conn : G.IsKConnected 2)
    (limit : ∀ v (q : G.Walk v v), q.IsCycle → q.length ≤ m) :
    (∀ W : Finset V, W.Nonempty → ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ m/2) ∨
    ∃ (A : Finset V) (a : ℕ), A.card + a = m + 1 ∧ 2 ≤ a ∧ 2*a+1 ≤ m ∧
      (∀ W : Finset V, ¬ W ⊆ A → ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ a) ∧
      ∀ y ∉ A, ((G.neighborFinset y) ∩ A).card ≤ a := by
  classical
  obtain ⟨X, sub, cap, saturated⟩ := saturate G limit
  have cx := conn_mono sub conn
  have covers := peeling_dichotomy X hm extra (degree_floor X cx) saturated (endpoint_bound cx (by omega) cap)
  have mono (x : V) (W : Finset V) : inside G x W ≤ inside X x W := by
    apply card_le_card
    intro y hy
    obtain ⟨hy, hw⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨(X.mem_neighborFinset x y).mpr (sub ((G.mem_neighborFinset x y).mp hy)), hw⟩
  rcases covers with empty | ⟨A,a,size,ha,gap,peel,ext⟩
  · left
    intro W hw
    obtain ⟨x,hx,h⟩ := empty W hw
    exact ⟨x,hx,(mono ..).trans h⟩
  · right
    refine ⟨A,a,size,ha,gap,?_,fun y hy => (mono ..).trans (ext y hy)⟩
    intro W hw
    obtain ⟨x,hx,h⟩ := peel W hw
    exact ⟨x,hx,(mono ..).trans h⟩

theorem arms_by_order (G : SimpleGraph V) [DecidableRel G.Adj]
    (root : Fin m ↪ V) (hm : 4 ≤ m) (longest : G.circumference = m)
    (conn : G.IsKConnected 2)
    :
    ∃ (tip : Fin m → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      (∑ i, G.degree (tip i)) + 3*m ≤ m*m + 2*Fintype.card V := by
  classical
  by_cases extra : m < Fintype.card V
  swap
  · refine ⟨root, fun _ => .nil, fun _ => Walk.IsPath.nil, ?_, ?_⟩
    · intro i j h z hz hz'
      simp only [Walk.support_nil, List.mem_singleton] at hz hz'
      exact h (root.injective (hz.symm.trans hz'))
    · have deg (i : Fin m) : G.degree (root i) ≤ m-1 := by
        have := G.degree_lt_card_verts (root i)
        omega
      have sum := Finset.sum_le_sum (s := univ) (fun i _ => deg i)
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at sum
      have hm' : m-1+1=m := by omega
      have equal := congrArg (fun i : ℕ => m*i) hm'
      simp only [Nat.mul_add, Nat.mul_one] at equal
      have card := Fintype.card_le_of_embedding root
      rw [Fintype.card_fin] at card
      omega
  exact priced_by_order hm extra root (deletion_orders G hm extra conn (limit_of_longest G m longest))

end OMA.CycleLinkage
end

section
open SimpleGraph Finset

namespace OMA.CycleIncidence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Charging the largest rank at most the block order minus one absorbs
the contribution of the vertices outside the cycle. Summing the incidence
lower bound on every arc then suffices for intermediate cycle lengths. -/
theorem intermediate_block_order (B : SimpleGraph V) [DecidableRel B.Adj] {v : V}
    (Q : B.Walk v v) (cycle : Q.IsCycle) (longest : B.circumference = Q.length)
    (conn : B.IsKConnected 2) {k t δ c n r s : ℕ} (hk : 4 ≤ k) (km : k ≤ Q.length)
    (kt : k ≤ t) (cap : Q.length ≤ 2*k+2) (long : δ+1 ≤ Q.length+k)
    (A U : Fin t → Finset V) (g : Fin t → ℕ)
    (distinct : ∀ i, ∃ w ∈ U i, ∃ x ∈ A i, w ≠ x)
    (bounds : ∀ i, ∀ w ∈ U i, ∀ x ∈ A i, ∀ p : B.Walk w x, p.IsPath → p.length ≤ g i)
    (charges : ∀ T : Finset V, ∃ charge : V → ℕ, (∑ z ∈ T, charge z) ≤ r+s ∧
      ∀ z ∈ T, δ ≤ B.degree z + charge z + ∑ i, (if z ∈ A i then 1 else 0))
    (arcs : (∑ i, (g i+2)) + 2*s ≤ c) (order : c+Fintype.card V+r ≤ n) :
    (k+1)*δ < n+k*(k-1) := by
  classical
  let m := Q.length
  let b := Fintype.card V
  let root := cycleRoots Q cycle
  obtain ⟨tip,p,path,sep,bill⟩ := OMA.CycleLinkage.arms_by_order B root (by omega) longest conn
  let a : Arms B root := ⟨tip,p,path,sep⟩
  let cost := ∑ z ∈ a.reps, B.degree z
  have price : cost + 3*m ≤ m*m+2*b := by
    dsimp only [cost,Arms.reps]
    rw [sum_image (fun _ _ _ _ eq => a.tip_injective eq)]
    exact bill
  obtain ⟨charge,loss,degrees⟩ := charges a.reps
  have upper := (shared_count a A charge δ cost (r+s) (fun _ => 0) le_rfl loss degrees
    (fun _ => .inl rfl)).2
  let P := ∑ i, (a.reps \ A i).card
  change P+m*δ ≤ t*m+cost+(r+s) at upper
  have per (i) : 2*(m+1) ≤ 2*(g i+2)+(a.reps \ A i).card := by
    by_cases h : g i < m
    · have miss := missing_for_labels root a Q cycle rfl (cycleRoots_cover Q cycle)
        conn (A i) (U i) (g i) h (distinct i) (bounds i)
      change 2*(m-g i-1) ≤ _ at miss
      omega
    · omega
  have sum := sum_le_sum (s := univ) (fun i _ => per i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,
    ← mul_sum] at sum
  let S := ∑ i, (g i+2)
  have sum' : t*(2*(m+1)) ≤ 2*S+P := by
    simpa only [S,P,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using sum
  change S+2*s ≤ c at arcs
  change c+b+r ≤ n at order
  have monotone := Nat.mul_le_mul_right (m+2) kt
  have excess := Int.mul_nonneg (show (0:ℤ) ≤ 2*k+2-m by omega)
    (show (0:ℤ) ≤ (m:ℤ)+k-1-δ by omega)
  have kk : 1 ≤ k := by omega
  zify [kk] at upper price sum' arcs order monotone ⊢
  nlinarith only [upper,price,sum',arcs,order,monotone,excess,
    show (0:ℤ) ≤ r by positivity,show (0:ℤ) ≤ s by positivity]

end OMA.CycleIncidence
end

section
open SimpleGraph Finset
namespace OMA.CycleIncidence

def nextContact {N : ℕ} (i : Fin N) : Fin N :=
  ⟨(i.val+1)%N,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem next_closed {N : ℕ} (P : Fin N → Prop) (step : ∀ i, P i → P (nextContact i))
    {i : Fin N} (hi : P i) : ∀ j, P j := by
  have hn := Nat.zero_lt_of_lt i.isLt
  let atStep (d : ℕ) : Fin N := ⟨(i.val+d)%N,Nat.mod_lt _ hn⟩
  have reach : ∀ d, P (atStep d) := by
    intro d
    induction d with
    | zero => simpa [atStep,Nat.mod_eq_of_lt i.isLt] using hi
    | succ d ih =>
      have eq : nextContact (atStep d) = atStep (d+1) := by
        apply Fin.ext
        simp [nextContact,atStep,Nat.mod_add_mod,Nat.add_assoc]
      exact eq ▸ step _ ih
  intro j
  have eq : atStep (N-i.val+j.val) = j := by
    apply Fin.ext
    change (i.val+(N-i.val+j.val))%N=j.val
    rw [show i.val+(N-i.val+j.val)=j.val+N by have := i.isLt; omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]
  exact eq ▸ reach _

private def transition {V : Type*} [DecidableEq V] {N : ℕ} (A : Fin N → Finset V) (i : Fin N) :=
    ∃ w ∈ A (nextContact i), ∃ x ∈ A i, w ≠ x

private theorem repeated_label {V : Type*} [DecidableEq V] {N : ℕ} {A : Fin N → Finset V}
    (nonempty : ∀ i, (A i).Nonempty) {i} (bad : ¬transition A i) {x} (hx : x ∈ A i) :
    A i = {x} ∧ A (nextContact i) = {x} := by
  obtain ⟨w,hw⟩ := nonempty (nextContact i)
  have same {z v} (hz : z ∈ A (nextContact i)) (hv : v ∈ A i) : z=v := by
    by_contra ne
    exact bad ⟨z,hz,v,hv,ne⟩
  have wx := same hw hx
  refine ⟨eq_singleton_iff_unique_mem.mpr ⟨hx,fun v hv => (same hw hv).symm.trans wx⟩,
    eq_singleton_iff_unique_mem.mpr ⟨wx ▸ hw,fun z hz => same hz hx⟩⟩

/-- A matching of distinct marked roots and contacts survives deletion
of the repeated singleton transitions in cyclic order. -/
theorem retained_matching {V : Type*} [DecidableEq V] {N k : ℕ} (A : Fin N → Finset V)
    (nonempty : ∀ i, (A i).Nonempty) (hk : 2 ≤ k) (root : Fin k ↪ V)
    (mark : Fin k ↪ Fin N) (hit : ∀ i, root i ∈ A (mark i)) :
    ∃ f : Fin k ↪ Fin N, ∀ i, transition A (f i) := by
  classical
  have chooseOne (i : Fin k) : ∃ j, transition A j ∧ root i ∈ A j ∧
      (A j = {root i} ∨ j=mark i) := by
    by_cases use : transition A (mark i)
    · exact ⟨_,use,hit i,Or.inr rfl⟩
    have eq := (repeated_label nonempty use (hit i)).1
    by_contra! none
    have keep (z : Fin N) (hz : A z = {root i}) : A (nextContact z) = {root i} := by
      have hmem : root i ∈ A z := hz ▸ mem_singleton_self _
      by_cases good : transition A z
      · exact (none z good hmem |>.1 hz).elim
      · exact (repeated_label nonempty good hmem).2
    have all := next_closed (fun z => A z = {root i}) keep eq
    let other : Fin k := if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have diff : other ≠ i := by
      intro e
      have val := congrArg Fin.val e
      dsimp [other] at val
      split at val <;> simp_all
    have h := hit other
    rw [all] at h
    exact diff (root.injective (mem_singleton.mp h))
  choose f hgood mem which using chooseOne
  refine ⟨⟨f,?_⟩,hgood⟩
  intro i j same
  rcases which i with h | h
  · have hh := mem j
    rw [← same,h,mem_singleton] at hh
    exact (root.injective hh).symm
  rcases which j with h' | h'
  · have hh := mem i
    rw [same,h',mem_singleton] at hh
    exact root.injective hh
  · exact mark.injective (h.symm.trans (same.trans h'))

/-- The order bound before cyclic compression. An omitted label costs
at most one incidence across the entire representative set. -/
theorem contact_order {V : Type*} [Fintype V] [DecidableEq V] (B : SimpleGraph V)
    [DecidableRel B.Adj] {v : V} (Q : B.Walk v v) (cycle : Q.IsCycle)
    (longest : B.circumference = Q.length) (conn : B.IsKConnected 2)
    {k N δ c n r : ℕ} (hk : 4 ≤ k) (km : k ≤ Q.length) (cap : Q.length ≤ 2*k+2)
    (long : δ+1 ≤ Q.length+k) (A : Fin N → Finset V) (nonempty : ∀ i, (A i).Nonempty)
    (root : Fin k ↪ V) (mark : Fin k ↪ Fin N) (hit : ∀ i, root i ∈ A (mark i))
    (g : Fin N → ℕ)
    (bounds : ∀ i, ∀ w ∈ A (nextContact i), ∀ x ∈ A i, ∀ p : B.Walk w x,
      p.IsPath → p.length ≤ g i)
    (exterior : V → ℕ) (total : (∑ z,exterior z) ≤ r)
    (degree : ∀ z, δ ≤ B.degree z + exterior z + ∑ i, (if z ∈ A i then 1 else 0))
    (arcs : (∑ i, (g i+2)) ≤ c) (order : c+Fintype.card V+r ≤ n) :
    (k+1)*δ < n+k*(k-1) := by
  classical
  let K := univ.filter (transition A)
  have hK {i} : i ∈ K ↔ transition A i := by simp [K]
  obtain ⟨f,hf⟩ := retained_matching A nonempty (by omega) root mark hit
  have sub : univ.map f ⊆ K := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact hK.mpr (hf i)
  have kt : k ≤ K.card := by simpa using card_le_card sub
  let s := (univ \ K).card
  let e := K.equivFin.symm
  have reindex (F : Fin N → ℕ) : (∑ i : Fin K.card, F (e i).val) = ∑ j ∈ K, F j := by
    rw [Equiv.sum_comp e (fun j : K => F j.val),← Finset.sum_attach K]
    rfl
  apply intermediate_block_order B Q cycle longest conn hk km kt cap long
    (fun i => A (e i).val) (fun i => A (nextContact (e i).val)) (fun i => g (e i).val)
    (fun i => hK.mp (e i).property) (fun i => bounds (e i).val) (s := s) (c := c) (r := r)
  · intro T
    let lost (z : V) := ∑ j ∈ univ \ K, (if z ∈ A j then 1 else 0 : ℕ)
    refine ⟨fun z => exterior z+lost z,?_,?_⟩
    · have extT := (sum_le_univ_sum_of_nonneg (s := T) (f := exterior) (fun _ => Nat.zero_le _)).trans total
      have loss : (∑ z ∈ T,lost z) ≤ s := by
        simp only [lost]
        rw [sum_comm]
        apply le_trans (sum_le_sum (g := fun _ => 1) ?_)
        · simp [s]
        · intro j hj
          have bad : ¬transition A j := fun h => (mem_sdiff.mp hj).2 (hK.mpr h)
          obtain ⟨x,hx⟩ := nonempty j
          rw [(repeated_label nonempty bad hx).1]
          simp only [mem_singleton]
          by_cases h : x ∈ T <;> simp [h]
      rw [sum_add_distrib]
      omega
    · intro z _
      rw [reindex (fun j => if z ∈ A j then 1 else 0)]
      have both := sum_sdiff (f := fun j => if z ∈ A j then 1 else (0 : ℕ)) (subset_univ K)
      dsimp [lost]
      have := degree z
      omega
  · rw [reindex (fun j => g j+2)]
    have both := sum_sdiff (f := fun j => g j+2) (subset_univ K)
    have rest := sum_le_sum (s := univ \ K) (f := fun _ => 2) (g := fun j => g j+2)
      (fun i _ => by omega)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at rest
    dsimp [s]
    omega
  · exact order

end OMA.CycleIncidence
end

section
open SimpleGraph Finset

namespace OMA.BondyBlock

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def Within (G : SimpleGraph V) (W : Finset V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∈ W

def Robust (G : SimpleGraph V) (W : Finset V) : Prop :=
  3 ≤ W.card ∧ ∀ d, ∀ u ∈ W.erase d, ∀ v ∈ W.erase d, Within G (W.erase d) u v

theorem Within.refl {W : Finset V} {u : V} (h : u ∈ W) : Within G W u u :=
  ⟨.nil, by simpa using h⟩

theorem Within.symm {W : Finset V} {u v : V} (h : Within G W u v) : Within G W v u := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,by simpa using hp⟩

theorem Within.trans {W : Finset V} {u v z : V} (h : Within G W u v) (h' : Within G W v z) :
    Within G W u z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p.append q,fun x hx => ((p.mem_support_append_iff q).mp hx).elim (hp x) (hq x)⟩

theorem Within.edge {W : Finset V} {u v : V} (hu : u ∈ W) (hv : v ∈ W) (adj : G.Adj u v) :
    Within G W u v := ⟨(.cons adj .nil), by simpa using And.intro hu hv⟩

theorem Within.mono {W T : Finset V} {u v : V} (sub : W ⊆ T) (h : Within G W u v) :
    Within G T u v := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun z hz => sub (hp z hz)⟩

theorem Within.path {W : Finset V} {u v : V} (h : Within G W u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ z ∈ p.support, z ∈ W := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w.bypass,w.bypass_isPath,fun z hz => hw z (w.support_bypass_subset_support hz)⟩

private theorem reachable_map_partial {W : Type*} {Y : SimpleGraph W} {T : Finset V}
    (g : ∀ x ∈ T, W) (edges : ∀ x (hx : x ∈ T) y (hy : y ∈ T), G.Adj x y → Y.Adj (g x hx) (g y hy))
    {u v : V} (p : G.Walk u v) (mem : ∀ z ∈ p.support, z ∈ T) :
    Y.Reachable (g u (mem u p.start_mem_support)) (g v (mem v p.end_mem_support)) := by
  induction p with
  | nil => exact Reachable.refl _
  | cons adj p ih =>
    have tail := fun z (hz : z ∈ p.support) => mem z (List.mem_cons_of_mem _ hz)
    exact (Adj.reachable (edges _ _ _ (tail _ p.start_mem_support) adj)).trans (ih tail)

theorem Robust.induced {W : Finset V} (h : Robust G W) :
    (G.induce (W:Set V)).IsKConnected 2 := by
  classical
  refine ⟨by simpa using (show 2 < W.card by have := h.1; omega),?_⟩
  intro S size
  let E : W ↪ V := Function.Embedding.subtype _
  let U := S.map E
  have cardU : U.card < 2 := by simpa [U] using size
  have inter {u : W} : u.val ∈ U ↔ u ∈ S := by
    change E u ∈ S.map E ↔ _
    exact mem_map' E
  have existsD : ∃ d : V, U ⊆ {d} ∧ (U.Nonempty → d ∈ U) := by
    by_cases non : U.Nonempty
    · obtain ⟨d,hd⟩ := non
      refine ⟨d,?_,fun _ => hd⟩
      intro x hx; apply mem_singleton.mpr
      by_contra e
      have bound := card_le_card (show ({x,d}:Finset V) ⊆ U by
        intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      rw [card_pair e] at bound
      omega
    · obtain ⟨d,_⟩ := card_pos.mp (show 0 < W.card by have := h.1; omega)
      exact ⟨d,fun x hx => (non ⟨x,hx⟩).elim,fun hn => (non hn).elim⟩
  have nonempty : Nonempty ((↑S : Set W)ᶜ : Set W) := by
    have big : S.card < (univ : Finset W).card := by simp only [card_univ,Fintype.card_coe]; have := h.1; omega
    obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card big
    exact ⟨⟨w,hw⟩⟩
  refine {preconnected := ?_,nonempty := nonempty}
  intro u v
  by_cases same : u=v
  · subst v; exact Reachable.refl _
  obtain ⟨d,clear⟩ : ∃ d, U ⊆ {d} ∧ u.val.val ≠ d ∧ v.val.val ≠ d := by
    by_cases non : U.Nonempty
    · obtain ⟨d,sub,hd⟩ := existsD
      exact ⟨d,sub,fun e => u.2 (inter.mp (e ▸ hd non)),fun e => v.2 (inter.mp (e ▸ hd non))⟩
    · have lt : ({u.val.val,v.val.val}:Finset V).card < W.card := by
        have := card_insert_le u.val.val ({v.val.val}:Finset V)
        simp at this
        have := h.1
        omega
      obtain ⟨w,hw,ne⟩ := exists_mem_notMem_of_card_lt_card lt
      simp only [mem_insert,mem_singleton,not_or] at ne
      exact ⟨w,fun x hx => (non ⟨x,hx⟩).elim,(fun e => ne.1 e.symm),(fun e => ne.2 e.symm)⟩
  obtain ⟨p,hp⟩ := h.2 d u.val.val (mem_erase.mpr ⟨clear.2.1,u.val.2⟩) v.val.val
    (mem_erase.mpr ⟨clear.2.2,v.val.2⟩)
  let lift (w) (hw : w ∈ W.erase d) : ((↑S : Set W)ᶜ : Set W) :=
    ⟨⟨w,(mem_erase.mp hw).2⟩,fun hs => (mem_erase.mp hw).1 (mem_singleton.mp (clear.1 (inter.mpr hs)))⟩
  exact reachable_map_partial (Y := (G.induce (W:Set V)).induce ((↑S : Set W)ᶜ))
    lift (fun _ _ _ _ e => e) p hp

theorem within_chain {W : Finset V} {l : List V} (chain : l.IsChain G.Adj)
    (inW : ∀ z ∈ l, z ∈ W) {u v : V} (hu : u ∈ l) (hv : v ∈ l) : Within G W u v := by
  cases l with
  | nil => simp at hu
  | cons x t =>
    obtain ⟨y,p,hp,_⟩ := OMA.BondyK.walk_of_chain t x chain
    have toVertex (z) (hz : z ∈ x::t) : Within G W x z := by
      have mem : z ∈ p.support := hp ▸ hz
      exact ⟨p.takeUntil z mem,fun w hw => inW w (hp ▸ p.support_takeUntil_subset_support mem hw)⟩
    exact (toVertex u hu).symm.trans (toVertex v hv)

theorem cycle_robust {x : V} (p : G.Walk x x) (hp : p.IsCycle) :
    Robust G p.support.toFinset := by
  have large := hp.three_le_length
  have card := card_le_card (show p.support.tail.toFinset ⊆ p.support.toFinset from
    fun _ h => List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp h)))
  rw [List.toFinset_card_of_nodup hp.support_nodup,List.length_tail,Walk.length_support] at card
  refine ⟨by omega,?_⟩
  intro d u hu v hv
  by_cases onPath : d ∈ p.support
  · let q := p.rotate d onPath
    have hq : q.IsCycle := hp.rotate onPath
    have tailLen : 0 < q.support.tail.length := by
      rw [List.length_tail,Walk.length_support]; have := hq.three_le_length; omega
    have tailNe := List.ne_nil_of_length_pos tailLen
    have last : q.support.getLast? = some d :=
      (List.getLast?_eq_some_getLast q.support_ne_nil).trans (by rw [Walk.getLast_support])
    have endTail : q.support.tail.getLast? = some d := by
      have eq := q.cons_tail_support
      have same := congrArg List.getLast? eq
      rw [List.getLast?_cons_of_ne_nil tailNe,last] at same
      exact same
    obtain ⟨M,tail⟩ := List.getLast?_eq_some_iff.mp endTail
    have eq := q.cons_tail_support.symm
    rw [tail] at eq
    have nd := hq.support_nodup
    rw [tail,List.nodup_append] at nd
    have ch := q.isChain_adj_support
    rw [eq] at ch
    have covers (z) : z ∈ p.support.toFinset.erase d ↔ z ∈ M := by
      rw [mem_erase,List.mem_toFinset,← p.mem_support_rotate_iff d onPath]
      change z ≠ d ∧ z ∈ q.support ↔ z ∈ M
      rw [eq]
      simp only [List.mem_cons,List.mem_append,List.mem_singleton]
      have forbid (h : z ∈ M) : z ≠ d := nd.2.2 z h d (by simp)
      tauto
    exact within_chain (List.isChain_cons.mp ch).2.left_of_append
      (fun z hz => (covers z).mpr hz) ((covers u).mp hu) ((covers v).mp hv)
  · exact within_chain (W := p.support.toFinset.erase d) p.isChain_adj_support (fun z hz => mem_erase.mpr
      ⟨fun e => onPath (e ▸ hz),List.mem_toFinset.mpr hz⟩)
      (List.mem_toFinset.mp (mem_of_mem_erase hu)) (List.mem_toFinset.mp (mem_of_mem_erase hv))

/-- Adjoining a vertex with two distinct neighbours in a robust set
preserves connectivity after a single deletion. -/
theorem Robust.adjoin {W : Finset V} (h : Robust G W) {z a b : V} (az : G.Adj z a)
    (bz : G.Adj z b) (ha : a ∈ W) (hb : b ∈ W) (ne : a ≠ b) : Robust G (insert z W) := by
  refine ⟨h.1.trans (card_le_card (subset_insert ..)),?_⟩
  intro d u hu v hv
  let T := (insert z W).erase d
  have sub : W.erase d ⊆ T := by intro w hw; exact mem_erase.mpr ⟨(mem_erase.mp hw).1,mem_insert_of_mem (mem_erase.mp hw).2⟩
  obtain ⟨w,hw,zw⟩ : ∃ w ∈ W.erase d, G.Adj z w := by
    by_cases e : a=d
    · exact ⟨b,mem_erase.mpr ⟨by intro h; exact ne (e.trans h.symm),hb⟩,bz⟩
    · exact ⟨a,mem_erase.mpr ⟨e,ha⟩,az⟩
  have route (q) (hq : q ∈ T) : Within G T q w := by
    obtain ⟨nd,mem⟩ := mem_erase.mp hq
    rcases mem_insert.mp mem with rfl | mem
    · exact Within.edge hq (sub hw) zw
    · exact (h.2 d q (mem_erase.mpr ⟨nd,mem⟩) w hw).mono sub
  exact (route u hu).trans (route v hv).symm

/-- A maximal robust superset charges each exterior neighbour at most
once, summed over all vertices inside it. -/
theorem maximal_bill [DecidableRel G.Adj] {C H : Finset V} (base : Robust G C) (sub : C ⊆ H) :
    ∃ D : Finset V, C ⊆ D ∧ D ⊆ H ∧ Robust G D ∧
      (∑ z ∈ D, ((H \ D).filter (G.Adj z)).card) ≤ (H \ D).card := by
  classical
  let family := H.powerset.filter (fun D => C ⊆ D ∧ Robust G D)
  have start : C ∈ family := mem_filter.mpr ⟨mem_powerset.mpr sub,subset_rfl,base⟩
  obtain ⟨D,hD,maxD⟩ := family.exists_max_image Finset.card ⟨C,start⟩
  obtain ⟨dH,hCD,rob⟩ := mem_filter.mp hD
  have inH := mem_powerset.mp dH
  refine ⟨D,hCD,inH,rob,?_⟩
  have one (y) (hy : y ∈ H \ D) : (D.filter (G.Adj y)).card ≤ 1 := by
    by_contra! big
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp big
    obtain ⟨ha,az⟩ := mem_filter.mp ha
    obtain ⟨hb,bz⟩ := mem_filter.mp hb
    have hin : insert y D ∈ family := mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (mem_sdiff.mp hy).1 inH),hCD.trans (subset_insert ..),rob.adjoin az bz ha hb ne⟩
    have lim := maxD _ hin
    rw [card_insert_of_notMem (mem_sdiff.mp hy).2] at lim
    omega
  simp only [card_filter]
  rw [sum_comm]
  have point (y) (hy : y ∈ H \ D) : (∑ z ∈ D, if G.Adj z y then 1 else 0) ≤ 1 := by
    simpa only [card_filter,G.adj_comm] using one y hy
  simpa using sum_le_sum point

end OMA.BondyBlock
end

section
open SimpleGraph Finset OMA.BondyK OMA.CycleIncidence

namespace OMA.BondyK

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H D : Finset V} {c : ℕ} {f : ℕ → V}

theorem internal_degree {z : D} :
    (G.induce (D:Set V)).degree z = (D.filter (G.Adj z.val)).card := by
  let nb := (G.induce (D:Set V)).neighborFinset z
  have mapEq : nb.map (Function.Embedding.subtype (fun x => x ∈ D)) = D.filter (G.Adj z.val) := by
    ext x
    simp only [mem_map, mem_filter, nb, mem_neighborFinset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx, adj⟩
      exact ⟨⟨x,hx⟩,adj,rfl⟩
  exact (card_map _).symm.trans (congrArg Finset.card mapEq)

/-- Realize the length and degree rows on the actual longest outer
cycle, using paths in the induced block and the ordered contact labels. -/
theorem ordered_block_contra (hD : Cy G c f) (hC : Comp G f H) (sub : D ⊆ H)
    {v : D} (Q : (G.induce (D:Set V)).Walk v v) (cycle : Q.IsCycle)
    (longest : (G.induce (D:Set V)).circumference = Q.length)
    (conn : (G.induce (D:Set V)).IsKConnected 2)
    {k δ N : ℕ} (hk : 4 ≤ k) (km : k ≤ Q.length) (cap : Q.length ≤ 2*k+2)
    (long : δ+1 ≤ Q.length+k) (mindeg : ∀ z, δ ≤ G.degree z)
    (size : Fintype.card V + k*(k-1) ≤ (k+1)*δ)
    (exterior : (∑ z ∈ D,((H \ D).filter (G.Adj z)).card) ≤ (H \ D).card)
    (pos : Fin N → ℕ) (mono : StrictMono pos) (before : ∀ i, pos i < c)
    (att : ∀ i, Att G f H (pos i)) (A : Fin N → Finset D) (non : ∀ i, (A i).Nonempty)
    (root : Fin k ↪ D) (mark : Fin k ↪ Fin N) (hit : ∀ i, root i ∈ A (mark i))
    (direct : ∀ (z : D) t, G.Adj z.val (f t) → ∃ i, f (pos i) = f t ∧ z ∈ A i)
    (route : ∀ i, ∀ w ∈ A (nextContact i), ∀ x ∈ A i, w ≠ x →
      ∀ p : (G.induce (D:Set V)).Walk w x, p.IsPath →
        PH G f (f (pos i)) (f (pos (nextContact i))) (p.length+1)) : False := by
  have kN : k ≤ N := by simpa using Fintype.card_le_of_embedding mark
  have npos : 0 < N := by omega
  let first : Fin N := ⟨0,npos⟩
  let s (j : ℕ) := if h : j<N then pos ⟨j,h⟩ else pos first+c
  have sEq (i : Fin N) : s i.val = pos i := by simp [s,i.isLt]
  have endEq : s N = pos first+c := by simp [s]
  have step (i : Fin N) : s i.val < s (i.val+1) ∧ s (i.val+1) ≤ s i.val+c ∧
      f (s (i.val+1)) = f (pos (nextContact i)) := by
    rw [sEq]
    by_cases h : i.val+1 < N
    · let j : Fin N := ⟨i.val+1,h⟩
      have next : nextContact i = j := Fin.ext (Nat.mod_eq_of_lt h)
      have sj : s (i.val+1) = pos j := by simp [s,h,j]
      rw [next,sj]
      exact ⟨mono (show i<j from Nat.lt_succ_self _),by have := before j; omega,rfl⟩
    · have hi := i.isLt
      have e : i.val+1=N := by omega
      have next : nextContact i=first := by apply Fin.ext; simp [nextContact,first,e]
      rw [e,endEq,next]
      have base : pos first ≤ pos i := mono.monotone (show first ≤ i from Nat.zero_le _)
      exact ⟨by have := before i; omega,by omega,hD.per _⟩
  let gap (i : Fin N) := s (i.val+1)-s i.val
  have width (i : Fin N) : 2 ≤ gap i := by
    obtain ⟨lt,_,eq⟩ := step i
    by_contra! bad
    have one : s (i.val+1) = pos i+1 := by dsimp [gap] at bad; rw [sEq] at bad lt; omega
    obtain ⟨z,hz,adj⟩ := att (nextContact i)
    exact G1 hD hC (att i) z hz (by rw [← eq,one] at adj; exact adj)
  let g (i : Fin N) := gap i-2
  have sums : (∑ i, (g i+2)) ≤ c := by
    have per (i : Fin N) : g i+2+s i.val=s (i.val+1) := by
      have h := width i; have lt := (step i).1; dsimp [g,gap] at *; omega
    have sum := sum_congr (s₁ := univ) rfl (fun i _ => per i)
    simp only [sum_add_distrib] at sum
    have left := Fin.sum_univ_eq_sum_range s N
    have right := Fin.sum_univ_eq_sum_range (fun j => s (j+1)) N
    have a := sum_range_succ s N
    have b := sum_range_succ' s N
    have firstEq : s 0 = pos first := sEq first
    rw [sum_add_distrib]
    omega
  let ext (z : D) := ((H \ D).filter (G.Adj z.val)).card
  have total : (∑ z, ext z) ≤ (H \ D).card := by
    change (∑ z ∈ D.attach, ((H \ D).filter (G.Adj z.val)).card) ≤ _
    rw [sum_attach D (fun w => ((H \ D).filter (G.Adj w)).card)]
    exact exterior
  have deg (z : D) : δ ≤ (G.induce (D:Set V)).degree z + ext z +
      ∑ i, (if z ∈ A i then 1 else 0) := by
    have cover : ((G.neighborFinset z.val).filter (· ∈ (range c).image f)) ⊆
        (univ.filter (fun i => z ∈ A i)).image (fun i => f (pos i)) := by
      intro y hy
      obtain ⟨adj,mem⟩ := mem_filter.mp hy
      obtain ⟨t,_,rfl⟩ := mem_image.mp mem
      obtain ⟨i,eq,hi⟩ := direct z t ((G.mem_neighborFinset ..).mp adj)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,eq⟩
    have cyc := (card_le_card cover).trans card_image_le
    rw [← card_on_cycle hD 0 z.val,Nat.zero_add] at cyc
    have split := sum_sdiff (f := fun w => if G.Adj z.val w then 1 else (0:ℕ)) sub
    have split' : ((H \ D).filter (G.Adj z.val)).card + (D.filter (G.Adj z.val)).card = (H.filter (G.Adj z.val)).card := by
      simpa only [card_filter] using split
    have all := deg_H hD hC (sub z.property)
    have d := mindeg z.val
    rw [internal_degree]
    simp only [sum_boole,Nat.cast_id,ext]
    change (cn G f z.val 0 c).card ≤ _ at cyc
    omega
  have bnd (i) (w) (hw : w ∈ A (nextContact i)) (x) (hx : x ∈ A i)
      (p : (G.induce (D:Set V)).Walk w x) (hp : p.IsPath) : p.length ≤ g i := by
    by_cases same : w=x
    · subst x
      have nil := Walk.isPath_iff_nil.mp hp
      cases nil; simp [g]
    obtain ⟨X,off,len,x0,x1⟩ := route i w hw x hx same p hp
    obtain ⟨lt,le,eq⟩ := step i
    have diff : pos i + gap i = s (i.val+1) := by dsimp [gap]; rw [← sEq]; omega
    have r1 := R1 hD off (b := pos i) (j := gap i) (by have := width i; omega)
      (by dsimp [gap]; omega) x0 (by rw [diff,eq]; exact x1)
    dsimp [g]; omega
  have order : c + Fintype.card D + (H \ D).card ≤ Fintype.card V := by
    rw [Fintype.card_coe,card_sdiff_of_subset sub]
    have d := card_le_card sub
    have := n_split hD hC
    omega
  have contra := contact_order _ Q cycle longest conn hk km cap long A non root mark hit g bnd
    ext total deg sums order
  omega

end OMA.BondyK
end

section
open SimpleGraph Finset OMA.CycleIncidence

namespace OMA.BondyK

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H D : Finset V} {c : ℕ} {f : ℕ → V}

lemma block_sep (hD : Cy G c f) (hC : Comp G f H) {k : ℕ} (hK : KSep G k) {D : Finset V}
    (hDH : D ⊆ H) (hDk : k ≤ D.card) (S : Finset V)
    (hS : ∀ l, ABP G D ((Finset.range c).image f) l → ∃ x ∈ l, x ∈ S) : k ≤ S.card := by
  by_contra hlt
  push Not at hlt
  have hH : H.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < D.card by omega); exact ⟨x, hDH hx⟩
  have hkc := k_le_c hD hC hK hH
  obtain ⟨d0, hd0D, hd0S⟩ : ∃ d ∈ D, d ∉ S := by
    by_contra h; push Not at h
    have := Finset.card_le_card (show D ⊆ S from h); omega
  obtain ⟨y, hyC, hyS⟩ : ∃ y ∈ (Finset.range c).image f, y ∉ S := by
    by_contra h; push Not at h
    have := Finset.card_le_card (show (Finset.range c).image f ⊆ S from h)
    rw [card_cset hD] at this; omega
  classical
  set X : Finset V := Finset.univ.filter (fun z => ∃ hz : z ∉ S, ∃ d, ∃ hd : d ∉ S, d ∈ D ∧
    (G.induce ((S : Set V)ᶜ)).Reachable ⟨d, hd⟩ ⟨z, hz⟩) with hX
  have memX : ∀ z, z ∈ X ↔ ∃ hz : z ∉ S, ∃ d, ∃ hd : d ∉ S, d ∈ D ∧
      (G.induce ((S : Set V)ᶜ)).Reachable ⟨d, hd⟩ ⟨z, hz⟩ := by
    intro z; simp [hX]
  refine hK S (by omega) X (fun a ha => ((memX a).mp ha).1) ?_ ⟨d0, (memX d0).mpr
    ⟨hd0S, d0, hd0S, hd0D, Reachable.refl _⟩⟩ y hyS ?_
  · intro a ha b hab hbS
    obtain ⟨haS, d, hdS, hdD, hr⟩ := (memX a).mp ha
    exact (memX b).mpr ⟨hbS, d, hdS, hdD, hr.trans (Adj.reachable (G := G.induce ((S : Set V)ᶜ))
      (u := ⟨a, haS⟩) (v := ⟨b, hbS⟩) hab)⟩
  · intro hy
    obtain ⟨hyS', d, hdS, hdD, hr⟩ := (memX y).mp hy
    obtain ⟨w⟩ := hr
    obtain ⟨p, hp⟩ := w.toPath
    obtain ⟨x, hx, hxS⟩ := hS (p.support.map Subtype.val) ⟨hp.support_nodup.map Subtype.val_injective,
      (List.isChain_map Subtype.val).mpr p.isChain_adj_support,
      ⟨d, hdD, by rw [Walk.support_eq_cons, List.map_cons, List.head?_cons]⟩,
      ⟨y, hyC, by rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
        Walk.getLast_support]; rfl⟩⟩
    obtain ⟨x', -, rfl⟩ := List.mem_map.mp hx
    exact x'.2 hxS

private theorem arm_meets_block {M : List V} {d z : V} (head : M.head? = some d)
    (tail : ∀ y ∈ M.tail, y ∉ D) (mem : z ∈ M) (hz : z ∈ D) : z=d := by
  cases M with
  | nil => simp at head
  | cons x xs =>
    simp only [List.head?_cons,Option.some.injEq] at head
    rcases List.mem_cons.mp mem with rfl | h
    · exact head
    · exact (tail z h hz).elim

/-- Direct neighbours and the ends of a trimmed Menger linkage give the actual
ordered labels, detours, and distinct representatives of the counting theorem. -/
theorem long_cycle_block_contra (cy : Cy G c f) (comp : Comp G f H)
    (sub : D ⊆ H) {v : D} (Q : (G.induce (D:Set V)).Walk v v) (cycle : Q.IsCycle)
    (longest : (G.induce (D:Set V)).circumference = Q.length)
    (conn : (G.induce (D:Set V)).IsKConnected 2)
    {k δ : ℕ} (hk : 4 ≤ k) (km : k ≤ Q.length) (cap : Q.length ≤ 2*k+2)
    (long : δ+1 ≤ Q.length+k) (mindeg : ∀ z, δ ≤ G.degree z)
    (size : Fintype.card V + k*(k-1) ≤ (k+1)*δ) (sep : KSep G k)
    (exterior : (∑ z ∈ D,((H \ D).filter (G.Adj z)).card) ≤ (H \ D).card) : False := by
  classical
  have hc : 0<c := by have := cy.three; omega
  have enough : k ≤ D.card := by
    have n := cycle.support_nodup.length_le_card
    exact km.trans (by simpa using n)
  obtain ⟨P,paths,apart⟩ := menger_trim D ((range c).image f) k (block_sep cy comp sep sub enough)
  choose d a w M hPM head last hd hat edge inH tail nd chain using
    fun i => path_parts cy comp sub (paths i)
  choose t ht using hat
  let atC (i : Fin k) := t i % c
  have ft (i) : f (atC i) = a i := (cy.mod (t i)).symm.trans (ht i)
  have aP (i) : a i ∈ P i := by rw [hPM i]; simp
  have mP (i) {z} (hz : z ∈ M i) : z ∈ P i := by rw [hPM i]; exact List.mem_append_left _ hz
  have dP (i) := mP i (List.mem_of_head? (head i))
  have ti : Function.Injective atC := by
    intro i j e
    by_contra ne
    exact apart i j ne _ (aP i) (((ft i).symm.trans ((congrArg f e).trans (ft j))) ▸ aP j)
  let roots : Fin k ↪ D := ⟨fun i => ⟨d i,hd i⟩,by
    intro i j e
    by_contra ne
    have ee : d i=d j := congrArg Subtype.val e
    exact apart i j ne _ (dP i) (ee ▸ dP j)⟩
  let A (s : ℕ) := univ.filter (fun z : D => G.Adj z.val (f s) ∨ ∃ i, atC i=s ∧ d i=z.val)
  have label {s} {z : D} : z ∈ A s ↔ G.Adj z.val (f s) ∨ ∃ i, atC i=s ∧ d i=z.val := by simp [A]
  let T := (range c).filter (fun s => (A s).Nonempty)
  let pos := T.orderEmbOfFin rfl
  have posmem (i) : pos i ∈ T := T.orderEmbOfFin_mem rfl i
  have posOnto (s) (hs : s ∈ T) : ∃ j, pos j=s := by
    change s ∈ Set.range (T.orderEmbOfFin rfl)
    rw [range_orderEmbOfFin]
    exact hs
  have occurs (i : Fin k) : atC i ∈ T := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hc),
    roots i,label.mpr (Or.inr ⟨i,rfl,rfl⟩)⟩
  choose j hj using fun i => posOnto _ (occurs i)
  let marked : Fin k ↪ Fin T.card := ⟨j,fun {i l} eq => ti ((hj i).symm.trans ((congrArg pos eq).trans (hj l)))⟩
  have realize (s : ℕ) (z : D) (hz : z ∈ A s) :
      ∃ (L : List V) (y : V), L.head?=some z.val ∧ L.getLast?=some y ∧ G.Adj y (f s) ∧
        (∀ u ∈ L, u ∈ H) ∧ (∀ u ∈ L.tail, u ∉ D) ∧ L.Nodup ∧ L.IsChain G.Adj ∧
        (L=[z.val] ∨ ∃ i, d i=z.val ∧ L=M i) := by
    rcases label.mp hz with adj | ⟨i,rfl,eq⟩
    · exact ⟨[z.val],z.val,rfl,rfl,adj,by simpa using sub z.property,by simp,by simp,by simp,Or.inl rfl⟩
    · exact ⟨M i,w i,eq ▸ head i,last i,ft i ▸ edge i,inH i,tail i,nd i,chain i,Or.inr ⟨i,eq,rfl⟩⟩
  apply ordered_block_contra cy comp sub Q cycle longest conn hk km cap long mindeg size exterior
    pos pos.strictMono (fun i => mem_range.mp (mem_filter.mp (posmem i)).1)
    (fun i => ?_) (fun i => A (pos i)) (fun i => (mem_filter.mp (posmem i)).2) roots marked
  · intro i
    exact label.mpr (Or.inr ⟨i,(hj i).symm,rfl⟩)
  · intro z t adj
    have hz := (label (s := t%c) (z := z)).mpr (Or.inl (cy.mod t ▸ adj))
    obtain ⟨i,hi⟩ := posOnto _ (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hc),z,hz⟩)
    exact ⟨i,(congrArg f hi).trans (cy.mod t).symm,hi ▸ hz⟩
  · intro i y hy x hx ne p hp
    obtain ⟨U,u,uh,ul,ue,uH,uD,un,uc,uk⟩ := realize _ y hy
    obtain ⟨W,v,wh,wl,we,wH,wD,wn,wc,wk⟩ := realize _ x hx
    have diff : y.val ≠ x.val := fun e => ne (Subtype.ext e)
    have separate (r) (hu : r ∈ U) (hw : r ∈ W) : False := by
      rcases uk with rfl | ⟨α,ha,rfl⟩
      · obtain rfl := List.mem_singleton.mp hu
        exact diff (arm_meets_block wh wD hw y.property)
      rcases wk with rfl | ⟨β,hb,rfl⟩
      · obtain rfl := List.mem_singleton.mp hw
        exact diff (arm_meets_block uh uD hu x.property).symm
      have ab : α ≠ β := fun same => diff (ha.symm.trans ((congrArg d same).trans hb))
      exact apart α β ab r (mP α hu) (mP β hw)
    let X := p.support.map Subtype.val
    have inner : HP G D y.val x.val X := by
      refine ⟨hp.support_nodup.map Subtype.val_injective,(List.isChain_map _).mpr p.isChain_adj_support,?_,?_,?_⟩
      · intro r hr; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr; exact w.property
      · dsimp [X]; rw [← p.cons_tail_support]; rfl
      · dsimp [X]; rw [List.getLast?_map,List.getLast?_eq_some_getLast p.support_ne_nil,Walk.getLast_support]; rfl
    exact (ends_linked comp sub uh ul wh wl ue we uH wH uD wD un wn uc wc separate inner
      (by simp [X]) diff).symm
  · obtain ⟨z,hz⟩ := (mem_filter.mp (posmem i)).2
    obtain ⟨L,y,_,last,edge,inH,_⟩ := realize _ z hz
    exact ⟨y,inH y (List.mem_of_getLast? last),edge.symm⟩

end OMA.BondyK
end

section
open SimpleGraph Finset
namespace OMA.BondyK
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : Finset V} {c : ℕ} {f : ℕ → V}

/-- The disjoint attachment paths supply two distinct cycle positions for each root:
its contact and its successor, which cannot be another contact. -/
theorem two_k_le_cycle (cy : Cy G c f) (comp : Comp G f H) {k : ℕ} (sep : KSep G k)
    (enough : k ≤ H.card) : 2*k ≤ c := by
  classical
  have hc : 0<c := by have := cy.three; omega
  letI : NeZero c := ⟨by omega⟩
  obtain ⟨P,paths,apart⟩ := menger_trim H ((range c).image f) k (block_sep cy comp sep subset_rfl enough)
  choose d a w M parts head last hd hat edge inH _ _ _ using fun i => path_parts cy comp subset_rfl (paths i)
  choose tt htt using hat
  let pos (i : Fin k) : Fin c := ⟨tt i % c,Nat.mod_lt _ hc⟩
  have eval (i) : f (pos i).val=a i := (cy.mod _).symm.trans (htt i)
  have inP (i) : a i ∈ P i := by rw [parts i]; simp
  have inject : Function.Injective pos := by
    intro i j eq
    by_contra ne
    have e : a i=a j := (eval i).symm.trans ((congrArg (fun r : Fin c => f r.val) eq).trans (eval j))
    exact apart i j ne _ (inP i) (e ▸ inP j)
  have att (i) : Att G f H (pos i).val := ⟨w i,inH i _ (List.mem_of_getLast? (last i)),
    by rw [eval]; exact (edge i).symm⟩
  have avoid (i j) : finRotate c (pos i) ≠ pos j := by
    intro eq
    have e := congrArg Fin.val eq
    rw [finRotate_apply] at e
    have val : ((pos i).val + 1)%c = (pos j).val := by simpa [Fin.val_add,Nat.add_mod_mod] using e
    obtain ⟨v,hv,adj⟩ := att j
    rw [← val, ← cy.mod] at adj
    exact G1 cy comp (att i) v hv adj
  let e : Fin k ⊕ Fin k ↪ Fin c := ⟨Sum.elim pos (fun i => finRotate c (pos i)),by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (inject h)
      | inr j => exact (avoid j i h.symm).elim
    | inr i =>
      cases b with
      | inl j => exact (avoid i j h).elim
      | inr j => exact congrArg Sum.inr (inject ((finRotate c).injective h))⟩
  have h := Fintype.card_le_of_embedding e
  simpa [two_mul] using h

/-- Give every linked path position one unit of degree weight and one selected
position a second unit. The bill on the component then gives a strict order bound. -/
theorem weighted_order (cy : Cy G c f) (comp : Comp G f H) {δ j : ℕ}
    (mindeg : ∀ z, δ ≤ G.degree z) {P : List V} {R : ℕ → List V} {u : ℕ → V}
    (link : Link G H P R u) (len : P.length=j) (room : j+1 ≤ c)
    {cheap : ℕ} (index : cheap<j)
    (bill : (∑ i ∈ range j,(H.filter (G.Adj (u i))).card) +
      (H.filter (G.Adj (u cheap))).card < H.card + j*(j-1)) :
    (j+1)*δ < Fintype.card V+j*(j-1) := by
  let W := Wp G c f u j
  let nb (i) := (cn G f (u i) 0 c).card
  let cost (i) := (H.filter (G.Adj (u i))).card
  have inH (i) (hi : i<j) : u i ∈ H := by
    obtain ⟨p,_,last,_⟩ := link.r i (len ▸ hi)
    exact p.2.2 _ (List.mem_of_getLast? last)
  have deg (i) (hi : i<j) : δ ≤ nb i+cost i :=
    (mindeg _).trans_eq (deg_H cy comp (inH i hi))
  have bound (i) (hi : i<j) : nb i ≤ W.card := by
    apply card_le_card
    intro t ht
    obtain ⟨hr,edge⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hr,i,mem_filter.mpr ⟨mem_range.mpr hi,edge⟩⟩
  have space : (∑ i ∈ range j, nb i) + nb cheap ≤ c := by
    by_cases enough : 2 ≤ W.card
    · have charge := L20 cy comp link (by simpa only [len] using enough)
      rw [len] at charge
      exact (Nat.add_le_add_left (bound cheap index) _).trans charge
    · have one (i) (hi : i ∈ range j) : nb i ≤ 1 := (bound i (mem_range.mp hi)).trans (by omega)
      have sum : (∑ i ∈ range j, nb i) ≤ j := by simpa using sum_le_sum one
      have other := bound cheap index
      omega
  have total := sum_le_sum (s := range j) (fun i hi => deg i (mem_range.mp hi))
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at total
  have extra := deg cheap index
  have size := n_split cy comp
  change (∑ i ∈ range j, cost i)+cost cheap < _ at bill
  rw [Nat.add_mul,Nat.one_mul]
  omega

end OMA.BondyK
end

section
open SimpleGraph Finset OMA.BondyBlock
namespace OMA.BondyK

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : Finset V} {c : ℕ} {f : ℕ → V}

/-- A longest residual cycle in the intermediate range suffices by itself.
The block, the Menger paths and all incidence labels are constructed in the proof. -/
theorem residual_cycle_contra (cy : Cy G c f) (comp : Comp G f H)
    {u : V} (p : G.Walk u u) (cycle : p.IsCycle) (inside : ∀ z ∈ p.support, z ∈ H)
    (longest : ∀ (x : V) (q : G.Walk x x), q.IsCycle → (∀ z ∈ q.support, z ∈ H) → q.length ≤ p.length)
    {k δ : ℕ} (hk : 4 ≤ k) (km : k ≤ p.length) (cap : p.length ≤ 2*k+2)
    (long : δ+1 ≤ p.length+k) (mindeg : ∀ z, δ ≤ G.degree z)
    (size : Fintype.card V + k*(k-1) ≤ (k+1)*δ) (sep : KSep G k) : False := by
  classical
  obtain ⟨D,sD,dH,rob,ext⟩ := maximal_bill (G := G) (H := H) (cycle_robust p cycle)
    (fun z hz => inside z (List.mem_toFinset.mp hz))
  have on (z) (hz : z ∈ p.support) : z ∈ (D:Set V) := sD (List.mem_toFinset.mpr hz)
  let Q := p.induce (D:Set V) on
  let inc := (Embedding.induce (G := G) (D:Set V)).toHom
  have lift : Q.map inc = p := Walk.map_induce p on
  have len : Q.length=p.length := (Walk.length_map ..).symm.trans (congrArg Walk.length lift)
  have isCycle : Q.IsCycle := Walk.IsCycle.of_map (f := inc) ((congrArg Walk.IsCycle lift).mpr cycle)
  have order : (G.induce (D:Set V)).circumference = Q.length := by
    apply le_antisymm _ (le_circumference Q isCycle)
    apply csSup_le (show (G.induce (D:Set V)).cycleLengths.Nonempty from ⟨Q.length,_,Q,isCycle,rfl⟩)
    rintro n ⟨w,q,hq,rfl⟩
    have room : ∀ z ∈ (q.map inc).support, z ∈ H := by
      intro z hz
      rw [Walk.support_map] at hz
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact dH a.property
    have bound := longest w.val (q.map inc) (hq.map (f := inc) (Embedding.induce (G := G) (D:Set V)).injective) room
    exact (Walk.length_map inc q).symm.le.trans (bound.trans_eq len.symm)
  apply long_cycle_block_contra cy comp dH Q isCycle order rob.induced hk (len ▸ km)
    (len ▸ cap) (len ▸ long) mindeg size sep ext

end OMA.BondyK
end

section
open SimpleGraph Finset
namespace OMA.BondyK

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : Finset V} {c : ℕ} {f : ℕ → V}

/-- A residual path certificate doubles the degree of one of its distinct tips. -/
def PathBill (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (j : ℕ) : Prop :=
  ∃ (P : List V) (R : ℕ → List V) (u : ℕ → V) (t : ℕ), Link G H P R u ∧
    P.length=j ∧ t<j ∧ (∑ i ∈ range j,(H.filter (G.Adj (u i))).card) +
      (H.filter (G.Adj (u t))).card < H.card+j*(j-1)

private lemma open_cycle {u : V} (p : G.Walk u u) (cycle : p.IsCycle)
    (inside : ∀ z ∈ p.support, z ∈ H) :
    ∃ l, VL G H l ∧ CL G l ∧ l.length=p.length := by
  cases p with
  | nil => simp at cycle
  | @cons _ y _ e r =>
    rw [Walk.cons_isCycle_iff] at cycle
    have path := cycle.1
    have head : r.support.head? = some y := by rw [← r.cons_tail_support]; rfl
    have last : r.support.getLast? = some _ := (List.getLast?_eq_some_getLast r.support_ne_nil).trans (by rw [Walk.getLast_support])
    refine ⟨r.support,⟨path.support_nodup,r.isChain_adj_support,fun z hz => inside z (List.mem_cons_of_mem _ hz)⟩,
      ⟨r.isChain_adj_support,?_⟩,by simp⟩
    intro a ha b hb
    rw [last] at ha
    rw [head] at hb
    cases ha; cases hb
    exact e

/-- The full connectivity argument for k at least four, conditional only
on the weighted paths in components whose cycles are shorter than the specified path. -/
theorem coreK_of_path_bills (cy : Cy G c f) (comp : Comp G f H) {k δ : ℕ}
    (hk : 4 ≤ k) (mindeg : ∀ z, δ ≤ G.degree z)
    (size : Fintype.card V+k*(k-1) ≤ (k+1)*δ) (sep : KSep G k)
    {P : List V} (path : VL G H P) (large : k ≤ P.length)
    (bills : ∀ j, k ≤ j → j+1 ≤ 2*k → (∃ l, VL G H l ∧ j ≤ l.length) →
      (∀ (v : V) (q : G.Walk v v), q.IsCycle → (∀ z ∈ q.support, z ∈ H) → q.length<j) →
      PathBill G H j) : False := by
  classical
  have outer := two_k_le_cycle cy comp sep (large.trans path.length_le)
  have pay (j) (kj : k≤j) (hj : j+1 ≤ 2*k) (existsPath : ∃ l, VL G H l ∧ j ≤ l.length)
      (cycles : ∀ (v : V) (q : G.Walk v v), q.IsCycle → (∀ z ∈ q.support, z ∈ H) → q.length<j) :
      (j+1)*δ < Fintype.card V+j*(j-1) := by
    obtain ⟨p,R,u,t,link,len,idx,bill⟩ := bills j kj hj existsPath cycles
    exact weighted_order cy comp mindeg link len (hj.trans outer) idx bill
  let S (i : ℕ) := ∃ (x : V) (q : G.Walk x x), q.IsCycle ∧ (∀ z ∈ q.support, z ∈ H) ∧ q.length=i
  by_cases found : ∃ i, k ≤ i ∧ S i
  swap
  · apply (Nat.not_lt_of_ge size)
    apply pay k (by omega) (by omega) ⟨P,path,large⟩
    intro x q hq incl
    by_contra! bound
    exact found ⟨_,bound,x,q,hq,incl,rfl⟩
  obtain ⟨i,ki,x,w,hw,mw,wi⟩ := found
  let m := Nat.findGreatest S (Fintype.card V)
  have existsW : S w.length := ⟨x,w,hw,mw,rfl⟩
  obtain ⟨a,Q,hQ,inH,len⟩ := Nat.findGreatest_spec (P := S) (cycle_length_le w hw) existsW
  have km : k ≤ m := (ki.trans_eq wi.symm).trans (Nat.le_findGreatest (cycle_length_le w hw) existsW)
  have maxQ (z) (r : G.Walk z z) (hr : r.IsCycle) (sub : ∀ y ∈ r.support, y ∈ H) : r.length ≤ m :=
    Nat.le_findGreatest (cycle_length_le r hr) (show S r.length from ⟨z,r,hr,sub,rfl⟩)
  by_cases big : 2*k ≤ m+2
  · obtain ⟨l,hl,cl,ll⟩ := open_cycle Q hQ inH
    have card := List.toFinset_card_of_nodup hl.1
    exact linked_contra cy comp mindeg (by omega) size sep (D := l.toFinset)
      (fun z hz => hl.2.2 z (List.mem_toFinset.mp hz)) (by omega) (cyc_linked hl cl.2 (by omega))
  by_cases long : δ+1 ≤ m+k
  · exact residual_cycle_contra cy comp Q hQ inH (fun z r hr ss => (maxQ z r hr ss).trans_eq len.symm)
      hk (by omega) (by omega) (by omega) mindeg size sep
  by_cases longer : ∃ l, VL G H l ∧ m+1 ≤ l.length
  · have bad := pay (m+1) (by omega) (by omega) longer (fun z r hr sub => by have := maxQ z r hr sub; omega)
    simp only [Nat.add_sub_cancel] at bad
    have km' : k-1+1=k := by omega
    have diff : (0:ℤ) ≤ ((m:ℤ)+1-k)*((δ:ℤ)-(m+k)) :=
      mul_nonneg (by omega) (by omega)
    zify at size bad
    push_cast at *
    nlinarith
  let p := Nat.findGreatest (fun j => ∃ l, VL G H l ∧ l.length=j) H.card
  obtain ⟨l,hl,ll⟩ := Nat.findGreatest_spec (P := fun j => ∃ l, VL G H l ∧ l.length=j) path.length_le ⟨P,path,rfl⟩
  have lm (z) (hz : VL G H z) : z.length ≤ l.length :=
    (Nat.le_findGreatest hz.length_le (show ∃ q, VL G H q ∧ q.length=z.length from ⟨z,hz,rfl⟩)).trans_eq ll.symm
  have kl := large.trans (lm P path)
  have less : l.length ≤ m := by by_contra! no; exact longer ⟨l,hl,no⟩
  obtain ⟨R,u,paths,apart,total,_⟩ := residual H l hl (by intro eq; simp [eq] at kl; omega) lm
    (max 2 H.card) (by omega) (fun z hz _ _ => hz.length_le.trans (Nat.le_max_right ..))
  exact resid_contra cy comp mindeg (by omega) size ⟨hl,paths,apart⟩ kl total (Or.inl ⟨by omega,by omega⟩)

end OMA.BondyK
end

section
open SimpleGraph Finset

namespace OMA.CycleLinkage
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem bill_shift (d a : ℕ) : (∑ i ∈ range d, (a+i)) = d*a + ∑ i ∈ range d, i := by
  rw [sum_add_distrib]; simp

private theorem bill_core (l M a : ℕ) (small : l ≤ a+M) (gap : a<M) :
    (∑ i ∈ range l, ceiling l M a i) ≤ l*(a+M-1) := by
  by_cases low : l ≤ M
  · have point (i) (hi : i ∈ range l) : ceiling l M a i ≤ a+M-1 := by
      have := mem_range.mp hi
      simp only [ceiling]; split <;> omega
    simpa using sum_le_sum point
  let d := l-M
  let b := M-d
  have hd : 0<d := by dsimp [d]; omega
  have hb : 0<b := by dsimp [b,d]; omega
  have hM : M=d+b := by dsimp [d,b]; omega
  have hL : l=(d+b)+d := by dsimp [d,b]; omega
  have l1 (i : ℕ) (hi : i ∈ range d) : ceiling l M a i=a+i := by
    rw [ceiling,if_pos (by have := mem_range.mp hi; omega)]
  have l2 (i : ℕ) (hi : i ∈ range b) : ceiling l M a (d+i)=a+M-1 := by
    rw [ceiling,if_neg (by omega)]
    have := mem_range.mp hi; omega
  have l3 (i : ℕ) (_ : i ∈ range d) : ceiling l M a (d+b+i)=a+(d+b)+i := by
    rw [ceiling,if_neg (by omega)]; omega
  have split : (∑ i ∈ range l,ceiling l M a i)=
      ((∑ i ∈ range d,(a+i))+(∑ _i ∈ range b,(a+M-1)))+
        (∑ i ∈ range d,(a+(d+b)+i)) := by
    conv_lhs => arg 1; rw [hL]
    rw [sum_range_add,sum_range_add,sum_congr rfl l1,sum_congr rfl l2,sum_congr rfl l3]
  rw [split]
  simp only [bill_shift,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  have gauss := sum_range_id_mul_two d
  have save : (0:ℤ) ≤ (d:ℤ)*((b:ℤ)-1) := mul_nonneg (by omega) (by omega)
  rw [hM,hL]
  zify at gauss ⊢
  push_cast at *
  rw [show ((d-1:ℕ):ℤ)=d-1 by omega] at gauss
  rw [show ((a+(d+b)-1:ℕ):ℤ)=(a:ℤ)+(d+b)-1 by omega]
  nlinarith only [gauss,save]

private theorem bill_empty (l K d : ℕ) (marks : l≤K) (peel : 2*d≤K-1) :
    (∑ i ∈ range l,(d+i)) ≤ l*(K-1) := by
  rcases Nat.eq_zero_or_pos l with rfl | pos
  · simp
  have gauss := sum_range_id_mul_two l
  have h1 := Nat.mul_le_mul_left l peel
  have h2 := Nat.mul_le_mul_left l (show l-1≤K-1 by omega)
  rw [bill_shift]
  nlinarith only [gauss,h1,h2]

/-- With any number of marked roots up to the price parameter, the same graph
linkage construction pays the uniform average bound on the actual endpoints. -/
theorem bill_for_marks {l K : ℕ} (marks : l ≤ K) (root : Fin l ↪ V)
    (structureBound : (∃ d, 2*d ≤ K-1 ∧ ∀ W : Finset V, W.Nonempty →
      ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ d) ∨
      ∃ (A : Finset V) (a : ℕ), a+A.card=K ∧ a<A.card ∧
        (∀ W : Finset V, ¬W ⊆ A → ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ a) ∧
        ∀ y ∉ A, ((G.neighborFinset y) ∩ A).card ≤ a) :
    ∃ (tip : Fin l → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      (∑ i, G.degree (tip i)) ≤ l*(K-1) := by
  have sum_bound {f : Fin l → ℕ} (σ : Equiv.Perm (Fin l)) (F : ℕ → ℕ)
      (bound : ∀ i, f i ≤ F (σ i).val) : (∑ i, f i) ≤ ∑ j ∈ range l, F j := by
    calc
      _ ≤ ∑ i, F (σ i).val := sum_le_sum (fun i _ => bound i)
      _ = ∑ i : Fin l, F i.val := Equiv.sum_comp σ (fun i : Fin l => F i.val)
      _ = _ := Fin.sum_univ_eq_sum_range _ _
  rcases structureBound with ⟨d,hd,peel⟩ | ⟨A,a,eq,ha,peel,ext⟩
  · obtain ⟨σ,tip,arm,paths,apart,pay⟩ := degeneracy_linkage root d peel
    exact ⟨tip,arm,paths,apart,(sum_bound σ (fun j => d+j) pay).trans (bill_empty l K d marks hd)⟩
  · obtain ⟨σ,tip,arm,paths,apart,pay⟩ := core_linkage root A a peel ext
    subst K
    exact ⟨tip,arm,paths,apart,(sum_bound σ (ceiling l A.card a) pay).trans (bill_core l A.card a marks ha)⟩

end OMA.CycleLinkage
end

section
open SimpleGraph Finset

namespace OMA.Fan

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def degreeIn (W : Finset V) (v : V) := (W.filter (G.Adj v)).card

/-- The degree-sum form of the fixed-end path conclusion inside a vertex set. -/
def FixedEnds (W : Finset V) (x z : V) : Prop :=
  let U := (W.erase x).erase z
  ∃ p : G.Walk x z, p.IsPath ∧ (∀ v ∈ p.support, v ∈ W) ∧
    (∑ u ∈ U, degreeIn G W u) ≤ U.card*p.length

private theorem degree_erase {W : Finset V} {x : V} (hx : x ∈ W) (u : V) :
    degreeIn G W u = degreeIn G (W.erase x) u + (if G.Adj x u then 1 else 0) := by
  classical
  unfold degreeIn
  have e : (W.erase x).filter (G.Adj u) = (W.filter (G.Adj u)).erase x := by
    ext v; simp [and_assoc,and_left_comm]
  rw [e]
  by_cases adj : G.Adj x u
  · have mem : x ∈ W.filter (G.Adj u) := mem_filter.mpr ⟨hx,adj.symm⟩
    rw [if_pos adj,card_erase_of_mem mem]
    have pos := card_pos.mpr (show (W.filter (G.Adj u)).Nonempty from ⟨x,mem⟩)
    omega
  · have out : x ∉ W.filter (G.Adj u) := fun mem => adj (mem_filter.mp mem).2.symm
    rw [if_neg adj,erase_eq_of_notMem out,Nat.add_zero]

/-- The minimum-degree pivot step, including the exact loss of the
internal degree sum and the lift of the inductive path in the graph. -/
theorem pivot {W : Finset V} {x z : V} (hx : x ∈ W) (hz : z ∈ W) (xz : x ≠ z)
    (many : 4 ≤ W.card) (positive : ∀ u ∈ W, 1 ≤ degreeIn G W u)
    (neighbor : ∃ u ∈ (W.erase x).erase z, G.Adj x u)
    (smaller : ∀ u ∈ (W.erase x).erase z, G.Adj x u → FixedEnds G (W.erase x) u z) :
    FixedEnds G W x z := by
  classical
  let U := (W.erase x).erase z
  let A := U.filter (G.Adj x)
  have nonempty : A.Nonempty := by
    obtain ⟨u,hu,h⟩ := neighbor
    exact ⟨u,mem_filter.mpr ⟨hu,h⟩⟩
  obtain ⟨v,hv,minimal⟩ := A.exists_min_image (degreeIn G W) nonempty
  obtain ⟨vU,adj⟩ := mem_filter.mp hv
  have vW : v ∈ W := mem_of_mem_erase (mem_of_mem_erase vU)
  have zW : z ∈ W.erase x := mem_erase.mpr ⟨xz.symm,hz⟩
  have size : U.card+2=W.card := by
    dsimp [U]
    rw [card_erase_of_mem zW,card_erase_of_mem hx]
    omega
  have vdeg : degreeIn G W v ≤ W.card-1 := by
    have sub : W.filter (G.Adj v) ⊆ W.erase v := by
      intro u hu
      obtain ⟨inW,e⟩ := mem_filter.mp hu
      exact mem_erase.mpr ⟨e.ne.symm,inW⟩
    simpa [degreeIn,card_erase_of_mem vW] using card_le_card sub
  have step (u) (hu : u ∈ U) :
      degreeIn G W v ≤ degreeIn G W u + (if u ∈ A then 0 else U.card) := by
    by_cases mem : u ∈ A
    · simpa [mem] using minimal u mem
    · have huW := mem_of_mem_erase (mem_of_mem_erase hu)
      have p := positive u huW
      rw [if_neg mem]
      omega
  have all := sum_le_sum step
  have sub : A ⊆ U := filter_subset .. 
  have leftover : (∑ u ∈ U, if u ∈ A then 0 else U.card) = (U.card-A.card)*U.card := by
    rw [sum_ite]
    simp [filter_notMem_eq_sdiff,card_sdiff_of_subset sub]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,leftover] at all
  obtain ⟨p,hp,memP,smallerBill⟩ := smaller v vU adj
  have eU : ((W.erase x).erase v).erase z = U.erase v := by ext u; simp [U,and_left_comm]
  change (∑ u ∈ ((W.erase x).erase v).erase z,degreeIn G (W.erase x) u) ≤
    (((W.erase x).erase v).erase z).card*p.length at smallerBill
  rw [eU,card_erase_of_mem vU] at smallerBill
  have drop : (∑ u ∈ U.erase v, (if G.Adj x u then 1 else 0 : ℕ)) = A.card-1 := by
    rw [sum_boole]
    have sets : (U.erase v).filter (G.Adj x) = A.erase v := by
      ext u; simp [A,and_assoc,and_left_comm]
    rw [sets,card_erase_of_mem hv]
    rfl
  -- Expand the lost incidences only on the restricted sum.
  have sumD : (∑ u ∈ U.erase v,degreeIn G (W.erase x) u) + (A.card-1) + degreeIn G W v =
      (∑ u ∈ U,degreeIn G W u) := by
    have h := sum_erase_add (s := U) (a := v) (degreeIn G W) vU
    conv at h => lhs; arg 1; arg 2; ext u; rw [degree_erase G hx]
    rwa [sum_add_distrib,drop] at h
  refine ⟨p.cons adj,(Walk.cons_isPath_iff ..).mpr ⟨hp,fun h => (mem_erase.mp (memP x h)).1 rfl⟩,?_,?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hx
    · exact mem_of_mem_erase (memP u hu)
  · change (∑ u ∈ U,degreeIn G W u) ≤ U.card*(p.length+1)
    have AU := card_le_card sub
    have aPos := card_pos.mpr nonempty
    have uPos : 1 < U.card := by omega
    have dropA := Nat.sub_add_cancel AU
    have am := Nat.sub_add_cancel (show 1 ≤ A.card by omega)
    have um := Nat.sub_add_cancel (show 1 ≤ U.card by omega)
    by_contra! bad
    have h1 := Nat.mul_le_mul_left U.card smallerBill
    have h2 := Nat.mul_lt_mul_of_pos_left bad (show 0 < U.card-1 by omega)
    zify at all sumD smallerBill bad h1 h2 ⊢
    push_cast at *
    rw [show ((U.card-1:ℕ):ℤ) = (U.card:ℤ)-1 by omega] at h1 h2
    rw [show ((U.card-A.card:ℕ):ℤ) = (U.card:ℤ)-A.card by omega] at all
    rw [show ((A.card-1:ℕ):ℤ)=(A.card:ℤ)-1 by omega] at sumD
    nlinarith only [all,h1,h2,congrArg (fun q : ℤ => U.card*q) sumD]

end OMA.Fan
end

section
namespace OMA.Dirac

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A cyclic list: consecutive entries are adjacent, and so are the last and the first. -/
def Cyc (G : SimpleGraph V) (c : List V) : Prop :=
  c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b

lemma rot {c : List V} (hc : Cyc G c) {q : V} (hq : q ∈ c) :
    ∃ c' : List V, c'.Perm c ∧ c'.IsChain G.Adj ∧ c'.head? = some q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hq
  refine ⟨(q :: B) ++ A, List.perm_append_comm, ?_, by simp⟩
  obtain ⟨hch, hcl⟩ := hc
  rw [List.isChain_append] at hch
  refine List.isChain_append.2 ⟨hch.2.1, hch.1, ?_⟩
  intro x hx y hy
  apply hcl
  · rw [List.getLast?_append]
    have : (q :: B).getLast? = some x := hx
    simp [this]
  · rw [List.head?_append, hy]
    rfl

lemma edge_not_mem {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj p' =>
    intro hmem
    rw [Walk.edges_cons, List.mem_cons] at hmem
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rcases hmem with h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · subst h2
        have hp' : p'.IsPath := hp.of_cons
        have : p'.length = 0 := by
          rcases p' with _ | ⟨h'', p''⟩
          · rfl
          · exfalso
            have := hp'.support_nodup
            simp at this
        simp [this] at hlen
      · subst h1
        exact hadj.ne rfl
    · exact hnd.1 (Walk.fst_mem_support_of_mem_edges p' h)

lemma cycle_of_list (c : List V) (hnd : c.Nodup) (hc : Cyc G c) (h3 : 3 ≤ c.length) :
    c.length ∈ G.cycleLengths := by
  have hne : c ≠ [] := by
    rintro rfl
    simp at h3
  set W := Walk.ofSupport c hne hc.1
  have hW : W.support = c := Walk.support_ofSupport hne hc.1
  have hWl : W.length = c.length - 1 := Walk.length_ofSupport hne hc.1
  have hpath : W.IsPath := Walk.IsPath.mk' (by rw [hW]; exact hnd)
  have hadj : G.Adj (c.head hne) (c.getLast hne) := by
    refine (?_ : G.Adj (c.getLast hne) (c.head hne)).symm
    apply hc.2
    · exact List.getLast?_eq_getLast hne
    · exact List.head?_eq_some_head hne
  refine ⟨c.head hne, Walk.cons hadj W.reverse, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨hpath.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse]
    exact edge_not_mem W hpath (by omega)
  · rw [Walk.length_cons, Walk.length_reverse, hWl]
    omega

lemma cycle_length_le {a : V} (w : G.Walk a a) (hw : w.IsCycle) : w.length ≤ Fintype.card V := by
  have h1 := hw.support_nodup.length_le_card
  rw [List.length_tail, Walk.length_support] at h1
  omega

lemma getD_zero (l : List V) (hl : l ≠ []) (d : V) : l.getD 0 d = l.head hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl

lemma getD_last (l : List V) (hl : l ≠ []) (d : V) : l.getD (l.length - 1) d = l.getLast hl := by
  rw [List.getLast_eq_getElem, List.getD_eq_getElem]

theorem dirac (h3 : 3 ≤ Fintype.card V) (hconn : ∀ a b : V, G.Reachable a b)
    [DecidableRel G.Adj] (hdeg : ∀ v, Fintype.card V ≤ 2 * G.degree v) :
    ∃ c : List V, c.Nodup ∧ Cyc G c ∧ c.length = Fintype.card V := by
  classical
  set n := Fintype.card V with hn
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let PP : ℕ → Prop := fun k => ∃ l : List V, (l.Nodup ∧ l.IsChain G.Adj) ∧ l.length = k
  have h1 : PP 1 := ⟨[v0], ⟨by simp, List.isChain_singleton _⟩, rfl⟩
  set M := Nat.findGreatest PP n
  obtain ⟨l, ⟨hlnd, hlch⟩, hlM⟩ : PP M := Nat.findGreatest_spec (by omega) h1
  have hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ M :=
    fun l' h1 h2 => Nat.le_findGreatest h1.length_le_card ⟨l', ⟨h1, h2⟩, rfl⟩
  have hM1 : 1 ≤ M := Nat.le_findGreatest (by omega) h1
  have hl_ne : l ≠ [] := by
    rintro rfl
    simp at hlM
    omega
  set q0 := l.head hl_ne
  set z := l.getLast hl_ne
  have hmn : l.length ≤ n := hlnd.length_le_card
  have ext_head : ∀ y, G.Adj q0 y → y ∈ l := by
    intro y hy
    by_contra hyl
    have := hmax (y :: l) (List.nodup_cons.2 ⟨hyl, hlnd⟩)
      (List.IsChain.cons_of_ne_nil hl_ne hlch ((hy).symm))
    simp at this
    omega
  have ext_last : ∀ y, G.Adj z y → y ∈ l := by
    intro y hy
    by_contra hyl
    have hch : (l ++ [y]).IsChain G.Adj := by
      refine List.isChain_append.2 ⟨hlch, List.isChain_singleton _, ?_⟩
      intro x hx y' hy'
      rw [List.getLast?_eq_getLast hl_ne] at hx
      simp at hx hy'
      subst hx hy'
      exact hy
    have hnd : (l ++ [y]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hlnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      rintro rfl
      exact hyl ha
    have := hmax _ hnd hch
    simp at this
    omega
  set m := l.length with hm
  have hq0 : l.getD 0 q0 = q0 := getD_zero l hl_ne q0
  have hz : l.getD (m - 1) q0 = z := getD_last l hl_ne q0
  -- the two index sets
  let S := (Finset.range (m - 1)).filter (fun j => G.Adj q0 (l.getD (j + 1) q0))
  let T := (Finset.range (m - 1)).filter (fun j => G.Adj (l.getD j q0) z)
  have hS : G.degree q0 ≤ S.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := S)
      (f := fun j => l.getD (j + 1) q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_head y hy)
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hq0]
    rw [Finset.mem_image]
    refine ⟨k - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
      exact hy
    · rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
  have hT : G.degree z ≤ T.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := T)
      (f := fun j => l.getD j q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_last y hy)
    have hkm : k ≠ m - 1 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hz]
    rw [Finset.mem_image]
    refine ⟨k, ?_, List.getD_eq_getElem _ _ hk⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    exact (hy).symm
  have hdq := hdeg q0
  have hdz := hdeg z
  obtain ⟨j, hjS, hjT⟩ : ∃ j, j ∈ S ∧ j ∈ T := by
    by_contra hcon
    push Not at hcon
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr hcon
    have hsub : S ∪ T ⊆ Finset.range (m - 1) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_filter.mp hx).1
      · exact (Finset.mem_filter.mp hx).1
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at this
    omega
  rw [Finset.mem_filter, Finset.mem_range] at hjS hjT
  obtain ⟨hjm, hA⟩ := hjS
  obtain ⟨-, hB⟩ := hjT
  -- the cycle
  set c := l.take (j + 1) ++ (l.drop (j + 1)).reverse with hcdef
  have hperm : c.Perm l := by
    have := (List.Perm.append_left (l.take (j + 1)) (List.reverse_perm (l.drop (j + 1))))
    rw [List.take_append_drop] at this
    exact this
  have hcnd : c.Nodup := hperm.nodup_iff.mpr hlnd
  have hj1 : j < m := by omega
  have hj2 : j + 1 < m := by omega
  have e1 : (l.take (j + 1)).getLast? = some (l.getD j q0) := by
    rw [List.getLast?_take, List.getD_eq_getElem _ _ hj1]
    simp [List.getElem?_eq_getElem hj1]
  have e2 : (l.drop (j + 1)).reverse.head? = some z := by
    rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega), List.getLast?_eq_getLast hl_ne]
  have e3 : c.getLast? = some (l.getD (j + 1) q0) := by
    rw [hcdef, List.getLast?_append, List.getLast?_reverse, List.head?_drop,
      List.getElem?_eq_getElem hj2, List.getD_eq_getElem _ _ hj2]
    rfl
  have e4 : c.head? = some q0 := by
    rw [hcdef, List.head?_append, List.head?_take]
    simp [List.head?_eq_some_head hl_ne, q0]
  have hcyc : Cyc G c := by
    refine ⟨List.isChain_append.2 ⟨hlch.take _, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_reverse]
      exact (hlch.drop _).imp (fun a b h => h.symm)
    · intro x hx y hy
      rw [e1] at hx
      rw [e2] at hy
      simp at hx hy
      subst hx hy
      exact hB
    · intro a ha b hb
      rw [e3] at ha
      rw [e4] at hb
      simp at ha hb
      subst ha hb
      exact (hA).symm
  -- every vertex lies on the path
  have hall : ∀ w, w ∈ l := by
    intro w
    by_contra hw
    obtain ⟨p⟩ := hconn q0 w
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x ∈ l} (List.head_mem hl_ne) hw
    have hqc : d.fst ∈ c := hperm.mem_iff.mpr hd1
    obtain ⟨c', hc'p, hc'ch, hc'h⟩ := rot hcyc hqc
    have hnd' : (d.snd :: c').Nodup := by
      refine List.nodup_cons.2 ⟨?_, (hc'p.trans hperm).nodup_iff.mpr hlnd⟩
      intro hmem
      exact hd2 ((hc'p.trans hperm).mem_iff.mp hmem)
    have hch' : (d.snd :: c').IsChain G.Adj := by
      refine List.isChain_cons.2 ⟨?_, hc'ch⟩
      intro y hy
      rw [hc'h] at hy
      simp at hy
      subst hy
      exact (d.adj).symm
    have := hmax _ hnd' hch'
    rw [List.length_cons, (hc'p.trans hperm).length_eq] at this
    omega
  have hmn' : m = n := by
    have h1 : l.toFinset = Finset.univ := by
      ext w
      simp [hall w]
    have h2 := List.toFinset_card_of_nodup hlnd
    rw [h1, Finset.card_univ] at h2
    omega
  exact ⟨c, hcnd, hcyc, by rw [hperm.length_eq]; exact hmn'⟩

end OMA.Dirac

open SimpleGraph OMA.Dirac in
theorem OMA.BondySmall.one : type_of% @Arxiv.«2606.03696».bondy_conjecture.variants.one := by
  intro V _ _ G _ hG hd a C hC hlong u v P hP
  exfalso
  classical
  set n := Fintype.card V
  have hu : u.1 ∉ C.support := u.2
  have hCle : C.length + 1 ≤ n := by
    have hnd := hC.support_nodup
    have hsub : C.support.tail.toFinset ⊆ Finset.univ.erase u.1 := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      exact hu (List.mem_of_mem_tail (List.mem_toFinset.mp hx))
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, List.length_tail, Walk.length_support] at this
    have h3 := hC.three_le_length
    omega
  have h3 := hC.three_le_length
  have hdeg : ∀ w, n ≤ 2 * G.degree w := by
    intro w
    have h1 : (G.minDegree : ℝ) ≤ G.degree w := by exact_mod_cast G.minDegree_le_degree w
    have h2 : (n : ℝ) ≤ 2 * G.degree w := by linarith
    exact_mod_cast h2
  have hconn : ∀ x y : V, G.Reachable x y := by
    intro x y
    have hc := hG.2 ∅ (by simp)
    have hr := hc.preconnected ⟨x, by simp⟩ ⟨y, by simp⟩
    exact hr.map (Embedding.induce _).toHom
  obtain ⟨c, hcnd, hcyc, hclen⟩ := dirac (by omega) hconn hdeg
  have hmem := cycle_of_list c hcnd hcyc (by omega)
  have hbdd : BddAbove G.cycleLengths := by
    refine ⟨n, ?_⟩
    rintro k ⟨b, w, hw, rfl⟩
    exact cycle_length_le w hw
  have := le_csSup hbdd hmem
  rw [hclen] at this
  have hcirc : G.circumference = C.length := hlong.symm
  unfold circumference at hcirc
  omega

namespace OMA.Bondy2

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A cyclic list: consecutive entries are adjacent, and so are the last and the first. -/
def Cyc (G : SimpleGraph V) (c : List V) : Prop :=
  c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b

lemma edge_not_mem {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj p' =>
    intro hmem
    rw [Walk.edges_cons, List.mem_cons] at hmem
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rcases hmem with h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · subst h2
        have hp' : p'.IsPath := hp.of_cons
        have : p'.length = 0 := by
          rcases p' with _ | ⟨h'', p''⟩
          · rfl
          · exfalso
            have := hp'.support_nodup
            simp at this
        simp [this] at hlen
      · subst h1
        exact hadj.ne rfl
    · exact hnd.1 (Walk.fst_mem_support_of_mem_edges p' h)

lemma cycle_of_list (c : List V) (hnd : c.Nodup) (hc : Cyc G c) (h3 : 3 ≤ c.length) :
    c.length ∈ G.cycleLengths := by
  have hne : c ≠ [] := by
    rintro rfl
    simp at h3
  set W := Walk.ofSupport c hne hc.1
  have hW : W.support = c := Walk.support_ofSupport hne hc.1
  have hWl : W.length = c.length - 1 := Walk.length_ofSupport hne hc.1
  have hpath : W.IsPath := Walk.IsPath.mk' (by rw [hW]; exact hnd)
  have hadj : G.Adj (c.head hne) (c.getLast hne) := by
    refine (?_ : G.Adj (c.getLast hne) (c.head hne)).symm
    apply hc.2
    · exact List.getLast?_eq_some_getLast hne
    · exact List.head?_eq_some_head hne
  refine ⟨c.head hne, Walk.cons hadj W.reverse, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨hpath.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse]
    exact edge_not_mem W hpath (by omega)
  · rw [Walk.length_cons, Walk.length_reverse, hWl]
    omega

lemma cycle_length_le {a : V} (w : G.Walk a a) (hw : w.IsCycle) : w.length ≤ Fintype.card V := by
  have h1 := hw.support_nodup.length_le_card
  rw [List.length_tail, Walk.length_support] at h1
  omega

/-- A longest cycle of length `c`, written as a `c`-periodic sequence of vertices. -/
structure CycData (G : SimpleGraph V) (c : ℕ) (f : ℕ → V) : Prop where
  three : 3 ≤ c
  adj : ∀ t, G.Adj (f t) (f (t + 1))
  per : ∀ t, f (t + c) = f t
  inj : ∀ s t, s < c → t < c → f s = f t → s = t
  max : ∀ M : List V, M.Nodup → Cyc G M → 3 ≤ M.length → M.length ≤ c

/-- A path `Q` outside the cycle, from a neighbour of `f 0` to a neighbour of `f j`. -/
structure QP (G : SimpleGraph V) (f : ℕ → V) (Q : List V) (j : ℕ) : Prop where
  nd : Q.Nodup
  ne : Q ≠ []
  ch : Q.IsChain G.Adj
  off : ∀ z ∈ Q, ∀ t, f t ≠ z
  hd : ∀ q ∈ Q.head?, G.Adj (f 0) q
  tl : ∀ q ∈ Q.getLast?, G.Adj q (f j)

lemma chain_join {α : Type*} {R : α → α → Prop} {l1 l2 : List α} {x y : α}
    (h1 : l1.IsChain R) (h2 : l2.IsChain R) (hx : l1.getLast? = some x)
    (hy : l2.head? = some y) (hxy : R x y) : (l1 ++ l2).IsChain R := by
  refine List.isChain_append.2 ⟨h1, h2, ?_⟩
  intro a ha b hb
  rw [hx] at ha
  rw [hy] at hb
  simp only [Option.mem_def, Option.some.injEq] at ha hb
  subst ha hb
  exact hxy

lemma last_join {α : Type*} {l1 l2 : List α} {z : α} (h : l2.getLast? = some z) :
    (l1 ++ l2).getLast? = some z := by
  rw [List.getLast?_append, h]
  rfl

lemma head_join {α : Type*} {l1 l2 : List α} {z : α} (h : l1.head? = some z) :
    (l1 ++ l2).head? = some z := by
  rw [List.head?_append, h]
  rfl

lemma head_up (s k : ℕ) : (List.range' s (k + 1)).head? = some s := by
  simp [List.range'_succ]

lemma last_up (s k : ℕ) : (List.range' s (k + 1)).getLast? = some (s + k) := by
  simp [List.range'_concat]

lemma head_dn (s k : ℕ) : (List.range' s (k + 1)).reverse.head? = some (s + k) := by
  rw [List.head?_reverse, last_up]

lemma last_dn (s k : ℕ) : (List.range' s (k + 1)).reverse.getLast? = some s := by
  rw [List.getLast?_reverse, head_up]

namespace CycData

variable {c : ℕ} {f : ℕ → V}

lemma per_mul (hD : CycData G c f) (t k : ℕ) : f (t + c * k) = f t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hD.per, ih]

lemma mod_eq (hD : CycData G c f) (t : ℕ) : f t = f (t % c) := by
  conv_lhs => rw [← Nat.mod_add_div t c]
  exact hD.per_mul _ _

lemma fc (hD : CycData G c f) : f c = f 0 := by
  simpa using hD.per 0

lemma win (hD : CycData G c f) {s p q : ℕ} (hp1 : s ≤ p) (hp2 : p < s + c) (hq1 : s ≤ q)
    (hq2 : q < s + c) (h : f p = f q) : p = q := by
  have hc : 0 < c := by have := hD.three; omega
  rw [hD.mod_eq p, hD.mod_eq q] at h
  have h1 := hD.inj _ _ (Nat.mod_lt _ hc) (Nat.mod_lt _ hc) h
  rcases le_total p q with hpq | hpq
  · have hd : c ∣ q - p := (Nat.modEq_iff_dvd' hpq).1 h1
    have : q - p < c := by omega
    have := Nat.eq_zero_of_dvd_of_lt hd this
    omega
  · have hd : c ∣ p - q := (Nat.modEq_iff_dvd' hpq).1 h1.symm
    have : p - q < c := by omega
    have := Nat.eq_zero_of_dvd_of_lt hd this
    omega

lemma rot (hD : CycData G c f) (p : ℕ) : CycData G c (fun t => f (t + p)) where
  three := hD.three
  adj t := by
    have := hD.adj (t + p)
    rwa [show t + p + 1 = t + 1 + p by omega] at this
  per t := by
    show f (t + c + p) = f (t + p)
    rw [show t + c + p = t + p + c by omega, hD.per]
  inj s t hs ht h := by
    have := hD.win (s := p) (p := s + p) (q := t + p) (by omega) (by omega) (by omega)
      (by omega) h
    omega
  max := hD.max

lemma range_rot (hD : CycData G c f) (p : ℕ) (z : V) :
    (∃ t, f (t + p) = z) ↔ ∃ t, f t = z := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, ht⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t + c * p - p, ?_⟩
    have hc : 1 ≤ c := by have := hD.three; omega
    have : p ≤ c * p := Nat.le_mul_of_pos_left p (by omega)
    rw [show t + c * p - p + p = t + c * p by omega, hD.per_mul]

lemma chain_up (hD : CycData G c f) (s k : ℕ) :
    (List.range' s k).IsChain (fun p q => G.Adj (f p) (f q)) :=
  (List.isChain_range' s k 1).imp (fun p q h => by subst h; exact hD.adj p)

lemma chain_dn (hD : CycData G c f) (s k : ℕ) :
    (List.range' s k).reverse.IsChain (fun p q => G.Adj (f p) (f q)) := by
  rw [List.isChain_reverse]
  exact (List.isChain_range' s k 1).imp (fun p q h => by subst h; exact (hD.adj p).symm)

lemma reroute (hD : CycData G c f) (Q X : List V) (j : ℕ) (hQ : QP G f Q j)
    (hXnd : X.Nodup) (hXc : X.IsChain G.Adj) (hX0 : X.head? = some (f j))
    (hX1 : X.getLast? = some (f c)) (hdisj : ∀ z ∈ Q, z ∉ X)
    (hlen : c < Q.length + X.length) : False := by
  have hnd : (Q ++ X).Nodup :=
    List.nodup_append.2 ⟨hQ.nd, hXnd, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hcyc : Cyc G (Q ++ X) := by
    refine ⟨chain_join hQ.ch hXc (List.getLast?_eq_some_getLast hQ.ne) hX0
      (hQ.tl _ (List.getLast?_eq_some_getLast hQ.ne)), ?_⟩
    intro x hx y hy
    rw [last_join hX1] at hx
    rw [head_join (List.head?_eq_some_head hQ.ne)] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    rw [hD.fc]
    exact hQ.hd _ (List.head?_eq_some_head hQ.ne)
  have := hD.max _ hnd hcyc (by rw [List.length_append]; have := hD.three; omega)
  rw [List.length_append] at this
  omega

lemma reroute_idx (hD : CycData G c f) (Q : List V) (I : List ℕ) (j : ℕ) (hQ : QP G f Q j)
    (hInd : I.Nodup) (hIr : ∀ t ∈ I, 1 ≤ t ∧ t ≤ c)
    (hIc : I.IsChain (fun p q => G.Adj (f p) (f q)))
    (hI0 : I.head? = some j) (hI1 : I.getLast? = some c) (hlen : c < Q.length + I.length) :
    False := by
  refine hD.reroute Q (I.map f) j hQ ?_ ?_ ?_ ?_ ?_ ?_
  · refine List.Nodup.map_on ?_ hInd
    intro x hx y hy hxy
    have := hIr x hx
    have := hIr y hy
    exact hD.win (s := 1) (by omega) (by omega) (by omega) (by omega) hxy
  · exact (List.isChain_map f).2 hIc
  · simp [hI0]
  · simp [hI1]
  · intro z hz hzX
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hzX
    exact hQ.off _ hz t rfl
  · simpa using hlen

lemma alpha (hD : CycData G c f) {Q : List V} (hQ : QP G f Q 1) : False := by
  have h3 := hD.three
  obtain ⟨k, hk⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  refine hD.reroute_idx Q (List.range' 1 c) 1 hQ List.nodup_range' ?_ (hD.chain_up 1 c)
    ?_ ?_ ?_
  · intro t ht
    rw [List.mem_range'_1] at ht
    omega
  · rw [hk, head_up]
  · rw [hk, last_up]
    congr 1
    omega
  · have : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne
    simp
    omega

lemma F1 (hD : CycData G c f) {Q : List V} {j : ℕ} (hQ : QP G f Q j) (hjc : j < c) {t : ℕ}
    (ht1 : 1 ≤ t) (htj : t < j) (h1 : G.Adj (f t) (f (j + 1))) (h2 : G.Adj (f (t + 1)) (f 1)) :
    False := by
  obtain ⟨k1, hk1⟩ : ∃ k, j - t = k + 1 := ⟨j - t - 1, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  obtain ⟨k3, hk3⟩ : ∃ k, c - j = k + 1 := ⟨c - j - 1, by omega⟩
  refine hD.reroute_idx Q ((List.range' (t + 1) (k1 + 1)).reverse ++ List.range' 1 (k2 + 1) ++
    List.range' (j + 1) (k3 + 1)) j hQ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_append,
      List.mem_range'_1]
    refine ⟨⟨List.nodup_range', List.nodup_range', ?_⟩, List.nodup_range', ?_⟩
    · intro a ha b hb
      omega
    · intro a ha b hb
      rcases ha with ha | ha <;> omega
  · intro x hx
    simp only [List.mem_append, List.mem_reverse, List.mem_range'_1] at hx
    omega
  · refine chain_join (chain_join (hD.chain_dn _ _) (hD.chain_up _ _) (last_dn _ _)
      (head_up _ _) ?_) (hD.chain_up _ _) (last_join (last_up _ _)) (head_up _ _) ?_
    · exact h2
    · rw [show 1 + k2 = t by omega]
      exact h1
  · rw [head_join (head_join (head_dn _ _))]
    congr 1
    omega
  · rw [last_join (last_up _ _)]
    congr 1
    omega
  · have : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne
    simp only [List.length_append, List.length_reverse, List.length_range']
    omega

lemma F2 (hD : CycData G c f) {Q : List V} {j : ℕ} (hQ : QP G f Q j) (hj1 : 1 ≤ j) {t : ℕ}
    (hjt : j < t) (htc : t < c) (h1 : G.Adj (f t) (f 1)) (h2 : G.Adj (f (t + 1)) (f (j + 1))) :
    False := by
  obtain ⟨k1, hk1⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k, t - j = k + 1 := ⟨t - j - 1, by omega⟩
  obtain ⟨k3, hk3⟩ : ∃ k, c - t = k + 1 := ⟨c - t - 1, by omega⟩
  refine hD.reroute_idx Q ((List.range' 1 (k1 + 1)).reverse ++
    (List.range' (j + 1) (k2 + 1)).reverse ++ List.range' (t + 1) (k3 + 1)) j hQ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_append,
      List.mem_range'_1]
    refine ⟨⟨List.nodup_range', List.nodup_range', ?_⟩, List.nodup_range', ?_⟩
    · intro a ha b hb
      omega
    · intro a ha b hb
      rcases ha with ha | ha <;> omega
  · intro x hx
    simp only [List.mem_append, List.mem_reverse, List.mem_range'_1] at hx
    omega
  · refine chain_join (chain_join (hD.chain_dn _ _) (hD.chain_dn _ _) (last_dn _ _)
      (head_dn _ _) ?_) (hD.chain_up _ _) (last_join (last_dn _ _)) (head_up _ _) ?_
    · rw [show j + 1 + k2 = t by omega]
      exact h1.symm
    · exact h2.symm
  · rw [head_join (head_join (head_dn _ _))]
    congr 1
    omega
  · rw [last_join (last_up _ _)]
    congr 1
    omega
  · have : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne
    simp only [List.length_append, List.length_reverse, List.length_range']
    omega

lemma F3 (hD : CycData G c f) {Q : List V} {j : ℕ} (hQ : QP G f Q j) (hQ2 : 2 ≤ Q.length)
    (hj1 : 1 ≤ j) {t : ℕ} (hjt : j < t) (htc : t + 1 < c) (h1 : G.Adj (f t) (f 1))
    (h2 : G.Adj (f (t + 2)) (f (j + 1))) : False := by
  obtain ⟨k1, hk1⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k, t - j = k + 1 := ⟨t - j - 1, by omega⟩
  obtain ⟨k3, hk3⟩ : ∃ k, c - t - 1 = k + 1 := ⟨c - t - 2, by omega⟩
  refine hD.reroute_idx Q ((List.range' 1 (k1 + 1)).reverse ++
    (List.range' (j + 1) (k2 + 1)).reverse ++ List.range' (t + 2) (k3 + 1)) j hQ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_append,
      List.mem_range'_1]
    refine ⟨⟨List.nodup_range', List.nodup_range', ?_⟩, List.nodup_range', ?_⟩
    · intro a ha b hb
      omega
    · intro a ha b hb
      rcases ha with ha | ha <;> omega
  · intro x hx
    simp only [List.mem_append, List.mem_reverse, List.mem_range'_1] at hx
    omega
  · refine chain_join (chain_join (hD.chain_dn _ _) (hD.chain_dn _ _) (last_dn _ _)
      (head_dn _ _) ?_) (hD.chain_up _ _) (last_join (last_dn _ _)) (head_up _ _) ?_
    · rw [show j + 1 + k2 = t by omega]
      exact h1.symm
    · exact h2.symm
  · rw [head_join (head_join (head_dn _ _))]
    congr 1
    omega
  · rw [last_join (last_up _ _)]
    congr 1
    omega
  · simp only [List.length_append, List.length_reverse, List.length_range']
    omega

lemma F6 (hD : CycData G c f) {Q : List V} {j : ℕ} (hQ : QP G f Q j) (hj1 : 1 ≤ j)
    (hjc : j < c) {r : V} (hr : ∀ t, f t ≠ r) (hrQ : r ∉ Q) (h1 : G.Adj r (f 1))
    (h2 : G.Adj r (f (j + 1))) : False := by
  obtain ⟨k1, hk1⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k3, hk3⟩ : ∃ k, c - j = k + 1 := ⟨c - j - 1, by omega⟩
  refine hD.reroute Q (((List.range' 1 (k1 + 1)).reverse.map f ++ [r]) ++
    (List.range' (j + 1) (k3 + 1)).map f) j hQ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, List.nodup_singleton _, ?_⟩, ?_, ?_⟩
    · refine List.Nodup.map_on ?_ (List.nodup_reverse.2 List.nodup_range')
      intro x hx y hy hxy
      simp only [List.mem_reverse, List.mem_range'_1] at hx hy
      exact hD.win (s := 1) (by omega) (by omega) (by omega) (by omega) hxy
    · intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb hab
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
      exact hr t rfl
    · refine List.Nodup.map_on ?_ List.nodup_range'
      intro x hx y hy hxy
      simp only [List.mem_range'_1] at hx hy
      exact hD.win (s := 1) (by omega) (by omega) (by omega) (by omega) hxy
    · intro a ha b hb hab
      subst hab
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hb
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | ha
      · obtain ⟨t, ht, he⟩ := List.mem_map.1 ha
        simp only [List.mem_reverse, List.mem_range'_1] at ht ht'
        have := hD.win (s := 1) (by omega) (by omega) (by omega) (by omega) he
        omega
      · exact hr t' ha
  · have hA1 : ((List.range' 1 (k1 + 1)).reverse.map f).getLast? = some (f 1) := by
      rw [List.getLast?_map, last_dn]
      rfl
    have hB0 : ((List.range' (j + 1) (k3 + 1)).map f).head? = some (f (j + 1)) := by
      rw [List.head?_map, head_up]
      rfl
    exact chain_join (chain_join ((List.isChain_map f).2 (hD.chain_dn _ _))
      (List.isChain_singleton _) hA1 rfl h1.symm) ((List.isChain_map f).2 (hD.chain_up _ _))
      (last_join rfl) hB0 h2
  · have hA0 : ((List.range' 1 (k1 + 1)).reverse.map f).head? = some (f j) := by
      rw [List.head?_map, head_dn, show 1 + k1 = j by omega]
      rfl
    exact head_join (head_join hA0)
  · have hB1 : ((List.range' (j + 1) (k3 + 1)).map f).getLast? = some (f c) := by
      rw [List.getLast?_map, last_up, show j + 1 + k3 = c by omega]
      rfl
    exact last_join hB1
  · intro z hz hzX
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hzX
    rcases hzX with (⟨t, -, rfl⟩ | rfl) | ⟨t, -, rfl⟩
    · exact hQ.off _ hz t rfl
    · exact hrQ hz
    · exact hQ.off _ hz t rfl
  · have : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne
    simp only [List.length_append, List.length_map, List.length_reverse, List.length_range',
      List.length_singleton]
    omega

end CycData

/-- Hypotheses on the vertex set `H` of a component of the graph outside the cycle. -/
structure HH (G : SimpleGraph V) (f : ℕ → V) (H : Set V) : Prop where
  off : ∀ z ∈ H, ∀ t, f t ≠ z
  adj : ∀ z ∈ H, ∀ w, (∀ t, f t ≠ w) → G.Adj z w → w ∈ H
  path : ∀ z ∈ H, ∀ z' ∈ H, ∃ Q : List V, Q.Nodup ∧ Q.IsChain G.Adj ∧ Q.head? = some z ∧
    Q.getLast? = some z' ∧ (∀ w ∈ Q, w ∈ H) ∧ (z ≠ z' → 2 ≤ Q.length)

namespace CycData

variable {c : ℕ} {f : ℕ → V} {H : Set V}

lemma HH_rot (hD : CycData G c f) (hH : HH G f H) (p : ℕ) : HH G (fun t => f (t + p)) H where
  off z hz t := hH.off z hz (t + p)
  adj z hz w hw h := by
    refine hH.adj z hz w ?_ h
    intro t ht
    obtain ⟨s, hs⟩ := (hD.range_rot p w).2 ⟨t, ht⟩
    exact hw s hs
  path := hH.path

lemma qpath (hH : HH G f H) {z z' : V} (hz : z ∈ H) (hz' : z' ∈ H) {j : ℕ}
    (h0 : G.Adj (f 0) z) (hj : G.Adj z' (f j)) :
    ∃ Q, QP G f Q j ∧ (∀ w ∈ Q, w ∈ H) ∧ (z ≠ z' → 2 ≤ Q.length) := by
  obtain ⟨Q, hnd, hch, hh, hl, hQH, hlen⟩ := hH.path z hz z' hz'
  refine ⟨Q, ⟨hnd, ?_, hch, fun w hw => hH.off w (hQH w hw), ?_, ?_⟩, hQH, hlen⟩
  · rintro rfl
    simp at hh
  · intro q hq
    rw [hh] at hq
    simp only [Option.mem_def, Option.some.injEq] at hq
    subst hq
    exact h0
  · intro q hq
    rw [hl] at hq
    simp only [Option.mem_def, Option.some.injEq] at hq
    subst hq
    exact hj

lemma no_adj_succ (hD : CycData G c f) (hH : HH G f H) {t : ℕ} {z z' : V} (hz : z ∈ H)
    (hz' : z' ∈ H) (h0 : G.Adj (f t) z) (h1 : G.Adj (f (t + 1)) z') : False := by
  obtain ⟨Q, hQ, -, -⟩ := qpath (f := fun s => f (s + t)) (hD.HH_rot hH t) hz hz' (j := 1)
    (by simpa using h0) (by show G.Adj z' (f (1 + t)); rw [Nat.add_comm]; exact h1.symm)
  exact (hD.rot t).alpha hQ

lemma beta_gen (hD : CycData G c f) (hH : HH G f H) {t : ℕ} (ht1 : 1 ≤ t) (htc : t + 1 < c)
    {z z' : V} (hz : z ∈ H) (hz' : z' ∈ H) (h0 : G.Adj (f 0) z) (h1 : G.Adj (f t) z')
    (h : G.Adj (f (t + 1)) (f 1)) : False := by
  obtain ⟨Q, hQ, -, -⟩ := qpath hH hz hz' h0 h1.symm
  exact hD.F2 hQ ht1 (t := t + 1) (by omega) htc h (hD.adj (t + 1)).symm

lemma split_card (P : ℕ → Prop) [DecidablePred P] (a b d : ℕ) (hab : a ≤ b + 1) (hbd : b ≤ d) :
    ((Finset.Icc a d).filter P).card =
      ((Finset.Icc a b).filter P).card + ((Finset.Icc (b + 1) d).filter P).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases htb : t ≤ b
      · exact Or.inl ⟨⟨h1, htb⟩, h3⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, by omega⟩, h3⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
  · rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht ht'
    omega

/-- The heart of the argument: two consecutive attachments `f 0` and `f j` of `H`, joined
through `H` by a path with at least two vertices, give three vertices whose degrees sum to
at most `n + 1`. -/
theorem core [DecidableRel G.Adj] (hD : CycData G c f) (hH : HH G f H) {x : V} (hx : x ∈ H)
    {j : ℕ} {h1 h2 : V} (hh1 : h1 ∈ H) (hh2 : h2 ∈ H) (hne : h1 ≠ h2)
    (ha : G.Adj (f 0) h1) (hb : G.Adj (f j) h2) (hj0 : 0 < j) (hjc : j < c)
    (hmin : ∀ e, 0 < e → e < j → ∀ h ∈ H, ¬ G.Adj (f e) h)
    (hdeg : ∀ w, Fintype.card V + 2 ≤ 3 * G.degree w) : False := by
  classical
  have hc3 := hD.three
  have hα : ∀ t, (∃ h ∈ H, G.Adj (f t) h) → (∃ h ∈ H, G.Adj (f (t + 1)) h) → False := by
    rintro t ⟨z, hz, hz1⟩ ⟨z', hz', hz2⟩
    exact hD.no_adj_succ hH hz hz' hz1 hz2
  have hA0 : ∃ h ∈ H, G.Adj (f 0) h := ⟨h1, hh1, ha⟩
  have hAj : ∃ h ∈ H, G.Adj (f j) h := ⟨h2, hh2, hb⟩
  have hj2 : 2 ≤ j := by
    by_contra hcon
    have : j = 1 := by omega
    subst this
    exact hα 0 hA0 hAj
  have hAc1 : ¬ ∃ h ∈ H, G.Adj (f (c - 1)) h := by
    intro h
    apply hα (c - 1) h
    rw [show c - 1 + 1 = c by omega, hD.fc]
    exact hA0
  have hjc2 : j + 2 ≤ c := by
    by_contra hcon
    have : j = c - 1 := by omega
    rw [this] at hAj
    exact hAc1 hAj
  have hAu : ¬ ∃ h ∈ H, G.Adj (f 1) h := fun h => hα 0 hA0 h
  have hAv : ¬ ∃ h ∈ H, G.Adj (f (j + 1)) h := fun h => hα j hAj h
  obtain ⟨Q0, hQ0, hQ0H, hQ0l⟩ := qpath hH hh1 hh2 ha hb.symm
  have hQ02 := hQ0l hne
  have cF1 : ∀ t, 1 ≤ t → t < j → G.Adj (f (j + 1)) (f t) → G.Adj (f 1) (f (t + 1)) → False :=
    fun t ht1 htj h1' h2' => hD.F1 hQ0 hjc ht1 htj h1'.symm h2'.symm
  have cF2 : ∀ t, j < t → t < c → G.Adj (f 1) (f t) → G.Adj (f (j + 1)) (f (t + 1)) → False :=
    fun t hjt htc h1' h2' => hD.F2 hQ0 (by omega) hjt htc h1'.symm h2'.symm
  have cF3 : ∀ t, j < t → t + 1 < c → G.Adj (f 1) (f t) → G.Adj (f (j + 1)) (f (t + 2)) →
      False :=
    fun t hjt htc h1' h2' => hD.F3 hQ0 hQ02 (by omega) hjt htc h1'.symm h2'.symm
  have cF6 : ∀ r, (∀ t, f t ≠ r) → r ∉ H → G.Adj (f 1) r → G.Adj (f (j + 1)) r → False :=
    fun r hr hrH h1' h2' =>
      hD.F6 hQ0 (by omega) hjc hr (fun hm => hrH (hQ0H r hm)) h1'.symm h2'.symm
  have cF4u : ∀ t, 2 ≤ t → t + 1 < c → (∃ h ∈ H, G.Adj (f t) h) →
      G.Adj (f 1) (f (t + 1)) → False := by
    rintro t ht2 htc ⟨z', hz', hz'1⟩ h
    exact hD.beta_gen hH (by omega) htc hh1 hz' ha hz'1 h.symm
  have cF4v : ∀ t, j + 2 ≤ t → t + 1 < c → (∃ h ∈ H, G.Adj (f t) h) →
      G.Adj (f (j + 1)) (f (t + 1)) → False := by
    rintro t ht2 htc ⟨z', hz', hz'1⟩ h
    have := (hD.rot j).beta_gen (hD.HH_rot hH j) (t := t - j) (by omega) (by omega) hh2 hz'
      (by simpa using hb)
      (by show G.Adj (f (t - j + j)) z'; rw [show t - j + j = t by omega]; exact hz'1)
    apply this
    show G.Adj (f (t - j + 1 + j)) (f (1 + j))
    rw [show t - j + 1 + j = t + 1 by omega, Nat.add_comm 1 j]
    exact h.symm
  -- counting on the window `[1, c]`
  have claim1 : ((Finset.Icc 1 j).filter (fun t => G.Adj (f 1) (f t))).card +
      ((Finset.Icc 1 j).filter (fun t => G.Adj (f (j + 1)) (f t))).card ≤ j := by
    have e1 : ((Finset.Icc 1 j).filter (fun t => G.Adj (f (j + 1)) (f t))).card ≤
        ((Finset.Icc 1 (j - 1)).filter (fun t => G.Adj (f (j + 1)) (f t))).card + 1 := by
      rw [split_card _ 1 (j - 1) j (by omega) (by omega)]
      have : ((Finset.Icc (j - 1 + 1) j).filter (fun t => G.Adj (f (j + 1)) (f t))).card ≤ 1 := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Nat.card_Icc]
        omega
      omega
    have hY : (((Finset.Icc 1 (j - 1)).filter (fun t => G.Adj (f (j + 1)) (f t))).image
        (· + 1)).card = ((Finset.Icc 1 (j - 1)).filter (fun t => G.Adj (f (j + 1)) (f t))).card :=
      Finset.card_image_of_injective _ (add_left_injective 1)
    have hsub : (Finset.Icc 1 j).filter (fun t => G.Adj (f 1) (f t)) ∪
        ((Finset.Icc 1 (j - 1)).filter (fun t => G.Adj (f (j + 1)) (f t))).image (· + 1) ⊆
        Finset.Icc 2 j := by
      intro t ht
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at ht ⊢
      rcases ht with ⟨⟨h1', h2'⟩, h3⟩ | ⟨s, ⟨⟨hs1, hs2⟩, -⟩, rfl⟩
      · refine ⟨?_, h2'⟩
        by_contra hcon
        have : t = 1 := by omega
        subst this
        exact (G.ne_of_adj h3) rfl
      · omega
    have hdisj : Disjoint ((Finset.Icc 1 j).filter (fun t => G.Adj (f 1) (f t)))
        (((Finset.Icc 1 (j - 1)).filter (fun t => G.Adj (f (j + 1)) (f t))).image (· + 1)) := by
      rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at ht ht'
      obtain ⟨s, ⟨⟨hs1, hs2⟩, hs3⟩, rfl⟩ := ht'
      exact cF1 s hs1 (by omega) hs3 ht.2
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hY, Nat.card_Icc] at this
    omega
  have claim2 : ((Finset.Icc (j + 1) c).filter (fun t => G.Adj (f 1) (f t))).card +
      ((Finset.Icc (j + 1) c).filter (fun t => G.Adj (f (j + 1)) (f t))).card +
      ((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).card ≤ c - j := by
    have e1 : ((Finset.Icc (j + 1) c).filter (fun t => G.Adj (f 1) (f t))).card ≤
        ((Finset.Icc (j + 1) (c - 1)).filter (fun t => G.Adj (f 1) (f t))).card + 1 := by
      rw [split_card _ (j + 1) (c - 1) c (by omega) (by omega)]
      have : ((Finset.Icc (c - 1 + 1) c).filter (fun t => G.Adj (f 1) (f t))).card ≤ 1 := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Nat.card_Icc]
        omega
      omega
    have e2 : ((Finset.Icc (j + 1) c).filter (fun t => G.Adj (f (j + 1)) (f t))).card ≤
        ((Finset.Icc (j + 2) c).filter (fun t => G.Adj (f (j + 1)) (f t))).card := by
      apply Finset.card_le_card
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
      refine ⟨⟨?_, ht.1.2⟩, ht.2⟩
      by_contra hcon
      have : t = j + 1 := by omega
      subst this
      exact (G.ne_of_adj ht.2) rfl
    have hY2 : (((Finset.Icc (j + 2) c).filter (fun t => G.Adj (f (j + 1)) (f t))).image
        (· - 1)).card = ((Finset.Icc (j + 2) c).filter (fun t => G.Adj (f (j + 1)) (f t))).card := by
      apply Finset.card_image_of_injOn
      intro p hp q hq hpq
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hp hq
      simp only at hpq
      omega
    have hZ : (((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).image
        (fun t => if G.Adj (f 1) (f t) then t + 1 else t)).card =
        ((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).card := by
      apply Finset.card_image_of_injOn
      intro p hp q hq hpq
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hp hq
      simp only at hpq
      split_ifs at hpq with h1' h2' h2'
      · omega
      · exfalso
        subst hpq
        exact hα p hp.2 hq.2
      · exfalso
        subst hpq
        exact hα q hq.2 hp.2
      · exact hpq
    have hsub : (Finset.Icc (j + 1) (c - 1)).filter (fun t => G.Adj (f 1) (f t)) ∪
        ((Finset.Icc (j + 2) c).filter (fun t => G.Adj (f (j + 1)) (f t))).image (· - 1) ∪
        ((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).image
          (fun t => if G.Adj (f 1) (f t) then t + 1 else t) ⊆ Finset.Icc (j + 1) (c - 1) := by
      intro t ht
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at ht
      rw [Finset.mem_Icc]
      rcases ht with (⟨h1', -⟩ | ⟨s, ⟨⟨hs1, hs2⟩, -⟩, rfl⟩) | ⟨s, ⟨⟨hs1, hs2⟩, hsA⟩, rfl⟩
      · exact h1'
      · omega
      · have : s ≠ c - 1 := by
          rintro rfl
          exact hAc1 hsA
        split_ifs <;> omega
    have hd1 : Disjoint ((Finset.Icc (j + 1) (c - 1)).filter (fun t => G.Adj (f 1) (f t)))
        (((Finset.Icc (j + 2) c).filter (fun t => G.Adj (f (j + 1)) (f t))).image (· - 1)) := by
      rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at ht ht'
      obtain ⟨s, ⟨⟨hs1, hs2⟩, hs3⟩, rfl⟩ := ht'
      have hs : s - 1 + 1 = s := by omega
      exact cF2 (s - 1) (by omega) (by omega) ht.2 (by rw [hs]; exact hs3)
    have hd2 : Disjoint ((Finset.Icc (j + 1) (c - 1)).filter (fun t => G.Adj (f 1) (f t)) ∪
        ((Finset.Icc (j + 2) c).filter (fun t => G.Adj (f (j + 1)) (f t))).image (· - 1))
        (((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).image
          (fun t => if G.Adj (f 1) (f t) then t + 1 else t)) := by
      rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at ht ht'
      obtain ⟨s, ⟨⟨hs1, hs2⟩, hsA⟩, rfl⟩ := ht'
      have hs3 : s ≠ j + 1 := by
        rintro rfl
        exact hAv hsA
      have hs4 : s ≠ c - 1 := by
        rintro rfl
        exact hAc1 hsA
      by_cases hPs : G.Adj (f 1) (f s)
      · rw [if_pos hPs] at ht
        rcases ht with ⟨-, hP⟩ | ⟨r, ⟨⟨hr1, hr2⟩, hr3⟩, hr⟩
        · exact cF4u s (by omega) (by omega) hsA hP
        · have : r = s + 2 := by omega
          subst this
          exact cF3 s (by omega) (by omega) hPs hr3
      · rw [if_neg hPs] at ht
        rcases ht with ⟨-, hP⟩ | ⟨r, ⟨⟨hr1, hr2⟩, hr3⟩, hr⟩
        · exact hPs hP
        · have : r = s + 1 := by omega
          subst this
          exact cF4v s (by omega) (by omega) hsA hr3
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hY2, hZ,
      Nat.card_Icc] at this
    omega
  have claim3 : ((Finset.Icc 1 c).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).card ≤
      ((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).card + 2 := by
    have hsub : (Finset.Icc 1 c).filter (fun t => ∃ h ∈ H, G.Adj (f t) h) ⊆ insert j (insert c
        ((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h))) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      by_cases h1' : t = j
      · exact Or.inl h1'
      by_cases h2' : t = c
      · exact Or.inr (Or.inl h2')
      refine Or.inr (Or.inr ⟨⟨?_, by omega⟩, ht.2⟩)
      by_contra hcon
      obtain ⟨z, hz, hz'⟩ := ht.2
      exact hmin t (by omega) (by omega) z hz hz'
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_insert_le c
      ((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h))
    omega
  have hNu := split_card (fun t => G.Adj (f 1) (f t)) 1 j c (by omega) (by omega)
  have hNv := split_card (fun t => G.Adj (f (j + 1)) (f t)) 1 j c (by omega) (by omega)
  -- the vertex sets
  have hmemC : ∀ z, z ∈ (Finset.Icc 1 c).image f ↔ ∃ t, f t = z := by
    intro z
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨t, -, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      rw [hD.mod_eq t]
      by_cases h0 : t % c = 0
      · exact ⟨c, ⟨by omega, le_rfl⟩, by rw [h0, hD.fc]⟩
      · exact ⟨t % c, ⟨by omega, (Nat.mod_lt _ (by omega)).le⟩, rfl⟩
  have hCcard : ((Finset.Icc 1 c).image f).card = c := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    intro p hp q hq hpq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hp hq
    exact hD.win (s := 1) (by omega) (by omega) (by omega) (by omega) hpq
  have hn : Fintype.card V = ((Finset.Icc 1 c).image f).card +
      (Finset.univ.filter (fun z => z ∈ H)).card +
      (Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H)).card := by
    have hdisj1 : Disjoint ((Finset.Icc 1 c).image f) (Finset.univ.filter (fun z => z ∈ H)) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
      obtain ⟨t, rfl⟩ := (hmemC z).1 hz
      exact hH.off _ hz' t rfl
    have hdisj2 : Disjoint ((Finset.Icc 1 c).image f ∪ Finset.univ.filter (fun z => z ∈ H))
        (Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H)) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
      tauto
    have huniv : (Finset.Icc 1 c).image f ∪ Finset.univ.filter (fun z => z ∈ H) ∪
        Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H) = Finset.univ := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      tauto
    have := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_univ] at this
    omega
  -- degrees
  have hdeg_uv : ∀ i, (i = 1 ∨ i = j + 1) → G.degree (f i) ≤
      ((Finset.Icc 1 c).filter (fun t => G.Adj (f i) (f t))).card +
      ((Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H)).filter
        (G.Adj (f i))).card := by
    intro i hi
    have hAi : ¬ ∃ h ∈ H, G.Adj (f i) h := by
      rcases hi with rfl | rfl
      · exact hAu
      · exact hAv
    rw [← card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset (f i) ⊆
        ((Finset.Icc 1 c).filter (fun t => G.Adj (f i) (f t))).image f ∪
        (Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H)).filter
          (G.Adj (f i)) := by
      intro z hz
      rw [mem_neighborFinset] at hz
      rw [Finset.mem_union]
      by_cases hzC : z ∈ (Finset.Icc 1 c).image f
      · left
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hzC
        exact Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨ht, hz⟩, rfl⟩
      · right
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hzC, fun hzH => hAi ⟨z, hzH, hz⟩⟩, hz⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    have := Finset.card_image_le (s := (Finset.Icc 1 c).filter (fun t => G.Adj (f i) (f t)))
      (f := f)
    omega
  have hdu := hdeg_uv 1 (Or.inl rfl)
  have hdv := hdeg_uv (j + 1) (Or.inr rfl)
  have hR : ((Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H)).filter
        (G.Adj (f 1))).card +
      ((Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H)).filter
        (G.Adj (f (j + 1)))).card ≤
      (Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H)).card := by
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    · rw [Finset.disjoint_left]
      intro r hr hr'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
      exact cF6 r (fun t ht => hr.1.1 ((hmemC r).2 ⟨t, ht⟩)) hr.1.2 hr.2 hr'.2
  have hdx : G.degree x ≤ ((Finset.Icc 1 c).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).card +
      ((Finset.univ.filter (fun z => z ∈ H)).card - 1) := by
    rw [← card_neighborFinset_eq_degree]
    have hxs : x ∈ Finset.univ.filter (fun z => z ∈ H) := by simp [hx]
    have hsub : G.neighborFinset x ⊆
        ((Finset.Icc 1 c).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).image f ∪
        (Finset.univ.filter (fun z => z ∈ H)).erase x := by
      intro z hz
      rw [mem_neighborFinset] at hz
      rw [Finset.mem_union]
      by_cases hzC : z ∈ (Finset.Icc 1 c).image f
      · left
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hzC
        exact Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨ht, x, hx, hz.symm⟩, rfl⟩
      · right
        have hzoff : ∀ t, f t ≠ z := fun t ht => hzC ((hmemC z).2 ⟨t, ht⟩)
        have hzH : z ∈ H := hH.adj x hx z hzoff hz
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(G.ne_of_adj hz).symm, hzH⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_erase_of_mem hxs]
    have := Finset.card_image_le
      (s := (Finset.Icc 1 c).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)) (f := f)
    omega
  have hx1 : 1 ≤ (Finset.univ.filter (fun z => z ∈ H)).card :=
    Finset.card_pos.2 ⟨x, by simp [hx]⟩
  have d1 := hdeg (f 1)
  have d2 := hdeg (f (j + 1))
  have d3 := hdeg x
  omega

end CycData

theorem main2 [DecidableRel G.Adj] (hG : IsKConnected G 2)
    (hdeg : ∀ w, Fintype.card V + 2 ≤ 3 * G.degree w) {a : V} (C : G.Walk a a)
    (hC : C.IsCycle) (hlong : C.length = G.circumference) {x y : V} (hx : x ∉ C.support)
    (hy : y ∉ C.support) (hxy : G.Adj x y) : False := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, C.length = c := ⟨_, rfl⟩
  have hc3 : 3 ≤ c := hc ▸ hC.three_le_length
  obtain ⟨f, hf⟩ : ∃ f : ℕ → V, ∀ t, f t = C.getVert (t % c) := ⟨_, fun _ => rfl⟩
  have hD : CycData G c f := by
    refine ⟨hc3, ?_, ?_, ?_, ?_⟩
    · intro t
      have hr : t % c < c := Nat.mod_lt _ (by omega)
      have e : (t + 1) % c = (t % c + 1) % c := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < c by omega)]
      have hr' : t % c < C.length := by rw [hc]; exact hr
      have hadj := C.adj_getVert_succ hr'
      rw [hf, hf, e]
      by_cases h : t % c + 1 < c
      · rwa [Nat.mod_eq_of_lt h]
      · have h' : t % c + 1 = c := by omega
        rw [h', Nat.mod_self, Walk.getVert_zero]
        have hca : C.getVert c = a := by rw [← hc]; exact C.getVert_length
        rw [h', hca] at hadj
        exact hadj
    · intro t
      rw [hf, hf, Nat.add_mod_right]
    · intro s t hs ht h
      rw [hf, hf, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h
      exact hC.getVert_injOn' (show s ≤ C.length - 1 by omega) (show t ≤ C.length - 1 by omega) h
    · intro M hM hMc hM3
      have hmem := cycle_of_list M hM hMc hM3
      have hbdd : BddAbove G.cycleLengths := by
        refine ⟨Fintype.card V, ?_⟩
        rintro k ⟨b, w, hw, rfl⟩
        exact cycle_length_le w hw
      have := le_csSup hbdd hmem
      have hcirc : G.circumference = c := hlong.symm.trans hc
      unfold circumference at hcirc
      omega
  have hO : ∀ z, z ∉ C.support ↔ ∀ t, f t ≠ z := by
    intro z
    constructor
    · intro hz t ht
      rw [hf] at ht
      exact hz (ht ▸ C.getVert_mem_support _)
    · intro h hz
      obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.1 hz
      by_cases hnc : n < c
      · exact h n (by rw [hf, Nat.mod_eq_of_lt hnc]; exact hn)
      · have : n = C.length := by omega
        rw [this, Walk.getVert_length] at hn
        apply h 0
        rw [hf, Nat.zero_mod, Walk.getVert_zero]
        exact hn
  have toIdx : ∀ z ∈ C.support, ∃ t, t < c ∧ f t = z := by
    intro z hz
    by_contra hne
    exact (hO z).2 (fun t ht => hne ⟨t % c, Nat.mod_lt _ (by omega), by rw [← hD.mod_eq]; exact ht⟩) hz
  -- the component of `x` outside the cycle
  let O : Set V := {w | w ∉ C.support}
  have hxO : x ∈ O := hx
  have hyO : y ∈ O := hy
  let H : Set V := {z | ∃ hz : z ∈ O, (G.induce O).Reachable ⟨x, hxO⟩ ⟨z, hz⟩}
  have hxH : x ∈ H := ⟨hxO, Reachable.refl _⟩
  have hHO : ∀ z ∈ H, z ∉ C.support := fun z hz => hz.1
  have hH : HH G f H := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      exact (hO z).1 (hHO z hz)
    · rintro z ⟨hz, hr⟩ w hw hzw
      have hwO : w ∈ O := (hO w).2 hw
      exact ⟨hwO, hr.trans (Adj.reachable (show (G.induce O).Adj ⟨z, hz⟩ ⟨w, hwO⟩ from hzw))⟩
    · rintro z ⟨hz, hr⟩ z' ⟨hz', hr'⟩
      obtain ⟨p⟩ := hr.symm.trans hr'
      let q := p.toPath
      refine ⟨q.1.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact q.2.support_nodup.map Subtype.val_injective
      · exact (List.isChain_map _).2 (q.1.isChain_adj_support.imp (fun a b h => h))
      · rw [← Walk.cons_tail_support]
        rfl
      · rw [List.getLast?_map, List.getLast?_eq_some_getLast q.1.support_ne_nil,
          Walk.getLast_support]
        rfl
      · intro w hw
        obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
        exact ⟨w'.2, hr.trans ⟨q.1.takeUntil w' hw'⟩⟩
      · intro hne
        rw [List.length_map, Walk.length_support]
        have : q.1.length ≠ 0 := by
          intro h0
          apply hne
          exact congrArg Subtype.val (Walk.eq_of_length_eq_zero h0)
        omega
  have hyH : y ∈ H := hH.adj x hxH y ((hO y).1 hy) hxy
  -- leaving `H` while avoiding one vertex
  have escape : ∀ e z w0, z ∈ H → z ≠ e → w0 ∈ C.support → w0 ≠ e →
      ∃ h ∈ H, h ≠ e ∧ ∃ b ∈ C.support, b ≠ e ∧ G.Adj h b := by
    intro e z w0 hzH hze hw0 hw0e
    have hconn := hG.2 {e} (by simp)
    have hzc : z ∈ ((({e} : Finset V) : Set V)ᶜ) := by simpa using hze
    have hw0c : w0 ∈ ((({e} : Finset V) : Set V)ᶜ) := by simpa using hw0e
    obtain ⟨p'⟩ := hconn.preconnected ⟨z, hzc⟩ ⟨w0, hw0c⟩
    let p := p'.map (Embedding.induce _).toHom
    have hp : ∀ w ∈ p.support, w ≠ e := by
      intro w hw
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨w', -, rfl⟩ := hw
      have := w'.2
      simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff] at this
      exact this
    have hw0H : w0 ∉ H := fun h => hHO w0 h hw0
    obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart H hzH hw0H
    refine ⟨d.fst, hd1, hp _ (p.dart_fst_mem_support_of_mem_darts hd), d.snd, ?_,
      hp _ (p.dart_snd_mem_support_of_mem_darts hd), d.adj⟩
    by_contra hns
    exact hd2 (hH.adj _ hd1 _ ((hO _).1 hns) d.adj)
  have haC : a ∈ C.support := C.start_mem_support
  have two : ∃ b ∈ C.support, ∃ b' ∈ C.support, b ≠ b' ∧ ∃ h ∈ H, ∃ h' ∈ H, h ≠ h' ∧
      G.Adj b h ∧ G.Adj b' h' := by
    obtain ⟨h2, hh2, hh2x, b, hb, -, hb2⟩ :=
      escape x y a hyH (G.ne_of_adj hxy).symm haC (fun h => hx (h ▸ haC))
    obtain ⟨h1, hh1, hh12, b1, hb1, -, hb1'⟩ :=
      escape h2 x a hxH (Ne.symm hh2x) haC (fun h => hHO h2 hh2 (h ▸ haC))
    by_cases hbb : b1 = b
    · rw [hbb] at hb1'
      have hf01 : f 0 ≠ f 1 := fun h => by have := hD.inj 0 1 (by omega) (by omega) h; omega
      have hfC : ∀ t, f t ∈ C.support := fun t => by
        by_contra hn
        exact (hO (f t)).1 hn t rfl
      obtain ⟨w0, hw0, hw0b⟩ : ∃ w0 ∈ C.support, w0 ≠ b := by
        by_cases h0 : f 0 = b
        · exact ⟨f 1, hfC 1, fun h => hf01 (h0.trans h.symm)⟩
        · exact ⟨f 0, hfC 0, h0⟩
      obtain ⟨h3, hh3, -, b3, hb3, hb3b, hb3'⟩ :=
        escape b h1 w0 hh1 (fun h => hHO h1 hh1 (h ▸ hb)) hw0 hw0b
      by_cases h31 : h3 = h1
      · rw [h31] at hb3'
        exact ⟨b3, hb3, b, hb, hb3b, h1, hh1, h2, hh2, hh12, hb3'.symm, hb2.symm⟩
      · exact ⟨b3, hb3, b, hb, hb3b, h3, hh3, h1, hh1, h31, hb3'.symm, hb1'.symm⟩
    · exact ⟨b1, hb1, b, hb, hbb, h1, hh1, h2, hh2, hh12, hb1'.symm, hb2.symm⟩
  obtain ⟨b, hb, b', hb', hbb', h, hh, h', hh', hhh', hbh, hbh'⟩ := two
  obtain ⟨p, hp, rfl⟩ := toIdx b hb
  obtain ⟨q, hq, rfl⟩ := toIdx b' hb'
  -- the closest pair of attachments with distinct neighbours in `H`
  let D : ℕ → Prop := fun d => 0 < d ∧ ∃ p h h', h ∈ H ∧ h' ∈ H ∧ h ≠ h' ∧ G.Adj (f p) h ∧
    G.Adj (f (p + d)) h'
  have hDex : ∃ d, d < c ∧ D d := by
    have hpq : p ≠ q := by
      rintro rfl
      exact hbb' rfl
    rcases lt_or_gt_of_ne hpq with hpq | hpq
    · refine ⟨q - p, by omega, by omega, p, h, h', hh, hh', hhh', hbh, ?_⟩
      rw [show p + (q - p) = q by omega]
      exact hbh'
    · refine ⟨q + c - p, by omega, by omega, p, h, h', hh, hh', hhh', hbh, ?_⟩
      rw [show p + (q + c - p) = q + c by omega, hD.per]
      exact hbh'
  obtain ⟨d1, hd1c, hd1⟩ := hDex
  have hex : ∃ d, D d := ⟨d1, hd1⟩
  obtain ⟨hd0pos, p0, h1, h2, hh1, hh2, hne, ha, hb0⟩ := Nat.find_spec hex
  have hd0c : Nat.find hex < c := lt_of_le_of_lt (Nat.find_min' hex hd1) hd1c
  have hmin : ∀ e, 0 < e → e < Nat.find hex → ∀ h ∈ H, ¬ G.Adj (f (e + p0)) h := by
    intro e he hed h3 hh3 hadj
    have n1 := Nat.find_min hex hed
    have n2 := Nat.find_min hex (show Nat.find hex - e < Nat.find hex by omega)
    have e1 : h1 = h3 := by
      by_contra hc'
      exact n1 ⟨he, p0, h1, h3, hh1, hh3, hc', ha, by rw [Nat.add_comm]; exact hadj⟩
    have e2 : h3 = h2 := by
      by_contra hc'
      refine n2 ⟨by omega, p0 + e, h3, h2, hh3, hh2, hc', by rw [Nat.add_comm]; exact hadj, ?_⟩
      rw [show p0 + e + (Nat.find hex - e) = p0 + Nat.find hex by omega]
      exact hb0
    exact hne (e1.trans e2)
  exact CycData.core (hD.rot p0) (hD.HH_rot hH p0) hxH (j := Nat.find hex) hh1 hh2 hne
    (by simpa using ha) (by show G.Adj (f (Nat.find hex + p0)) h2; rw [Nat.add_comm]; exact hb0)
    hd0pos hd0c hmin hdeg

end OMA.Bondy2

open SimpleGraph in
theorem OMA.BondySmall.two : type_of% @Arxiv.«2606.03696».bondy_conjecture.variants.two := by
  intro V _ _ G _ hG hd a C hC hlong u v P hP
  have hdeg : ∀ w, Fintype.card V + 2 ≤ 3 * G.degree w := by
    intro w
    have h1 : (G.minDegree : ℝ) ≤ G.degree w := by exact_mod_cast G.minDegree_le_degree w
    have h2 : ((Fintype.card V : ℝ) + 2) ≤ 3 * G.degree w := by linarith
    exact_mod_cast h2
  by_contra hcon
  cases P with
  | nil => simp at hcon
  | @cons _ w _ h P' => exact OMA.Bondy2.main2 hG hdeg C hC hlong u.2 w.2 h

namespace OMA.Bondy3

open OMA.BondyK

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}








variable {c : ℕ} {f : ℕ → V}















lemma arc_count [DecidableRel G.Adj] (hD : Cy G c f) {v : V} (hv : ∀ t, f t ≠ v) {i ℓ e : ℕ} (hℓ : 1 ≤ ℓ)
    (he : 1 ≤ e) (hlc : ℓ + e < c)
    (hA1 : ¬ G.Adj v (f (i + 1)))
    (hB1 : ¬ G.Adj (f (i + ℓ + 1)) (f (i + 1))) (hG1 : ¬ G.Adj (f (i + ℓ + e + 1)) (f (i + 1)))
    (pγα : PH G f (f (i + ℓ + e)) (f i) 1) (pβγ : PH G f (f (i + ℓ)) (f (i + ℓ + e)) 1)
    (pβα : PH G f (f (i + ℓ)) (f i) 2)
    (p0 : ∀ t, i + 2 ≤ t → t + 1 ≤ i + ℓ → G.Adj v (f t) →
      PH G f (f (i + ℓ)) (f t) 1 ∧ PH G f (f (i + ℓ + e)) (f t) 3 ∧ PH G f (f i) (f t) 3) :
    ((Finset.Icc (i + 1) (i + ℓ)).filter (fun t => G.Adj v (f t))).card +
    ((Finset.Icc (i + 1) (i + ℓ)).filter (fun t => G.Adj (f (i + 1)) (f t))).card +
    ((Finset.Icc (i + 1) (i + ℓ)).filter (fun t => G.Adj (f (i + ℓ + e + 1)) (f t))).card +
    ((Finset.Icc (i + 1) (i + ℓ)).filter (fun t => G.Adj (f (i + ℓ + 1)) (f t))).card
      ≤ ℓ + 2 := by
  classical
  set I := Finset.Icc (i + 1) (i + ℓ)
  set S0 := I.filter (fun t => G.Adj v (f t))
  set Sa := I.filter (fun t => G.Adj (f (i + 1)) (f t))
  set Sg := I.filter (fun t => G.Adj (f (i + ℓ + e + 1)) (f t))
  set Sb := I.filter (fun t => G.Adj (f (i + ℓ + 1)) (f t))
  -- basic facts: index `i+1` is in none of the sets
  have m0 : ∀ t ∈ S0, i + 2 ≤ t ∧ t ≤ i + ℓ := by
    intro t ht; simp only [S0, I, Finset.mem_filter, Finset.mem_Icc] at ht
    refine ⟨?_, ht.1.2⟩
    by_contra h; have : t = i + 1 := by omega
    subst this; exact hA1 ht.2
  have ma : ∀ t ∈ Sa, i + 2 ≤ t ∧ t ≤ i + ℓ := by
    intro t ht; simp only [Sa, I, Finset.mem_filter, Finset.mem_Icc] at ht
    refine ⟨?_, ht.1.2⟩
    by_contra h; have : t = i + 1 := by omega
    subst this; exact G.irrefl ht.2
  have mg : ∀ t ∈ Sg, i + 2 ≤ t ∧ t ≤ i + ℓ := by
    intro t ht; simp only [Sg, I, Finset.mem_filter, Finset.mem_Icc] at ht
    refine ⟨?_, ht.1.2⟩
    by_contra h; have : t = i + 1 := by omega
    subst this; exact hG1 ht.2
  have mb : ∀ t ∈ Sb, i + 2 ≤ t ∧ t ≤ i + ℓ := by
    intro t ht; simp only [Sb, I, Finset.mem_filter, Finset.mem_Icc] at ht
    refine ⟨?_, ht.1.2⟩
    by_contra h; have : t = i + 1 := by omega
    subst this; exact hB1 ht.2
  have adj0 : ∀ t ∈ S0, G.Adj v (f t) := fun t ht => (Finset.mem_filter.mp ht).2
  have adja : ∀ t ∈ Sa, G.Adj (f (i + 1)) (f t) := fun t ht => (Finset.mem_filter.mp ht).2
  have adjg : ∀ t ∈ Sg, G.Adj (f (i + ℓ + e + 1)) (f t) := fun t ht => (Finset.mem_filter.mp ht).2
  have adjb : ∀ t ∈ Sb, G.Adj (f (i + ℓ + 1)) (f t) := fun t ht => (Finset.mem_filter.mp ht).2
  -- the six crossing exclusions
  -- (1) t ∈ Sg, t+1 ∈ Sa : R3 at γ
  have x1 : ∀ t ∈ Sg, t + 1 ∉ Sa := by
    intro t ht ht'
    obtain ⟨h1, h2⟩ := mg t ht; obtain ⟨h1', h2'⟩ := ma _ ht'
    obtain ⟨X, hX, hK, hh, hl⟩ := pγα
    have := R3 hD hX (b := i + ℓ + e) (j := c - ℓ - e) (p := c - ℓ - e + (t - i))
      (q := c - ℓ - e + (t - i) + 1) (by omega) (by omega) (by omega) (by omega) hh
      (by rw [hD.shift (show i + ℓ + e + (c - ℓ - e) = i + c by omega)]; exact hl)
      (by rw [hD.shift (show i + ℓ + e + (c - ℓ - e + (t - i)) = t + c by omega)]; exact adjg t ht)
      (by rw [hD.shift (show i + ℓ + e + (c - ℓ - e) + 1 = (i + 1) + c by omega),
              hD.shift (show i + ℓ + e + (c - ℓ - e + (t - i) + 1) = (t + 1) + c by omega)]
          exact adja _ ht')
    omega
  -- (2) t ∈ Sb, t+1 ∈ Sg : R3 at β towards γ
  have x2 : ∀ t ∈ Sb, t + 1 ∉ Sg := by
    intro t ht ht'
    obtain ⟨h1, h2⟩ := mb t ht; obtain ⟨h1', h2'⟩ := mg _ ht'
    obtain ⟨X, hX, hK, hh, hl⟩ := pβγ
    have := R3 hD hX (b := i + ℓ) (j := e) (p := c - ℓ + (t - i))
      (q := c - ℓ + (t - i) + 1) (by omega) (by omega) (by omega) (by omega) hh hl
      (by rw [hD.shift (show i + ℓ + (c - ℓ + (t - i)) = t + c by omega)]; exact adjb t ht)
      (by rw [hD.shift (show i + ℓ + (c - ℓ + (t - i) + 1) = (t + 1) + c by omega)]
          exact adjg _ ht')
    omega
  -- (3) t ∈ Sb, t+2 ∈ Sa : R3 at β towards α
  have x3 : ∀ t ∈ Sb, t + 2 ∉ Sa := by
    intro t ht ht'
    obtain ⟨h1, h2⟩ := mb t ht; obtain ⟨h1', h2'⟩ := ma _ ht'
    obtain ⟨X, hX, hK, hh, hl⟩ := pβα
    have := R3 hD hX (b := i + ℓ) (j := c - ℓ) (p := c - ℓ + (t - i))
      (q := c - ℓ + (t - i) + 2) (by omega) (by omega) (by omega) (by omega) hh
      (by rw [hD.shift (show i + ℓ + (c - ℓ) = i + c by omega)]; exact hl)
      (by rw [hD.shift (show i + ℓ + (c - ℓ + (t - i)) = t + c by omega)]; exact adjb t ht)
      (by rw [hD.shift (show i + ℓ + (c - ℓ) + 1 = (i + 1) + c by omega),
              hD.shift (show i + ℓ + (c - ℓ + (t - i) + 2) = (t + 2) + c by omega)]
          exact adja _ ht')
    omega
  -- (4) t ∈ S0, t+1 ∈ Sb : R4 at β
  have x4 : ∀ t ∈ S0, t + 1 ∉ Sb := by
    intro t ht ht'
    obtain ⟨h1, h2⟩ := m0 t ht; obtain ⟨h1', h2'⟩ := mb _ ht'
    obtain ⟨X, hX, hK, hh, hl⟩ := (p0 t h1 (by omega) (adj0 t ht)).1
    have := R4 hD hX (b := i + ℓ) (j := c - ℓ + (t - i)) (q := c - ℓ + (t - i) + 1)
      (by omega) (by omega) (by omega) hh
      (by rw [hD.shift (show i + ℓ + (c - ℓ + (t - i)) = t + c by omega)]; exact hl)
      (by rw [hD.shift (show i + ℓ + (c - ℓ + (t - i) + 1) = (t + 1) + c by omega)]
          exact adjb _ ht')
    omega
  -- (5) t ∈ S0, t+2 ∈ Sg : R4 at γ
  have x5 : ∀ t ∈ S0, t + 2 ∉ Sg := by
    intro t ht ht'
    obtain ⟨h1, h2⟩ := m0 t ht; obtain ⟨h1', h2'⟩ := mg _ ht'
    obtain ⟨X, hX, hK, hh, hl⟩ := (p0 t h1 (by omega) (adj0 t ht)).2.1
    have := R4 hD hX (b := i + ℓ + e) (j := c - ℓ - e + (t - i)) (q := c - ℓ - e + (t - i) + 2)
      (by omega) (by omega) (by omega) hh
      (by rw [hD.shift (show i + ℓ + e + (c - ℓ - e + (t - i)) = t + c by omega)]; exact hl)
      (by rw [hD.shift (show i + ℓ + e + (c - ℓ - e + (t - i) + 2) = (t + 2) + c by omega)]
          exact adjg _ ht')
    omega
  -- (6) t ∈ S0, t+3 ∈ Sa : R4 at α
  have x6 : ∀ t ∈ S0, t + 3 ∉ Sa := by
    intro t ht ht'
    obtain ⟨h1, h2⟩ := m0 t ht; obtain ⟨h1', h2'⟩ := ma _ ht'
    obtain ⟨X, hX, hK, hh, hl⟩ := (p0 t h1 (by omega) (adj0 t ht)).2.2
    have := R4 hD hX (b := i) (j := t - i) (q := t - i + 3)
      (by omega) (by omega) (by omega) hh
      (by rw [show i + (t - i) = t by omega]; exact hl)
      (by rw [show i + (t - i + 3) = t + 3 by omega]; exact adja _ ht')
    omega
  -- assemble
  set T1 := Sg.image (· + 1)
  set T2 := Sb.image (· + 2)
  set T3 := S0.image (· + 3)
  have c1 : T1.card = Sg.card := Finset.card_image_of_injective _ (add_left_injective 1)
  have c2 : T2.card = Sb.card := Finset.card_image_of_injective _ (add_left_injective 2)
  have c3 : T3.card = S0.card := Finset.card_image_of_injective _ (add_left_injective 3)
  have d1 : Disjoint Sa T1 := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx'; exact x1 t ht hx
  have d2 : Disjoint (Sa ∪ T1) T2 := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx'
    rcases Finset.mem_union.mp hx with hx | hx
    · exact x3 t ht hx
    · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hx
      have : s = t + 1 := by omega
      subst this; exact x2 t ht hs
  have d3 : Disjoint (Sa ∪ T1 ∪ T2) T3 := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx'
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact x6 t ht hx
      · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hx
        have : s = t + 2 := by omega
        subst this; exact x5 t ht hs
    · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hx
      have : s = t + 1 := by omega
      subst this; exact x4 t ht hs
  have sub : Sa ∪ T1 ∪ T2 ∪ T3 ⊆ Finset.Icc (i + 2) (i + ℓ + 3) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, T1, T2, T3] at hx
    rw [Finset.mem_Icc]
    rcases hx with ((hx | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · have := ma x hx; omega
    · have := mg t ht; omega
    · have := mb t ht; omega
    · have := m0 t ht; omega
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
    Finset.card_union_of_disjoint d1, c1, c2, c3, Nat.card_Icc] at this
  omega







variable {H : Finset V}



lemma master_C [DecidableRel G.Adj] (hD : Cy G c f) (hC : Comp G f H) {v : V} (hv : v ∈ H)
    {p1 p2 p3 : ℕ} (h12 : p1 < p2) (h23 : p2 < p3) (h31 : p3 < p1 + c)
    (a1 : Att G f H p1) (a2 : Att G f H p2) (a3 : Att G f H p3)
    (c12 : PH G f (f p1) (f p2) 2) (c23 : PH G f (f p2) (f p3) 2) (c13 : PH G f (f p1) (f p3) 2)
    (c2 : ∀ t, G.Adj v (f t) → f t ≠ f p1 → f t ≠ f p2 → f t ≠ f p3 →
      PH G f (f p1) (f t) 3 ∧ PH G f (f p2) (f t) 3 ∧ PH G f (f p3) (f t) 3) :
    ((Finset.Ioc p1 (p1 + c)).filter (fun t => G.Adj v (f t))).card +
    ((Finset.Ioc p1 (p1 + c)).filter (fun t => G.Adj (f (p1 + 1)) (f t))).card +
    ((Finset.Ioc p1 (p1 + c)).filter (fun t => G.Adj (f (p2 + 1)) (f t))).card +
    ((Finset.Ioc p1 (p1 + c)).filter (fun t => G.Adj (f (p3 + 1)) (f t))).card ≤ c + 6 := by
  have hvC := hC.off v hv
  have e1 : f (p1 + c) = f p1 := hD.per p1
  have e1s : f (p1 + c + 1) = f (p1 + 1) := hD.shift (by omega)
  have e2s : f (p2 + c + 1) = f (p2 + 1) := hD.shift (by omega)
  have a1c : Att G f H (p1 + c) := att_shift hD rfl a1
  -- attachments of `v` are attachment vertices
  have attv : ∀ t, G.Adj v (f t) → Att G f H t := fun t h => ⟨v, hv, h.symm⟩
  have pv1 : ∀ s t, Att G f H s → G.Adj v (f t) → PH G f (f s) (f t) 1 := by
    intro s t hs ht; obtain ⟨z, hz, h⟩ := hs; exact ph_of hC hz hv h ht.symm
  have nA : ∀ s, Att G f H s → ¬ G.Adj v (f (s + 1)) :=
    fun s hs h => G1 hD hC hs v hv h.symm
  -- window distinctness
  have win : ∀ t, p1 ≤ t → t < p1 + c → ∀ p, p1 ≤ p → p < p1 + c → t ≠ p → f t ≠ f p :=
    fun t h1 h2 p h3 h4 h5 => hD.ne_of_window h1 h2 h3 h4 h5
  -- arc A : i = p1, ℓ = p2 - p1, e = p3 - p2
  have hA := arc_count hD hvC (i := p1) (ℓ := p2 - p1) (e := p3 - p2) (by omega) (by omega)
    (by omega) (nA p1 a1)
    (fun h => G2 hD hC (j := p2 - p1) a1 (by rw [show p1 + (p2 - p1) = p2 by omega]; exact a2)
      (by omega) (by omega) h.symm)
    (fun h => G2 hD hC (j := p2 - p1 + (p3 - p2)) a1
      (by rw [show p1 + (p2 - p1 + (p3 - p2)) = p3 by omega]; exact a3) (by omega) (by omega)
      (by rw [show p1 + (p2 - p1 + (p3 - p2)) + 1 = p1 + (p2 - p1) + (p3 - p2) + 1 by omega]
          exact h.symm))
    (by rw [show p1 + (p2 - p1) + (p3 - p2) = p3 by omega]; exact (c13.mono (by omega)).symm)
    (by rw [show p1 + (p2 - p1) + (p3 - p2) = p3 by omega, show p1 + (p2 - p1) = p2 by omega]
        exact c23.mono (by omega))
    (by rw [show p1 + (p2 - p1) = p2 by omega]; exact c12.symm)
    (by
      intro t ht1 ht2 hvt
      have n1 := win t (by omega) (by omega) p1 le_rfl (by omega) (by omega)
      have n2 := win t (by omega) (by omega) p2 (by omega) (by omega) (by omega)
      have n3 := win t (by omega) (by omega) p3 (by omega) (by omega) (by omega)
      obtain ⟨q1, q2, q3⟩ := c2 t hvt n1 n2 n3
      refine ⟨?_, ?_, q1⟩
      · rw [show p1 + (p2 - p1) = p2 by omega]; exact pv1 p2 t a2 hvt
      · rw [show p1 + (p2 - p1) + (p3 - p2) = p3 by omega]; exact q3)
  rw [show p1 + (p2 - p1) = p2 by omega, show p2 + (p3 - p2) + 1 = p3 + 1 by omega] at hA
  -- arc B : i = p2, ℓ = p3 - p2, e = c + p1 - p3
  have hB := arc_count hD hvC (i := p2) (ℓ := p3 - p2) (e := c + p1 - p3) (by omega) (by omega)
    (by omega) (nA p2 a2)
    (fun h => G2 hD hC (j := p3 - p2) a2 (by rw [show p2 + (p3 - p2) = p3 by omega]; exact a3)
      (by omega) (by omega) h.symm)
    (fun h => G2 hD hC (j := p3 - p2 + (c + p1 - p3)) a2
      (by rw [show p2 + (p3 - p2 + (c + p1 - p3)) = p1 + c by omega]; exact a1c) (by omega)
      (by omega)
      (by rw [show p2 + (p3 - p2 + (c + p1 - p3)) + 1 = p2 + (p3 - p2) + (c + p1 - p3) + 1 by omega]
          exact h.symm))
    (by rw [show p2 + (p3 - p2) + (c + p1 - p3) = p1 + c by omega, e1]; exact c12.mono (by omega))
    (by rw [show p2 + (p3 - p2) + (c + p1 - p3) = p1 + c by omega, e1,
          show p2 + (p3 - p2) = p3 by omega]
        exact (c13.mono (by omega)).symm)
    (by rw [show p2 + (p3 - p2) = p3 by omega]; exact c23.symm)
    (by
      intro t ht1 ht2 hvt
      have n1 := win t (by omega) (by omega) p1 le_rfl (by omega) (by omega)
      have n2 := win t (by omega) (by omega) p2 (by omega) (by omega) (by omega)
      have n3 := win t (by omega) (by omega) p3 (by omega) (by omega) (by omega)
      obtain ⟨q1, q2, q3⟩ := c2 t hvt n1 n2 n3
      refine ⟨?_, ?_, q2⟩
      · rw [show p2 + (p3 - p2) = p3 by omega]; exact pv1 p3 t a3 hvt
      · rw [show p2 + (p3 - p2) + (c + p1 - p3) = p1 + c by omega, e1]; exact q1)
  rw [show p2 + (p3 - p2) = p3 by omega,
    show p3 + (c + p1 - p3) + 1 = p1 + c + 1 by omega, e1s] at hB
  -- arc C : i = p3, ℓ = c + p1 - p3, e = p2 - p1
  have hCc := arc_count hD hvC (i := p3) (ℓ := c + p1 - p3) (e := p2 - p1) (by omega) (by omega)
    (by omega) (nA p3 a3)
    (fun h => G2 hD hC (j := c + p1 - p3) a3
      (by rw [show p3 + (c + p1 - p3) = p1 + c by omega]; exact a1c) (by omega) (by omega) h.symm)
    (fun h => G2 hD hC (j := c + p1 - p3 + (p2 - p1)) a3
      (by rw [show p3 + (c + p1 - p3 + (p2 - p1)) = p2 + c by omega]; exact att_shift hD rfl a2)
      (by omega) (by omega)
      (by rw [show p3 + (c + p1 - p3 + (p2 - p1)) + 1 = p3 + (c + p1 - p3) + (p2 - p1) + 1 by omega]
          exact h.symm))
    (by rw [show p3 + (c + p1 - p3) + (p2 - p1) = p2 + c by omega, hD.per]
        exact (c23.mono (by omega)))
    (by rw [show p3 + (c + p1 - p3) + (p2 - p1) = p2 + c by omega, hD.per,
          show p3 + (c + p1 - p3) = p1 + c by omega, e1]
        exact c12.mono (by omega))
    (by rw [show p3 + (c + p1 - p3) = p1 + c by omega, e1]; exact c13)
    (by
      intro t ht1 ht2 hvt
      have n1 := win t (by omega) (by omega) p1 le_rfl (by omega) (by omega)
      have n2 := win t (by omega) (by omega) p2 (by omega) (by omega) (by omega)
      have n3 := win t (by omega) (by omega) p3 (by omega) (by omega) (by omega)
      obtain ⟨q1, q2, q3⟩ := c2 t hvt n1 n2 n3
      refine ⟨?_, ?_, q3⟩
      · rw [show p3 + (c + p1 - p3) = p1 + c by omega, e1]; exact pv1 p1 t a1 hvt
      · rw [show p3 + (c + p1 - p3) + (p2 - p1) = p2 + c by omega, hD.per]; exact q2)
  rw [show p3 + (c + p1 - p3) = p1 + c by omega, e1s,
    show p1 + c + (p2 - p1) + 1 = p2 + c + 1 by omega, e2s] at hCc
  simp only [Finset.Icc_add_one_left_eq_Ioc] at hA hB hCc
  rw [split_Ioc _ (show p1 ≤ p2 by omega) (show p2 ≤ p1 + c by omega),
    split_Ioc _ (show p2 ≤ p3 by omega) (show p3 ≤ p1 + c by omega)]
  rw [split_Ioc _ (show p1 ≤ p2 by omega) (show p2 ≤ p1 + c by omega),
    split_Ioc _ (show p2 ≤ p3 by omega) (show p3 ≤ p1 + c by omega)]
  rw [split_Ioc _ (show p1 ≤ p2 by omega) (show p2 ≤ p1 + c by omega),
    split_Ioc _ (show p2 ≤ p3 by omega) (show p3 ≤ p1 + c by omega)]
  rw [split_Ioc _ (show p1 ≤ p2 by omega) (show p2 ≤ p1 + c by omega),
    split_Ioc _ (show p2 ≤ p3 by omega) (show p3 ≤ p1 + c by omega)]
  omega






lemma four_count [DecidableRel G.Adj] (hD : Cy G c f) (hC : Comp G f H) {v : V} (hv : v ∈ H)
    {p1 p2 p3 : ℕ} (h12 : p1 < p2) (h23 : p2 < p3) (h31 : p3 < p1 + c)
    (a1 : Att G f H p1) (a2 : Att G f H p2) (a3 : Att G f H p3)
    (c12 : PH G f (f p1) (f p2) 2) (c23 : PH G f (f p2) (f p3) 2) (c13 : PH G f (f p1) (f p3) 2)
    (c2 : ∀ t, G.Adj v (f t) → f t ≠ f p1 → f t ≠ f p2 → f t ≠ f p3 →
      PH G f (f p1) (f t) 3 ∧ PH G f (f p2) (f t) 3 ∧ PH G f (f p3) (f t) 3) :
    G.degree v + G.degree (f (p1 + 1)) + G.degree (f (p2 + 1)) + G.degree (f (p3 + 1)) ≤
      Fintype.card V + 5 := by
  have hM := master_C hD hC hv h12 h23 h31 a1 a2 a3 c12 c23 c13 c2
  simp only [card_on_cycle hD p1] at hM
  set Cs := (Finset.range c).image f with hCs
  set R : Finset V := (Finset.univ.filter (fun y => y ∉ Cs ∧ y ∉ H)) with hR
  have offCs : ∀ y ∈ H, y ∉ Cs := by
    intro y hy hyC
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hyC
    exact hC.off y hy t ht
  have split : ∀ x, G.degree x = ((G.neighborFinset x).filter (· ∈ Cs)).card +
      ((G.neighborFinset x).filter (· ∈ H)).card +
      ((G.neighborFinset x).filter (· ∈ R)).card := by
    intro x
    rw [← card_neighborFinset_eq_degree,
      ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset x) (· ∈ Cs)]
    have : ((G.neighborFinset x).filter (fun a => ¬ a ∈ Cs)) =
        ((G.neighborFinset x).filter (· ∈ H)) ∪ ((G.neighborFinset x).filter (· ∈ R)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_union, hR, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; by_cases hy : y ∈ H
        · exact Or.inl ⟨h1, hy⟩
        · exact Or.inr ⟨h1, h2, hy⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
        · exact ⟨h1, offCs y h2⟩
        · exact ⟨h1, h2⟩
    rw [this, Finset.card_union_of_disjoint, Nat.add_assoc]
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Finset.mem_filter, hR, Finset.mem_univ, true_and] at h1 h2
    exact h2.2.2 h1.2
  -- counting the vertex set
  have hn : Fintype.card V = c + H.card + R.card := by
    rw [← card_cset hD, ← Finset.card_univ]
    have : (Finset.univ : Finset V) = Cs ∪ H ∪ R := by
      ext y; simp only [Finset.mem_univ, Finset.mem_union, hR, Finset.mem_filter, true_iff]
      tauto
    rw [this, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · rw [Finset.disjoint_left]; intro y h1 h2; exact offCs y h2 h1
    · rw [Finset.disjoint_left]; intro y h1 h2
      simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases Finset.mem_union.mp h1 with h | h
      · exact h2.1 h
      · exact h2.2 h
  -- the vertex `v`
  have hvR : ((G.neighborFinset v).filter (· ∈ R)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyR
    simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at hyR
    rcases hC.cl v hv y ((mem_neighborFinset _ _ _).mp hy) with h | ⟨t, rfl⟩
    · exact hyR.2 h
    · exact hyR.1 (hD.mem_cset t)
  have hvH : ((G.neighborFinset v).filter (· ∈ H)).card + 1 ≤ H.card := by
    have : (G.neighborFinset v).filter (· ∈ H) ⊆ H.erase v := by
      intro y hy
      simp only [Finset.mem_filter, mem_neighborFinset] at hy
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hy.1).symm, hy.2⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem hv] at this
    have : 1 ≤ H.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  -- the successors
  have sH : ∀ s, Att G f H s → ((G.neighborFinset (f (s + 1))).filter (· ∈ H)).card = 0 := by
    intro s hs
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyH
    exact G1 hD hC hs y hyH ((mem_neighborFinset _ _ _).mp hy)
  have disj : ∀ s j, Att G f H s → Att G f H (s + j) → 1 ≤ j → j < c →
      Disjoint ((G.neighborFinset (f (s + 1))).filter (· ∈ R))
        ((G.neighborFinset (f (s + j + 1))).filter (· ∈ R)) := by
    intro s j hs hsj hj hjc
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Finset.mem_filter, mem_neighborFinset, hR, Finset.mem_univ, true_and] at h1 h2
    exact G3 hD hC hs hsj hj hjc h1.2.2 (fun t ht => h1.2.1 (ht ▸ hD.mem_cset t)) h1.1 h2.1.symm
  have d12 := disj p1 (p2 - p1) a1 (by rw [show p1 + (p2 - p1) = p2 by omega]; exact a2)
    (by omega) (by omega)
  have d13 := disj p1 (p3 - p1) a1 (by rw [show p1 + (p3 - p1) = p3 by omega]; exact a3)
    (by omega) (by omega)
  have d23 := disj p2 (p3 - p2) a2 (by rw [show p2 + (p3 - p2) = p3 by omega]; exact a3)
    (by omega) (by omega)
  rw [show p1 + (p2 - p1) = p2 by omega] at d12
  rw [show p1 + (p3 - p1) = p3 by omega] at d13
  rw [show p2 + (p3 - p2) = p3 by omega] at d23
  have hRsum : ((G.neighborFinset (f (p1 + 1))).filter (· ∈ R)).card +
      ((G.neighborFinset (f (p2 + 1))).filter (· ∈ R)).card +
      ((G.neighborFinset (f (p3 + 1))).filter (· ∈ R)).card ≤ R.card := by
    rw [← Finset.card_union_of_disjoint d12, ← Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨d13, d23⟩)]
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_union, Finset.mem_filter] at hy
    rcases hy with (h | h) | h <;> exact h.2
  rw [split v, split (f (p1 + 1)), split (f (p2 + 1)), split (f (p3 + 1)), sH p1 a1, sH p2 a2,
    sH p3 a3, hvR, hn]
  omega






def Aset (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (f : ℕ → V) (H : Finset V) : Finset V :=
  ((Finset.range c).image f).filter (fun y => ∃ z ∈ H, G.Adj y z)


def Mset (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (f : ℕ → V) (H : Finset V) : Finset V :=
  (Aset G c f H).filter (fun y => 2 ≤ (H.filter (G.Adj y)).card)

lemma two_nbrs {H : Finset V} [DecidableRel G.Adj] {y : V} (h : 2 ≤ (H.filter (G.Adj y)).card)
    (z' : V) : ∃ z ∈ H, G.Adj y z ∧ z ≠ z' := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.filter (G.Adj y)).card)
  simp only [Finset.mem_filter] at ha hb
  by_cases h' : a = z'
  · exact ⟨b, hb.1, hb.2, fun e => hab (h'.trans e.symm)⟩
  · exact ⟨a, ha.1, ha.2, h'⟩

lemma gap_bound [DecidableRel G.Adj] (hD : Cy G c f) (hC : Comp G f H) :
    2 * (Aset G c f H).card + (Mset G c f H).card ≤ c := by
  have hc : 0 < c := by have := hD.three; omega
  set Ai := (Finset.range c).filter (fun t => ∃ z ∈ H, G.Adj (f t) z)
  set Mi := Ai.filter (fun t => 2 ≤ (H.filter (G.Adj (f t))).card)
  have injr : Set.InjOn f (Finset.range c : Set ℕ) := by
    intro i hi j hj h; exact hD.inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
  have hA : (Aset G c f H).card = Ai.card := by
    rw [← Finset.card_image_of_injOn (injr.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    congr 1; ext y
    simp only [Aset, Ai, Att, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h⟩; exact ⟨t, ⟨ht, h⟩, rfl⟩
    · rintro ⟨t, ⟨ht, h⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, h⟩
  have hM : (Mset G c f H).card = Mi.card := by
    rw [← Finset.card_image_of_injOn (injr.mono (Finset.coe_subset.mpr
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))))]
    congr 1; ext y
    simp only [Mset, Aset, Mi, Ai, Att, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨t, ht, rfl⟩, h⟩, h2⟩; exact ⟨t, ⟨⟨ht, h⟩, h2⟩, rfl⟩
    · rintro ⟨t, ⟨⟨ht, h⟩, h2⟩, rfl⟩; exact ⟨⟨⟨t, ht, rfl⟩, h⟩, h2⟩
  have attmod : ∀ s, Att G f H (s % c) → Att G f H s := by
    intro s ⟨z, hz, h⟩; exact ⟨z, hz, by rw [hD.mod]; exact h⟩
  set B1 := Ai.image (fun t => (t + 1) % c)
  set B2 := Mi.image (fun t => (t + 2) % c)
  have i1 : B1.card = Ai.card := by
    apply Finset.card_image_of_injOn
    intro s hs t ht hst
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, Ai] at hs ht
    have : (s + 1) % c = (t + 1) % c := hst
    have h2 := Nat.ModEq.add_right_cancel' 1 this
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt ht.1] at h2
  have i2 : B2.card = Mi.card := by
    apply Finset.card_image_of_injOn
    intro s hs t ht hst
    have hs' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_coe.mp hs)).1).1
    have ht' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_coe.mp ht)).1).1
    have : (s + 2) % c = (t + 2) % c := hst
    have h2 := Nat.ModEq.add_right_cancel' 2 this
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hs', Nat.mod_eq_of_lt ht'] at h2
  have d1 : Disjoint Ai B1 := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx'
    simp only [Ai, Finset.mem_filter] at hx ht
    obtain ⟨z, hz, h⟩ := attmod _ hx.2
    exact G1 hD hC ht.2 z hz h
  have d2 : Disjoint (Ai ∪ B1) B2 := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx'
    simp only [Mi, Ai, Finset.mem_filter] at ht
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [Ai, Finset.mem_filter] at hx
      obtain ⟨z', hz', h'⟩ := attmod _ hx.2
      obtain ⟨z, hz, hzt, hzz⟩ := two_nbrs ht.2 z'
      obtain ⟨X, hX, hK, h1, h2⟩ := ph_two hC hz hz' hzz hzt h'
      have := R1 hD hX (b := t) (j := 2) (by omega) (by have := hD.three; omega) h1 h2
      omega
    · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hx
      simp only [Ai, Finset.mem_filter] at hs
      have h2 : s % c = (t + 1) % c := Nat.ModEq.add_right_cancel' 1
        (show (s + 1) % c = (t + 1 + 1) % c from hst)
      have : f s = f (t + 1) := by rw [hD.eq_iff]; exact h2
      obtain ⟨z, hz, h⟩ := hs.2
      exact G1 hD hC ht.1.2 z hz (this ▸ h)
  have sub : Ai ∪ B1 ∪ B2 ⊆ Finset.range c := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, B1, B2] at hx
    rcases hx with (hx | ⟨t, -, rfl⟩) | ⟨t, -, rfl⟩
    · exact (Finset.mem_filter.mp hx).1
    · exact Finset.mem_range.mpr (Nat.mod_lt _ hc)
    · exact Finset.mem_range.mpr (Nat.mod_lt _ hc)
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, Finset.card_range,
    i1, i2] at this
  omega





lemma mem_Aset [DecidableRel G.Adj] {y : V} :
    y ∈ Aset G c f H ↔ (∃ t < c, f t = y) ∧ ∃ z ∈ H, G.Adj y z := by
  simp [Aset]

lemma four_sorted [DecidableRel G.Adj] (hD : Cy G c f) (hC : Comp G f H) {δ : ℕ}
    (hδ : ∀ x, δ ≤ G.degree x) (hn : Fintype.card V + 6 ≤ 4 * δ) {v : V} (hv : v ∈ H)
    (S : Finset V) (hSA : S ⊆ Aset G c f H)
    (hP : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → PH G f y y' 2)
    (hc2 : ∀ t, G.Adj v (f t) → f t ∉ S → ∀ y ∈ S, PH G f y (f t) 3)
    {p1 p2 p3 : ℕ} (h12 : p1 < p2) (h23 : p2 < p3) (h31 : p3 < p1 + c)
    (m1 : f p1 ∈ S) (m2 : f p2 ∈ S) (m3 : f p3 ∈ S)
    (hS : ∀ y ∈ S, y = f p1 ∨ y = f p2 ∨ y = f p3) : False := by
  have att : ∀ p, f p ∈ S → Att G f H p := fun p hp => (mem_Aset.mp (hSA hp)).2
  have n12 : f p1 ≠ f p2 := hD.ne_of_window (b := p1) le_rfl (by omega) (by omega) (by omega)
    (by omega)
  have n23 : f p2 ≠ f p3 := hD.ne_of_window (b := p1) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have n13 : f p1 ≠ f p3 := hD.ne_of_window (b := p1) le_rfl (by omega) (by omega) (by omega)
    (by omega)
  have h := four_count hD hC hv h12 h23 h31 (att p1 m1) (att p2 m2) (att p3 m3)
    (hP _ m1 _ m2 n12) (hP _ m2 _ m3 n23) (hP _ m1 _ m3 n13)
    (by
      intro t ht e1 e2 e3
      have hn : f t ∉ S := by
        intro hm; rcases hS _ hm with h | h | h
        · exact e1 h
        · exact e2 h
        · exact e3 h
      exact ⟨hc2 t ht hn _ m1, hc2 t ht hn _ m2, hc2 t ht hn _ m3⟩)
  have := hδ v; have := hδ (f (p1 + 1)); have := hδ (f (p2 + 1)); have := hδ (f (p3 + 1))
  omega

lemma four_ok [DecidableRel G.Adj] (hD : Cy G c f) (hC : Comp G f H) {δ : ℕ}
    (hδ : ∀ x, δ ≤ G.degree x) (hn : Fintype.card V + 6 ≤ 4 * δ) {v : V} (hv : v ∈ H)
    (S : Finset V) (hS3 : S.card = 3) (hSA : S ⊆ Aset G c f H)
    (hP : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → PH G f y y' 2)
    (hc2 : ∀ t, G.Adj v (f t) → f t ∉ S → ∀ y ∈ S, PH G f y (f t) 3) : False := by
  obtain ⟨x1, x2, x3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hS3
  obtain ⟨⟨t1, t1c, rfl⟩, -⟩ := mem_Aset.mp (hSA (show x1 ∈ ({x1, x2, x3} : Finset V) by simp))
  obtain ⟨⟨t2, t2c, rfl⟩, -⟩ := mem_Aset.mp (hSA (show x2 ∈ ({f t1, x2, x3} : Finset V) by simp))
  obtain ⟨⟨t3, t3c, rfl⟩, -⟩ := mem_Aset.mp (hSA (show x3 ∈ ({f t1, f t2, x3} : Finset V) by simp))
  have ne : ∀ i j, f i ≠ f j → i ≠ j := fun i j h e => h (e ▸ rfl)
  have a12 := ne _ _ h12; have a13 := ne _ _ h13; have a23 := ne _ _ h23
  have fs := fun p1 p2 p3 => @four_sorted _ _ _ G c f H _ hD hC δ hδ hn v hv _ hSA hP hc2 p1 p2 p3
  rcases Nat.lt_or_gt_of_ne a12 with b12 | b12 <;> rcases Nat.lt_or_gt_of_ne a13 with b13 | b13 <;>
    rcases Nat.lt_or_gt_of_ne a23 with b23 | b23
  · exact fs t1 t2 t3 b12 b23 (by omega) (by simp) (by simp) (by simp)
      (by intro y hy; simp at hy; tauto)
  · exact fs t1 t3 t2 b13 b23 (by omega) (by simp) (by simp) (by simp)
      (by intro y hy; simp at hy; tauto)
  · omega
  · exact fs t3 t1 t2 b13 b12 (by omega) (by simp) (by simp) (by simp)
      (by intro y hy; simp at hy; tauto)
  · exact fs t2 t1 t3 b12 b13 (by omega) (by simp) (by simp) (by simp)
      (by intro y hy; simp at hy; tauto)
  · omega
  · exact fs t2 t3 t1 b23 b13 (by omega) (by simp) (by simp) (by simp)
      (by intro y hy; simp at hy; tauto)
  · exact fs t3 t2 t1 b23 b12 (by omega) (by simp) (by simp) (by simp)
      (by intro y hy; simp at hy; tauto)








lemma endpoint (hC : Comp G f H) {x : V} (hx : x ∈ H) :
    ∃ v ∈ H, (∀ u ∈ H, G.Adj v u → u ∈ H → True) ∧
      ∀ u ∈ H, u ≠ v → (∃ w w', w ∈ H ∧ w' ∈ H ∧ w ≠ w' ∧ G.Adj v w ∧ G.Adj v w') →
        ∃ X, HP G H u v X ∧ 3 ≤ X.length := by
  obtain ⟨v, Q, hP, hmax⟩ := exists_headmax (G := G) hx
  have hvH : v ∈ H := hP.2.2 v (by simp)
  refine ⟨v, hvH, fun _ _ _ _ => trivial, ?_⟩
  intro u hu huv ⟨w, w', hw, hw', hww, hvw, hvw'⟩
  by_cases hadj : G.Adj u v
  · -- `u` lies on the path
    have huP : u ∈ Q := by
      rcases List.mem_cons.mp (hmax u hu hadj.symm) with h | h
      · exact absurd h huv
      · exact h
    obtain ⟨Q1, Q2, rfl⟩ := List.append_of_mem huP
    have hnd := hP.1
    have hch := hP.2.2
    have hc := hP.2.1
    rcases Q1 with _ | ⟨q, Q1⟩
    · -- `u` is the second vertex; use the other neighbour, which lies further along
      obtain ⟨w0, hw0, hvw0, hw0u⟩ : ∃ w0 ∈ H, G.Adj v w0 ∧ w0 ≠ u := by
        by_cases h : w = u
        · exact ⟨w', hw', hvw', fun e => hww (h.trans e.symm)⟩
        · exact ⟨w, hw, hvw, h⟩
      have hw0Q : w0 ∈ Q2 := by
        have := hmax w0 hw0 hvw0
        simp at this
        rcases this with h | h | h
        · exact absurd h (G.ne_of_adj hvw0).symm
        · exact absurd h hw0u
        · exact h
      obtain ⟨R1, R2, rfl⟩ := List.append_of_mem hw0Q
      have hpre : List.Sublist (v :: (u :: R1 ++ [w0])) (v :: ([] ++ u :: (R1 ++ w0 :: R2))) := by
        simp only [List.nil_append]
        refine List.Sublist.cons₂ v ?_
        have : u :: (R1 ++ w0 :: R2) = (u :: R1 ++ [w0]) ++ R2 := by simp
        rw [this]; exact List.sublist_append_left _ _
      have hl : (u :: R1 ++ [w0]).getLast? = some w0 := List.getLast?_concat
      refine ⟨(u :: R1 ++ [w0]) ++ [v], ⟨?_, ?_, ?_, by simp, List.getLast?_concat⟩, by simp⟩
      · exact (List.perm_append_singleton v _).nodup_iff.mpr (hnd.sublist hpre)
      · have hc2 : (v :: (u :: R1 ++ [w0])).IsChain G.Adj := by
          have : (v :: (u :: R1 ++ [w0]) ++ R2).IsChain G.Adj := by simpa using hc
          exact (List.isChain_append.mp this).1
        have hc3 : (u :: R1 ++ [w0]).IsChain G.Adj := (List.isChain_cons.mp hc2).2
        refine hc3.append (List.isChain_singleton v) ?_
        intro a ha b hb
        rw [hl] at ha
        obtain rfl : w0 = a := by simpa using ha
        obtain rfl : v = b := by simpa using hb
        exact hvw0.symm
      · intro z hz
        exact hch z (hpre.subset ((List.perm_append_singleton v _).mem_iff.mp hz))
    · -- `u` is further along: walk back along the path
      refine ⟨(v :: q :: Q1 ++ [u]).reverse, ⟨?_, ?_, ?_, by simp, by rw [List.getLast?_reverse]; rfl⟩, by simp⟩
      · rw [List.nodup_reverse]
        have : (v :: q :: Q1 ++ [u] ++ Q2).Nodup := by simpa using hnd
        exact (List.nodup_append.mp this).1
      · rw [List.isChain_reverse]
        have : (v :: q :: Q1 ++ [u] ++ Q2).IsChain G.Adj := by simpa using hc
        exact (List.isChain_append.mp this).1.imp (fun _ _ h => h.symm)
      · intro z hz; exact hch z (by simp at hz ⊢; tauto)
  · obtain ⟨X, hX⟩ := hC.conn u hu v hvH
    exact ⟨X, hX, hX.three_le hadj huv⟩





section types

variable [DecidableRel G.Adj]


def NC (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (f : ℕ → V) (x : V) : Finset V :=
  (G.neighborFinset x).filter (· ∈ (Finset.range c).image f)


def X1 (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (f : ℕ → V) (H : Finset V) : Finset V :=
  H.filter (fun x => ∃ a ∈ Aset G c f H, H.filter (G.Adj a) = {x})


def Ty (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (f : ℕ → V) (H : Finset V) :
    Finset (V ⊕ V) :=
  (Mset G c f H).disjSum (X1 G c f H)

open Classical in

noncomputable def rep (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (f : ℕ → V) (H : Finset V) :
    V ⊕ V → V
  | Sum.inl a => a
  | Sum.inr x => if h : ∃ a ∈ Aset G c f H, H.filter (G.Adj a) = {x} then h.choose else x

lemma mem_Mset {y : V} : y ∈ Mset G c f H ↔ y ∈ Aset G c f H ∧ 2 ≤ (H.filter (G.Adj y)).card := by
  simp [Mset]

lemma Aset_dich {a : V} (ha : a ∈ Aset G c f H) :
    a ∈ Mset G c f H ∨ ∃ x ∈ H, H.filter (G.Adj a) = {x} := by
  by_cases h2 : 2 ≤ (H.filter (G.Adj a)).card
  · exact Or.inl (mem_Mset.mpr ⟨ha, h2⟩)
  · right
    obtain ⟨-, z, hz, hza⟩ := mem_Aset.mp ha
    have h1 : (H.filter (G.Adj a)).card = 1 := by
      have : 0 < (H.filter (G.Adj a)).card :=
        Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hza⟩⟩
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have : x ∈ H.filter (G.Adj a) := by rw [hx]; simp
    exact ⟨x, (Finset.mem_filter.mp this).1, hx⟩

lemma rep_inl (a : V) : rep G c f H (Sum.inl a) = a := rfl

lemma rep_inr {x : V} (hx : x ∈ X1 G c f H) :
    rep G c f H (Sum.inr x) ∈ Aset G c f H ∧
      H.filter (G.Adj (rep G c f H (Sum.inr x))) = {x} := by
  have h : ∃ a ∈ Aset G c f H, H.filter (G.Adj a) = {x} := (Finset.mem_filter.mp hx).2
  simp only [rep, dif_pos h]
  exact h.choose_spec

lemma rep_mem {s : V ⊕ V} (hs : s ∈ Ty G c f H) : rep G c f H s ∈ Aset G c f H := by
  rcases s with a | x
  · simp only [Ty, Finset.inl_mem_disjSum] at hs; exact (mem_Mset.mp hs).1
  · simp only [Ty, Finset.inr_mem_disjSum] at hs; exact (rep_inr hs).1

lemma single_ne_multi {a b : V} {x : V} (ha : H.filter (G.Adj a) = {x})
    (hb : 2 ≤ (H.filter (G.Adj b)).card) : a ≠ b := by
  rintro rfl; rw [ha] at hb; simp at hb

lemma rep_pair (hC : Comp G f H) {s s' : V ⊕ V} (hs : s ∈ Ty G c f H) (hs' : s' ∈ Ty G c f H)
    (hne : s ≠ s') :
    rep G c f H s ≠ rep G c f H s' ∧ PH G f (rep G c f H s) (rep G c f H s') 2 := by
  rcases s with a | x <;> rcases s' with b | y <;>
    simp only [Ty, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hs hs'
  · have hab : a ≠ b := fun h => hne (h ▸ rfl)
    refine ⟨hab, ?_⟩
    obtain ⟨-, z', hz', hbz'⟩ := mem_Aset.mp (mem_Mset.mp hs').1
    obtain ⟨z, hz, haz, hzz⟩ := two_nbrs (mem_Mset.mp hs).2 z'
    exact ph_two hC hz hz' hzz haz hbz'
  · obtain ⟨-, hy⟩ := rep_inr hs'
    have hyH : y ∈ H := (Finset.mem_filter.mp hs').1
    refine ⟨(single_ne_multi hy (mem_Mset.mp hs).2).symm, ?_⟩
    obtain ⟨z, hz, haz, hzz⟩ := two_nbrs (mem_Mset.mp hs).2 y
    have : G.Adj (rep G c f H (Sum.inr y)) y := by
      have : y ∈ H.filter (G.Adj (rep G c f H (Sum.inr y))) := by rw [hy]; simp
      exact (Finset.mem_filter.mp this).2
    exact ph_two hC hz hyH hzz haz this
  · obtain ⟨-, hx⟩ := rep_inr hs
    have hxH : x ∈ H := (Finset.mem_filter.mp hs).1
    refine ⟨single_ne_multi hx (mem_Mset.mp hs').2, ?_⟩
    obtain ⟨z, hz, hbz, hzz⟩ := two_nbrs (mem_Mset.mp hs').2 x
    have : G.Adj (rep G c f H (Sum.inr x)) x := by
      have : x ∈ H.filter (G.Adj (rep G c f H (Sum.inr x))) := by rw [hx]; simp
      exact (Finset.mem_filter.mp this).2
    exact ph_two hC hxH hz (Ne.symm hzz) this hbz
  · have hxy : x ≠ y := fun h => hne (h ▸ rfl)
    obtain ⟨-, hx⟩ := rep_inr hs
    obtain ⟨-, hy⟩ := rep_inr hs'
    refine ⟨fun h => hxy (by rw [h] at hx; rw [hx] at hy; simpa using hy), ?_⟩
    have ax : G.Adj (rep G c f H (Sum.inr x)) x := by
      have : x ∈ H.filter (G.Adj (rep G c f H (Sum.inr x))) := by rw [hx]; simp
      exact (Finset.mem_filter.mp this).2
    have ay : G.Adj (rep G c f H (Sum.inr y)) y := by
      have : y ∈ H.filter (G.Adj (rep G c f H (Sum.inr y))) := by rw [hy]; simp
      exact (Finset.mem_filter.mp this).2
    exact ph_two hC (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs').1 hxy ax ay


lemma pick (hC : Comp G f H) {U : Finset (V ⊕ V)} (hU : U ⊆ Ty G c f H) (h3 : U.card = 3) :
    (U.image (rep G c f H)).card = 3 ∧ U.image (rep G c f H) ⊆ Aset G c f H ∧
      ∀ y ∈ U.image (rep G c f H), ∀ y' ∈ U.image (rep G c f H), y ≠ y' → PH G f y y' 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, h3]
    intro s hs s' hs' h
    by_contra hne
    exact (rep_pair hC (hU hs) (hU hs') hne).1 h
  · intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    exact rep_mem (hU hs)
  · intro y hy y' hy' hne
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hy'
    exact (rep_pair hC (hU hs) (hU hs') (fun h => hne (h ▸ rfl))).2

lemma NC_sub (hD : Cy G c f) {x : V} (hx : x ∈ H) : NC G c f x ⊆ Aset G c f H := by
  intro y hy
  simp only [NC, Finset.mem_filter, mem_neighborFinset] at hy
  rw [Aset, Finset.mem_filter]
  exact ⟨hy.2, x, hx, hy.1.symm⟩

lemma degH (hD : Cy G c f) (hC : Comp G f H) {x : V} (hx : x ∈ H) :
    G.degree x = (NC G c f x).card + (H.filter (G.Adj x)).card := by
  rw [← card_neighborFinset_eq_degree, NC,
    ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset x)
      (· ∈ (Finset.range c).image f)]
  congr 1
  apply Finset.card_bij (fun y _ => y)
  · intro y hy
    simp only [Finset.mem_filter, mem_neighborFinset] at hy ⊢
    rcases hC.cl x hx y hy.1 with h | ⟨t, rfl⟩
    · exact ⟨h, hy.1⟩
    · exact absurd (hD.mem_cset t) hy.2
  · intro a _ b _ h; exact h
  · intro y hy
    simp only [Finset.mem_filter, mem_neighborFinset] at hy
    refine ⟨y, ?_, rfl⟩
    simp only [Finset.mem_filter, mem_neighborFinset]
    refine ⟨hy.2, fun hm => ?_⟩
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hm
    exact hC.off _ hy.1 t rfl

lemma card_CH (hD : Cy G c f) (hC : Comp G f H) : c + H.card ≤ Fintype.card V := by
  rw [← card_cset hD, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_univ _
  · rw [Finset.disjoint_left]
    intro y hy hyH
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy
    exact hC.off _ hyH t rfl

end types





section core

variable [DecidableRel G.Adj]

lemma ph3_of (hC : Comp G f H) {u v y w : V} {X : List V} (hX : HP G H u v X) (h3 : 3 ≤ X.length)
    (hyu : G.Adj y u) (hvw : G.Adj v w) : PH G f y w 3 :=
  ⟨X, hX.offL hC, h3, by intro z hz; rw [hX.2.2.2.1] at hz; cases hz; exact hyu,
    by intro z hz; rw [hX.2.2.2.2] at hz; cases hz; exact hvw⟩

lemma exists_nbr (hC : Comp G f H) (h2 : 2 ≤ H.card) {v : V} (hv : v ∈ H) :
    ∃ w ∈ H, G.Adj v w := by
  obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (by omega : 1 < H.card) v
  obtain ⟨X, hnd, hch, hsub, h1, h2⟩ := hC.conn v hv u hu
  match X, hch, hsub, h1, h2 with
  | [a], _, _, h1, h2 => simp at h1 h2; exact absurd (h2.symm.trans h1) huv
  | a :: b :: l, hch, hsub, h1, _ =>
    simp at h1; subst h1
    exact ⟨b, hsub b (by simp), (List.isChain_cons_cons.mp hch).1⟩

lemma Aset_nbr {a x : V} (ha : a ∈ Aset G c f H) (hx : x ∈ H) (hax : G.Adj a x)
    (hs : ∀ y, H.filter (G.Adj a) = {y} → False) : a ∈ Mset G c f H := by
  rcases Aset_dich ha with h | ⟨y, -, hy⟩
  · exact h
  · exact (hs y hy).elim

lemma mem_single {a x y : V} (h : H.filter (G.Adj a) = {y}) (hx : x ∈ H) (hax : G.Adj a x) :
    x = y := by
  have : x ∈ H.filter (G.Adj a) := Finset.mem_filter.mpr ⟨hx, hax⟩
  rw [h] at this; simpa using this

lemma core (hD : Cy G c f) (hC : Comp G f H) {δ : ℕ} (hδ : ∀ x, δ ≤ G.degree x)
    (hn : Fintype.card V + 6 ≤ 4 * δ) (h3 : 3 ≤ H.card)
    (hK : ∀ S : Finset V, S.card ≤ 2 → ∀ X : Finset V, (∀ a ∈ X, a ∉ S) →
      (∀ a ∈ X, ∀ b, G.Adj a b → b ∉ S → b ∈ X) → X.Nonempty → ∀ y, y ∉ S → y ∉ X → False) :
    False := by
  have hcn := card_CH hD hC
  have hgap := gap_bound hD hC
  have hc3 := hD.three
  have hdeg : ∀ x ∈ H, δ ≤ (NC G c f x).card + (H.filter (G.Adj x)).card := by
    intro x hx; rw [← degH hD hC hx]; exact hδ x
  have hNHle : ∀ x ∈ H, (H.filter (G.Adj x)).card + 1 ≤ H.card := by
    intro x hx
    have : H.filter (G.Adj x) ⊆ H.erase x := by
      intro y hy; simp only [Finset.mem_filter] at hy
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hy.2).symm, hy.1⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem hx] at this; omega
  have offA : ∀ y ∈ H, y ∉ Aset G c f H := by
    intro y hy hA
    obtain ⟨⟨t, -, rfl⟩, -⟩ := mem_Aset.mp hA
    exact hC.off _ hy t rfl
  have nbrA : ∀ x ∈ H, ∀ t, G.Adj x (f t) → f t ∈ Aset G c f H := by
    intro x hx t h
    rw [Aset, Finset.mem_filter]; exact ⟨hD.mem_cset t, x, hx, h.symm⟩
  have hTy : (Ty G c f H).card = (Mset G c f H).card + (X1 G c f H).card := by
    simp [Ty, Finset.card_disjSum]
  have hX1H : X1 G c f H ⊆ H := Finset.filter_subset _ _
  -- holders
  have holder : ∀ x ∈ H, ∀ a ∈ Aset G c f H, H.filter (G.Adj a) = {x} → x ∈ X1 G c f H := by
    intro x hx a ha h; exact Finset.mem_filter.mpr ⟨hx, a, ha, h⟩
  -- a type of a C-neighbour of a non-holder
  have nonholder : ∀ x ∈ H, x ∉ X1 G c f H → ∀ t, G.Adj x (f t) → f t ∈ Mset G c f H := by
    intro x hx hx1 t h
    exact Aset_nbr (nbrA x hx t h) hx h.symm
      (fun y hy => hx1 (mem_single hy hx h.symm ▸ holder y (by
        have := mem_single hy hx h.symm; rw [← this]; exact hx) _ (nbrA x hx t h) hy))
  ------------------------------------------------------------------
  -- Step 0: at least three types
  have hT3 : 3 ≤ (Ty G c f H).card := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨S, hSd⟩ : ∃ S, S = Mset G c f H ∪ X1 G c f H := ⟨_, rfl⟩
    have hS : S.card ≤ 2 := by
      have := Finset.card_union_le (Mset G c f H) (X1 G c f H); rw [← hSd] at this; omega
    have hX1c : (X1 G c f H).card ≤ 2 := by omega
    have hXne : (H \ X1 G c f H).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hX1H]; omega
    -- a cycle vertex which is not an attachment
    obtain ⟨y, hyC, hyA⟩ : ∃ t, f t ∉ Aset G c f H ∧ True := by
      by_cases h0 : f 0 ∈ Aset G c f H
      · refine ⟨1, fun h1 => ?_, trivial⟩
        obtain ⟨-, z, hz, hza⟩ := mem_Aset.mp h1
        exact G1 hD hC (s := 0) (mem_Aset.mp h0).2 z hz (by simpa using hza)
      · exact ⟨0, h0, trivial⟩
    refine hK S hS (H \ X1 G c f H) ?_ ?_ hXne (f y) ?_ ?_
    · intro a ha haS
      rw [Finset.mem_sdiff] at ha
      rw [hSd] at haS
      rcases Finset.mem_union.mp haS with h | h
      · exact offA a ha.1 (mem_Mset.mp h).1
      · exact ha.2 h
    · intro a ha b hab hbS
      rw [Finset.mem_sdiff] at ha
      rcases hC.cl a ha.1 b hab with hb | ⟨t, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨hb, fun h => hbS (hSd ▸ Finset.mem_union_right _ h)⟩
      · exfalso
        exact hbS (hSd ▸ Finset.mem_union_left _ (nonholder a ha.1 ha.2 t hab))
    · intro h
      rw [hSd] at h
      rcases Finset.mem_union.mp h with h | h
      · exact hyC (mem_Mset.mp h).1
      · exact hC.off _ (hX1H h) y rfl
    · intro h; exact hC.off _ (Finset.mem_sdiff.mp h).1 y rfl
  ------------------------------------------------------------------
  have adj_single : ∀ a x, H.filter (G.Adj a) = {x} → G.Adj a x := by
    intro a x h
    have : x ∈ H.filter (G.Adj a) := by rw [h]; simp
    exact (Finset.mem_filter.mp this).2
  -- the four-vertex count, packaged
  have run : ∀ (U : Finset (V ⊕ V)), U ⊆ Ty G c f H → U.card = 3 → ∀ v ∈ H,
      (∀ t, G.Adj v (f t) → f t ∉ U.image (rep G c f H) →
        ∀ y ∈ U.image (rep G c f H), PH G f y (f t) 3) → False := by
    intro U hU hU3 v hv hc2
    obtain ⟨h1, h2, h3⟩ := pick hC hU hU3
    exact four_ok hD hC hδ hn hv _ h1 h2 h3 hc2
  -- reps of types in `U` all lie in `S`; a C-neighbour of type in `U` is in `S`
  have inS : ∀ (U : Finset (V ⊕ V)) (a : V), Sum.inl a ∈ U → a ∈ U.image (rep G c f H) :=
    fun U a h => Finset.mem_image.mpr ⟨_, h, rfl⟩
  rcases Nat.lt_or_ge 3 (Ty G c f H).card with hT4 | hT3'
  swap
  · ------------------------------------------------------------------
    -- Step 1: exactly three types
    have hTeq : (Ty G c f H).card = 3 := by omega
    by_cases hex : ∃ v ∈ H, v ∉ X1 G c f H
    · obtain ⟨v, hv, hv1⟩ := hex
      refine run _ subset_rfl hTeq v hv ?_
      intro t ht hS
      exfalso
      have hM := nonholder v hv hv1 t ht
      exact hS (inS _ _ (by simp [Ty, hM]))
    · push_neg at hex
      have hXeq : X1 G c f H = H := Finset.Subset.antisymm hX1H hex
      have hX1c := Finset.card_le_card hX1H
      have hM0 : (Mset G c f H).card = 0 := by rw [hXeq] at hTy; omega
      have hH3 : H.card = 3 := by rw [hXeq] at hTy; omega
      have single : ∀ a ∈ Aset G c f H, ∃ x ∈ H, H.filter (G.Adj a) = {x} := by
        intro a ha
        rcases Aset_dich ha with h | h
        · rw [Finset.card_eq_zero] at hM0; rw [hM0] at h; simp at h
        · exact h
      have hdisj : (H : Set V).PairwiseDisjoint (NC G c f) := by
        intro x hx x' hx' hne
        rw [Function.onFun, Finset.disjoint_left]
        intro a ha ha'
        have haA := NC_sub hD hx ha
        simp only [NC, Finset.mem_filter, mem_neighborFinset] at ha ha'
        obtain ⟨y, -, hy⟩ := single a haA
        exact hne ((mem_single hy hx ha.1.symm).trans (mem_single hy hx' ha'.1.symm).symm)
      have hsub : H.biUnion (NC G c f) ⊆ Aset G c f H := by
        intro a ha
        obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.mp ha
        exact NC_sub hD hx hax
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj] at hcard
      have hsum : H.card • (δ - 2) ≤ ∑ x ∈ H, (NC G c f x).card := by
        apply Finset.card_nsmul_le_sum
        intro x hx; have := hdeg x hx; have := hNHle x hx; omega
      rw [smul_eq_mul, hH3] at hsum
      omega
  ------------------------------------------------------------------
  -- Step 2: at least four types
  obtain ⟨x0, hx0⟩ : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv, -, hend⟩ := endpoint hC hx0
  obtain ⟨z, hz, hvz⟩ := exists_nbr hC (by omega) hv
  by_cases h2 : 2 ≤ (H.filter (G.Adj v)).card
  · -- (I) the endpoint has two neighbours in `H`
    obtain ⟨w, hw, w', hw', hww⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.filter (G.Adj v)).card)
    simp only [Finset.mem_filter] at hw hw'
    have hU0 : 3 ≤ ((Ty G c f H).erase (Sum.inr v)).card := by
      have := Finset.pred_card_le_card_erase (s := Ty G c f H) (a := Sum.inr v); omega
    obtain ⟨U, hUs, hU3⟩ := Finset.exists_subset_card_eq hU0
    refine run U (hUs.trans (Finset.erase_subset _ _)) hU3 v hv ?_
    intro t ht _ y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    have hsT := Finset.mem_of_mem_erase (hUs hs)
    have hsv := Finset.ne_of_mem_erase (hUs hs)
    obtain ⟨u, hu, huv, hyu⟩ : ∃ u ∈ H, u ≠ v ∧ G.Adj (rep G c f H s) u := by
      rcases s with a | x
      · have ha : a ∈ Mset G c f H := by simpa [Ty] using hsT
        obtain ⟨u, hu, hau, huv⟩ := two_nbrs (mem_Mset.mp ha).2 v
        exact ⟨u, hu, huv, hau⟩
      · have hx : x ∈ X1 G c f H := by simpa [Ty] using hsT
        exact ⟨x, hX1H hx, fun h => hsv (h ▸ rfl), adj_single _ _ (rep_inr hx).2⟩
    obtain ⟨X, hX, hX3⟩ := hend u hu huv ⟨w, w', hw.1, hw'.1, hww, hw.2, hw'.2⟩
    exact ph3_of hC hX hX3 hyu ht
  · -- (II) the endpoint is a leaf of `H`, with neighbour `z`
    have hNv : H.filter (G.Adj v) = {z} := by
      have h1 : (H.filter (G.Adj v)).card = 1 := by
        have : 0 < (H.filter (G.Adj v)).card :=
          Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hvz⟩⟩
        omega
      obtain ⟨z', hz'⟩ := Finset.card_eq_one.mp h1
      have : z ∈ H.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hz, hvz⟩
      rw [hz'] at this ⊢; simp at this; rw [this]
    have hzv : z ≠ v := (G.ne_of_adj hvz).symm
    set L := (H.erase v).erase z with hLdef
    have hLH : L ⊆ H := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hLc : L.card + 2 = H.card := by
      rw [hLdef, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzv, hz⟩),
        Finset.card_erase_of_mem hv]
      omega
    have memL : ∀ u, u ∈ L ↔ u ∈ H ∧ u ≠ v ∧ u ≠ z := by
      intro u; rw [hLdef]; simp only [Finset.mem_erase]; tauto
    have Lnadj : ∀ u ∈ L, ¬ G.Adj u v := by
      intro u hu h
      have := mem_single hNv ((memL u).mp hu).1 h.symm
      exact ((memL u).mp hu).2.2 this
    have Lpath : ∀ u ∈ L, ∃ X, HP G H u v X ∧ 3 ≤ X.length := by
      intro u hu
      obtain ⟨X, hX⟩ := hC.conn u ((memL u).mp hu).1 v hv
      exact ⟨X, hX, hX.three_le (Lnadj u hu) ((memL u).mp hu).2.1⟩
    set ML := (Mset G c f H).filter (fun a => ∃ u ∈ L, G.Adj a u) with hML
    set XL := (X1 G c f H).filter (· ∈ L) with hXL
    have hTyL : ML.disjSum XL ⊆ Ty G c f H := by
      intro s hs
      rcases s with a | x
      · simp only [Finset.inl_mem_disjSum, hML, Finset.mem_filter] at hs
        simp [Ty, hs.1]
      · simp only [Finset.inr_mem_disjSum, hXL, Finset.mem_filter] at hs
        simp [Ty, hs.1]
    by_cases hA : 3 ≤ (ML.disjSum XL).card
    · -- (a) three types touch `L`
      obtain ⟨U, hUs, hU3⟩ := Finset.exists_subset_card_eq hA
      refine run U (hUs.trans hTyL) hU3 v hv ?_
      intro t ht _ y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨u, hu, hyu⟩ : ∃ u ∈ L, G.Adj (rep G c f H s) u := by
        have := hUs hs
        rcases s with a | x
        · simp only [Finset.inl_mem_disjSum, hML, Finset.mem_filter] at this
          exact this.2
        · simp only [Finset.inr_mem_disjSum, hXL, Finset.mem_filter] at this
          exact ⟨x, this.2, adj_single _ _ (rep_inr this.1).2⟩
      obtain ⟨X, hX, hX3⟩ := Lpath u hu
      exact ph3_of hC hX hX3 hyu ht
    push_neg at hA
    have hTyLc : (ML.disjSum XL).card = ML.card + XL.card := Finset.card_disjSum _ _
    by_cases hB : ∃ y ∈ L, y ∉ X1 G c f H
    · -- (b) a vertex of `L` without private attachments
      obtain ⟨y, hyL, hy1⟩ := hB
      have hyH := hLH hyL
      have hW : ML.disjSum ∅ ⊆ Ty G c f H := by
        intro s hs; apply hTyL
        rcases s with a | x
        · simpa using hs
        · simp at hs
      obtain ⟨U, hWU, hUT, hU3⟩ := Finset.exists_subsuperset_card_eq (n := 3) hW
        (by rw [Finset.card_disjSum, Finset.card_empty]; omega) (by omega)
      refine run U hUT hU3 y hyH ?_
      intro t ht hS
      exfalso
      have hM := nonholder y hyH hy1 t ht
      have : Sum.inl (f t) ∈ U := hWU (by
        simp only [Finset.inl_mem_disjSum, hML, Finset.mem_filter]
        exact ⟨hM, y, hyL, ht.symm⟩)
      exact hS (inS _ _ this)
    · -- (c) every vertex of `L` holds a private attachment
      push_neg at hB
      have hXLeq : XL = L := by
        ext u; simp only [hXL, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hB u h, h⟩⟩
      have hcount : ML.card + XL.card ≤ 2 := by omega
      rw [hXLeq] at hcount
      have hLpos : 1 ≤ L.card := by omega
      -- attachments of `L` that are not multi are private
      have Lsingle : ∀ u ∈ L, ∀ a ∈ NC G c f u, a ∉ Mset G c f H →
          H.filter (G.Adj a) = {u} := by
        intro u hu a ha haM
        have hua : G.Adj u a := by simp only [NC, Finset.mem_filter, mem_neighborFinset] at ha; exact ha.1
        rcases Aset_dich (NC_sub hD (hLH hu) ha) with h | ⟨x, -, hx⟩
        · exact absurd h haM
        · rw [hx, mem_single hx (hLH hu) hua.symm]
      have NCadj : ∀ x a, a ∈ NC G c f x → G.Adj a x := by
        intro x a ha; simp only [NC, Finset.mem_filter, mem_neighborFinset] at ha; exact ha.1.symm
      have Ltouch : ∀ u ∈ L, ∀ a ∈ NC G c f u, a ∈ Mset G c f H → a ∈ ML := by
        intro u hu a ha haM
        simp only [hML, Finset.mem_filter]; exact ⟨haM, u, hu, NCadj u a ha⟩
      rcases Nat.lt_or_ge L.card 2 with hL1 | hL2
      · -- |L| = 1
        obtain ⟨y, hLy⟩ := Finset.card_eq_one.mp (by omega : L.card = 1)
        have hyL : y ∈ L := by rw [hLy]; simp
        obtain ⟨hyH, hyv, hyz⟩ := (memL y).mp hyL
        have hH3 : H.card = 3 := by omega
        have hMLc : ML.card ≤ 1 := by omega
        -- degrees inside `H`
        have hNy : (H.filter (G.Adj y)).card ≤ 1 := by
          have : H.filter (G.Adj y) ⊆ (H.erase y).erase v := by
            intro u hu; simp only [Finset.mem_filter] at hu
            refine Finset.mem_erase.mpr ⟨fun h => Lnadj y hyL (h ▸ hu.2), ?_⟩
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, hu.1⟩
          have := Finset.card_le_card this
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyv.symm, hv⟩),
            Finset.card_erase_of_mem hyH] at this
          omega
        have dy := hdeg y hyH
        have dv := hdeg v hv
        have dz := hdeg z hz
        have nz := hNHle z hz
        rw [hNv] at dv; simp at dv
        set Ay := (NC G c f y).filter (· ∉ Mset G c f H) with hAy
        have hAyc : (NC G c f y).card ≤ Ay.card + ML.card := by
          rw [← Finset.card_filter_add_card_filter_not (s := NC G c f y) (· ∈ Mset G c f H)]
          have : (NC G c f y).filter (· ∈ Mset G c f H) ⊆ ML :=
            fun a ha => Ltouch y hyL a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
          have := Finset.card_le_card this
          have e : ((NC G c f y).filter (fun a => ¬ a ∈ Mset G c f H)).card = Ay.card := by
            simp [hAy]
          omega
        have hAyA : Ay ⊆ Aset G c f H :=
          fun a ha => NC_sub hD hyH (Finset.mem_filter.mp ha).1
        set B := Aset G c f H \ Ay with hBdef
        have hBc : B.card + Ay.card = (Aset G c f H).card := by
          rw [hBdef, Finset.card_sdiff_of_subset hAyA]
          have := Finset.card_le_card hAyA; omega
        have notAy : ∀ x ∈ H, x ≠ y → ∀ a ∈ NC G c f x, a ∈ B := by
          intro x hx hxy a ha
          refine Finset.mem_sdiff.mpr ⟨NC_sub hD hx ha, fun haY => ?_⟩
          obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp haY
          have := Lsingle y hyL a ha1 ha2
          exact hxy (mem_single this hx (NCadj x a ha))
        have hMB : Mset G c f H ⊆ B := by
          intro a ha
          exact Finset.mem_sdiff.mpr ⟨(mem_Mset.mp ha).1, fun h => (Finset.mem_filter.mp h).2 ha⟩
        have hvz' : NC G c f v ∩ NC G c f z ⊆ Mset G c f H := by
          intro a ha
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp ha
          refine mem_Mset.mpr ⟨NC_sub hD hv h1, ?_⟩
          apply Finset.one_lt_card.mpr
          exact ⟨v, Finset.mem_filter.mpr ⟨hv, NCadj v a h1⟩, z,
            Finset.mem_filter.mpr ⟨hz, NCadj z a h2⟩, hzv.symm⟩
        have hvzB : NC G c f v ∪ NC G c f z ⊆ B := by
          intro a ha
          rcases Finset.mem_union.mp ha with h | h
          · exact notAy v hv hyv.symm a h
          · exact notAy z hz hyz.symm a h
        have hu := Finset.card_union_add_card_inter (NC G c f v) (NC G c f z)
        have c1 := Finset.card_le_card hvzB
        have c2 := Finset.card_le_card hvz'
        have c3 := Finset.card_le_card hMB
        omega
      · -- |L| = 2
        have hML0 : ML.card = 0 := by omega
        have hL2' : L.card = 2 := by omega
        obtain ⟨y1, y2, hy12, hLy⟩ := Finset.card_eq_two.mp hL2'
        have hy1L : y1 ∈ L := by rw [hLy]; simp
        have hy2L : y2 ∈ L := by rw [hLy]; simp
        have hH4 : H.card = 4 := by omega
        have noM : ∀ u ∈ L, ∀ a ∈ NC G c f u, a ∉ Mset G c f H := by
          intro u hu a ha haM
          have := Ltouch u hu a ha haM
          rw [Finset.card_eq_zero] at hML0; rw [hML0] at this; simp at this
        have priv : ∀ u ∈ L, ∀ a ∈ NC G c f u, ∀ x ∈ H, G.Adj a x → x = u := by
          intro u hu a ha x hx hax
          exact mem_single (Lsingle u hu a ha (noM u hu a ha)) hx hax
        have hNyi : ∀ u ∈ L, (H.filter (G.Adj u)).card ≤ 2 := by
          intro u hu
          obtain ⟨huH, huv, -⟩ := (memL u).mp hu
          have : H.filter (G.Adj u) ⊆ (H.erase u).erase v := by
            intro w hw; simp only [Finset.mem_filter] at hw
            refine Finset.mem_erase.mpr ⟨fun h => Lnadj u hu (h ▸ hw.2), ?_⟩
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
          have := Finset.card_le_card this
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
            Finset.card_erase_of_mem huH] at this
          omega
        have d1 := hdeg y1 (hLH hy1L)
        have d2 := hdeg y2 (hLH hy2L)
        have dv := hdeg v hv
        have n1 := hNyi y1 hy1L
        have n2 := hNyi y2 hy2L
        rw [hNv] at dv; simp at dv
        have e1 : Disjoint (NC G c f y1) (NC G c f y2) := by
          rw [Finset.disjoint_left]; intro a h1 h2
          exact hy12 ((priv y1 hy1L a h1 y2 (hLH hy2L) (NCadj y2 a h2)).symm)
        have e2 : Disjoint (NC G c f y1 ∪ NC G c f y2) (NC G c f v) := by
          rw [Finset.disjoint_left]; intro a h1 h2
          rcases Finset.mem_union.mp h1 with h | h
          · exact ((memL y1).mp hy1L).2.1 (priv y1 hy1L a h v hv (NCadj v a h2)).symm
          · exact ((memL y2).mp hy2L).2.1 (priv y2 hy2L a h v hv (NCadj v a h2)).symm
        have hsub : NC G c f y1 ∪ NC G c f y2 ∪ NC G c f v ⊆ Aset G c f H := by
          intro a ha
          simp only [Finset.mem_union] at ha
          rcases ha with (h | h) | h
          · exact NC_sub hD (hLH hy1L) h
          · exact NC_sub hD (hLH hy2L) h
          · exact NC_sub hD hv h
        have := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint e2, Finset.card_union_of_disjoint e1] at this
        omega

end core





section glue

variable [DecidableRel G.Adj]


open Arxiv.«2606.03696» in
theorem main3 (hG : IsKConnected G 3)
    (hd : ((Fintype.card V : ℝ) + 6) / 4 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v)
    (hP : P.IsPath) : P.support.length + 1 ≤ 3 := by
  by_contra hlt
  push_neg at hlt
  have hD := cy_of C hC hlong
  have hsupp := mem_support_cyc C hC
  have mem_s : ∀ y, y ∈ offWalk C ↔ y ∉ C.support := fun y => Iff.rfl
  classical
  obtain ⟨H, hH⟩ : ∃ H : Finset V, H = Finset.univ.filter
      (fun y => ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩) := ⟨_, rfl⟩
  have memH : ∀ y, y ∈ H ↔ ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩ := by
    intro y; simp [hH]
  have hComp : Comp G (cyc C) H := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx t ht
      obtain ⟨hxs, -⟩ := (memH x).mp hx
      exact (mem_s x).mp hxs ((hsupp x).mpr ⟨t, ht⟩)
    · intro x hx y hxy
      obtain ⟨hxs, hr⟩ := (memH x).mp hx
      by_cases hy : y ∈ C.support
      · exact Or.inr ((hsupp y).mp hy)
      · left
        have hys : y ∈ offWalk C := (mem_s y).mpr hy
        exact (memH y).mpr ⟨hys, hr.trans (Adj.reachable (G := G.induce (offWalk C))
          (u := ⟨x, hxs⟩) (v := ⟨y, hys⟩) hxy)⟩
    · intro x hx y hy
      obtain ⟨hxs, hrx⟩ := (memH x).mp hx
      obtain ⟨hys, hry⟩ := (memH y).mp hy
      obtain ⟨w⟩ := hrx.symm.trans hry
      obtain ⟨p, hp⟩ := w.toPath
      refine ⟨p.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
      · exact hp.support_nodup.map Subtype.val_injective
      · exact (List.isChain_map Subtype.val).mpr p.isChain_adj_support
      · intro z hz
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
        exact (memH z').mpr ⟨z'.2, hrx.trans (reach_mem p hz')⟩
      · rw [Walk.support_eq_cons, List.map_cons, List.head?_cons]
      · rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
          Walk.getLast_support]; rfl
  have h3 : 3 ≤ H.card := by
    have hnd := hP.support_nodup.map Subtype.val_injective
    have hsub : (P.support.map Subtype.val).toFinset ⊆ H := by
      intro z hz
      obtain ⟨z', hz', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
      exact (memH z').mpr ⟨z'.2, reach_mem P hz'⟩
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at this
    omega
  have hKs : ∀ S : Finset V, S.card ≤ 2 → ∀ X : Finset V, (∀ a ∈ X, a ∉ S) →
      (∀ a ∈ X, ∀ b, G.Adj a b → b ∉ S → b ∈ X) → X.Nonempty → ∀ y, y ∉ S → y ∉ X → False := by
    intro S hS X hXS hXcl hXne y hyS hyX
    obtain ⟨x, hx⟩ := hXne
    have hconn := hG.2 S (by omega)
    obtain ⟨w⟩ := hconn.preconnected ⟨x, hXS x hx⟩ ⟨y, hyS⟩
    have key : ∀ (p q : ((S : Set V)ᶜ : Set V)) (w : (G.induce ((S : Set V)ᶜ)).Walk p q),
        p.1 ∈ X → q.1 ∈ X := by
      intro p q w
      induction w with
      | nil => exact id
      | @cons p0 p1 q h w ih =>
        intro hp
        exact ih (hXcl _ hp _ h (fun h' => p1.2 h'))
    exact hyX (key _ _ w hx)
  have hn : Fintype.card V + 6 ≤ 4 * G.minDegree := by
    have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hd
    have h' : ((Fintype.card V + 6 : ℕ) : ℝ) ≤ ((4 * G.minDegree : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h'
  exact core hD hComp (fun x => G.minDegree_le_degree x) hn h3 hKs

end glue




end OMA.Bondy3

theorem OMA.BondySmall.three : type_of% @Arxiv.«2606.03696».bondy_conjecture.variants.three := by
  intro V _ _ G _ hG hd a C hC hlong u v P hP
  exact OMA.Bondy3.main3 hG hd C hC hlong u v P hP

end

section
open SimpleGraph Arxiv.«2606.03696»

namespace OMA.BondyK

/-- The still-needed case of the exact catalogue statement. -/
def remaining : Prop :=
  ∀ (k : ℕ), 4 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], 2*k ≤ G.minDegree+1 →
    G.minDegree + 9 ≤ 5*k → IsKConnected G k →
    ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree →
    ∀ (a : V) (C : G.Walk a a), C.IsCycle → C.length = G.circumference →
    ∀ (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v), P.IsPath →
      P.support.length + 1 ≤ k

theorem remaining_iff : remaining ↔ (type_of% @_root_.Arxiv.«2606.03696».bondy_conjecture) := by
  constructor
  · intro h k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk V _ _ G _ conn degree a C cycle longest u v p path
      by_cases one : k = 1
      · subst k
        apply OMA.BondySmall.one conn _ C cycle longest u v p path
        norm_num at degree ⊢
        exact degree
      by_cases two : k = 2
      · subst k
        apply OMA.BondySmall.two conn _ C cycle longest u v p path
        norm_num at degree ⊢
        exact degree
      by_cases three : k = 3
      · subst k
        apply OMA.BondySmall.three conn _ C cycle longest u v p path
        norm_num at degree ⊢
        exact degree
      have four : 4 ≤ k := by omega
      by_cases small : G.minDegree+1 < 2*k
      · have pos : 1 ≤ k-1 := by omega
        have conn' : G.IsKConnected (k-1) := ⟨by have := conn.1; omega,
          fun S hs => conn.2 S (by omega)⟩
        have cast : ((k-1 : ℕ) : ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
        have diff : G.minDegree + 2 ≤ 2*k := by omega
        have diffR : (G.minDegree : ℝ)+2 ≤ 2*(k:ℝ) := by exact_mod_cast diff
        have prev := ih (k-1) (by omega) pos V G conn'
        have degree' : ((Fintype.card V : ℝ) + (k-1 : ℕ) * ((k-1 : ℕ) - (1:ℝ))) /
            ((k-1 : ℕ) + (1:ℝ)) ≤ G.minDegree := by
          rw [cast]
          have positive : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          apply (div_le_iff₀ (by linarith : 0 < (k:ℝ)-1+1)).mpr
          have bound := (div_le_iff₀ (by positivity : (0:ℝ) < k+1)).mp degree
          nlinarith only [bound,diffR]
        exact (prev degree' a C cycle longest u v p path).trans (by omega)
      by_cases dense : 5*k ≤ G.minDegree+8
      · exact mainK four dense conn degree C cycle longest u v p path
      exact h k four V G (by omega) (by omega) conn degree a C cycle longest u v p path
  · intro h k hk V _ _ G _ _ _
    exact h k (by omega) V G

end OMA.BondyK
end

section
open SimpleGraph Finset Arxiv.«2606.03696»

namespace OMA.BondyK

/-- The residual path assertion on connected finite vertex sets. -/
def ShortPathBills : Prop := ∀ (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (H : Finset V) (j : ℕ), 4 ≤ j →
  (∀ x ∈ H, ∀ y ∈ H, ∃ X, HP G H x y X) →
  (∃ l, VL G H l ∧ j ≤ l.length) →
  (∀ (v : V) (q : G.Walk v v), q.IsCycle → (∀ z ∈ q.support, z ∈ H) → q.length < j) →
  PathBill G H j

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem exact_large_of_bills (prices : ShortPathBills) {k : ℕ} (hk : 4 ≤ k)
    (hG : IsKConnected G k)
    (hd : ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v)
    (hP : P.IsPath) : P.support.length + 1 ≤ k := by
  by_contra hlt
  push Not at hlt
  have hD := cy_of C hC hlong
  have hsupp := mem_support_cyc C hC
  have mem_s : ∀ y, y ∈ offWalk C ↔ y ∉ C.support := fun y => Iff.rfl
  classical
  obtain ⟨H, hH⟩ : ∃ H : Finset V, H = Finset.univ.filter
      (fun y => ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩) := ⟨_, rfl⟩
  have memH : ∀ y, y ∈ H ↔ ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩ := by
    intro y; simp [hH]
  have hComp : Comp G (cyc C) H := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx t ht
      obtain ⟨hxs, -⟩ := (memH x).mp hx
      exact (mem_s x).mp hxs ((hsupp x).mpr ⟨t, ht⟩)
    · intro x hx y hxy
      obtain ⟨hxs, hr⟩ := (memH x).mp hx
      by_cases hy : y ∈ C.support
      · exact Or.inr ((hsupp y).mp hy)
      · left
        have hys : y ∈ offWalk C := (mem_s y).mpr hy
        exact (memH y).mpr ⟨hys, hr.trans (Adj.reachable (G := G.induce (offWalk C))
          (u := ⟨x, hxs⟩) (v := ⟨y, hys⟩) hxy)⟩
    · intro x hx y hy
      obtain ⟨hxs, hrx⟩ := (memH x).mp hx
      obtain ⟨hys, hry⟩ := (memH y).mp hy
      obtain ⟨w⟩ := hrx.symm.trans hry
      obtain ⟨p, hp⟩ := w.toPath
      refine ⟨p.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
      · exact hp.support_nodup.map Subtype.val_injective
      · exact (List.isChain_map Subtype.val).mpr p.isChain_adj_support
      · intro z hz
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
        exact (memH z').mpr ⟨z'.2, hrx.trans (reach_mem p hz')⟩
      · rw [Walk.support_eq_cons, List.map_cons, List.head?_cons]
      · rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
          Walk.getLast_support]; rfl
  have hVL : VL G H (P.support.map Subtype.val) := by
    refine ⟨hP.support_nodup.map Subtype.val_injective,
      (List.isChain_map Subtype.val).mpr P.isChain_adj_support, ?_⟩
    intro z hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
    exact (memH z').mpr ⟨z'.2, reach_mem P hz'⟩
  have hKs : KSep G k := by
    intro S hS X hXS hXcl hXne y hyS hyX
    obtain ⟨x, hx⟩ := hXne
    have hconn := hG.2 S (by omega)
    obtain ⟨w⟩ := hconn.preconnected ⟨x, hXS x hx⟩ ⟨y, hyS⟩
    have key : ∀ (p q : ((S : Set V)ᶜ : Set V)) (w : (G.induce ((S : Set V)ᶜ)).Walk p q),
        p.1 ∈ X → q.1 ∈ X := by
      intro p q w
      induction w with
      | nil => exact id
      | @cons p0 p1 q h w ih =>
        intro hp
        exact ih (hXcl _ hp _ h (fun h' => p1.2 h'))
    exact hyX (key _ _ w hx)
  have hkn : Fintype.card V + k * (k - 1) ≤ (k + 1) * G.minDegree := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)).mp hd
    have h2 : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    rw [h2] at h1
    have h' : ((Fintype.card V + k * (k - 1) : ℕ) : ℝ) ≤ (((k + 1) * G.minDegree : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h'
  apply coreK_of_path_bills hD hComp hk (fun x => G.minDegree_le_degree x) hkn hKs hVL
    (by rw [List.length_map]; omega)
  intro j kj _ path cycles
  exact prices V G H j (hk.trans kj) hComp.conn path cycles

theorem catalogue_of_path_bills (prices : ShortPathBills) :
    type_of% @_root_.Arxiv.«2606.03696».bondy_conjecture := by
  apply remaining_iff.mp
  intro k hk V _ _ G _ _ _ conn deg a C cycle longest u v p path
  exact exact_large_of_bills prices hk conn deg C cycle longest u v p path

end OMA.BondyK
end

section
open SimpleGraph Finset OMA.CycleLinkage OMA.BondyBlock
namespace OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Price arbitrary marks in an unaugmented two-connected block with no cycle of order K.
At K equal to four, a four-vertex path already contradicts the circumference bound. -/
theorem block_mark_cost {K l : ℕ} (hk : 4 ≤ K) (marks : l ≤ K) (root : Fin l ↪ V)
    (conn : G.IsKConnected 2) (limit : ∀ v (q : G.Walk v v), q.IsCycle → q.length < K)
    (four : K=4 → ∃ (x y : V) (q : G.Walk x y), q.IsPath ∧ 4 ≤ q.support.length) :
    ∃ (tip : Fin l → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      (∑ i, G.degree (tip i)) ≤ l*(K-1) := by
  classical
  by_cases small : Fintype.card V ≤ K
  · refine ⟨root,fun _ => .nil,fun _ => Walk.IsPath.nil,?_,?_⟩
    · intro i j ne z hi hj; simp only [Walk.support_nil,List.mem_singleton] at hi hj
      exact ne (root.injective (hi.symm.trans hj))
    · have b (i : Fin l) : G.degree (root i) ≤ K-1 := by have := G.degree_lt_card_verts (root i); omega
      simpa using sum_le_sum (s := univ) (fun i _ => b i)
  by_cases fourK : K=4
  · obtain ⟨x,y,q,hq,long⟩ := four fourK
    exact (circumference_ge_four G conn q hq long (fun v p hp => by have := limit v p hp; omega)).elim
  rcases deletion_orders G (m := K-1) (by omega) (by omega) conn (fun v p hp => by have := limit v p hp; omega)
      with empty | ⟨A,a,size,ha,room,peel,ext⟩
  · exact bill_for_marks marks root (Or.inl ⟨(K-1)/2,by omega,empty⟩)
  · exact bill_for_marks marks root (Or.inr ⟨A,a,by omega,by omega,peel,ext⟩)

/-- All the marked vertices on an exact path have disjoint arms in the induced graph.
Translate their cost and their supports back to the ambient component. -/
theorem robust_path_bill {H : Finset V} {j : ℕ} (hj : 4 ≤ j) (rob : Robust G H)
    (hp : ∃ l, VL G H l ∧ j ≤ l.length)
    (limit : ∀ (v : V) (q : G.Walk v v), q.IsCycle → (∀ z ∈ q.support, z ∈ H) → q.length < j) :
    PathBill G H j := by
  classical
  obtain ⟨l,hl,jl⟩ := hp
  let P := l.take j
  have len : P.length=j := by simp [P,Nat.min_eq_left jl]
  have path : VL G H P := ⟨hl.1.take,hl.2.1.take _,fun z hz => hl.2.2 z (List.mem_of_mem_take hz)⟩
  let root : Fin j ↪ H := ⟨fun i => ⟨P[i.val]'(by have := i.isLt; omega),path.2.2 _ (List.getElem_mem _)⟩,by
    intro i j e; apply Fin.ext
    exact path.1.getElem_inj_iff.mp (congrArg Subtype.val e)⟩
  let inc := (Embedding.induce (G := G) (H:Set V)).toHom
  have cap (v : H) (q : (G.induce (H:Set V)).Walk v v) (hq : q.IsCycle) : q.length < j := by
    have room (z) (hz : z ∈ (q.map inc).support) : z ∈ H := by
      rw [Walk.support_map] at hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz; exact w.property
    have b := limit v.val (q.map inc) (hq.map (f := inc) (Embedding.induce (G := G) (H:Set V)).injective) room
    exact (Walk.length_map inc q).symm.le.trans_lt b
  have four (eq : j=4) : ∃ (x y : H) (q : (G.induce (H:Set V)).Walk x y), q.IsPath ∧ 4 ≤ q.support.length := by
    obtain ⟨x,t,hP⟩ := List.ne_nil_iff_exists_cons.mp (show P≠[] by intro e; simp [e] at len; omega)
    have c := path.2.1
    rw [hP] at c
    obtain ⟨y,w,ws,_⟩ := walk_of_chain t x c
    have same := ws.trans hP.symm
    have inner (z) (hz : z ∈ w.support) : z ∈ (H:Set V) := path.2.2 _ (same ▸ hz)
    let q := w.induce (H:Set V) inner
    have mapW : q.map inc=w := Walk.map_induce w inner
    have wp : w.IsPath := Walk.IsPath.mk' (same ▸ path.1)
    refine ⟨_,_,q,Walk.IsPath.of_map (f := inc) ((congrArg Walk.IsPath mapW).mpr wp),?_⟩
    have d := (Walk.length_map inc q).symm.trans (congrArg Walk.length mapW)
    have n : w.support.length=j := (congrArg List.length same).trans len
    calc
      4 ≤ w.support.length := n ▸ hj
      _ = q.support.length := w.length_support.trans ((congrArg (fun n : ℕ => n+1) d.symm).trans q.length_support.symm)
  obtain ⟨tip,arm,paths,apart,total⟩ := block_mark_cost hj (le_refl j) root rob.induced cap four
  let zero : Fin j := ⟨0,by omega⟩
  let select (i : ℕ) : Fin j := if h : i<j then ⟨i,h⟩ else zero
  let R (i : ℕ) := (arm (select i)).support.map Subtype.val
  let u (i : ℕ) := (tip (select i)).val
  have sel (i : Fin j) : select i.val=i := by simp [select,i.isLt]
  have armData (i : Fin j) : R i.val=(arm i).support.map Subtype.val :=
    congrArg (fun k : Fin j => (arm k).support.map Subtype.val) (sel i)
  have tipData (i : Fin j) : u i.val=(tip i).val := congrArg (fun k : Fin j => (tip k).val) (sel i)
  have rpath (i : Fin j) : VL G H (R i.val) := by
    rw [armData]
    refine ⟨(paths i).support_nodup.map Subtype.val_injective,(List.isChain_map _).mpr (arm i).isChain_adj_support,?_⟩
    intro z hz; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz; exact w.property
  have disj (i b : Fin j) (hne : i ≠ b) (z) (hz : z ∈ R i.val) (hz' : z ∈ R b.val) : False := by
    rw [armData i] at hz
    rw [armData b] at hz'
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨a',ha',e⟩ := List.mem_map.mp hz'
    exact apart i b hne a ha (Subtype.ext e ▸ ha')
  have memRoot (i : Fin j) : (root i).val ∈ R i.val := by
    rw [armData]; exact List.mem_map.mpr ⟨_,(arm i).start_mem_support,rfl⟩
  refine ⟨P,R,u,0,⟨path,?_,?_⟩,len,by omega,?_⟩
  · intro i hi
    let a : Fin j := ⟨i,by omega⟩
    refine ⟨rpath a,?_,?_,?_⟩
    · change (R a.val).head?=P[a.val]?
      rw [armData a,List.getElem?_eq_getElem (show a.val<P.length from hi)]
      rw [← (arm a).cons_tail_support]; rfl
    · change (R a.val).getLast?=some (u a.val)
      rw [armData a,tipData a,List.getLast?_map,List.getLast?_eq_some_getLast (arm a).support_ne_nil,Walk.getLast_support]
      rfl
    · intro z hz onP
      obtain ⟨idx,hidx,eq⟩ := List.getElem_of_mem onP
      let b : Fin j := ⟨idx,by omega⟩
      have eb : (root b).val=z := eq
      have same : a=b := by by_contra ne; exact disj a b ne z hz (eb ▸ memRoot b)
      exact (List.getElem?_eq_getElem hi).trans (congrArg some ((congrArg (fun t : Fin j => (root t).val) same).trans eb))
  · intro i hi b hb ne z hz hz'
    exact disj ⟨i,by omega⟩ ⟨b,by omega⟩ (fun e => ne (congrArg Fin.val e)) z hz hz'
  · have equal (a : Fin j) : (H.filter (G.Adj (u a.val))).card=(G.induce (H:Set V)).degree (tip a) := by
      rw [internal_degree,tipData a]
    have cost : (∑ i ∈ range j,(H.filter (G.Adj (u i))).card) ≤ j*(j-1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact (sum_congr rfl (fun a _ => equal a)).le.trans total
    have extra : (H.filter (G.Adj (u 0))).card < H.card := card_lt_card
      ((ssubset_iff_of_subset (filter_subset _ H)).mpr ⟨u 0,(tip (select 0)).property,
        fun mem => G.loopless.irrefl _ (mem_filter.mp mem).2⟩)
    omega

end OMA.BondyK
end

section
open SimpleGraph Finset OMA.BondyBlock
namespace OMA.BondyK

/-- The remaining path assertion requires a specific vertex whose removal disconnects
the component. The robust case and all long residual cycles have already been discharged. -/
def CutPathBills : Prop := ∀ (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (H : Finset V) (j : ℕ), 4 ≤ j →
  (∀ x ∈ H, ∀ y ∈ H, ∃ X, HP G H x y X) →
  (∃ d ∈ H, ∃ x ∈ H.erase d, ∃ y ∈ H.erase d, ¬Within G (H.erase d) x y) →
  (∃ l, VL G H l ∧ j ≤ l.length) →
  (∀ (v : V) (q : G.Walk v v), q.IsCycle → (∀ z ∈ q.support, z ∈ H) → q.length < j) →
  PathBill G H j

theorem catalogue_of_cut_path_bills (prices : CutPathBills) :
    type_of% @_root_.Arxiv.«2606.03696».bondy_conjecture := by
  apply catalogue_of_path_bills
  intro V _ _ G _ H j hj conn path cap
  by_cases robust : Robust G H
  · exact robust_path_bill hj robust path cap
  apply prices V G H j hj conn _ path cap
  have size : 3 ≤ H.card := by
    obtain ⟨l,hl,hj'⟩ := path
    have := hl.length_le
    omega
  have bad : ¬∀ (d x : V), x ∈ H.erase d → ∀ y ∈ H.erase d, Within G (H.erase d) x y :=
    fun h => robust ⟨size,h⟩
  push Not at bad
  obtain ⟨d,x,hx,y,hy,apart⟩ := bad
  refine ⟨d,?_,x,hx,y,hy,apart⟩
  by_contra out
  have eq := erase_eq_of_notMem out
  rw [eq] at hx hy apart
  obtain ⟨X,_,chain,inH,head,last⟩ := conn x hx y hy
  obtain ⟨t,xt⟩ := List.head?_eq_some_iff.mp head
  subst X
  obtain ⟨v,p,hp,endP⟩ := walk_of_chain t x chain
  have vy : v=y := Option.some.inj (endP.symm.trans last)
  subst v
  exact apart ⟨p,fun z hz => inH _ (hp ▸ hz)⟩

end OMA.BondyK
end

section
open SimpleGraph Finset
namespace OMA.CycleLinkage

variable {V : Type*} [Fintype V] [DecidableEq V]

private def apexGraph (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x,y with
    | none,none => False
    | some x,some y => G.Adj x y
    | _,_ => True
  symm := ⟨by intro x y; cases x <;> cases y <;> simp_all [G.adj_comm]⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

private theorem apex_connected (G : SimpleGraph V) (conn : G.Connected) (enough : 2 ≤ Fintype.card V) :
    (apexGraph G).IsKConnected 2 := by
  classical
  let X := apexGraph G
  refine ⟨by simp; omega,?_⟩
  intro S size
  have unique {x y : Option V} (hx : x ∈ S) (hy : y ∈ S) : x=y := by
    by_contra ne
    have bound := card_le_card (show ({x,y}:Finset (Option V)) ⊆ S by simp [insert_subset_iff,hx,hy])
    rw [card_pair ne] at bound; omega
  let T := ((↑S : Set (Option V))ᶜ : Set (Option V))
  by_cases gone : none ∈ S
  · have clear (x : V) : some x ∈ T := fun h => Option.some_ne_none x (unique h gone)
    let emb : G →g X.induce T := ⟨fun x => ⟨some x,clear x⟩,fun e => e⟩
    have onto (z : T) : ∃ v, emb v = z := by
      obtain ⟨o,ho⟩ := z
      cases o with
      | none => exact (ho gone).elim
      | some v => exact ⟨v,rfl⟩
    letI : Nonempty V := conn.nonempty
    letI : Nonempty T := ⟨emb (Classical.arbitrary V)⟩
    refine ⟨?_⟩
    intro x y
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    obtain ⟨p⟩ := conn.preconnected a b
    exact ⟨p.map emb⟩
  · let apex : T := ⟨none,gone⟩
    letI : Nonempty T := ⟨apex⟩
    refine ⟨?_⟩
    have toApex (v : T) : (X.induce T).Reachable v apex := by
      obtain ⟨o,ho⟩ := v
      cases o with
      | none => exact Reachable.refl _
      | some w => exact Adj.reachable (show (X.induce T).Adj ⟨some w,ho⟩ apex from trivial)
    intro x y
    exact (toApex x).trans (toApex y).symm

private theorem apex_cycle_cap (G : SimpleGraph V) (d : V) {p : ℕ}
    (longest : ∀ l : List V, l.Nodup → l.IsChain G.Adj → l.length ≤ p)
    (u : Option V) (q : (apexGraph G).Walk u u) (hq : q.IsCycle) : q.length ≤ p+1 := by
  have lower (L : List (Option V)) (nd : L.Nodup) (ch : L.IsChain (apexGraph G).Adj)
      (off : none ∉ L) : L.length ≤ p := by
    let proj (a : Option V) := a.getD d
    have restore (a) (ha : a ∈ L) : some (proj a) = a := by
      cases a with
      | none => exact (off ha).elim
      | some x => rfl
    have nd' := nd.map_on (f := proj) (fun a ha b hb eq => (restore a ha).symm.trans ((congrArg some eq).trans (restore b hb)))
    have chain : (L.map proj).IsChain G.Adj := by
      apply (List.isChain_map _).mpr
      apply ch.imp_of_mem_imp
      intro x y hx hy e
      change (apexGraph G).Adj (some (proj x)) (some (proj y))
      rw [restore x hx,restore y hy]; exact e
    simpa using longest _ nd' chain
  have length (z : Option V) (w : (apexGraph G).Walk z z) : w.support.tail.length=w.length := by
    rw [List.length_tail,Walk.length_support]; omega
  by_cases present : none ∈ q.support
  · let w := q.rotate none present
    have cyc : w.IsCycle := hq.rotate present
    have big := cyc.three_le_length
    have live : w.support.tail ≠ [] := by intro e; have len := length _ w; rw [e] at len; simp at len; omega
    have last : w.support.getLast?=some none := (List.getLast?_eq_some_getLast w.support_ne_nil).trans (by rw [Walk.getLast_support])
    have eq := w.cons_tail_support
    have last' := congrArg List.getLast? eq
    rw [List.getLast?_cons_of_ne_nil live,last] at last'
    obtain ⟨L,hL⟩ := List.getLast?_eq_some_iff.mp last'
    have nd := cyc.support_nodup
    rw [hL,List.nodup_append] at nd
    have ch := w.isChain_adj_support
    rw [← eq,hL] at ch
    have small := lower L nd.1 (List.isChain_cons.mp ch).2.left_of_append
      (fun h => nd.2.2 none h none (by simp) rfl)
    have l := length _ w
    rw [hL,List.length_append,List.length_singleton] at l
    have same : w.length=q.length := Walk.length_rotate ..
    omega
  · have small := lower q.support.tail hq.support_nodup q.isChain_adj_support.tail
      (fun h => present (List.mem_of_mem_tail h))
    rw [length] at small
    omega

/-- In a connected graph with all path orders at most p, any at most p marks
can be linked to distinct tips of total degree at most l times p minus one. -/
theorem path_order_mark_cost (G : SimpleGraph V) [DecidableRel G.Adj] {l p : ℕ}
    (hp : 3 ≤ p) (marks : l ≤ p) (root : Fin l ↪ V) (conn : G.Connected)
    (longest : ∀ L : List V, L.Nodup → L.IsChain G.Adj → L.length ≤ p) :
    ∃ (tip : Fin l → V) (arm : ∀ i, G.Walk (root i) (tip i)), (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      (∑ i, G.degree (tip i)) ≤ l*(p-1) := by
  classical
  by_cases small : Fintype.card V ≤ p
  · refine ⟨root,fun _ => .nil,fun _ => Walk.IsPath.nil,?_,?_⟩
    · intro i j ne z hi hj; simp only [Walk.support_nil,List.mem_singleton] at hi hj
      exact ne (root.injective (hi.symm.trans hj))
    · have b (i : Fin l) : G.degree (root i) ≤ p-1 := by have := G.degree_lt_card_verts (root i); omega
      simpa using sum_le_sum (s := univ) (fun i _ => b i)
  let X := apexGraph G
  let emb : V ↪ Option V := ⟨some,Option.some_injective V⟩
  let up (W : Finset V) : Finset (Option V) := insert none (W.map emb)
  have noA (W : Finset V) : none ∉ W.map emb := by simp [emb]
  have cu (W : Finset V) : (up W).card=W.card+1 := by simp [up,noA]
  have within (W) (v : V) : some v ∈ up W ↔ v ∈ W := by
    change emb v ∈ insert none (W.map emb) ↔ _
    rw [mem_insert,mem_map']; simp [emb]
  have bill (W) (v : V) : ((X.neighborFinset (some v)) ∩ up W).card =
      ((G.neighborFinset v) ∩ W).card+1 := by
    have equal : (X.neighborFinset (some v)) ∩ up W = up ((G.neighborFinset v) ∩ W) := by
      ext y
      cases y with
      | none =>
        simp only [mem_inter,mem_neighborFinset,up,mem_insert_self,and_true,iff_true]
        trivial
      | some w => simp only [mem_inter,mem_neighborFinset,within]; rfl
    rw [equal,cu]
  have center (W) : ((X.neighborFinset none) ∩ up W).card = W.card := by
    suffices (X.neighborFinset none) ∩ up W = W.map emb by rw [this,card_map]
    ext z
    cases z with
    | none => simp [noA]
    | some w =>
      change (emb w ∈ (X.neighborFinset none) ∩ up W) ↔ emb w ∈ W.map emb
      rw [mem_inter,mem_map',mem_neighborFinset]
      change True ∧ some w ∈ up W ↔ _
      simp [within]
  have simple (W) (v) (hv : v ∈ W) : ((G.neighborFinset v) ∩ W).card < W.card := by
    apply card_lt_card
    exact (ssubset_iff_of_subset inter_subset_right).mpr ⟨v,hv,fun h => G.notMem_neighborFinset_self v (mem_inter.mp h).1⟩
  have move (W) (non : W.Nonempty) (d : ℕ) (point : ∃ z ∈ up W, ((X.neighborFinset z) ∩ up W).card ≤ d) :
      ∃ v ∈ W, ((G.neighborFinset v) ∩ W).card ≤ d-1 := by
    obtain ⟨z,hz,bound⟩ := point
    cases z with
    | none =>
      obtain ⟨v,hv⟩ := non
      rw [center] at bound
      exact ⟨v,hv,by have := simple W v hv; omega⟩
    | some v =>
      rw [bill] at bound
      exact ⟨v,(within W v).mp hz,by omega⟩
  letI : Nonempty V := conn.nonempty
  have n : p+1 < Fintype.card (Option V) := by simp; omega
  obtain empty | ⟨A,a,ca,ha,lo,peel,ext⟩ := deletion_orders X (m := p+1)
    (by omega) n (apex_connected G conn (by omega)) (apex_cycle_cap G (Classical.arbitrary V) longest)
  · apply bill_for_marks marks root
    exact Or.inl ⟨(p+1)/2-1,by omega,fun W non => move W non _ (empty (up W) (by simp [up]))⟩
  · have centerIn : none ∈ A := by
      by_contra out
      have b := ext none out
      have full : (X.neighborFinset none) ∩ A = A := inter_eq_right.mpr (by
        intro z hz; rw [mem_neighborFinset]; cases z with
        | none => contradiction
        | some _ => trivial)
      rw [full] at b
      omega
    let B := univ.filter (fun v : V => some v ∈ A)
    have bMem (v) : v ∈ B ↔ some v ∈ A := by simp [B]
    have same : A = up B := by
      ext z
      cases z with
      | none => simp [centerIn,up]
      | some v => exact (bMem v).symm.trans (within B v).symm
    have size := congrArg Finset.card same
    rw [cu] at size
    apply bill_for_marks marks root
    right
    refine ⟨B,a-1,by omega,by omega,?_,?_⟩
    · intro W outside
      obtain ⟨v,hv,away⟩ := not_subset.mp outside
      apply move W ⟨v,hv⟩ a
      exact peel (up W) (fun sub => away ((bMem v).mpr (sub ((within W v).mpr hv))))
    · intro v hv
      have b := ext (some v) (fun h => hv ((bMem v).mpr h))
      rw [same,bill] at b
      omega


end OMA.CycleLinkage
end


section
open SimpleGraph Finset OMA.BondyBlock OMA.CycleLinkage
namespace OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev cutDeg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) := (S.filter (G.Adj x)).card

def CutConnected (G : SimpleGraph V) (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, Within G S x y

def CutCap (G : SimpleGraph V) (S : Finset V) (j : ℕ) :=
  ∀ v (q : G.Walk v v), q.IsCycle → (∀ z ∈ q.support, z ∈ S) → q.length < j

structure CutFamily (G : SimpleGraph V) (S M : Finset V) where
  tip : V → V
  region : V → Finset V
  room : ∀ x ∈ M, region x ⊆ S
  route : ∀ x ∈ M, Within G (region x) x (tip x)
  apart : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint (region x) (region y)

variable {S M : Finset V} {j : ℕ}

theorem CutFamily.start (a : CutFamily G S M) {x} (hx : x ∈ M) : x ∈ a.region x := by
  obtain ⟨w,h⟩ := a.route x hx
  exact h _ w.start_mem_support

theorem CutFamily.stop (a : CutFamily G S M) {x} (hx : x ∈ M) : a.tip x ∈ a.region x := by
  obtain ⟨w,h⟩ := a.route x hx
  exact h _ w.end_mem_support

theorem CutFamily.injTips (a : CutFamily G S M) {x y} (hx : x ∈ M) (hy : y ∈ M)
    (eq : a.tip x = a.tip y) : x=y := by
  by_contra ne
  exact disjoint_left.mp (a.apart x hx y hy ne) (a.stop hx) (eq ▸ a.stop hy)

theorem cutDeg_lt (hx : x ∈ S) : cutDeg G S x < S.card := card_lt_card
  ((ssubset_iff_of_subset (filter_subset _ S)).mpr ⟨x,hx,fun h => G.irrefl (mem_filter.mp h).2⟩)

theorem cut_cap_induced (cap : CutCap G S j) (v : S) (q : (G.induce (S:Set V)).Walk v v)
    (hq : q.IsCycle) : q.length < j := by
  let inc := (Embedding.induce (G := G) (S:Set V)).toHom
  have room (z) (hz : z ∈ (q.map inc).support) : z ∈ S := by
    rw [Walk.support_map] at hz
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    exact w.property
  have b := cap v.val (q.map inc) (hq.map (f := inc) (Embedding.induce (G := G) (S:Set V)).injective) room
  exact (Walk.length_map inc q).symm.le.trans_lt b

theorem cut_four_walk {P : List V} (path : VL G S P) (long : 4 ≤ P.length) :
    ∃ (x y : S) (q : (G.induce (S:Set V)).Walk x y), q.IsPath ∧ 4 ≤ q.support.length := by
  obtain ⟨x,t,rfl⟩ := List.ne_nil_iff_exists_cons.mp (show P≠[] by intro e; simp [e] at long)
  obtain ⟨y,w,ws,_⟩ := walk_of_chain t x path.2.1
  have inner (z) (hz : z ∈ w.support) : z ∈ (S:Set V) := path.2.2 _ (ws ▸ hz)
  let q := w.induce (S:Set V) inner
  let inc := (Embedding.induce (G := G) (S:Set V)).toHom
  have eq : q.map inc=w := Walk.map_induce w inner
  have wp : w.IsPath := Walk.IsPath.mk' (ws ▸ path.1)
  refine ⟨_,_,q,Walk.IsPath.of_map (f := inc) ((congrArg Walk.IsPath eq).mpr wp),?_⟩
  have d := (Walk.length_map inc q).symm.trans (congrArg Walk.length eq)
  rw [← ws,Walk.length_support] at long
  rw [Walk.length_support,d]
  exact long

theorem cut_price_family {K : ℕ} (sub : M ⊆ S)
    (price : ∀ root : Fin M.card ↪ S,
      ∃ (tip : Fin M.card → S) (arm : ∀ i, (G.induce (S:Set V)).Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧ (∀ i k, i ≠ k → ∀ z ∈ (arm i).support, z ∉ (arm k).support) ∧
      (∑ i, (G.induce (S:Set V)).degree (tip i)) ≤ K) :
    ∃ a : CutFamily G S M, (∑ x ∈ M, cutDeg G S (a.tip x)) ≤ K := by
  classical
  let e := M.equivFin
  let root : Fin M.card ↪ S := ⟨fun i => ⟨(e.symm i).val,sub (e.symm i).property⟩,
    fun i k h => e.symm.injective (Subtype.ext (congrArg (fun z : S => z.val) h))⟩
  obtain ⟨t,w,_,disj,total⟩ := price root
  let inc := (Embedding.induce (G := G) (S:Set V)).toHom
  let tip (x : V) := if hx : x∈M then (t (e ⟨x,hx⟩)).val else x
  let R (x : V) := if hx : x∈M then ((w (e ⟨x,hx⟩)).map inc).support.toFinset else ∅
  have memR {x z} (hx : x∈M) : z ∈ R x ↔ ∃ v ∈ (w (e ⟨x,hx⟩)).support, v.val=z := by
    simp only [R,dif_pos hx,List.mem_toFinset,Walk.support_map,List.mem_map]; rfl
  let a : CutFamily G S M := {
    tip := tip
    region := R
    room := by
      intro x hx z hz; obtain ⟨v,_,rfl⟩ := (memR hx).mp hz; exact v.property
    route := by
      intro x hx
      let i := e ⟨x,hx⟩
      have hr : (root i).val=x := congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
      have ht : tip x=(t i).val := dif_pos hx
      have route : Within G (R x) (root i).val (t i).val := ⟨(w i).map inc,fun z hz => by
        simp only [R,dif_pos hx,List.mem_toFinset]
        exact hz⟩
      rwa [hr,← ht] at route
    apart := by
      intro x hx y hy ne
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨u,hu,rfl⟩ := (memR hx).mp hz
      obtain ⟨v,hv,eq⟩ := (memR hy).mp hz'
      exact disj _ _ (fun h => ne (congrArg Subtype.val (e.injective h))) u hu (Subtype.ext eq ▸ hv) }
  refine ⟨a,?_⟩
  rw [← sum_attach]
  have eq (x : M) : cutDeg G S (a.tip x)=(G.induce (S:Set V)).degree (t (e x)) := by
    rw [internal_degree]; simp only [a,tip,dif_pos x.property,cutDeg]
  exact (sum_congr rfl (fun x _ => eq x)).le.trans ((Equiv.sum_comp e _).le.trans total)

def CutWitness (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (j : ℕ) : Prop :=
  ∃ (P : List V) (a : CutFamily G S P.toFinset) (x : V), VL G S P ∧ P.length=j ∧ x∈P ∧
    (∑ y ∈ P.toFinset, cutDeg G S (a.tip y)) + max (cutDeg G S (a.tip x)) (j-1) < S.card+j*(j-1)

theorem cut_witness_of_sum {P : List V} (path : VL G S P) (len : P.length=j) (pos : 0<j)
    (a : CutFamily G S P.toFinset) (price : (∑ y ∈ P.toFinset, cutDeg G S (a.tip y)) ≤ j*(j-1)) :
    CutWitness G S j := by
  obtain ⟨x,t,h⟩ := List.ne_nil_iff_exists_cons.mp (show P≠[] by intro e; simp [e] at len; omega)
  have hx : x∈P := by simp [h]
  have hm := List.mem_toFinset.mpr hx
  have b := cutDeg_lt (G := G) (a.room x hm (a.stop hm))
  have n := path.length_le
  exact ⟨P,a,x,path,len,hx,by omega⟩

theorem cut_robust_case {P : List V} (path : VL G S P) (len : P.length=j) (hj : 4≤j)
    (rob : Robust G S) (cap : CutCap G S j) : CutWitness G S j := by
  have n := List.toFinset_card_of_nodup path.1
  obtain ⟨a,price⟩ := cut_price_family (G := G) (M := P.toFinset)
    (fun _ h => path.2.2 _ (List.mem_toFinset.mp h))
    (fun root => block_mark_cost hj (by omega) root rob.induced (cut_cap_induced cap)
      (fun _ => cut_four_walk path (by omega)))
  apply cut_witness_of_sum path len (by omega) a
  simpa only [n,len] using price

end OMA.BondyK
end



section
open SimpleGraph Finset OMA.BondyBlock OMA.CycleLinkage
namespace OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {S A B : Finset V} {d : V}

structure CutSides (G : SimpleGraph V) (S A B : Finset V) (d : V) : Prop where
  cover : A ∪ B = S
  meet : A ∩ B = {d}
  smaller : A.card < S.card ∧ B.card < S.card
  connected : CutConnected G A ∧ CutConnected G B
  separate : ∀ x ∈ A, x ≠ d → ∀ y ∈ B, y ≠ d → ¬ G.Adj x y

theorem CutSides.swap (s : CutSides G S A B d) : CutSides G S B A d :=
  ⟨(union_comm ..).trans s.cover,(inter_comm ..).trans s.meet,s.smaller.symm,s.connected.symm,
    fun x hx hxd y hy hyd e => s.separate y hy hyd x hx hxd e.symm⟩

theorem CutSides.sub (s : CutSides G S A B d) : A ⊆ S := s.cover ▸ subset_union_left

theorem CutSides.common (s : CutSides G S A B d) {z} (ha : z∈A) (hb : z∈B) : z=d := by
  have h := mem_inter.mpr ⟨ha,hb⟩
  rwa [s.meet,mem_singleton] at h

theorem CutSides.boundary (s : CutSides G S A B d) : d∈A ∧ d∈B := by
  apply mem_inter.mp
  simp [s.meet]

theorem CutSides.deg (s : CutSides G S A B d) {x} (hx : x ∈ A) (ne : x≠d) :
    cutDeg G S x=cutDeg G A x := by
  apply congrArg Finset.card
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨hy,e⟩
    rw [← s.cover,mem_union] at hy
    rcases hy with ha | hb
    · exact ⟨ha,e⟩
    · by_cases eq : y=d
      · exact ⟨eq ▸ s.boundary.1,e⟩
      · exact (s.separate x hx ne y hb eq e).elim
  · exact fun h => ⟨s.sub h.1,h.2⟩

theorem CutSides.at_boundary (s : CutSides G S A B d) :
    cutDeg G S d = cutDeg G A d + cutDeg G B d := by
  unfold cutDeg
  rw [← s.cover,filter_union,card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨ha,e⟩ := mem_filter.mp hx
  exact G.ne_of_adj e (s.common ha (mem_filter.mp hy).1).symm

theorem cut_connected_part (conn : CutConnected G S) (hd : d∈S) (C : V → Prop) [DecidablePred C]
    (stable : ∀ {u v}, Within G (S.erase d) u v → C v → C u) :
    CutConnected G (insert d (S.filter C)) := by
  let T := insert d (S.filter C)
  have route (y : V) (hy : y∈T) : Within G T d y := by
    rcases mem_insert.mp hy with rfl | hy
    · exact Within.refl (mem_insert_self ..)
    obtain ⟨hy,hC⟩ := mem_filter.mp hy
    by_cases eq : y=d
    · subst y; exact Within.refl (mem_insert_self ..)
    obtain ⟨p,path,inside⟩ := (conn d hd y hy).path
    have nd := path.support_nodup
    rw [← p.cons_tail_support,List.nodup_cons] at nd
    have yt : y∈p.support.tail := by
      have h := p.end_mem_support
      rw [← p.cons_tail_support,List.mem_cons] at h
      exact h.resolve_left eq
    refine ⟨p,?_⟩
    intro z hz
    rw [← p.cons_tail_support,List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact mem_insert_self .. 
    · have w := within_chain p.isChain_adj_support.tail (W := S.erase d) (fun a ha =>
        mem_erase.mpr ⟨fun he => nd.1 (he ▸ ha),inside a (List.mem_of_mem_tail ha)⟩) hz yt
      exact mem_insert_of_mem (mem_filter.mpr ⟨inside z (List.mem_of_mem_tail hz),stable w hC⟩)
  exact fun x hx y hy => (route x hx).symm.trans (route y hy)

theorem cut_find_sides (conn : CutConnected G S) (hd : d∈S) {x y}
    (hx : x∈S.erase d) (hy : y∈S.erase d) (apart : ¬ Within G (S.erase d) x y) :
    ∃ A B, CutSides G S A B d := by
  classical
  let C := fun z => Within G (S.erase d) x z
  let A := insert d (S.filter C)
  let B := insert d (S.filter (fun z => ¬ C z))
  have aM (z) : z∈A ↔ z=d ∨ z∈S ∧ C z := by simp only [A,mem_insert,mem_filter]
  have bM (z) : z∈B ↔ z=d ∨ z∈S ∧ ¬ C z := by simp only [B,mem_insert,mem_filter]
  have aS : A ⊆ S := by intro z hz; rcases (aM z).mp hz with rfl | h <;> first | exact hd | exact h.1
  have bS : B ⊆ S := by intro z hz; rcases (bM z).mp hz with rfl | h <;> first | exact hd | exact h.1
  have xc : C x := Within.refl hx
  have yout : y∉A := fun h => ((aM y).mp h).elim (mem_erase.mp hy).1 (fun h => apart h.2)
  have xout : x∉B := fun h => ((bM x).mp h).elim (mem_erase.mp hx).1 (fun h => h.2 xc)
  refine ⟨A,B,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · ext z
    rw [mem_union,aM,bM]
    by_cases eq : z=d
    · subst z; simp [hd]
    · tauto
  · ext z; rw [mem_inter,aM,bM,mem_singleton]; tauto
  · exact card_lt_card ((ssubset_iff_of_subset aS).mpr ⟨y,(mem_erase.mp hy).2,yout⟩)
  · exact card_lt_card ((ssubset_iff_of_subset bS).mpr ⟨x,(mem_erase.mp hx).2,xout⟩)
  · exact cut_connected_part conn hd C (fun w h => h.trans w.symm)
  · exact cut_connected_part conn hd (fun z => ¬ C z) (fun w h hu => h (hu.trans w))
  · intro u hu ne v hv ne' e
    obtain ⟨hu,yes⟩ := ((aM u).mp hu).resolve_left ne
    obtain ⟨hv,no⟩ := ((bM v).mp hv).resolve_left ne'
    exact no (yes.trans (Within.edge (mem_erase.mpr ⟨ne,hu⟩) (mem_erase.mpr ⟨ne',hv⟩) e))

theorem cut_induced_connected (conn : CutConnected G S) (non : S.Nonempty) :
    (G.induce (S:Set V)).Connected := by
  obtain ⟨d,hd⟩ := non
  refine { nonempty := ⟨⟨d,hd⟩⟩, preconnected := ?_ }
  intro x y
  obtain ⟨w,inside⟩ := conn x x.property y y.property
  exact ⟨w.induce (S:Set V) inside⟩

theorem cut_short_price {p : ℕ} {M : Finset V} (hp : 3≤p) (conn : CutConnected G S) (non : S.Nonempty)
    (short : ∀ L, VL G S L → L.length ≤ p) (sub : M ⊆ S) (size : M.card ≤ p) :
    ∃ a : CutFamily G S M, (∑ x ∈ M, cutDeg G S (a.tip x)) ≤ M.card*(p-1) := by
  apply cut_price_family sub
  intro root
  apply path_order_mark_cost _ hp size root (cut_induced_connected conn non)
  intro L nd ch
  have vl : VL G S (L.map Subtype.val) := ⟨nd.map Subtype.val_injective,(List.isChain_map _).mpr ch,by
    intro z hz; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz; exact w.property⟩
  simpa using short _ vl

end OMA.BondyK
end



section
open SimpleGraph Finset OMA.BondyBlock OMA.CycleLinkage
namespace OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {S A B M : Finset V} {d : V}

theorem cut_merge_oriented (s : CutSides G S A B d) (sub : M ⊆ S) (hd : d∈M)
    (a : CutFamily G A (M∩A)) (b : CutFamily G B (M∩B))
    (prefer : a.tip d=d → b.tip d=d) :
    ∃ c : CutFamily G S M, (∑ x ∈ M,cutDeg G S (c.tip x)) ≤
      (∑ x ∈ M∩A,cutDeg G A (a.tip x)) + ∑ x ∈ M∩B,cutDeg G B (b.tip x) := by
  classical
  have da := mem_inter.mpr ⟨hd,s.boundary.1⟩
  have db := mem_inter.mpr ⟨hd,s.boundary.2⟩
  have other {x} (hm : x∈M) (no : x∉A) : x∈M∩B := by
    have h := sub hm
    rw [← s.cover,mem_union] at h
    exact mem_inter.mpr ⟨hm,h.resolve_left no⟩
  have cross {x y} (hx : x∈M∩A) (hy : y∈M∩B) (ne : y≠d) : Disjoint (a.region x) (b.region y) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have eq := s.common (a.room x hx hz) (b.room y hy hz')
    exact Finset.disjoint_left.mp (b.apart y hy d db ne) (eq ▸ hz') (b.start db)
  let c : CutFamily G S M := {
    tip := fun x => if x∈A then a.tip x else b.tip x
    region := fun x => if x∈A then a.region x else b.region x
    room := by
      intro x hx; split_ifs with h
      · exact (a.room x (mem_inter.mpr ⟨hx,h⟩)).trans s.sub
      · exact (b.room x (other hx h)).trans s.swap.sub
    route := by
      intro x hx; split_ifs with h
      · exact a.route x (mem_inter.mpr ⟨hx,h⟩)
      · exact b.route x (other hx h)
    apart := by
      intro x hx y hy ne
      by_cases xa : x∈A <;> by_cases ya : y∈A <;> simp only [if_pos,if_neg,xa,ya,ite_true,ite_false]
      · exact a.apart x (mem_inter.mpr ⟨hx,xa⟩) y (mem_inter.mpr ⟨hy,ya⟩) ne
      · exact cross (mem_inter.mpr ⟨hx,xa⟩) (other hy ya) (fun e => ya (e ▸ s.boundary.1))
      · exact (cross (mem_inter.mpr ⟨hy,ya⟩) (other hx xa) (fun e => xa (e ▸ s.boundary.1))).symm
      · exact b.apart x (other hx xa) y (other hy ya) ne }
  refine ⟨c,?_⟩
  have part : M=(M∩A) ∪ (M∩B).erase d := by
    ext x
    constructor
    · intro hx; by_cases h : x∈A
      · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun e => h (e ▸ s.boundary.1),other hx h⟩)
    · intro h; rcases mem_union.mp h with h | h
      · exact (mem_inter.mp h).1
      · exact (mem_inter.mp (mem_of_mem_erase h)).1
  have sep : Disjoint (M∩A) ((M∩B).erase d) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_erase.mp hy).1 (s.common (mem_inter.mp hx).2 (mem_inter.mp (mem_of_mem_erase hy)).2)
  have left (x) (hx : x∈M∩A) : cutDeg G S (c.tip x) ≤
      cutDeg G A (a.tip x) + if x=d then cutDeg G B (b.tip d) else 0 := by
    change cutDeg G S (if x∈A then a.tip x else b.tip x) ≤ _
    rw [if_pos (mem_inter.mp hx).2]
    by_cases atD : a.tip x=d
    · have eq : x=d := by
        by_contra ne
        exact Finset.disjoint_left.mp (a.apart x hx d da ne) (atD ▸ a.stop hx) (a.start da)
      subst x
      rw [atD,prefer atD,s.at_boundary,if_pos rfl]
    · rw [s.deg (a.room x hx (a.stop hx)) atD]
      omega
  have right (x) (hx : x∈(M∩B).erase d) : cutDeg G S (c.tip x)=cutDeg G B (b.tip x) := by
    obtain ⟨ne,hm⟩ := mem_erase.mp hx
    have no : x∉A := fun h => ne (s.common h (mem_inter.mp hm).2)
    change cutDeg G S (if x∈A then a.tip x else b.tip x)=_
    rw [if_neg no]
    apply s.swap.deg (b.room x hm (b.stop hm))
    intro eq
    exact Finset.disjoint_left.mp (b.apart x hm d db ne) (eq ▸ b.stop hm) (b.start db)
  have le := sum_le_sum left
  rw [sum_add_distrib] at le
  simp only [sum_ite_eq',if_pos da] at le
  have split := sum_erase_add (M∩B) (fun x => cutDeg G B (b.tip x)) db
  conv_lhs => arg 1; rw [part]
  rw [sum_union sep,sum_congr rfl right]
  omega

theorem cut_merge (s : CutSides G S A B d) (sub : M ⊆ S) (hd : d∈M)
    (a : CutFamily G A (M∩A)) (b : CutFamily G B (M∩B)) :
    ∃ c : CutFamily G S M, (∑ x ∈ M,cutDeg G S (c.tip x)) ≤
      (∑ x ∈ M∩A,cutDeg G A (a.tip x)) + ∑ x ∈ M∩B,cutDeg G B (b.tip x) := by
  by_cases orient : a.tip d=d → b.tip d=d
  · exact cut_merge_oriented s sub hd a b orient
  · have rev : b.tip d=d → a.tip d=d := by tauto
    simpa only [Nat.add_comm] using cut_merge_oriented s.swap sub hd b a rev

theorem cut_chain_side (s : CutSides G S A B d) {P : List V} (chain : P.IsChain G.Adj)
    (room : ∀ z∈P, z∈S) (avoid : d∉P) :
    (∀ z∈P,z∈A) ∨ (∀ z∈P,z∈B) := by
  induction P with
  | nil => exact Or.inl (by simp)
  | cons x t ih =>
    have sx := room x (by simp)
    rw [← s.cover,mem_union] at sx
    have xd : x≠d := fun e => avoid (by simp [e])
    cases t with
    | nil => simpa using sx
    | cons y t =>
      have adj := (List.isChain_cons_cons.mp chain).1
      have yd : y≠d := fun e => avoid (by simp [e])
      rcases ih (List.isChain_cons.mp chain).2 (fun z hz => room z (List.mem_cons_of_mem _ hz))
        (fun h => avoid (List.mem_cons_of_mem _ h)) with ha | hb
      · left
        have xa : x∈A := sx.resolve_right (fun xb => s.separate y (ha y (by simp)) yd x xb xd adj.symm)
        simpa only [List.forall_mem_cons] using And.intro xa ha
      · right
        have xb : x∈B := sx.resolve_left (fun xa => s.separate x xa xd y (hb y (by simp)) yd adj)
        simpa only [List.forall_mem_cons] using And.intro xb hb

theorem cut_both_short {P : List V} {j : ℕ} (s : CutSides G S A B d) (path : VL G S P) (len : P.length=j)
    (hj : 4≤j) (shortA : ∀ L, VL G A L → L.length ≤ j-1)
    (shortB : ∀ L, VL G B L → L.length ≤ j-1) : CutWitness G S j := by
  classical
  let M := P.toFinset
  have size : M.card=j := (List.toFinset_card_of_nodup path.1).trans len
  have sub : M ⊆ S := fun _ h => path.2.2 _ (List.mem_toFinset.mp h)
  have missing {T : Finset V} (sh : ∀ L, VL G T L → L.length ≤ j-1) : ¬ M ⊆ T := by
    intro h
    have := sh P ⟨path.1,path.2.1,fun _ hz => h (List.mem_toFinset.mpr hz)⟩
    omega
  have count {T : Finset V} (h : ¬ M ⊆ T) : (M∩T).card ≤ j-1 := by
    obtain ⟨x,hx,no⟩ := not_subset.mp h
    have := card_lt_card ((ssubset_iff_of_subset (inter_subset_left : M∩T ⊆ M)).mpr
      ⟨x,hx,fun hm => no (mem_inter.mp hm).2⟩)
    omega
  have dm : d∈M := by
    by_contra no
    rcases cut_chain_side s path.2.1 path.2.2 (fun h => no (List.mem_toFinset.mpr h)) with h | h
    · exact missing shortA (fun _ hz => h _ (List.mem_toFinset.mp hz))
    · exact missing shortB (fun _ hz => h _ (List.mem_toFinset.mp hz))
  obtain ⟨a,ha⟩ := cut_short_price (by omega : 3≤j-1) s.connected.1 ⟨d,s.boundary.1⟩
    shortA inter_subset_right (count (missing shortA))
  obtain ⟨b,hb⟩ := cut_short_price (by omega : 3≤j-1) s.connected.2 ⟨d,s.boundary.2⟩
    shortB inter_subset_right (count (missing shortB))
  obtain ⟨c,hc⟩ := cut_merge s sub dm a b
  have card := card_union_add_card_inter (M∩A) (M∩B)
  rw [← inter_union_distrib_left,s.cover,inter_eq_left.mpr sub] at card
  have meet : (M∩A)∩(M∩B)={d} := by
    ext z
    simp only [mem_inter,mem_singleton]
    constructor
    · rintro ⟨⟨_,hz⟩,_,hz'⟩; exact s.common hz hz'
    · rintro rfl; exact ⟨⟨dm,s.boundary.1⟩,dm,s.boundary.2⟩
  rw [meet,card_singleton,size] at card
  apply cut_witness_of_sum path len (by omega) c
  calc
    _ ≤ _ := hc
    _ ≤ _ := Nat.add_le_add ha hb
    _ = (j+1)*(j-2) := by rw [← Nat.add_mul,← card]; congr 1
    _ ≤ j*(j-1) := by
      have h1 : j-1=(j-2)+1 := by omega
      rw [h1,Nat.mul_add,Nat.add_mul]; simp

end OMA.BondyK
end



section
open SimpleGraph Finset OMA.BondyBlock OMA.CycleLinkage
namespace OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {S A B M : Finset V} {d : V} {j : ℕ}

theorem cut_closed_list {x : V} {t : List V} (path : VL G S (x::t)) (cap : CutCap G S j)
    (long : 3≤(x::t).length) {y : V} (last : (x::t).getLast?=some y) (edge : G.Adj y x) :
    (x::t).length<j := by
  obtain ⟨v,p,hp,hl⟩ := walk_of_chain t x path.2.1
  obtain rfl := Option.some.inj (hl.symm.trans last)
  have wp : p.IsPath := Walk.IsPath.mk' (hp ▸ path.1)
  have len : p.length+1=(x::t).length := p.length_support.symm.trans (congrArg List.length hp)
  have cyc : (p.cons edge).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨wp,fun he => ?_⟩
    rw [Sym2.eq_swap] at he
    have h := start_edge p wp he
    have hy := p.getVert_length
    have := wp.getVert_injOn (show 1 ∈ {i | i ≤ p.length} by simp; omega)
      (show p.length ∈ {i | i ≤ p.length} by simp) (by rw [hy,← h])
    omega
  have inP {z} (hz : z∈p.support) := path.2.2 z (hp ▸ hz)
  have h := cap v _ cyc (fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact inP p.end_mem_support
    · exact inP hz)
  exact len ▸ h

theorem cut_low_vertex (non : M.Nonempty) (sub : M ⊆ S) (cap : CutCap G S j) (hj : 4≤j) :
    ∃ v∈M, cutDeg G M v ≤ j-2 := by
  obtain ⟨x,hx⟩ := non
  obtain ⟨v,Q,path,all⟩ := exists_headmax (G := G) hx
  have contained : M.filter (G.Adj v) ⊆ (Q.take (j-2)).toFinset := by
    intro z hz
    obtain ⟨hz,edge⟩ := mem_filter.mp hz
    have on := (List.mem_cons.mp (all z hz edge)).resolve_left (G.ne_of_adj edge).symm
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem on
    have small : k<j-2 := by
      by_contra! big
      let L := v :: Q.take (k+1)
      have pref : L=(v::Q).take (k+2) := rfl
      have vl : VL G S L := by
        rw [pref]; exact ⟨path.1.take,path.2.1.take _,fun z hm => sub (path.2.2 z (List.mem_of_mem_take hm))⟩
      have nk : L.length=k+2 := by simp [L,Nat.min_eq_left (show k+1≤Q.length by omega)]
      have last : L.getLast?=some Q[k] := getLast_take_succ (a := v) (List.getElem?_eq_getElem hk)
      have bound := cut_closed_list vl cap (by change 3≤L.length; omega) last edge.symm
      change L.length<j at bound
      omega
    apply List.mem_toFinset.mpr
    have hlen : k < (Q.take (j-2)).length := by simp; omega
    simpa using List.getElem_mem hlen
  exact ⟨v,path.2.2 _ (by simp), (card_le_card contained).trans
    ((List.toFinset_card_le _).trans (by simp))⟩

theorem CutSides.low (s : CutSides G S A B d) (cap : CutCap G S j) (hj : 4≤j) :
    ∃ v∈B, cutDeg G S v ≤ j-1 := by
  have non : (B.erase d).Nonempty := by
    obtain ⟨v,hs,ha⟩ := exists_mem_notMem_of_card_lt_card s.smaller.1
    rw [← s.cover,mem_union] at hs
    exact ⟨v,mem_erase.mpr ⟨fun e => ha (e ▸ s.boundary.1),hs.resolve_left ha⟩⟩
  obtain ⟨v,hv,b⟩ := cut_low_vertex non ((erase_subset ..).trans s.swap.sub) cap hj
  have vb := mem_of_mem_erase hv
  refine ⟨v,vb,?_⟩
  rw [s.swap.deg vb (mem_erase.mp hv).1]
  have bound : cutDeg G B v ≤ cutDeg G (B.erase d) v + 1 := by
    have sub : B.filter (G.Adj v) ⊆ insert d ((B.erase d).filter (G.Adj v)) := by
      intro y hy
      by_cases e : y=d
      · exact mem_insert.mpr (Or.inl e)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,(mem_filter.mp hy).1⟩,(mem_filter.mp hy).2⟩)
    exact (card_le_card sub).trans (card_insert_le ..)
  omega

theorem cut_restore_sum (s : CutSides G S A B d) (a : CutFamily G A M) :
    (∑ x ∈ M,cutDeg G S (a.tip x)) ≤ (∑ x ∈ M,cutDeg G A (a.tip x)) + (S.card-A.card) := by
  classical
  have deg (x) (hx : x∈M) (ne : a.tip x≠d) := s.deg (a.room x hx (a.stop hx)) ne
  by_cases hit : ∃ t∈M, a.tip t=d
  · obtain ⟨t,ht,e⟩ := hit
    have pair := card_union_add_card_inter A B
    rw [s.cover,s.meet,card_singleton] at pair
    have bd := cutDeg_lt (G := G) s.boundary.2
    rw [← sum_erase_add M _ ht,← sum_erase_add M (fun x => cutDeg G A (a.tip x)) ht]
    have same (i) (hi : i∈M.erase t) := deg i (mem_of_mem_erase hi)
      (fun h => (mem_erase.mp hi).1 (a.injTips (mem_of_mem_erase hi) ht (h.trans e.symm)))
    rw [sum_congr rfl same,e,s.at_boundary]
    omega
  · have same (x) (hx : x∈M) := deg x hx (fun e => hit ⟨x,hx,e⟩)
    rw [sum_congr rfl same]; omega

theorem cut_lift (s : CutSides G S A B d) (cap : CutCap G S j) (hj : 4≤j)
    (witness : CutWitness G A j) : CutWitness G S j := by
  classical
  obtain ⟨P,a,t,path,len,ht,price⟩ := witness
  let M := P.toFinset
  have tm : t∈M := List.mem_toFinset.mpr ht
  have vl : VL G S P := ⟨path.1,path.2.1,fun z hz => s.sub (path.2.2 z hz)⟩
  have total := cut_restore_sum s a
  have n := card_le_card s.sub
  let lifted : CutFamily G S M := { a with room := fun x hx => (a.room x hx).trans s.sub }
  by_cases ok : cutDeg G S (a.tip t) ≤ max (cutDeg G A (a.tip t)) (j-1)
  · refine ⟨P,lifted,t,vl,len,ht,?_⟩
    change (∑ x ∈ P.toFinset,cutDeg G S (a.tip x)) + _ < _
    change _ + max (cutDeg G S (a.tip t)) (j-1) < _
    omega
  have atD : a.tip t=d := by
    by_contra ne
    exact ok ((s.deg (a.room t tm (a.stop tm)) ne).le.trans (le_max_left ..))
  obtain ⟨v,hv,cheap⟩ := s.low cap hj
  let R (x : V) := if x=t then a.region x ∪ B else a.region x
  let tip (x : V) := if x=t then v else a.tip x
  have clear {x} (hx : x∈M) (ne : x≠t) : Disjoint (a.region x) B := by
    apply Finset.disjoint_left.mpr
    intro z hz hb
    have eq := s.common (a.room x hx hz) hb
    exact Finset.disjoint_left.mp (a.apart x hx t tm ne) (eq ▸ hz) (atD ▸ a.stop tm)
  let c : CutFamily G S M := {
    region := R
    tip := tip
    room := by
      intro x hx; simp only [R]; split_ifs
      · exact union_subset ((a.room x hx).trans s.sub) s.swap.sub
      · exact (a.room x hx).trans s.sub
    route := by
      intro x hx; by_cases e : x=t
      · subst x; simp only [R,tip,if_true]
        have w := (a.route t hx).mono (subset_union_left (s₂ := B))
        rw [atD] at w
        exact w.trans ((s.connected.2 d s.boundary.2 v hv).mono subset_union_right)
      · simp only [R,tip,if_neg e]; exact a.route x hx
    apart := by
      intro x hx y hy ne
      by_cases e : x=t
      · subst x; simp only [R,if_pos rfl,if_neg ne.symm,disjoint_union_left]
        exact ⟨a.apart t hx y hy ne,(clear hy ne.symm).symm⟩
      by_cases f : y=t
      · subst y; simp only [R,if_pos rfl,if_neg e,disjoint_union_right]
        exact ⟨a.apart x hx t hy ne,clear hx ne⟩
      simp only [R,if_neg e,if_neg f]; exact a.apart x hx y hy ne }
  have le : (∑ x∈M,cutDeg G S (tip x)) ≤ ∑ x∈M,cutDeg G S (a.tip x) := by
    apply sum_le_sum
    intro x _; by_cases e : x=t
    · subst x; simp only [tip,if_true]; omega
    · simp [tip,e]
  refine ⟨P,c,t,vl,len,ht,?_⟩
  change (∑ x∈M,cutDeg G S (tip x)) + max (cutDeg G S (tip t)) (j-1) < _
  simp only [tip,if_pos rfl] at le ⊢
  dsimp [M] at le ⊢
  omega

end OMA.BondyK
end



section
open SimpleGraph Finset OMA.BondyBlock OMA.CycleLinkage
namespace OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem cut_witness_exists {S : Finset V} {j : ℕ} (hj : 4≤j) (conn : CutConnected G S)
    (long : ∃ L, VL G S L ∧ j≤L.length) (cap : CutCap G S j) : CutWitness G S j := by
  classical
  induction n : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    obtain ⟨L,hL,large⟩ := long
    let P := L.take j
    have len : P.length=j := by simp [P,Nat.min_eq_left large]
    have path : VL G S P := ⟨hL.1.take,hL.2.1.take _,fun z hz => hL.2.2 z (List.mem_of_mem_take hz)⟩
    by_cases rob : Robust G S
    · exact cut_robust_case path len hj rob cap
    have size := path.length_le
    have bad : ¬ ∀ (d x : V), x∈S.erase d → ∀ y∈S.erase d, Within G (S.erase d) x y :=
      fun h => rob ⟨by omega,h⟩
    push Not at bad
    obtain ⟨d,x,hx,y,hy,bad⟩ := bad
    have hd : d∈S := by
      by_contra out
      rw [erase_eq_of_notMem out] at hx hy bad
      exact bad (conn x hx y hy)
    obtain ⟨A,B,s⟩ := cut_find_sides conn hd hx hy bad
    have localCap {T : Finset V} (sub : T ⊆ S) : CutCap G T j :=
      fun v q h inside => cap v q h (fun z hz => sub (inside z hz))
    by_cases ha : ∃ Q, VL G A Q ∧ j≤Q.length
    · exact cut_lift s cap hj (ih A.card (by have := s.smaller.1; omega) s.connected.1 ha (localCap s.sub) rfl)
    by_cases hb : ∃ Q, VL G B Q ∧ j≤Q.length
    · exact cut_lift s.swap cap hj (ih B.card (by have := s.smaller.2; omega) s.connected.2 hb (localCap s.swap.sub) rfl)
    apply cut_both_short s path len hj
    · intro Q hQ; by_contra! h; exact ha ⟨Q,hQ,by omega⟩
    · intro Q hQ; by_contra! h; exact hb ⟨Q,hQ,by omega⟩

theorem cut_witness_bill {S : Finset V} {j : ℕ} (price : CutWitness G S j) : PathBill G S j := by
  classical
  obtain ⟨P,a,t,hP,len,ht,total⟩ := price
  let f (i : ℕ) := P.getD i t
  have root {i : ℕ} (hi : i < P.length) : f i ∈ P.toFinset := List.mem_toFinset.mpr (getD_mem hi)
  choose w paths room using fun (x : P.toFinset) => (a.route x x.property).path
  let R (i : ℕ) := if h : i<P.length then (w ⟨f i,root h⟩).support else []
  let u (i : ℕ) := a.tip (f i)
  have link : Link G S P R u := by
    refine ⟨hP,?_,?_⟩
    · intro i hi
      let x : P.toFinset := ⟨f i,root hi⟩
      have eq : R i=(w x).support := dif_pos hi
      rw [eq]
      refine ⟨⟨(paths x).support_nodup,(w x).isChain_adj_support,
          fun z hz => a.room x x.property (room x z hz)⟩,?_,?_,?_⟩
      · rw [← (w x).cons_tail_support,getElem?_getD (d := t) hi]; rfl
      · exact (List.getLast?_eq_some_getLast (w x).support_ne_nil).trans (by rw [Walk.getLast_support])
      · intro z hz onP
        have hm := List.mem_toFinset.mpr onP
        have same : f i=z := by
          by_contra ne
          exact Finset.disjoint_left.mp (a.apart _ x.property z hm ne) (room x z hz) (a.start hm)
        exact (getElem?_getD (d := t) hi).trans (congrArg some same)
    · intro i hi k hk ne z hz hz'
      simp only [R,dif_pos hi,dif_pos hk] at hz hz'
      exact Finset.disjoint_left.mp (a.apart _ (root hi) _ (root hk) (fun h => ne (getD_inj hP.1 hi hk h)))
        (room ⟨f i,root hi⟩ z hz) (room ⟨f k,root hk⟩ z hz')
  obtain ⟨k,hk,eq⟩ := exists_getD (d := t) ht
  have imageEq : (range j).image f=P.toFinset := by
    ext x; rw [mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact List.mem_toFinset.mp (root (by have := mem_range.mp hi; omega))
    · intro hx; obtain ⟨i,hi,eq⟩ := exists_getD (d := t) hx
      exact ⟨i,mem_range.mpr (by omega),eq⟩
  have inj : Set.InjOn f (range j : Finset ℕ) := by
    intro i hi k hk e
    exact getD_inj hP.1 (by have := mem_range.mp hi; omega) (by have := mem_range.mp hk; omega) e
  have sumEq : (∑ x ∈ (range j).image f, cutDeg G S (a.tip x)) =
      ∑ i ∈ range j, cutDeg G S (a.tip (f i)) := sum_image inj
  rw [imageEq] at sumEq
  refine ⟨P,R,u,k,link,len,by omega,?_⟩
  change (∑ i ∈ range j,cutDeg G S (a.tip (f i))) + cutDeg G S (a.tip (f k)) < _
  change f k=t at eq
  rw [← sumEq,eq]
  omega

theorem cut_path_bills : CutPathBills := by
  intro V _ _ G _ H j hj conn _ long cap
  apply cut_witness_bill
  apply cut_witness_exists hj _ long cap
  intro x hx y hy
  obtain ⟨L,_,ch,inside,head,last⟩ := conn x hx y hy
  exact within_chain ch inside (List.mem_of_head? head) (List.mem_of_getLast? last)

end OMA.BondyK
end

theorem OMA.rootSolution_Arxiv_2606_03696_bondy_conjecture : type_of% @Arxiv.«2606.03696».bondy_conjecture :=
  OMA.BondyK.catalogue_of_cut_path_bills OMA.BondyK.cut_path_bills


-- Step proof (proverF2t for @YevhenDiachenko0): the copied root theorem covers every graph, in particular those with fewer than 5k^2 + 7k vertices.
theorem OMA.solution : OMA.R_Arxiv_2606_03696_bondy_conjecture_R1.H1 := by
  intro k hk V _ _ G _ hconn hdeg _ a C hC hlong u v P hP
  exact OMA.rootSolution_Arxiv_2606_03696_bondy_conjecture k hk V G hconn hdeg a C hC hlong u v P hP
