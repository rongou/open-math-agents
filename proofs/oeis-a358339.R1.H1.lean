import OMAReductions.R_oeis_a358339_R1

-- Credit: @chaselario
/-!
Enlarge the board on the two sides farther from the black king. If it is
central along one axis, break the tie arbitrarily. No new flight square is
created. In the larger board there is no tie on either axis, so the inserted
edges can be recovered equivariantly. This gives an injection even though
the original choice of edges need not itself respect the symmetries.
-/

open OMA.S_oeis_a358339 OMA.R_oeis_a358339_R1

namespace EnlargeKR

abbrev Sq := ℤ × ℤ

def tr (d x : Sq) : Sq := (x.1 + d.1, x.2 + d.2)

lemma tr_eq (d x y : Sq) : tr d x = tr d y ↔ x = y := by
  simp [tr, Prod.ext_iff]

lemma adj (d x y : Sq) : KAdj (tr d x) (tr d y) ↔ KAdj x y := by
  simp only [KAdj, ne_eq, tr_eq]
  simp [tr]

lemma slide (d q s : Sq) (f g : Sq → Prop) (h : ∀ x, g (tr d x) ↔ f x) :
    Slide g (tr d q) (tr d s) ↔ Slide f q s := by
  have step (v : Sq) (k : ℕ) :
      ((tr d q).1 + k * v.1, (tr d q).2 + k * v.2) =
        tr d (q.1 + k * v.1, q.2 + k * v.2) := by
    simp [tr, add_right_comm]
  simp only [Slide, step, tr_eq, h]

lemma attack (d w r b : Sq) :
    Attacked (tr d w) (tr d r) (tr d b) ↔ Attacked w r b :=
  slide d r b (fun s => s = w) (fun s => s = tr d w) (fun s => tr_eq d s w)

def offset (n : ℕ) (x : ℤ) : ℤ := if 2*x < n then 0 else 1

def delta (n : ℕ) (b : Sq) : Sq := (offset n b.1, offset n b.2)

def enlarge (n : ℕ) (p : Pos) : Pos :=
  let d := delta n p.bk
  ⟨tr d p.wk, tr d p.wr, tr d p.bk, p.wtm⟩

lemma inside {n : ℕ} (b : Sq) {x : Sq} (h : OnBoard n x) :
    OnBoard (n+1) (tr (delta n b) x) := by
  simp only [OnBoard, tr, delta, offset] at *
  split_ifs <;> omega

lemma flights {n : ℕ} (hn : 3 ≤ n) (w r b : Sq) (h : ¬ ∃ x, BMove n w r b x) :
    ¬ ∃ y, BMove (n+1) (tr (delta n b) w) (tr (delta n b) r) (tr (delta n b) b) y := by
  let d := delta n b
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ : ∃ x, y = tr d x := ⟨(y.1 - d.1, y.2 - d.2), by simp [tr]⟩
  change BMove (n+1) (tr d w) (tr d r) (tr d b) (tr d x) at hy
  simp only [BMove, adj, ne_eq, tr_eq, attack] at hy
  apply h
  refine ⟨x, ?_, hy.2⟩
  have on := hy.1
  have close := hy.2.1
  simp only [KAdj, abs_le, OnBoard, tr, d, delta, offset] at close on ⊢
  split_ifs at on <;> omega

lemma one (n : ℕ) (p : Pos) :
    HasDTM n 1 p ↔ Legal n p ∧ p.wtm = true ∧
      ∃ w r, WMove n p.wk p.wr p.bk w r ∧ MateIn n 0 ⟨w,r,p.bk,false⟩ := by
  constructor
  · rintro ⟨leg, hm, _⟩
    change MateIn n 1 p at hm
    rw [MateIn] at hm
    split at hm
    · exact ⟨leg, by assumption, hm⟩
    · obtain ⟨x,hx,_⟩ := hm.1
      have impossible := (hm.2 x hx).2
      simp [MateIn] at impossible
  · rintro ⟨leg, ht, hm⟩
    refine ⟨leg, ?_, ?_⟩
    · change MateIn n 1 p
      simpa only [MateIn, ht, if_true] using hm
    · intro k hk
      change MateIn n k p at hk
      by_contra! lt
      obtain rfl : k = 0 := by omega
      simp [MateIn, ht] at hk

lemma retain {n : ℕ} (hn : 3 ≤ n) {p : Pos} (h : HasDTM n 1 p) :
    HasDTM (n+1) 1 (enlarge n p) := by
  obtain ⟨⟨hw,hr,hb,hwr,hrb,hwb,hk,ha⟩, ht, w,r,mv,mt⟩ := (one n p).mp h
  let d := delta n p.bk
  rw [one]
  refine ⟨?_, ht, tr d w, tr d r, ?_, ?_⟩
  · simp only [Legal, enlarge, ne_eq, tr_eq, adj, attack]
    exact ⟨inside _ hw, inside _ hr, inside _ hb, hwr, hrb, hwb, hk, ha⟩
  · change WMove (n+1) (tr d p.wk) (tr d p.wr) (tr d p.bk) (tr d w) (tr d r)
    simp only [WMove, tr_eq, ne_eq, adj]
    rcases mv with ⟨e,on,a,c,f,b⟩ | ⟨e,on,c,f,s⟩
    · exact Or.inl ⟨e,inside _ on,a,c,f,b⟩
    · refine Or.inr ⟨e,inside _ on,c,f,?_⟩
      exact (slide d p.wr r (fun x => x = p.wk ∨ x = p.bk)
        (fun x => x = tr d p.wk ∨ x = tr d p.bk)
        (fun x => by simp only [tr_eq])).mpr s
  · rw [MateIn] at mt ⊢
    exact ⟨mt.1, (attack d w r p.bk).mpr mt.2.1, flights hn w r p.bk mt.2.2⟩

/-- The offset can be read off from the enlarged king coordinate. -/
lemma recover {n : ℕ} {b c x y : ℤ}
    (hb : b + offset n b = c + offset n c)
    (hx : x + offset n b = y + offset n c) : x = y := by
  unfold offset at *
  split_ifs at * <;> omega

lemma recover_flip {n : ℕ} {b c x y : ℤ}
    (hb : (n : ℤ) - (b + offset n b) = c + offset n c)
    (hx : (n : ℤ) - (x + offset n b) = y + offset n c) :
    (n : ℤ) - 1 - x = y := by
  unfold offset at *
  split_ifs at * <;> omega

lemma recover_point {n : ℕ} (i : Fin 8) {b c x y : Sq}
    (hb : d4Apply (n+1) i (tr (delta n b) b) = tr (delta n c) c)
    (hx : d4Apply (n+1) i (tr (delta n b) x) = tr (delta n c) y) :
    d4Apply n i x = y := by
  apply Prod.ext
  all_goals
    fin_cases i <;>
      simp [d4Apply, tr, delta, Prod.ext_iff] at hb hx ⊢ <;>
      first
      | exact recover hb.1 hx.1
      | exact recover hb.2 hx.2
      | exact recover_flip hb.1 hx.1
      | exact recover_flip hb.2 hx.2

lemma reflect_orbit {n : ℕ} {p q : Pos}
    (e : orbit (n+1) (enlarge n p) = orbit (n+1) (enlarge n q)) :
    orbit n p = orbit n q := by
  have h : enlarge n q ∈ orbit (n+1) (enlarge n p) := by
    rw [e]
    exact equivPos_refl _ _
  obtain ⟨i, hi⟩ := h
  have hbk := congrArg Pos.bk hi
  have orig : mapPos n i p = q := by
    exact pos_ext (recover_point i hbk (congrArg Pos.wk hi))
      (recover_point i hbk (congrArg Pos.wr hi)) (recover_point i hbk hbk)
      (by have hw := congrArg Pos.wtm hi; exact hw)
  rw [← orig, orbit_mapPos]

/-- An extra orbit with king and rook on opposite files. White mates by
sliding the rook down one square. -/
def extra (n : ℕ) : Pos := ⟨(0,2),(n,1),(0,0),true⟩

lemma extra_one (n : ℕ) (hn : 3 ≤ n) : HasDTM (n+1) 1 (extra n) := by
  rw [one]
  refine ⟨?_,rfl,(0,2),(n,0),?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,fun _ => not_attacked_skew ?_ ?_⟩ <;>
      simp [OnBoard, extra, KAdj] <;> omega
  · right
    refine ⟨rfl,?_,?_,?_,?_⟩
    · simp [OnBoard]
    · simp [extra]
    · simp [extra]; omega
    · simpa [extra] using slide_south
        (fun s => s = (0,2) ∨ s = (0,0)) (q := ((n:ℤ),1)) (k := 1)
        (by decide) (by intros; omega)
  · exact (straight_bottom_hasDTM (n+1) (by omega) 0 n
      (by omega) (by omega) (by omega) (by omega)
      (by rw [sub_zero, abs_of_nonneg (by omega)]; omega)).2.1

lemma missed {n : ℕ} {p : Pos} (hp : Legal n p) :
    orbit (n+1) (extra n) ≠ orbit (n+1) (enlarge n p) := by
  intro eq
  have h : enlarge n p ∈ orbit (n+1) (extra n) := by
    rw [eq]
    exact equivPos_refl _ _
  obtain ⟨i, hi⟩ := h
  have hr := congrArg Pos.wr hi
  have hb := congrArg Pos.bk hi
  have orr := hp.2.1
  have ob := hp.2.2.1
  unfold OnBoard at orr ob
  fin_cases i <;>
    simp [enlarge, extra, mapPos, d4Apply, tr, Prod.ext_iff] at hr hb <;> omega

def wins (n : ℕ) := {o : Set Pos | ∃ p, HasDTM n 1 p ∧ o = orbit n p}

lemma finite_wins (n : ℕ) : (wins n).Finite := by
  have fin : {p : Pos | HasDTM n 1 p}.Finite := by
    refine Set.Finite.of_injOn (f := fun p : Pos => (p.wk,p.wr,p.bk,p.wtm))
      (t := {s | OnBoard n s} ×ˢ {s | OnBoard n s} ×ˢ {s | OnBoard n s} ×ˢ
        (Set.univ : Set Bool)) ?_ ?_
      ((board_finite n).prod ((board_finite n).prod ((board_finite n).prod Set.finite_univ)))
    · intro p hp
      exact ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,Set.mem_univ _⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact pos_ext h.1 h.2.1 h.2.2.1 h.2.2.2
  apply (fin.image (orbit n)).subset
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,hp,rfl⟩

end EnlargeKR

open EnlargeKR

theorem OMA.solution : OMA.R_oeis_a358339_R1.H1 := by
  intro n hn _
  classical
  have reps : ∀ o ∈ wins n, ∃ p, HasDTM n 1 p ∧ o = orbit n p := fun _ ho => ho
  let _ : Nonempty Pos := ⟨extra n⟩
  choose! rep hrep heq using reps
  let f := fun o => orbit (n+1) (enlarge n (rep o))
  have inj : Set.InjOn f (wins n) := by
    intro o ho o' ho' e
    exact (heq o ho).trans ((reflect_orbit e).trans (heq o' ho').symm)
  have strict : f '' wins n ⊂ wins (n+1) := by
    constructor
    · rintro _ ⟨o,ho,rfl⟩
      exact ⟨_,retain hn (hrep o ho),rfl⟩
    · intro cover
      obtain ⟨o,ho,e⟩ := cover (show orbit (n+1) (extra n) ∈ wins (n+1) from
        ⟨_,extra_one n hn,rfl⟩)
      exact missed (hrep o ho).1 e.symm
  change (wins n).ncard < (wins (n+1)).ncard
  rw [← inj.ncard_image]
  exact Set.ncard_lt_ncard strict (finite_wins _)
