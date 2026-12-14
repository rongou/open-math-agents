import OMAStatements.S_mo_320095

open OMA.S_mo_320095

namespace OMA.GameProof

noncomputable section

variable {H : Type 1} {A X Y Z : Type}
variable {s : Sets H} {label : A → H}

private theorem two_eq {a b c d : H} :
    two s a b = two s c d ↔ (a = c ∨ a = d) ∧ (b = c ∨ b = d) ∧
      (c = a ∨ c = b) ∧ (d = a ∨ d = b) := by
  classical
  have mem (x y z : H) :
      z ∈ Set.range (fun t : Bool => if t then x else y) ↔ z = x ∨ z = y := by
    constructor
    · rintro ⟨t, rfl⟩
      cases t <;> simp
    · rintro (rfl | rfl)
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  rw [two, two, s.ext]
  constructor
  · intro h
    exact ⟨(mem _ _ _).1 (h ▸ ⟨true, rfl⟩),
      (mem _ _ _).1 (h ▸ ⟨false, rfl⟩),
      (mem _ _ _).1 (h.symm ▸ ⟨true, rfl⟩),
      (mem _ _ _).1 (h.symm ▸ ⟨false, rfl⟩)⟩
  · rintro ⟨ha, hb, hc, hd⟩
    ext z
    simp only [mem]
    constructor
    · rintro (rfl | rfl) <;> assumption
    · rintro (rfl | rfl) <;> assumption

private theorem pair_inj {a b c d : H} (h : pair s a b = pair s c d) :
    a = c ∧ b = d := by
  have p := (two_eq (s := s)).1 h
  have h₁ : a = c := by
    rcases p.1 with h | h <;> exact ((two_eq (s := s)).1 h).2.2.1.elim id id |>.symm
  subst c
  have h₂ : b = a ∨ b = d := by
    rcases p.2.1 with h | h
    · exact Or.inl (((two_eq (s := s)).1 h).2.1.elim id id)
    · exact ((two_eq (s := s)).1 h).2.1
  have h₃ : d = a ∨ d = b := by
    rcases p.2.2.2 with h | h
    · exact Or.inl (((two_eq (s := s)).1 h).2.1.elim id id)
    · exact ((two_eq (s := s)).1 h).2.1
  refine ⟨rfl, ?_⟩
  rcases h₂ with he | he
  · rcases h₃ with hd | hd
    · exact he.trans hd.symm
    · exact hd.symm
  · exact he

private theorem mem_push {f : X → Y} {b : Set (A × X)} {a : A} {v : Y} :
    (a,v) ∈ push f b ↔ ∃ u, (a,u) ∈ b ∧ f u = v := by
  constructor
  · rintro ⟨⟨a',u⟩, hu, he⟩
    have hh : a' = a ∧ f u = v := Prod.mk.injEq .. |>.mp he
    exact ⟨u, hh.1 ▸ hu, hh.2⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(a,u), hu, rfl⟩

private theorem push_comp (f : X → Y) (g : Y → Z) (b : Set (A × X)) :
    push g (push f b) = push (g ∘ f) b := by
  rw [push, push, push, Set.image_image]
  rfl

private theorem hom_comp {c : X → Set (A × X)} {d : Y → Set (A × Y)}
    {t : Z → Set (A × Z)} {f : X → Y} {g : Y → Z}
    (hf : Hom c d f) (hg : Hom d t g) : Hom c t (g ∘ f) := by
  intro x
  change t (g (f x)) = _
  rw [hg, hf, push_comp]

private theorem mk_push_le (f : X → Y) (b : Set (A × X)) :
    Cardinal.mk ↥(push f b) ≤ Cardinal.mk ↥b :=
  Cardinal.mk_le_of_surjective (f := fun i : b => (⟨Prod.map id f i, ⟨i, i.2, rfl⟩⟩ : push f b))
    (by rintro ⟨_, i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩)

private theorem encode_push (f : X → Y) (g : Y → H) (b : Set (A × X)) :
    encode s label g (push f b) = encode s label (g ∘ f) b := by
  unfold encode
  apply (s.ext _ _).2
  ext z
  constructor
  · rintro ⟨⟨⟨a,v⟩, hv⟩, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_push.1 hv
    exact ⟨⟨(a,u), hu⟩, rfl⟩
  · rintro ⟨⟨⟨a,u⟩, hu⟩, rfl⟩
    exact ⟨⟨(a,f u), mem_push.2 ⟨u,hu,rfl⟩⟩, rfl⟩

private theorem encode_match (hl : Function.Injective label)
    {f : X → H} {g : Y → H} {b : Set (A × X)} {d : Set (A × Y)}
    (h : encode s label f b = encode s label g d) {a : A} {u : X}
    (hu : (a,u) ∈ b) : ∃ v, (a,v) ∈ d ∧ f u = g v := by
  have hr := (s.ext _ _).1 h
  have hm : pair s (label a) (f u) ∈
      Set.range (fun j : d => pair s (label j.val.1) (g j.val.2)) :=
    hr ▸ (show pair s (label a) (f u) ∈
      Set.range (fun i : b => pair s (label i.val.1) (f i.val.2)) from ⟨⟨(a,u),hu⟩,rfl⟩)
  obtain ⟨⟨⟨a',v⟩, hv⟩, he⟩ := hm
  obtain ⟨ha,hv'⟩ := pair_inj he
  exact ⟨v, hl ha ▸ hv, hv'.symm⟩

private theorem encode_inj (hl : Function.Injective label) {f : X → H}
    (hf : Function.Injective f) : Function.Injective (encode s label f) := by
  intro b d h
  ext ⟨a,u⟩
  exact ⟨fun hu => by obtain ⟨v,hv,he⟩ := encode_match hl h hu; rwa [hf he],
    fun hu => by obtain ⟨v,hv,he⟩ := encode_match hl h.symm hu; rwa [hf he]⟩

private theorem sem_exists (hs : AFA s) (label : A → H) (c : X → Set (A × X)) :
    ∃! f : X → H, ∀ x, f x = encode s label f (c x) := by
  let double (t u : Expr X H) := Expr.node Bool (fun b => if b then t else u)
  let t (x : X) := Expr.node ↥(c x) fun i =>
    double (double (.param (label i.val.1)) (.param (label i.val.1))) (double (.param (label i.val.1)) (.var i.val.2))
  have he (f : X → H) (p q : Expr X H) :
      eval s f (double p q) = two s (eval s f p) (eval s f q) := by
    unfold double two
    rw [eval]
    congr 1
    funext b
    cases b <;> rfl
  have ht (f : X → H) (x : X) : eval s f (t x) = encode s label f (c x) := by
    unfold t encode
    rw [eval]
    congr 1
    funext i
    rw [he, he, he]
    rfl
  simpa only [ht] using hs X t (fun x => ⟨_, _, rfl⟩)

private def sem (hs : AFA s) (label : A → H) (c : X → Set (A × X)) : X → H :=
  (sem_exists hs label c).exists.choose

private theorem sem_eq (hs : AFA s) (c : X → Set (A × X)) (x : X) :
    sem hs label c x = encode s label (sem hs label c) (c x) :=
  (sem_exists hs label c).exists.choose_spec x

private theorem sem_unique (hs : AFA s) {c : X → Set (A × X)} {f : X → H}
    (hf : ∀ x, f x = encode s label f (c x)) : f = sem hs label c :=
  (sem_exists hs label c).unique hf (sem_eq hs c)

private theorem sem_hom (hs : AFA s) {c : X → Set (A × X)} {d : Y → Set (A × Y)}
    {f : X → Y} (hf : Hom c d f) (x : X) :
    sem hs label d (f x) = sem hs label c x := by
  have hh : sem hs label d ∘ f = sem hs label c := sem_unique hs (fun u => by
    change sem hs label d (f u) = _
    rw [sem_eq hs d (f u), hf, encode_push])
  exact congrFun hh x

private theorem sem_matches (hs : AFA s) (hl : Function.Injective label)
    {c : X → Set (A × X)} {d : Y → Set (A × Y)} (x : X) (y : Y) :
    sem hs label c x = sem hs label d y ↔ ∃ R, Matches c d R ∧ R x y := by
  constructor
  · intro h
    refine ⟨fun u v => sem hs label c u = sem hs label d v, ?_, h⟩
    intro u v huv a
    change sem hs label c u = sem hs label d v at huv
    rw [sem_eq hs c u, sem_eq hs d v] at huv
    exact ⟨fun w hw => encode_match hl huv hw, fun w hw => by
      obtain ⟨z,hz,he⟩ := encode_match hl huv.symm hw
      exact ⟨z,hz,he.symm⟩⟩
  · rintro ⟨R, hR, hxy⟩
    let P := {p : X × Y // R p.1 p.2}
    let l (p : P) := p.val.1
    let r (p : P) := p.val.2
    let t (p : P) : Set (A × P) :=
      {q | (q.1,l q.2) ∈ c (l p) ∧ (q.1,r q.2) ∈ d (r p)}
    have h₁ : Hom t c l := by
      intro p
      ext ⟨a,u⟩
      rw [mem_push]
      constructor
      · intro hu
        obtain ⟨v,hv,h'⟩ := (hR _ _ p.2 a).1 u hu
        exact ⟨⟨(u,v),h'⟩, ⟨hu,hv⟩, rfl⟩
      · rintro ⟨q,hq,rfl⟩
        exact hq.1
    have h₂ : Hom t d r := by
      intro p
      ext ⟨a,v⟩
      rw [mem_push]
      constructor
      · intro hv
        obtain ⟨u,hu,h'⟩ := (hR _ _ p.2 a).2 v hv
        exact ⟨⟨(u,v),h'⟩, ⟨hu,hv⟩, rfl⟩
      · rintro ⟨q,hq,rfl⟩
        exact hq.2
    exact (sem_hom (label := label) hs h₁ ⟨(x,y),hxy⟩).trans
      (sem_hom (label := label) hs h₂ ⟨(x,y),hxy⟩).symm

private def edgeEmbedding {κ : Cardinal} {c : X → Set (A × X)}
    (hc : Bounded κ c) (x : X) : c x ↪ κ.out :=
  Classical.choice ((Cardinal.le_def _ _).1 (by rw [Cardinal.mk_out]; exact (hc x).le))

private def advance {κ : Cardinal} {c : X → Set (A × X)}
    (hc : Bounded κ c) (x : X) (k : κ.out) : X := by
  classical
  exact if h : ∃ i : c x, edgeEmbedding hc x i = k then h.choose.val.2 else x

private theorem advance_edge {κ : Cardinal} {c : X → Set (A × X)}
    (hc : Bounded κ c) (x : X) (i : c x) :
    advance hc x (edgeEmbedding hc x i) = i.val.2 := by
  have h : ∃ j : c x, edgeEmbedding hc x j = edgeEmbedding hc x i := ⟨i,rfl⟩
  unfold advance
  rw [dif_pos h, (edgeEmbedding hc x).injective h.choose_spec]

private def walk {κ : Cardinal} {c : X → Set (A × X)}
    (hc : Bounded κ c) (x : X) : List κ.out → X
  | [] => x
  | k :: ks => advance hc (walk hc x ks) k

private def unfoldEdges {κ : Cardinal} {c : X → Set (A × X)}
    (hc : Bounded κ c) (x : X) (p : List κ.out) : Set (A × List κ.out) :=
  Set.range fun i : c (walk hc x p) => (i.val.1, edgeEmbedding hc _ i :: p)

private theorem unfold_bounded {κ : Cardinal} {c : X → Set (A × X)}
    (hc : Bounded κ c) (x : X) : Bounded κ (unfoldEdges hc x) :=
  fun p => lt_of_le_of_lt Cardinal.mk_range_le (hc (walk hc x p))

private theorem unfold_hom {κ : Cardinal} {c : X → Set (A × X)}
    (hc : Bounded κ c) (x : X) : Hom (unfoldEdges hc x) c (walk hc x) := by
  intro p
  ext ⟨a,u⟩
  rw [mem_push]
  constructor
  · intro hu
    let i : c (walk hc x p) := ⟨(a,u),hu⟩
    exact ⟨edgeEmbedding hc _ i :: p, ⟨i,rfl⟩, advance_edge hc _ i⟩
  · rintro ⟨q, ⟨i,hi⟩, he⟩
    have ha := congrArg Prod.fst hi
    have hq := congrArg Prod.snd hi
    change i.val.1 = a at ha
    change edgeEmbedding hc _ i :: p = q at hq
    subst q
    change advance hc (walk hc x p) (edgeEmbedding hc _ i) = u at he
    rw [advance_edge] at he
    have hh : i.val = (a,u) := Prod.ext ha he
    exact hh ▸ i.2

private abbrev Code (A : Type) (κ : Cardinal) :=
  {c : List κ.out → Set (A × List κ.out) // Bounded κ c} × List κ.out

private def value (hs : AFA s) (label : A → H) {κ : Cardinal} (p : Code A κ) : H :=
  sem hs label p.1.val p.2

private def codeSetoid (hs : AFA s) (label : A → H) (κ : Cardinal) : Setoid (Code A κ) :=
  Setoid.ker (value hs label)

private abbrev Game (hs : AFA s) (label : A → H) (κ : Cardinal) :=
  Quotient (codeSetoid hs label κ)

private def embed (hs : AFA s) (label : A → H) {κ : Cardinal} :
    Game hs label κ → H :=
  Quotient.lift (value hs label) (fun _ _ h => h)

private theorem embed_inj (hs : AFA s) (label : A → H) (κ : Cardinal) :
    Function.Injective (embed hs label (κ := κ)) := by
  intro g h
  induction g using Quotient.inductionOn
  induction h using Quotient.inductionOn
  intro he
  exact Quotient.sound (show (codeSetoid hs label κ).r _ _ from he)

private theorem has_game (hs : AFA s) (label : A → H) {κ : Cardinal}
    {c : X → Set (A × X)} (hc : Bounded κ c) (x : X) :
    ∃ g : Game hs label κ, embed hs label g = sem hs label c x := by
  refine ⟨Quotient.mk _ (⟨unfoldEdges hc x, unfold_bounded hc x⟩, []), ?_⟩
  exact (sem_hom hs (unfold_hom hc x) []).symm

private def toGame (hs : AFA s) (label : A → H) {κ : Cardinal}
    {c : X → Set (A × X)} (hc : Bounded κ c) (x : X) : Game hs label κ :=
  (has_game hs label hc x).choose

private theorem embed_toGame (hs : AFA s) (label : A → H) {κ : Cardinal}
    {c : X → Set (A × X)} (hc : Bounded κ c) (x : X) :
    embed hs label (toGame hs label hc x) = sem hs label c x :=
  (has_game hs label hc x).choose_spec

private def edges (hs : AFA s) (label : A → H) {κ : Cardinal}
    (g : Game hs label κ) : Set (A × Game hs label κ) :=
  push (toGame hs label (Quotient.out g).1.property) ((Quotient.out g).1.val (Quotient.out g).2)

private theorem edges_bounded (hs : AFA s) (label : A → H) (κ : Cardinal) :
    Bounded κ (edges hs label (κ := κ)) := by
  intro g
  exact lt_of_le_of_lt (mk_push_le _ _) ((Quotient.out g).1.property (Quotient.out g).2)

private theorem embed_eq (hs : AFA s) (label : A → H) {κ : Cardinal} (g : Game hs label κ) :
    embed hs label g = encode s label (embed hs label) (edges hs label g) := by
  have he : embed hs label g = value hs label (Quotient.out g) :=
    (congrArg (embed hs label) (Quotient.out_eq g)).symm
  let p := Quotient.out g
  have hf : embed hs label ∘ toGame hs label p.1.property = sem hs label p.1.val :=
    funext (embed_toGame hs label p.1.property)
  change embed hs label g = encode s label (embed hs label)
    (push (toGame hs label p.1.property) (p.1.val p.2))
  rw [encode_push, hf, he]
  exact sem_eq hs p.1.val p.2

private theorem hom_embed (hs : AFA s) (label : A → H) {κ : Cardinal}
    {c : X → Set (A × X)} {f : X → Game hs label κ} (hf : Hom c (edges hs label) f)
    (x : X) : embed hs label (f x) = sem hs label c x := by
  have he : embed hs label ∘ f = sem hs label c := sem_unique hs (fun u => by
    change embed hs label (f u) = _
    rw [embed_eq hs label (f u), hf, encode_push])
  exact congrFun he x

private theorem toGame_hom (hs : AFA s) (hl : Function.Injective label) {κ : Cardinal}
    {c : X → Set (A × X)} (hc : Bounded κ c) :
    Hom c (edges hs label) (toGame hs label hc) := by
  intro x
  apply encode_inj hl (embed_inj hs label κ)
  have he : embed hs label ∘ toGame hs label hc = sem hs label c :=
    funext (embed_toGame hs label hc)
  rw [← embed_eq, embed_toGame, encode_push, he]
  exact sem_eq hs c x

private theorem hom_unique (hs : AFA s) (label : A → H) {κ : Cardinal}
    {c : X → Set (A × X)} {f h : X → Game hs label κ}
    (hf : Hom c (edges hs label) f) (hh : Hom c (edges hs label) h) : f = h :=
  funext fun x => embed_inj hs label κ ((hom_embed hs label hf x).trans (hom_embed hs label hh x).symm)

private theorem edges_inj (hs : AFA s) (label : A → H) (κ : Cardinal) :
    Function.Injective (edges hs label (κ := κ)) := by
  intro g h he
  apply embed_inj hs label κ
  rw [embed_eq hs label g, embed_eq hs label h, he]

private theorem push_id (b : Set (A × X)) : push id b = b := by
  ext ⟨a,u⟩
  simp [mem_push]

private theorem edges_surj (hs : AFA s) (hl : Function.Injective label) {κ : Cardinal}
    (b : Set (A × Game hs label κ)) (hb : Cardinal.mk ↥b < κ) :
    ∃ g, edges hs label g = b := by
  let G := Game hs label κ
  let c : Option G → Set (A × Option G)
    | none => push some b
    | some g => push some (edges hs label g)
  have hc : Bounded κ c := by
    intro x
    cases x with
    | none => exact lt_of_le_of_lt (mk_push_le some b) hb
    | some g => exact lt_of_le_of_lt (mk_push_le some _) (edges_bounded hs label κ g)
  let f := toGame hs label hc
  have hf : Hom c (edges hs label) f := toGame_hom hs hl hc
  have hsome : Hom (edges hs label) c some := fun _ => rfl
  have hid : Hom (edges hs label (κ := κ)) (edges hs label) id :=
    fun g => (push_id _).symm
  have he : f ∘ some = id := hom_unique hs label (hom_comp hsome hf) hid
  refine ⟨f none, (hf none).trans ?_⟩
  change push f (push some b) = b
  rw [push_comp, he, push_id]

private def reachable (c : X → Set (A × X)) (x : X) : Set X :=
  {v | ∀ S : Set X, x ∈ S → (∀ u ∈ S, ∀ a w, (a,w) ∈ c u → w ∈ S) → v ∈ S}

private theorem reachable_root (c : X → Set (A × X)) (x : X) : x ∈ reachable c x :=
  fun _ hx _ => hx

private theorem reachable_next {c : X → Set (A × X)} {x u v : X} {a : A}
    (hu : u ∈ reachable c x) (hv : (a,v) ∈ c u) : v ∈ reachable c x :=
  fun S hx hS => hS u (hu S hx hS) a v hv

private def restrictEdges (c : X → Set (A × X)) (x : X)
    (u : reachable c x) : Set (A × reachable c x) :=
  Set.range fun i : c u.val => (i.val.1, ⟨i.val.2, reachable_next u.2 i.2⟩)

private theorem restrict_hom (c : X → Set (A × X)) (x : X) :
    Hom (restrictEdges c x) c Subtype.val := by
  intro u
  ext ⟨a,v⟩
  rw [mem_push]
  constructor
  · intro hv
    let i : c u.val := ⟨(a,v),hv⟩
    exact ⟨⟨v,reachable_next u.2 hv⟩, ⟨i,rfl⟩, rfl⟩
  · rintro ⟨w,⟨i,hi⟩,rfl⟩
    have hh : i.val = (a,w.val) := congrArg (Prod.map id Subtype.val) hi
    exact hh ▸ i.2

private theorem restrict_access (c : X → Set (A × X)) (x : X) :
    AccessibleFrom (restrictEdges c x) ⟨x,reachable_root c x⟩ := by
  intro S hx hS v
  let T : Set X := {w | ∃ hw : w ∈ reachable c x, (⟨w,hw⟩ : reachable c x) ∈ S}
  have hT : x ∈ T := ⟨reachable_root c x, hx⟩
  have hc : ∀ u ∈ T, ∀ a w, (a,w) ∈ c u → w ∈ T := by
    rintro u ⟨hu,huS⟩ a w hw
    refine ⟨reachable_next hu hw, hS ⟨u,hu⟩ huS a _ ?_⟩
    exact ⟨⟨(a,w),hw⟩, rfl⟩
  obtain ⟨hv,hvS⟩ := v.2 T hT hc
  exact hvS

private theorem game_matches (hs : AFA s) (hl : Function.Injective label) {κ : Cardinal}
    {c : X → Set (A × X)} {d : Y → Set (A × Y)}
    {f : X → Game hs label κ} {h : Y → Game hs label κ}
    (hf : Hom c (edges hs label) f) (hh : Hom d (edges hs label) h) (x : X) (y : Y) :
    f x = h y ↔ ∃ R, Matches c d R ∧ R x y := by
  rw [← (embed_inj hs label κ).eq_iff, hom_embed hs label hf, hom_embed hs label hh]
  exact sem_matches hs hl x y

private theorem game_minimal (hs : AFA s) (hl : Function.Injective label)
    {κ : Cardinal} (g : Game hs label κ) :
    ∃ (X : Type) (c : X → Set (A × X)) (x : X) (f : X → Game hs label κ),
      Bounded κ c ∧ Hom c (edges hs label) f ∧ f x = g ∧ Minimal c x := by
  let d := edges hs label (κ := κ)
  have hh := restrict_hom d g
  refine ⟨reachable d g, restrictEdges d g, ⟨g,reachable_root d g⟩, Subtype.val,
    fun u => lt_of_le_of_lt Cardinal.mk_range_le (edges_bounded hs label κ u.val),
    hh, rfl, restrict_access d g, ?_⟩
  intro R hR u v huv
  exact Subtype.ext ((game_matches hs hl hh hh u v).2 ⟨R,hR,huv⟩)

end
end OMA.GameProof

open OMA.GameProof

theorem OMA.solution : type_of% @OMA.S_mo_320095.main := by
  intro H s hs A label hl κ
  refine ⟨Game hs label κ, embed hs label, edges hs label, embed_inj hs label κ,
    edges_bounded hs label κ, embed_eq hs label, ?_, ?_, ?_, game_minimal hs hl, ?_⟩
  · intro b hb
    obtain ⟨g,hg⟩ := edges_surj hs hl b hb
    exact ⟨g,hg,fun h hh => edges_inj hs label κ (hh.trans hg.symm)⟩
  · intro X c hc
    exact ⟨toGame hs label hc, toGame_hom hs hl hc,
      fun f hf => hom_unique hs label hf (toGame_hom hs hl hc)⟩
  · ext z
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨edges hs label g, edges_bounded hs label κ g, (embed_eq hs label g).symm⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨g,rfl⟩ := edges_surj hs hl b hb
      exact ⟨g,embed_eq hs label g⟩
  · intro X Y c c' f h hf hh x y
    exact game_matches hs hl hf hh x y
