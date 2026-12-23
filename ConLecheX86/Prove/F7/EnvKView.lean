import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.Env.Step
import ConLecheX86.M1.LinkBase
import ConLecheX86.M4a.Names
import ConLecheX86.M3k.EnvGrow
import ConLecheX86.M3c.Whnf
import ConLecheX86.Prove.Store.FixMakers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7

/-! ## NAMES -/

/-- `h` is a NAME node of the store. -/
def IsNameN (st : Store) (h : Handle) : Prop := ∃ v, st.node? h = some (.n v)

/-- The name handles inside a constant that a reader hands to `env_find`. -/
def CNames (st : Store) : CInfoH → Prop
  | .ctorInfo _ _ _ T => IsNameN st T
  | .recInfo _ _ _ _ rules => ∀ rl ∈ rules, IsNameN st rl.ctor
  | .indInfo _ caps => (∀ h ∈ caps.ctors, IsNameN st h) ∧ (∀ h ∈ caps.all, IsNameN st h)
  | _ => True

/-- **NAMES**: every constant the view `fe` finds holds name nodes of `st` where its words name constants. -/
def NamesOK (st : Store) (fe : EnvV) : Prop := ∀ n c, fe.findV st n = some c → CNames st c

theorem IsNameN.ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hn : IsNameN st h) : IsNameN st' h := by
  obtain ⟨v, hv⟩ := hn
  exact ⟨v, hx.node? hv⟩

theorem CNames.ext {st st' : Store} (hx : st.Ext st') : ∀ {c : CInfoH}, CNames st c → CNames st' c
  | .ctorInfo _ _ _ _, h => IsNameN.ext hx h
  | .recInfo _ _ _ _ _, h => fun rl hr => IsNameN.ext hx (h rl hr)
  | .indInfo _ _, h => ⟨fun x hx' => IsNameN.ext hx (h.1 x hx'), fun x hx' => IsNameN.ext hx (h.2 x hx')⟩
  | .axiomInfo _, _ => trivial
  | .defnInfo _ _ _, _ => trivial
  | .thmInfo _, _ => trivial

/-- The view's lookup reads the store only through the declaration numbers. -/
theorem findV_of_decl {st st' : Store} (hd : st'.decl = st.decl) (fe : EnvV) (n : Handle) :
    fe.findV st' n = fe.findV st n := by
  have h := declOf_eq hd n
  show (match fe.ovl.find? (fun c => c.cv.name == n) with
      | some c => some c
      | none => (match st'.declOf n with | i + 1 => fe.base.consts[i]? | 0 => none)) =
    (match fe.ovl.find? (fun c => c.cv.name == n) with
      | some c => some c
      | none => (match st.declOf n with | i + 1 => fe.base.consts[i]? | 0 => none))
  rw [h]

theorem NamesOK.of_step {st st' : Store} {fe : EnvV} (h : NamesOK st fe) (hx : st.Ext st')
    (hd : st'.decl = st.decl) : NamesOK st' fe := by
  intro n c hf
  rw [findV_of_decl hd] at hf
  exact CNames.ext hx (h n c hf)

/-- A found constant's names (the use of NAMES). -/
theorem NamesOK.find {st : Store} {fe : EnvV} (h : NamesOK st fe) {n : Handle} {c : CInfoH}
    (hf : fe.findV st n = some c) : CNames st c := h n c hf

/-! ## TYPES, TABLE CTORS, LIVES -/

/-- **TYPES**: every constant the view finds has a type that decodes. -/
def FoundTypes (st : Store) (fe : EnvV) : Prop :=
  ∀ n c, fe.findV st n = some c → (st.decodeE c.cv.type).isSome = true

/-- **TABLE CTORS**: a projection table the view finds names its constructor by a name node. -/
def TableCtors (st : Store) (fe : EnvV) : Prop := ∀ T tb, fe.findTableV st T = some tb → IsNameN st tb.ctor

/-- **TABLE BODIES**: every field body of a projection table the view finds decodes (`decPT` decodes
`bodies` element by element; that `numFields ≤ bodies.size` is not part of the view). -/
def TableBodies (st : Store) (fe : EnvV) : Prop :=
  ∀ T tb, fe.findTableV st T = some tb → ∀ b ∈ tb.bodies.toList, (st.decodeE b).isSome = true

/-- A recursor rule's fire data decode. -/
def FireLive (st : Store) : RecRuleFireH → Prop
  | .plain => True
  | .nested lvls pins => (∀ l ∈ lvls, (st.decodeL l).isSome = true) ∧ ∀ p ∈ pins, (st.decodeE p).isSome = true
  | .levels lvls => ∀ l ∈ lvls, (st.decodeL l).isSome = true

/-- A constant's name and level-parameter names are name nodes, and a recursor's rules' fire data decode. -/
def ConstLive (st : Store) (c : CInfoH) : Prop :=
  IsNameN st c.cv.name ∧ (∀ p ∈ c.cv.lps, IsNameN st p) ∧
    (match c with
      | .recInfo _ _ _ _ rules => ∀ rl ∈ rules, FireLive st rl.fire
      | _ => True)

/-- **LIVES**: every constant the view finds is `ConstLive`. -/
def FoundLives (st : Store) (fe : EnvV) : Prop := ∀ n c, fe.findV st n = some c → ConstLive st c

/-- A handle whose term decodes is a live expression node. -/
theorem liveE_of_decodeE {st : Store} {h : Handle} (hd : (st.decodeE h).isSome = true) : LiveE st h := by
  unfold LiveE
  cases hv : st.viewE? h with
  | none =>
    rw [Store.decodeE, hv] at hd
    simp at hd
  | some _ => rfl

theorem isSome_decodeE_of_ext {st st' : Store} (hx : st.Ext st') {h : Handle}
    (hd : (st.decodeE h).isSome = true) : (st'.decodeE h).isSome = true := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  rw [ConLecheX86.Link.decodeE_ext hx he]; rfl

theorem isSome_decodeL_of_ext {st st' : Store} (hx : st.Ext st') {h : Handle}
    (hd : (st.decodeL h).isSome = true) : (st'.decodeL h).isSome = true := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hd
  rw [ConLecheX86.Link.decodeL_ext hx hu]; rfl

/-- A found constant's type decodes (the use of TYPES). -/
theorem FoundTypes.find {st : Store} {fe : EnvV} (h : FoundTypes st fe) {n : Handle} {c : CInfoH}
    (hf : fe.findV st n = some c) : (st.decodeE c.cv.type).isSome = true := h n c hf

/-- A found constant's type is a live expression node. -/
theorem FoundTypes.live {st : Store} {fe : EnvV} (h : FoundTypes st fe) {n : Handle} {c : CInfoH}
    (hf : fe.findV st n = some c) : LiveE st c.cv.type := liveE_of_decodeE (h n c hf)

/-- A found table's constructor is a name node (the use of TABLE CTORS). -/
theorem TableCtors.find {st : Store} {fe : EnvV} (h : TableCtors st fe) {T : Handle} {tb : ProjTableH}
    (hf : fe.findTableV st T = some tb) : IsNameN st tb.ctor := h T tb hf

/-- A found table's field body `j < bodies.size` decodes, and is a live expression node (the use of TABLE BODIES). -/
theorem TableBodies.find {st : Store} {fe : EnvV} (h : TableBodies st fe) {T : Handle} {tb : ProjTableH}
    (hf : fe.findTableV st T = some tb) {j : Nat} (hj : j < tb.bodies.size) :
    (st.decodeE (tb.bodies.getD j 0)).isSome = true := by
  apply h T tb hf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
  exact Array.getElem_mem_toList hj

theorem TableBodies.live {st : Store} {fe : EnvV} (h : TableBodies st fe) {T : Handle} {tb : ProjTableH}
    (hf : fe.findTableV st T = some tb) {j : Nat} (hj : j < tb.bodies.size) : LiveE st (tb.bodies.getD j 0) :=
  liveE_of_decodeE (h.find hf hj)

/-- A found constant is `ConstLive` (the use of LIVES). -/
theorem FoundLives.find {st : Store} {fe : EnvV} (h : FoundLives st fe) {n : Handle} {c : CInfoH}
    (hf : fe.findV st n = some c) : ConstLive st c := h n c hf

/-- The table lookup reads the store only through the declaration numbers. -/
theorem findTableV_of_decl {st st' : Store} (hd : st'.decl = st.decl) (fe : EnvV) (T : Handle) :
    fe.findTableV st' T = fe.findTableV st T := by
  unfold EnvV.findTableV
  rw [findV_of_decl hd]

theorem FoundTypes.of_step {st st' : Store} {fe : EnvV} (h : FoundTypes st fe) (hx : st.Ext st')
    (hd : st'.decl = st.decl) : FoundTypes st' fe := by
  intro n c hf
  rw [findV_of_decl hd] at hf
  exact isSome_decodeE_of_ext hx (h n c hf)

theorem TableCtors.of_step {st st' : Store} {fe : EnvV} (h : TableCtors st fe) (hx : st.Ext st')
    (hd : st'.decl = st.decl) : TableCtors st' fe := by
  intro T tb hf
  rw [findTableV_of_decl hd] at hf
  exact IsNameN.ext hx (h T tb hf)

theorem TableBodies.of_step {st st' : Store} {fe : EnvV} (h : TableBodies st fe) (hx : st.Ext st')
    (hd : st'.decl = st.decl) : TableBodies st' fe := by
  intro T tb hf b hb
  rw [findTableV_of_decl hd] at hf
  exact isSome_decodeE_of_ext hx (h T tb hf b hb)

theorem FireLive.ext {st st' : Store} (hx : st.Ext st') : ∀ {f : RecRuleFireH}, FireLive st f → FireLive st' f
  | .plain, _ => trivial
  | .nested _ _, h => ⟨fun l hl => isSome_decodeL_of_ext hx (h.1 l hl), fun p hp => isSome_decodeE_of_ext hx (h.2 p hp)⟩
  | .levels _, h => fun l hl => isSome_decodeL_of_ext hx (h l hl)

theorem ConstLive.ext {st st' : Store} (hx : st.Ext st') {c : CInfoH} (h : ConstLive st c) : ConstLive st' c := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨IsNameN.ext hx h1, fun p hp => IsNameN.ext hx (h2 p hp), ?_⟩
  cases c with
  | recInfo _ _ _ _ rules => exact fun rl hr => FireLive.ext hx (h3 rl hr)
  | _ => trivial

theorem FoundLives.of_step {st st' : Store} {fe : EnvV} (h : FoundLives st fe) (hx : st.Ext st')
    (hd : st'.decl = st.decl) : FoundLives st' fe := by
  intro n c hf
  rw [findV_of_decl hd] at hf
  exact ConstLive.ext hx (h n c hf)

def ConstDecs (st : Store) (c : CInfoH) : Prop :=
  (st.decodeN c.cv.name).isSome = true ∧ (∀ p ∈ c.cv.lps, (st.decodeN p).isSome = true) ∧
    (∀ cv v hint, c = .defnInfo cv v hint → (st.decodeE v).isSome = true) ∧
    ∀ cv mI rP isK rules, c = .recInfo cv mI rP isK rules → ∀ rl ∈ rules, (st.decodeE rl.rhs).isSome = true

/-- **DECODES**: every constant the view finds is `ConstDecs`. -/
def FoundDecs (st : Store) (fe : EnvV) : Prop := ∀ n c, fe.findV st n = some c → ConstDecs st c

theorem isSome_decodeN_of_ext {st st' : Store} (hx : st.Ext st') {h : Handle}
    (hd : (st.decodeN h).isSome = true) : (st'.decodeN h).isSome = true := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hd
  rw [ConLecheX86.Link.decodeN_ext hx hu]; rfl

theorem ConstDecs.ext {st st' : Store} (hx : st.Ext st') {c : CInfoH} (h : ConstDecs st c) : ConstDecs st' c :=
  ⟨isSome_decodeN_of_ext hx h.1, fun p hp => isSome_decodeN_of_ext hx (h.2.1 p hp),
    fun cv v hint hc => isSome_decodeE_of_ext hx (h.2.2.1 cv v hint hc),
    fun cv mI rP isK rules hc rl hr => isSome_decodeE_of_ext hx (h.2.2.2 cv mI rP isK rules hc rl hr)⟩

theorem FoundDecs.of_step {st st' : Store} {fe : EnvV} (h : FoundDecs st fe) (hx : st.Ext st')
    (hd : st'.decl = st.decl) : FoundDecs st' fe := by
  intro n c hf
  rw [findV_of_decl hd] at hf
  exact ConstDecs.ext hx (h n c hf)

/-- A found constant's name decodes (the uses of DECODES). -/
theorem FoundDecs.name {st : Store} {fe : EnvV} (h : FoundDecs st fe) {n : Handle} {c : CInfoH}
    (hf : fe.findV st n = some c) : (st.decodeN c.cv.name).isSome = true := (h n c hf).1

theorem FoundDecs.lps {st : Store} {fe : EnvV} (h : FoundDecs st fe) {n : Handle} {c : CInfoH}
    (hf : fe.findV st n = some c) {p : Handle} (hp : p ∈ c.cv.lps) : (st.decodeN p).isSome = true :=
  (h n c hf).2.1 p hp

theorem FoundDecs.val {st : Store} {fe : EnvV} (h : FoundDecs st fe) {n : Handle} {c : CInfoH}
    (hf : fe.findV st n = some c) {cv : CValH} {v : Handle} {hint} (hc : c = .defnInfo cv v hint) :
    (st.decodeE v).isSome = true :=
  (h n c hf).2.2.1 cv v hint hc

theorem FoundDecs.val_live {st : Store} {fe : EnvV} (h : FoundDecs st fe) {n : Handle} {c : CInfoH}
    (hf : fe.findV st n = some c) {cv : CValH} {v : Handle} {hint} (hc : c = .defnInfo cv v hint) :
    LiveE st v :=
  liveE_of_decodeE (h.val hf hc)

/-- A found recursor's rule right-hand sides decode. -/
theorem FoundDecs.rules {st : Store} {fe : EnvV} (h : FoundDecs st fe) {n : Handle} {c : CInfoH}
    (hf : fe.findV st n = some c) {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH}
    (hc : c = .recInfo cv mI rP isK rules) : ∀ rl ∈ rules, (st.decodeE rl.rhs).isSome = true :=
  (h n c hf).2.2.2 cv mI rP isK rules hc

/-- **THE TABLE DECODES**: the view's table denotes a con-leche environment (M4a's `EnvT.decode`: every
constant's `decCI` and every table's `decPT`). -/
def EnvDec (st : Store) (fe : EnvV) : Prop := (fe.base.decode st).isSome = true

theorem EnvDec.of_step {st st' : Store} {fe : EnvV} (h : EnvDec st fe) (hx : st.Ext st') : EnvDec st' fe := by
  obtain ⟨env, he⟩ := Option.isSome_iff_exists.mp h
  unfold EnvDec
  rw [ConLecheX86.Link.EnvT.decode_ext hx he]; rfl

/-- **THE OVERLAY DECODES**: every constant on the view's overlay decodes in the store. -/
def OvlDec (st : Store) (fe : EnvV) : Prop := ∀ c ∈ fe.ovl, (st.decCI c).isSome = true

/-- **A store step keeps the overlay's decodes**: `decCI` is monotone in the store (`decCI_ext`). -/
theorem OvlDec.of_ext {st st' : Store} {fe : EnvV} (h : OvlDec st fe) (hx : st.Ext st') :
    OvlDec st' fe := by
  intro c hc
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (h c hc)
  rw [ConLecheX86.Link.decCI_ext hx hci]; rfl

/-- **A view built from a table alone has no overlay**: the fact is vacuous (the entry's view, and the view
the block install leaves). -/
theorem OvlDec.ofT {st : Store} {E : ConLecheX86.Model.EnvT} {wk : Wk} : OvlDec st (EnvV.ofT E wk) := by
  intro c hc
  simp only [EnvV.ofT, List.not_mem_nil] at hc

/-- **A push**: the pushed constant decodes, the rest by the old fact. -/
theorem OvlDec.push {st : Store} {fe : EnvV} {c : CInfoH} (h : OvlDec st fe)
    (hc : (st.decCI c).isSome = true) : OvlDec st (fe.pushOvl c) := by
  intro c' hc'
  rcases List.mem_cons.mp (show c' ∈ c :: fe.ovl from hc') with rfl | hmem
  · exact hc
  · exact h c' hmem

/-- **A pop drops entries**: what the pop leaves is a suffix of the overlay, so every constant on it was on
the old one. -/
theorem OvlDec.pop {st : Store} {fe : EnvV} (h : OvlDec st fe) (k : Nat) :
    OvlDec st (fe.popOvlTo k) := by
  intro c hc
  exact h c (List.mem_of_mem_drop (show c ∈ fe.ovl.drop (fe.ovl.length - k) from hc))

/-! ## Name flags -/

def flagNumW (w : BitVec 64) : Nat := w.toNat / 2 ^ 32 % 32

def NFlagW (wk : Wk) (n : Handle) (w : BitVec 64) : Prop :=
  (natOpNamesH wk n = true ↔ 8 ≤ flagNumW w ∧ flagNumW w < 15) ∧
  (natDivModNamesH wk n = true ↔ 15 ≤ flagNumW w ∧ flagNumW w < 23) ∧
  (byteOpNamesH wk n = true ↔ 23 ≤ flagNumW w ∧ flagNumW w < 26) ∧
  (ofListGateNamesH wk n = true ↔ 26 ≤ flagNumW w) ∧
  (nameIs wk n .byteArraySizeName = true ↔ flagNumW w = 23) ∧
  (nameIs wk n .byteArrayGetAsNatName = true ↔ flagNumW w = 24)

/-- **NAME FLAGS**: every name node's word 2 carries its flag number. -/
def NameFlagsOK (st : Store) (wk : Wk) (ws : List (BitVec 64)) : Prop :=
  ∀ n v, st.node? n = some (.n v) → NFlagW wk n (ws.getD (n + 2) 0#64)

/-- **WELL-KNOWN NAMES**: every well-known name handle is a name node. -/
def WkNames (st : Store) (wk : Wk) : Prop := ∀ k : WkN, IsNameN st (wk.get k)

theorem WkNames.ext {st st' : Store} {wk : Wk} (hx : st.Ext st') (h : WkNames st wk) : WkNames st' wk :=
  fun k => IsNameN.ext hx (h k)

/-- A handle that is no node of the store is none of the well-known names, so word 0 is its right flag word. -/
theorem nflagW_zero {st : Store} {wk : Wk} (hwk : WkNames st wk) {n : Handle} (hn : st.node? n = none) :
    NFlagW wk n 0#64 := by
  have hne : ∀ k : WkN, (n == wk.get k) = false := by
    intro k
    obtain ⟨v, hv⟩ := hwk k
    cases hb : (n == wk.get k) with
    | false => rfl
    | true =>
      have he : n = wk.get k := by simpa using hb
      rw [← he, hn] at hv; cases hv
  have h1 : natOpNamesH wk n = false := by
    simp only [natOpNamesH, nameIn, nameIs, List.any_eq_false]
    intro k _; simp [hne k]
  have h2 : natDivModNamesH wk n = false := by
    simp only [natDivModNamesH, nameIn, nameIs, List.any_eq_false]
    intro k _; simp [hne k]
  have h3 : byteOpNamesH wk n = false := by
    simp only [byteOpNamesH, nameIn, nameIs, List.any_eq_false]
    intro k _; simp [hne k]
  have h4 : ofListGateNamesH wk n = false := by
    simp only [ofListGateNamesH, nameIn, nameIs, List.any_eq_false]
    intro k _; simp [hne k]
  have h5 : ∀ k, nameIs wk n k = false := hne
  have hf : flagNumW 0#64 = 0 := by simp [flagNumW]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, h3, h4, h5, hf]

/-- **Name flags across a change of the image**: an old name node keeps its word 2, a new name node's word 2 is 0,
and the well-known names are old name nodes. -/
theorem NameFlagsOK.of_words {st st' : Store} {wk : Wk} {ws ws' : List (BitVec 64)} (h : NameFlagsOK st wk ws)
    (hwk : WkNames st wk) (hx : st.Ext st')
    (hold : ∀ n v, st.node? n = some (.n v) → ws'.getD (n + 2) 0#64 = ws.getD (n + 2) 0#64)
    (hnew : ∀ n v, st'.node? n = some (.n v) → st.node? n = none → ws'.getD (n + 2) 0#64 = 0#64) :
    NameFlagsOK st' wk ws' := by
  intro n v hn
  cases hs : st.node? n with
  | none => rw [hnew n v hn hs]; exact nflagW_zero hwk hs
  | some w =>
    have hw' := ConLecheX86.Prove.Env.node_ext hx hs
    rw [hn] at hw'
    have hwv : w = .n v := (Option.some.inj hw').symm
    subst hwv
    rw [hold n v hs]; exact h n v hs

/-- A store step keeps an old name node's word 2. -/
theorem w2_storeStep {st st' : Store} {img img' : StoreImg} (hok : StoreImgOK st img) (hs : StoreStep st st' img img')
    {n : Handle} {v : NodeN} (hn : st.node? n = some (.n v)) : img'.ws.getD (n + 2) 0#64 = img.ws.getD (n + 2) 0#64 := by
  have hlt := ConLecheX86.Prove.Env.name_word_lt_top hok.wf hn
  exact hs.1.old (n + 2) (by rw [hok.top]; exact hlt)

/-- A name node a store step makes has word 2 = 0. -/
theorem w2_new_storeStep {st st' : Store} {img img' : StoreImg} (hs : StoreStep st st' img img')
    {n : Handle} {v : NodeN} (hn : st'.node? n = some (.n v)) (hn0 : st.node? n = none) :
    img'.ws.getD (n + 2) 0#64 = 0#64 := by
  have hn' : (st'.nodes[n]?).map Entry.node = some (.n v) := hn
  have hn0' : (st.nodes[n]?).map Entry.node = none := hn0
  rw [Option.map_eq_some_iff] at hn'
  rw [Option.map_eq_none_iff] at hn0'
  obtain ⟨ent, hent, hnode⟩ := hn'
  exact hs.2.1 n ent hent hn0' 2 (by rw [hnode]; exact List.mem_singleton.mpr rfl)

theorem NameFlagsOK.of_step {st st' : Store} {img img' : StoreImg} {wk : Wk} (h : NameFlagsOK st wk img.ws)
    (hwk : WkNames st wk) (hok : StoreImgOK st img) (hx : st.Ext st') (hs : StoreStep st st' img img') :
    NameFlagsOK st' wk img'.ws :=
  h.of_words hwk hx (fun _ _ hn => w2_storeStep hok hs hn) (fun _ _ hn hn0 => w2_new_storeStep hs hn hn0)

/-! ## Exact operation flags -/

def NameFlagsX (st : Store) (fe : EnvV) (ws : List (BitVec 64)) : Prop :=
  ∀ (c : Handle) (v : NodeN), st.node? c = some (.n v) → ∀ op : ConLeche.Cached.NatBinOp,
    ConLecheX86.Model.M3c.natBinOpOfH? fe c = some op ↔ (ws.getD (c + 2) 0 >>> 32).toNat % 32 = op.ctorIdx + 9

/-- A handle that is no node of the store is none of the well-known names. -/
theorem ne_wk_of_none {st : Store} {wk : Wk} (hwk : WkNames st wk) {n : Handle} (hn : st.node? n = none) :
    ∀ k : WkN, (n == wk.get k) = false := by
  intro k
  obtain ⟨v, hv⟩ := hwk k
  cases hb : (n == wk.get k) with
  | false => rfl
  | true =>
    have he : n = wk.get k := by simpa using hb
    rw [← he, hn] at hv; cases hv

/-- The operation test answers `none` at a handle that is none of the well-known names. -/
theorem natBinOpOfH?_none {fe : EnvV} {c : Handle} (hne : ∀ k : WkN, (c == fe.wk.get k) = false) :
    ConLecheX86.Model.M3c.natBinOpOfH? fe c = none := by
  simp [ConLecheX86.Model.M3c.natBinOpOfH?, ConLecheX86.Model.M3c.wkIs, nameIs, hne]

/-- The operation test reads only the view's well-known names. -/
theorem natBinOpOfH?_wk {fe fe' : EnvV} (hw : fe'.wk = fe.wk) (c : Handle) :
    ConLecheX86.Model.M3c.natBinOpOfH? fe' c = ConLecheX86.Model.M3c.natBinOpOfH? fe c := by
  unfold ConLecheX86.Model.M3c.natBinOpOfH? ConLecheX86.Model.M3c.wkIs nameIs
  rw [hw]

/-- Exact flags at another view with the same well-known names (an overlay push or pop). -/
theorem NameFlagsX.of_wk {st : Store} {fe fe' : EnvV} {ws : List (BitVec 64)} (h : NameFlagsX st fe ws)
    (hw : fe'.wk = fe.wk) : NameFlagsX st fe' ws := by
  intro c v hn op
  rw [natBinOpOfH?_wk hw c]
  exact h c v hn op

/-- **Exact flags across a change of the image**: an old name node keeps its word 2, a new name node's word 2 is 0
(flag 0, and it is no well-known name, so the test answers `none`). -/
theorem NameFlagsX.of_words {st st' : Store} {fe : EnvV} {ws ws' : List (BitVec 64)} (h : NameFlagsX st fe ws)
    (hwk : WkNames st fe.wk) (hx : st.Ext st')
    (hold : ∀ n v, st.node? n = some (.n v) → ws'.getD (n + 2) 0#64 = ws.getD (n + 2) 0#64)
    (hnew : ∀ n v, st'.node? n = some (.n v) → st.node? n = none → ws'.getD (n + 2) 0#64 = 0#64) :
    NameFlagsX st' fe ws' := by
  intro c v hn op
  cases hs : st.node? c with
  | none =>
    rw [natBinOpOfH?_none (ne_wk_of_none hwk hs)]
    have h0 : ws'.getD (c + 2) 0 = 0 := hnew c v hn hs
    have hz : ((0 : BitVec 64) >>> 32).toNat = 0 := by rw [BitVec.toNat_ushiftRight]; rfl
    rw [h0, hz]
    simp only [reduceCtorEq, false_iff, Nat.zero_mod]
    all_goals omega
  | some w =>
    have hw' := ConLecheX86.Prove.Env.node_ext hx hs
    rw [hn] at hw'
    have hwv : w = .n v := (Option.some.inj hw').symm
    subst hwv
    have e : ws'.getD (c + 2) 0 = ws.getD (c + 2) 0 := hold c v hs
    rw [e]; exact h c v hs op

theorem NameFlagsX.of_step {st st' : Store} {img img' : StoreImg} {fe : EnvV} (h : NameFlagsX st fe img.ws)
    (hwk : WkNames st fe.wk) (hok : StoreImgOK st img) (hx : st.Ext st') (hs : StoreStep st st' img img') :
    NameFlagsX st' fe img'.ws :=
  h.of_words hwk hx (fun _ _ hn => w2_storeStep hok hs hn) (fun _ _ hn hn0 => w2_new_storeStep hs hn hn0)

/-! ## Declaration words -/

private theorem node_of_viewN' {st : Store} {h : Handle} {w : NodeN} (hv : st.viewN? h = some w) :
    st.node? h = some (.n w) := by
  unfold Store.viewN? at hv
  split at hv
  · rename_i v hn
    cases hv
    exact hn
  · cases hv

private theorem viewN_of_decodeN' {st : Store} {h : Handle} (hd : (st.decodeN h).isSome = true) :
    ∃ w, st.viewN? h = some w := by
  cases hv : st.viewN? h with
  | none =>
    have h0 : st.decodeN h = none := by rw [Store.decodeN.eq_def, hv]
    rw [h0] at hd
    cases hd
  | some w => exact ⟨w, rfl⟩

/-- A name node of a well-formed store decodes. -/
theorem decodeN_of_node {st : Store} (hwf : st.WF) {h : Handle} {v : NodeN} (hn : st.node? h = some (.n v)) :
    (st.decodeN h).isSome = true := by
  have hn' : (st.nodes[h]?).map Entry.node = some (.n v) := hn
  rw [Option.map_eq_some_iff] at hn'
  obtain ⟨ent, hent, hnode⟩ := hn'
  have hd := hwf.decodes h ent hent
  rw [hnode] at hd
  exact hd

/-- **Declaration words across a change of the image**: an old name node keeps its word 2 and its declaration
number; a new name node has word 2 = 0 and no declaration. -/
theorem _root_.ConLecheX86.Prove.Store.DeclWordOK.of_words {st st' : Store} {ws ws' : List (BitVec 64)} (h : DeclWordOK st ws) (hwf : st.WF)
    (hdn : ∀ g : Handle, st.declOf g ≠ 0 → ∃ v, st.node? g = some (.n v)) (hx : st.Ext st')
    (hd : st'.decl = st.decl)
    (hold : ∀ n v, st.node? n = some (.n v) → ws'.getD (n + 2) 0#64 = ws.getD (n + 2) 0#64)
    (hnew : ∀ n v, st'.node? n = some (.n v) → st.node? n = none → ws'.getD (n + 2) 0#64 = 0#64) :
    DeclWordOK st' ws' := by
  intro g hg
  obtain ⟨w, hw⟩ := viewN_of_decodeN' hg
  have hn' : st'.node? g = some (.n w) := node_of_viewN' hw
  rw [ConLecheX86.Prove.Env.declOf_eq hd g]
  cases hs : st.node? g with
  | none =>
    rw [hnew g w hn' hs]
    have hd0 : st.declOf g = 0 := by
      cases hz : st.declOf g with
      | zero => rfl
      | succ m =>
        obtain ⟨u, hu⟩ := hdn g (by omega)
        rw [hs] at hu; cases hu
    rw [hd0]
    simp
  | some u =>
    have hu' := ConLecheX86.Prove.Env.node_ext hx hs
    rw [hn'] at hu'
    have huv : u = .n w := (Option.some.inj hu').symm
    subst huv
    rw [hold g w hs]
    exact h g (decodeN_of_node hwf hs)

theorem _root_.ConLecheX86.Prove.Store.DeclWordOK.of_step {st st' : Store} {img img' : StoreImg} (h : DeclWordOK st img.ws)
    (hdn : ∀ g : Handle, st.declOf g ≠ 0 → ∃ v, st.node? g = some (.n v)) (hok : StoreImgOK st img)
    (hx : st.Ext st') (hs : StoreStep st st' img img') : DeclWordOK st' img'.ws :=
  h.of_words hok.wf hdn hx (by first | exact hs.2.2 | exact hs.2.2.1) (fun _ _ hn => w2_storeStep hok hs hn)
    (fun _ _ hn hn0 => w2_new_storeStep hs hn hn0)

/-! ## The step -/

theorem envRep_of_storeStep {fe : EnvV} {st st' : Store} {img img' : StoreImg} {e : EnvImg}
    (hr : EnvRep st fe img e) (hok : StoreImgOK st img) (hx : st.Ext st') (hs : StoreStep st st' img img') :
    EnvRep st' fe img' e := by
  have hg := hs.grow
  have hc := hs.fresh
  have hd : st'.decl = st.decl := hs.decl'
  refine EnvRep.of_step hok hr hx hd hg ?_
  intro h v hn hn0
  have hn' : (st'.nodes[h]?).map Entry.node = some (.n v) := hn
  have hn0' : (st.nodes[h]?).map Entry.node = none := hn0
  rw [Option.map_eq_some_iff] at hn'
  rw [Option.map_eq_none_iff] at hn0'
  obtain ⟨ent, hent, hnode⟩ := hn'
  have h2 := hc h ent hent hn0' 2 (by rw [hnode]; exact List.mem_singleton.mpr rfl)
  have h2' : img'.ws.getD (h + 2) 0 = 0 := h2
  show fld (img'.ws.getD (h + 2) 0) 0 32 = 0
  rw [h2']
  rfl

structure EnvOKW (fe : EnvV) (st : Store) (img : StoreImg) (e : EnvImg) : Prop where
  rep : EnvRep st fe img e
  names : NamesOK st fe
  types : FoundTypes st fe
  tctors : TableCtors st fe
  lives : FoundLives st fe
  tbodies : TableBodies st fe
  decs : FoundDecs st fe
  flags : NameFlagsOK st fe.wk img.ws
  wkN : WkNames st fe.wk
  envDec : EnvDec st fe
  /-- the names' declaration words -/
  decls : DeclWordOK st img.ws
  /-- the exact flags of the operation names -/
  flagsX : NameFlagsX st fe img.ws
  /-- THE OVERLAY DECODES: every constant on the overlay decodes, as `EnvDec` says of the table -/
  ovlDec : OvlDec st fe

/-- A declared handle lies below the top: it is a
name node (`EnvRep.decl_name`). -/
theorem EnvOKW.declLive {fe : EnvV} {st : Store} {img : StoreImg} {e : EnvImg} (h : EnvOKW fe st img e)
    (hwf : st.WF) : ∀ g : Handle, st.declOf g ≠ 0 → g < st.top := by
  intro g hg
  obtain ⟨v, hv⟩ := h.rep.decl_name g hg
  exact Nat.lt_of_le_of_lt (Nat.le_add_right g 2) (ConLecheX86.Prove.Env.name_word_lt_top hwf hv)

/-- **A store step keeps the environment part.** -/
theorem EnvOKW.of_step {fe : EnvV} {st st' : Store} {img img' : StoreImg} {e : EnvImg}
    (h : EnvOKW fe st img e) (hok : StoreImgOK st img) (hx : st.Ext st') (hs : StoreStep st st' img img') :
    EnvOKW fe st' img' e where
  rep := envRep_of_storeStep h.rep hok hx hs
  names := h.names.of_step hx hs.decl'
  types := h.types.of_step hx hs.decl'
  tctors := h.tctors.of_step hx hs.decl'
  lives := h.lives.of_step hx hs.decl'
  tbodies := h.tbodies.of_step hx hs.decl'
  decs := h.decs.of_step hx hs.decl'
  flags := h.flags.of_step h.wkN hok hx hs
  wkN := h.wkN.ext hx
  envDec := h.envDec.of_step hx
  decls := h.decls.of_step h.rep.decl_name hok hx hs
  flagsX := h.flagsX.of_step h.wkN hok hx hs
  ovlDec := h.ovlDec.of_ext hx

def KView.withEnv [XHost] (W : KView) : KView :=
  { W with
    Env := EnvImg
    envCells := fun S _ e => EnvCells S e
    envOK := EnvOKW
    envAcc := fun _ _ e => EnvAcc e
    env_step := fun {_ _ _ _ _ _} hr hok hx hs => EnvOKW.of_step hr hok hx hs
    envG := ConLecheX86.Prove.Env.EnvGrow
    envG_refl := ConLecheX86.Prove.Env.EnvGrow.refl
    envG_trans := fun h1 h2 => ConLecheX86.Prove.Env.EnvGrow.trans h1 h2 }

section
variable [XHost] (W : KView)

theorem KView.withEnv_Env : (KView.withEnv W).Env = EnvImg := rfl
theorem KView.withEnv_envCells (S B : BitVec 64) (e : EnvImg) :
    (KView.withEnv W).envCells S B e = EnvCells S e := rfl
theorem KView.withEnv_envOK (fe : EnvV) (st : Store) (img : StoreImg) (e : EnvImg) :
    (KView.withEnv W).envOK fe st img e = EnvOKW fe st img e := rfl
theorem KView.withEnv_envAcc (S B : BitVec 64) (e : EnvImg) :
    (KView.withEnv W).envAcc S B e = EnvAcc e := rfl

end

end ConLecheX86.Prove.F7
