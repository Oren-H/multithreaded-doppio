import ConLecheX86.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.QuotAt
import ConLecheX86.Prove.Env.LitRes
import ConLecheX86.Prove.Env.Step
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.Prove.Env.Push
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86Text.G6b1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Env.InstallQuot

open ConLecheX86.Prove.Env.QuotAt

theorem code_eq_text : code = ConLecheX86.Text.G6b1.fn.env_install_quot := by rfl

/-! ## The ghost values and the cells -/

structure Args (V : Tables) where
  st : Store
  img : StoreImg
  vi : V.Img
  E : EnvT
  wk : Wk
  e : EnvImg
  d : F1.Decl.DeclImg
  hs : List (BitVec 32)
  lr : BitVec 64
  j : Nat
  r : DeclH
  q : QuotKind
  cv : CValH

/-- The H area holds the well-known names: slot `k.idx` is `wk.get k`. -/
def HOK (wk : Wk) (hs : List (BitVec 32)) : Prop :=
  ∀ k : WkN, k.idx < hs.length ∧ (hs.getD k.idx 0#32).toNat = wk.get k

/-- The cells, with the store image `img`, the other tables' image `vi` and the ENV image `e` given. -/
def CellsAt (V : Tables) (x : Args V) (B S : BitVec 64) (img : StoreImg) (vi : V.Img) (e : EnvImg) : SepProp :=
  StoreCells B S img ∗ V.cells S vi ∗ EnvCells S e ∗ ((S + 704#64) ↦₆₄ x.lr) ∗ X86WP.Heap.pointsToWords32 (S + 8192#64) x.hs ∗
    F1.Decl.DeclCells S x.d

/-- The cells at entry. -/
abbrev Cells (V : Tables) (x : Args V) (B S : BitVec 64) : SepProp := CellsAt V x B S x.img x.vi x.e

/-- What the caller gives besides the registers (quotM's three checks passed: only the pin hit is used). -/
structure Stat (V : Tables) (x : Args V) : Prop where
  img : StoreImgOK x.st x.img
  vok : V.ok x.st x.img x.vi
  env : EnvRep x.st (EnvV.ofT x.E x.wk) x.img x.e
  wk : WkOK x.st x.wk
  hok : HOK x.wk x.hs
  rcd : F1.Decl.RecAt x.d.dw x.d.bw x.d.top x.j x.r
  kind : x.r = .quotDecl x.q x.cv ∨ (x.q = .sound ∧ x.r = .axiomDecl x.cv)
  hit : quotPinHitH x.st x.q x.cv = some true
  jlt : 4 * x.j + 4 ≤ x.d.dw.length
  dgeom : x.d.db.toNat + 8 * x.d.dw.length < 2 ^ 64
  top_le : x.d.top ≤ x.d.bw.length
  bw_cap : x.d.bw.length ≤ 2 ^ 32

def ArgsOK (V : Tables) (x : Args V) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.j) ∧ t.regs.rsi.toBitVec.toNat = F1.Decl.quotCode x.q ∧
    Stat V x

/-! ## The post -/

def PushOK (img1 : StoreImg) (e : EnvImg) (c : CInfoH) (img2 : StoreImg) (e2 : EnvImg) : Prop :=
  img2 = { img1 with ws := setNW img1.ws c.cv.name e.et } ∧
  e2.eb = e.eb ∧ e2.ews.length = e.ews.length ∧ e2.off = e.off ∧ e2.ob = e.ob ∧ e2.ows = e.ows ∧ e2.n = e.n ∧
  e2.mb = e.mb ∧ e2.mws = e.mws ∧ e2.rb = e.rb ∧ e2.rws = e.rws ∧ e2.rt = e.rt ∧
  AgreeBelow e.ews e2.ews e.et ∧ e2.et = e.et + crecSize e2.ews e.et ∧ e2.et ≤ e.ews.length ∧
  CRecOK e2.ews e2.et e.et c ∧ c5Of e2.ews e.et = 0 ∧
    (Laid.LaidOut e2.ews e.et c ∧ (kindOf e2.ews e.et = 3 → u32At e2.ews (e.et + 2) 1 = 0) ∧
      (kindOf e2.ews e.et = 6 → (Laid.rulesExtent e2.ews e.et).2 ≠ 0))

theorem thm0_of_crec {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : ckOf c ≠ 3) : kindOf ws o = 3 → u32At ws (o + 2) 1 = 0 :=
  fun h => absurd (hc.kind.symm.trans h) hk

theorem rz_of_crec {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : ckOf c ≠ 6) : kindOf ws o = 6 → (Laid.rulesExtent ws o).2 ≠ 0 :=
  fun h => absurd (hc.kind.symm.trans h) hk

/-- The same for a REC with rules: its rules' count word is their number (`KindAt`). -/
theorem rz_of_rec {ws : List (BitVec 64)} {lim o : Nat} {v : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} (hc : CRecOK ws lim o (.recInfo v mI rP isK rules)) (hr : rules ≠ []) :
    kindOf ws o = 6 → (Laid.rulesExtent ws o).2 ≠ 0 := by
  intro _
  have hk := hc.2.2.2.2
  simp only [KindAt] at hk
  have hl := hk.2.2.2.2.1
  show 2 * fld (ws.getD (o + 4) 0) 0 32 ≠ 0
  rw [hl]
  cases rules with
  | nil => exact absurd rfl hr
  | cons a l => simp

/-- **GrowsW's fire conjunct at a `PushOK` install**: the one record the
install adds (index `|e.off|` of `e.off ++ [e.et]`) owes no fire fact, for every word list that agrees with the
post's words below the new top and every store, since it is no zero-rule REC (the eighteenth conjunct's third
half; its tile is at least 6 words, so its kind byte and rules word lie below `e2.et`). -/
theorem PushOK.fireDead_new {img1 : StoreImg} {e : EnvImg} {c : CInfoH} {img2 : StoreImg} {e2 : EnvImg}
    (h : PushOK img1 e c img2 e2) :
    ∀ k o, e.off.length ≤ k → (e.off ++ [e.et])[k]? = some o →
      ∀ (ws : List (BitVec 64)) (s : Store), (∀ j, j < e2.et → ws.getD j 0#64 = e2.ews.getD j 0#64) →
        Laid.FireDead ws s o := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, het, -, -, -, hL, -, hrz⟩ := h
  exact Laid.FireDead.push_new hrz (by have := hL.1.1; omega)

def installPostL (img1 : StoreImg) (x_e : EnvImg) (c : CInfoH) (lr : BitVec 64) (hs : List (BitVec 32))
    (B S : BitVec 64) : SepProp :=
  ∃∗ img2 : StoreImg, ∃∗ e2 : EnvImg, ⌜PushOK img1 x_e c img2 e2⌝ ∗
    (StoreCells B S img2 ∗ EnvCells S e2 ∗ ((S + 704#64) ↦₆₄ LitRes.litWord lr img2.ws hs c.cv.name) ∗
      X86WP.Heap.pointsToWords32 (S + 8192#64) hs)

/-- What a return says: `quotAtH` made `c` on `st1` (store image `img1`, grown from the entry's), the name is not
declared (installBasisH's test), and the install's post; the other tables and DECL handed back. -/
def QPost (V : Tables) (x : Args V) (B S : BitVec 64) : SepProp :=
  ∃∗ c : CInfoH, ∃∗ st1 : Store, ∃∗ img1 : StoreImg, ∃∗ vi1 : V.Img,
    ⌜quotAtH x.st x.q x.cv = some (c, st1) ∧ StoreImgOK st1 img1 ∧ V.ok st1 img1 vi1 ∧ V.acc S vi1 ∧
      Grow x.img img1 ∧ x.E.declared st1 c.cv.name = false ∧
      EnvRep st1 (EnvV.ofT x.E x.wk) img1 x.e⌝ ∗
    (V.cells S vi1 ∗ F1.Decl.DeclCells S x.d ∗ installPostL img1 x.e c x.lr x.hs B S)

variable [XHost]

/-- The access facts: the store's (arena, state block, hot tables), the other tables', ENV's, DECL's, the H area. -/
def AccOK (V : Tables) (x : Args V) (B S : BitVec 64) : Prop :=
  StoreAcc B S x.img ∧ V.acc S x.vi ∧ EnvAcc x.e ∧ F1.Decl.DeclAcc S x.d ∧ RdOK (S + 8192#64) (4 * x.hs.length)

/-- **The contract of `env_install_quot`** (System V; it calls the makers `st_mk_lparam`, `st_mk_bvar`, `st_mk_app`,
`st_mk_lam` and tail-jumps to `env_install_cv` or `env_lit_res`). -/
def installQuotC (V : Tables) : Contract (Args V) where
  pre x t := Cells V x t.regs.r15.toBitVec t.regs.r14.toBitVec
  args x t := ArgsOK V x t
  post x t _ := QPost V x t.regs.r15.toBitVec t.regs.r14.toBitVec
  ends _ t a s := GiveUpAt t a s
  acc x t := AccOK V x t.regs.r15.toBitVec t.regs.r14.toBitVec

/-- The stack reservation: four pushes and seven 8-byte slots (88 bytes), then a call's return address (8); the
makers use no stack. -/
abbrev D : Nat := 96

/-! ## The spine of the type -/

/-- The handle after `i` steps down the forallE spine of `h` (`none` when a non-forallE is met). -/
def spineAt (st : Store) : Nat → Handle → Option Handle
  | 0, h => some h
  | n + 1, h => match st.viewE? h with
    | some (.forallE _ b) => spineAt st n b
    | _ => none

/-- The first six makers of the rule's rhs (`quotRuleM` without the outer lambdas): the fire level, the three
bvars, the app, the inner lambda. -/
def quotHeadM (st : Store) (p0 : Handle) (n : Nat) : Option (Handle × Handle × Store) := do
  let (lp, st1) ← st.mkLParam p0
  let (b1, st2) ← st1.mkBVar (n - 1)
  let (b3, st3) ← st2.mkBVar (n - 3)
  let (b0, st4) ← st3.mkBVar 0
  let (ap, st5) ← st4.mkApp b3 b0
  let (l, st6) ← st5.mkLam b1 ap
  pure (lp, l, st6)

/-! ## The cut table -/

/-- The cuts: the entry (the dispatch on `esi`), the five slot arms' labels, the two list copies, the spine loop
(ghost: the seven slot words) and the lambda loop (ghost: the slots, the fire level and the inner lambda, the store
after the first six makers, and the current store with its images). -/
inductive Cut (V : Tables) where
  | entry | ctor | sound | type | recA
  | tcopy (img1 : StoreImg) (ews : List (BitVec 64))
  | dom (sl : List (BitVec 64))
  | lam (sl : List (BitVec 64)) (lp l : Handle) (st6 stc : Store) (imgc : StoreImg) (vic : V.Img)
  | rcopy (sl : List (BitVec 64)) (c : CInfoH) (st7 : Store) (img7 : StoreImg) (vi7 : V.Img)
      (ews : List (BitVec 64))

/-- What every cut keeps: `r14`, `r15`, DF, the machine constants. -/
def Base (t s : MachineData) : Prop :=
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The registers at a cut before the pushes: the entry's stack, the callee-saved registers, the access facts. -/
def Top (V : Tables) (x : Args V) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ Base t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    s.regs.rdi.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.j) ∧ Stat V x ∧
    AccOK V x t.regs.r15.toBitVec t.regs.r14.toBitVec ∧ StackAt D s.regs.rsp.toBitVec

def Low (V : Tables) (x : Args V) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64 ∧ Base t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
    StackAt D t.regs.rsp.toBitVec ∧ Stat V x ∧ AccOK V x t.regs.r15.toBitVec t.regs.r14.toBitVec ∧
    (x.q = .lift ∨ x.q = .ind) ∧ x.r = .quotDecl x.q x.cv ∧
    s.regs.r12.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.j) ∧ s.regs.r13.toBitVec.toNat = recN x.q

/-- The memory after the pushes: the return cell, the four saved words, the seven slots `sl`, the call slot, the
cells (with the given images) and the caller's frame. -/
def LowMem (V : Tables) (x : Args V) (R : SepProp) (ra : Int64) (t s : MachineData) (sl : List (BitVec 64))
    (img : StoreImg) (vi : V.Img) (e : EnvImg) : SepProp :=
  ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄* sl) ∗
    memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    (CellsAt V x t.regs.r15.toBitVec t.regs.r14.toBitVec img vi e ∗ R)

def lpsOff (V : Tables) (x : Args V) : Nat := (x.d.dw.getD (4 * x.j + 1) 0#64).toNat / 2 ^ 32

def lpsAddr (V : Tables) (x : Args V) : BitVec 64 := x.d.bb + BitVec.ofNat 64 (8 * lpsOff V x)

/-- The CREC's address `S_ENV_TOP` at entry. -/
def topAddr (e : EnvImg) : BitVec 64 := e.eb + BitVec.ofNat 64 (8 * e.et)

def Copied (bw ews : List (BitVec 64)) (lo o i : Nat) : Prop :=
  ∀ m, m < i → Env.u32At ews (o + 6) m = F1.Decl.u32At bw lo m

def TypeWords (ews : List (BitVec 64)) (o p name ty : Nat) : Prop :=
  let wl := (p + 2) / 2
  let a := o + 6 + wl
  ews.getD o 0 = pack 4 (wl + 2 + 6) ∧ ews.getD (o + 1) 0 = pack name (o + 6) ∧
    ews.getD (o + 2) 0 = BitVec.ofNat 64 ty ∧ ews.getD (o + 3) 0 = 0#64 ∧ ews.getD (o + 4) 0 = pack a (a + 1) ∧
    ews.getD (o + 5) 0 = 0#64 ∧ ews.getD a 0 = 0#64 ∧ ews.getD (a + 1) 0 = 0#64

def RecWords (ews : List (BitVec 64)) (o p name ty n qmk rhs lp : Nat) : Prop :=
  let wl := (p + 2) / 2
  let r := o + 6 + wl
  ews.getD o 0 = pack 6 (wl + 4 + 6) ∧ ews.getD (o + 1) 0 = pack name (o + 6) ∧
    ews.getD (o + 2) 0 = BitVec.ofNat 64 ty ∧ ews.getD (o + 3) 0 = pack n n ∧ ews.getD (o + 4) 0 = pack 1 r ∧
    ews.getD (o + 5) 0 = 0#64 ∧ ews.getD r 0 = pack qmk 1 ∧ ews.getD (r + 1) 0 = pack rhs (r + 2) ∧
    ews.getD (r + 2) 0 = pack 2 1 ∧ ews.getD (r + 3) 0 = BitVec.ofNat 64 lp

def envWith (e : EnvImg) (ews : List (BitVec 64)) (et' : Nat) : EnvImg := { e with ews := ews, et := et' }

def CopyRegs (V : Tables) (x : Args V) (s : MachineData) (ews : List (BitVec 64)) (W : Prop) : Prop :=
  s.regs.rsi.toBitVec = lpsAddr V x ∧ s.regs.rax.toBitVec = topAddr x.e ∧
    s.regs.r8.toBitVec.toNat = x.cv.lps.length + 1 ∧ s.regs.r9.toBitVec.toNat < x.cv.lps.length + 1 ∧
    ews.length = x.e.ews.length ∧ AgreeBelow x.e.ews ews x.e.et ∧ W ∧
    x.e.et + 6 + (x.cv.lps.length + 2) / 2 ≤ x.e.ews.length ∧
    Copied x.d.bw ews (lpsOff V x) x.e.et s.regs.r9.toBitVec.toNat

variable (V : Tables) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData)

def cuts : Cuts (Cut V) where
  lab
    | .entry => "env_install_quot" | .ctor => "env_install_quot__ctor" | .sound => "env_install_quot__sound"
    | .type => "env_install_quot__type" | .recA => "env_install_quot__rec"
    | .tcopy .. => "env_install_quot__tcopy" | .dom .. => "env_install_quot__dom"
    | .lam .. => "env_install_quot__lam" | .rcopy .. => "env_install_quot__rcopy"
  pre
    | .entry => fun s => Top V x t s ∧ s.regs.rsi.toBitVec.toNat = F1.Decl.quotCode x.q
    | .ctor => fun s => Top V x t s ∧ x.q = .ctor
    | .sound => fun s => Top V x t s ∧ x.q = .sound
    | .type => fun s => Top V x t s ∧ x.q = .type
    | .recA => fun s => Top V x t s ∧ (x.q = .lift ∨ x.q = .ind) ∧ s.regs.rsi.toBitVec.toNat = recN x.q
    | .tcopy img1 ews => fun s => Top V x t s ∧ x.q = .type ∧ x.r = .quotDecl x.q x.cv ∧
        img1 = { x.img with ws := setNW x.img.ws x.cv.name x.e.et } ∧
        x.E.declared x.st x.cv.name = false ∧ x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 2 ≤ x.e.ews.length ∧
        CopyRegs V x s ews (TypeWords ews x.e.et x.cv.lps.length x.cv.name x.cv.type)
    | .dom sl => fun s => Low V x t s ∧ sl.length = 7 ∧
        s.regs.rbx.toBitVec = lpsAddr V x ∧ x.cv.lps ≠ [] ∧
        ∃ i ds h, i < recN x.q ∧ s.regs.rcx.toBitVec.toNat = i ∧ s.regs.rax.toBitVec.toNat = h ∧
          spineDoms x.st i x.cv.type = some ds ∧ spineAt x.st i x.cv.type = some h ∧
          (x.st.decodeE h).isSome ∧ ∀ m, m < i → sl.getD m 0#64 = BitVec.ofNat 64 (ds.getD m 0)
    | .lam sl lp l st6 stc imgc vic => fun s => Low V x t s ∧ sl.length = 7 ∧
        ∃ ds p0 m, spineDoms x.st (recN x.q) x.cv.type = some ds ∧ x.cv.lps.head? = some p0 ∧
          quotHeadM x.st p0 (recN x.q) = some (lp, l, st6) ∧ sl.getD 5 0#64 = BitVec.ofNat 64 lp ∧
          (∀ m, m < recN x.q → sl.getD m 0#64 = BitVec.ofNat 64 (ds.getD m 0)) ∧
          1 ≤ m ∧ m ≤ recN x.q ∧ s.regs.rbp.toBitVec.toNat = m ∧
          lamsM st6 (ds.drop m) l = some (s.regs.rbx.toBitVec.toNat, stc) ∧
          StoreImgOK stc imgc ∧ V.ok stc imgc vic ∧ V.acc t.regs.r14.toBitVec vic ∧ Grow x.img imgc ∧
          x.st.Ext stc ∧ stc.decl = x.st.decl ∧ EnvRep stc (EnvV.ofT x.E x.wk) imgc x.e
    | .rcopy sl c st7 img7 vi7 ews => fun s => Low V x t s ∧ sl.length = 7 ∧
        quotAtH x.st x.q x.cv = some (c, st7) ∧ c.cv = x.cv ∧ StoreImgOK st7 img7 ∧ V.ok st7 img7 vi7 ∧
        V.acc t.regs.r14.toBitVec vi7 ∧ Grow x.img img7 ∧ EnvRep st7 (EnvV.ofT x.E x.wk) img7 x.e ∧
        x.E.declared st7 x.cv.name = false ∧
        ∃ rhs lp, c = recCI x.q x.cv (x.wk.get .quotMkName) lp rhs ∧ rhs < 2 ^ 32 ∧ lp < 2 ^ 32 ∧
          x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 4 ≤ x.e.ews.length ∧
          CopyRegs V x s ews (RecWords ews x.e.et x.cv.lps.length x.cv.name x.cv.type (recN x.q)
            (x.wk.get .quotMkName) rhs lp)
  mem
    | .entry | .ctor | .sound | .type | .recA => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗ (Cells V x t.regs.r15.toBitVec t.regs.r14.toBitVec ∗ R))
    | .tcopy img1 ews => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
        (CellsAt V x t.regs.r15.toBitVec t.regs.r14.toBitVec img1 x.vi
          (envWith x.e ews (x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 2)) ∗ R))
    | .dom sl => fun s => SepProp.Satisfies (LowMem V x R ra t s sl x.img x.vi x.e)
    | .lam sl _ _ _ _ imgc vic => fun s => SepProp.Satisfies (LowMem V x R ra t s sl imgc vic x.e)
    | .rcopy sl _ _ img7 vi7 ews => fun s => SepProp.Satisfies (LowMem V x R ra t s sl
        { img7 with ws := setNW img7.ws x.cv.name x.e.et } vi7
        (envWith x.e ews (x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 4)))
  meas
    | .entry => fun _ => 2 ^ 200
    | .ctor | .sound | .type | .recA => fun _ => 2 ^ 190
    | .tcopy .. | .rcopy .. => fun s => s.regs.r8.toBitVec.toNat - s.regs.r9.toBitVec.toNat
    | .dom .. => fun s => 2 ^ 100 + (s.regs.r13.toBitVec.toNat - s.regs.rcx.toBitVec.toNat)
    | .lam .. => fun s => 2 ^ 80 + s.regs.rbp.toBitVec.toNat

end ConLecheX86.Prove.Env.InstallQuot
