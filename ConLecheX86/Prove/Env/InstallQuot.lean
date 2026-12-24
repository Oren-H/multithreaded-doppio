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

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Env.InstallQuot

open ConLecheX86.Prove.Env.QuotAt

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

variable [XHost]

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

/-! ## The cut table -/

/-- What every cut keeps: `r14`, `r15`, DF, the machine constants. -/
def Base (t s : MachineData) : Prop :=
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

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

variable (V : Tables) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData)

end ConLecheX86.Prove.Env.InstallQuot
