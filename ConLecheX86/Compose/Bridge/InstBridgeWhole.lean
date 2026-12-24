import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.View.LitInstall
import ConLecheX86.Prove.View.RBitsInst

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Compose.Bridge.InstBridgeWhole

open ConLecheX86.Prove.F7 (KView NamesOK)
open ConLecheX86.Prove.F11.Blk (InstBridge)
open ConLecheX86.Prove.View (WholeLaws wholeKView KeptW keptCellsW keptOKW hOKW HOKW KeptOKW KeptMore
  LitBasisWk litResOK_of_litView)

variable [XHost]

/-! ## The named hypotheses -/

/-! ## The H area's three facts (`h_wk`) -/

omit [XHost] in
/-- A handle that decodes to a name is a NAME node of the store (`IsNameN`'s body). -/
theorem isNameN_of_decodeN {st : Store} {h : Handle} {N : ConLeche.Name} (hd : st.decodeN h = some N) :
    ∃ v, st.node? h = some (.n v) := by
  unfold Store.decodeN at hd
  unfold Store.viewN? at hd
  revert hd
  cases hn : st.node? h with
  | none => simp
  | some nd =>
    cases nd with
    | n v => exact fun _ => ⟨v, rfl⟩
    | e _ => simp
    | l _ => simp
    | ls _ => simp
    | s _ => simp
    | bs _ => simp

omit [XHost] in
/-- **The H area's three facts** of `InstBridge.h_wk`, from `HOKW`. -/
theorem h_wk_whole {fe : EnvV} {st : Store} {hs : List (BitVec 32)} (h : HOKW fe st hs) :
    ConLecheX86.Prove.Env.Block.WkSlots hs fe.wk ∧
      ConLecheX86.Prove.Env.Block.WkLitNames st fe.wk ∧ 101 ≤ hs.length :=
  ⟨fun k => (h.wk k).2,
    fun _ _ k _ => isNameN_of_decodeN (h.wkOK k),
    (h.wk .stringOfByteArrayName).1⟩

/-! ## What the install keeps -/

omit [XHost] in
/-- **The install only grows the store** (`instAll_same`: it changes no node, the top and the capacity). -/
theorem ext_instAll (wk : Wk) (cs : List CInfoH) (st : Store) (E : EnvT) :
    st.Ext (ConLecheX86.Prove.Env.Block.instAll wk cs (st, E)).1 :=
  let h := (ConLecheX86.Prove.Env.Block.instAll_same wk cs (st, E)).1
  ⟨fun _ _ hh => by rw [h.1]; exact hh, Nat.le_of_eq h.2.2.1.symm, h.2.2.2.1, ConLecheX86.Prove.Env.Block.instAll_ctx wk cs (st, E)⟩

omit [XHost] in
/-- The bvar table reads only `node?`, which the install keeps. -/
theorem bvarOK_instAll {st : Store} {E : EnvT} {wk : Wk} {cs : List CInfoH} {b : BvarImg}
    (h : BvarOK st b) : BvarOK (ConLecheX86.Prove.Env.Block.instAll wk cs (st, E)).1 b where
  len := h.len
  sound := fun i hi hne => by
    rw [ConLecheX86.Prove.Env.Block.instAll_node?]; exact h.sound i hi hne
  complete := fun hdl i hn => by
    rw [ConLecheX86.Prove.Env.Block.instAll_node?] at hn; exact h.complete hdl i hn

omit [XHost] in
/-- **The H area's meaning survives the install**, at the view after it: `HOKW` reads the view only through
`fe.wk`, and `EnvV.ofT` keeps it. -/
theorem hOKW_instAll {E E' : EnvT} {wk : Wk} {cs : List CInfoH} {st : Store} {hs : List (BitVec 32)}
    (h : hOKW (EnvV.ofT E wk) st hs) :
    hOKW (EnvV.ofT E' wk) (ConLecheX86.Prove.Env.Block.instAll wk cs (st, E)).1 hs :=
  let hx := ext_instAll wk cs st E
  { wk := h.wk
    wkOK := ConLecheX86.Link.WkOK.ext hx h.wkOK
    bi := ConLecheX86.Prove.F9.Pin.PinsOK.ext hx h.bi }

/-! ## The instance -/

end ConLecheX86.Compose.Bridge.InstBridgeWhole
