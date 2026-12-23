import ConLecheX86.Prove.F9.FlushInstTheM
import ConLecheX86.M6.PinsLinkNode

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)

namespace ConLecheX86.Prove.F9.FlushInst

/-- Tiling `[a, b)` reads only the nodes below `b`: a store that agrees on them is tiled the same. -/
theorem tiles_of_node_below {st st' : Store} {a b : Nat}
    (hk : ∀ h, h < b → st'.node? h = st.node? h) (ht : st.Tiles a b) : st'.Tiles a b := by
  induction ht with
  | refl a => exact .refl a
  | @step a b ent he hrest ih =>
    have hw := Node.words_pos ent.node
    have hle := ConLecheX86.Link.tiles_le hrest
    have hab : a < b := by omega
    have hn := hk a hab
    cases h' : st'.nodes[a]? with
    | none => simp [Store.node?, h', he] at hn
    | some ent' =>
      have hent : ent'.node = ent.node := by simpa [Store.node?, h', he] using hn
      refine .step ent' h' ?_
      rw [hent]
      first | exact ih hk | exact ih

section
variable [XHost] {O : Outer} (C : CapView O)

/-- **What every part of the flush keeps**: the promotion top does not go down, the decodes and the nodes below
the old top are kept, and `FlSemW`. `FlStoreW` without its last clause, with `FlSemW`. -/
def KeepW (σ : St) (g : DG O) (σ' : St) (g' : DG O) : Prop :=
  C.pt g.o ≤ C.pt g'.o ∧
    ConLecheX86.Link.Kept.DecKept σ.rs.store σ'.rs.store (fun h => decide (h < C.pt g.o)) ∧
    (∀ h, h < C.pt g.o → σ'.rs.store.node? h = σ.rs.store.node? h) ∧
    ConLecheX86.Prove.F9.ClCheckCap.FlSemW σ σ'

structure TiledW4 (σ : St) (g : DG O) : Prop where
  tiled : σ.rs.store.TiledTo (C.pt g.o)
  pos : 1 ≤ C.pt g.o
  pt_sb : C.pt g.o ≤ C.sb g.o
  sb_lt : C.sb g.o ≤ 2 ^ 32
  wkinl : WkInlBelow σ (C.pt g.o)
  pl_sb : C.pl g.o = C.sb g.o
  es_dvd : 8 ∣ (C.es g.o - g.w.env.eb).toNat
  ss_le : (C.es g.o - g.w.env.eb).toNat / 8 ≤ g.w.env.et
  env_fit : g.w.env.eb.toNat + 8 * g.w.env.ews.length < 2 ^ 64
  scan_below : ScanBelow σ g.w.env (scanW C g) (C.sb g.o)
  /-- no node between the promotion top and the scratch base (`TiledW.z_empty`; after the promotion the top is the
  promoted store's top, above which a well-formed store has no node) -/
  z_empty : ∀ h : Handle, C.pt g.o ≤ h → h < C.sb g.o → σ.rs.store.nodes[h]? = none
  /-- every constant's name is below the promotion top (`TiledW.names_low`) -/
  names_low : ∀ (k : Nat) (c : CInfoH), σ.env.consts[k]? = some c → c.cv.name < C.pt g.o
  /-- every record lies below the scan mark (after the promotion the mark is ENV's top), so `TiledW.fire_dead`
  holds with nothing to show -/
  off_below : ∀ (k o : Nat), g.w.env.off[k]? = some o → o < scanW C g
  /-- `TiledW.bools_low`: the empty level list and the two boolean constants are interned below the promotion
  top. The promotion ends here, so the zero step builds `TiledW.bools_low` from this field and its own node
  agreement (`BoolsLow.mono`); without it the zero step has nothing to build it from -/
  bools_low : ConLecheX86.Prove.Cap16.ZeroAfter.BoolsLow σ.rs.store σ.wk (C.pt g.o)
  /-- `TiledW.inl`: the two inline handles decode -/
  inl : ConLecheX86.Link.InlineOK σ.rs.store σ.inl.1 σ.inl.2
  /-- `TiledW.pins_low`: every pinned slot that decodes holds a handle below the promotion top -/
  pins_low : PinsLow g.w.hs (C.pt g.o)

end

section
variable [XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)

end

end ConLecheX86.Prove.F9.FlushInst
