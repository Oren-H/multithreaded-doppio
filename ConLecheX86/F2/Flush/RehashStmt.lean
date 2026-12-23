import ConLecheX86.FlushCone.Prove.Cap16.RehashStage
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Flush.Rehash.Enter2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Decl (Iface Cells)
open ConLecheX86.Prove.F9.Flush (FlushI StageV partC)
open ConLecheX86.Cap16.BvarSweep (BvarView BvarOKBelow sweepScr M1)

namespace ConLecheX86.F2.Flush.Rehash

/-! ## What `cap_zero_words` asks of the four tables -/

structure ZeroOK2 (img : StoreImg2) (g : GenImg) : Prop where
  lg_app : 4 ≤ img.tapp.lg
  lg_lam : 4 ≤ img.tlam.lg
  lg_pi : 4 ≤ img.tpi.lg
  lg_gen : 3 ≤ g.lg
  al_app : img.tapp.base.toNat % 8 = 0
  al_lam : img.tlam.base.toNat % 8 = 0
  al_pi : img.tpi.base.toNat % 8 = 0
  al_gen : g.base.toNat % 8 = 0
  wrap_app : img.tapp.base.toNat + 4 * img.tapp.n ≤ 2 ^ 64
  wrap_lam : img.tlam.base.toNat + 4 * img.tlam.n ≤ 2 ^ 64
  wrap_pi : img.tpi.base.toNat + 4 * img.tpi.n ≤ 2 ^ 64
  wrap_gen : g.base.toNat + 8 * g.n ≤ 2 ^ 64

/-! ## What the scan leaves of the arena, on units -/

structure NodeCutF2 (st : Store) (P sb : Nat) (us us' : List (BitVec 32)) (h : Handle) : Prop where
  cache2 : ∀ n : NodeE, st.node? h = some (.e n) → (Node.e n).small = false → h + 4 < P →
    WordCutF sb (u64At us (h + 4)) (u64At us' (h + 4))
  /-- **T11**: unit `h + 4` of a level node, written at `cap_rehash__notexpr`; unit `h + 5` is
  never written. -/
  cache2lo : ∀ l : NodeL, st.node? h = some (.l l) → h + 4 < P →
    WordCutFLo sb (u64At us (h + 4)) (u64At us' (h + 4))
  cache3 : ∀ nm us0 : Handle, st.node? h = some (.e (.const nm us0)) → h + 6 < P →
    WordCutF sb (u64At us (h + 6)) (u64At us' (h + 6))

structure ArenaCut2 (st : Store) (P sb : Nat) (us us' : List (BitVec 32)) : Prop where
  len : us'.length = us.length
  high : ∀ j, P ≤ j → us'.getD j 0 = us.getD j 0
  /-- The licence, per unit: the text's writes are the units `h + 4`, `h + 5` of an expression node that is not
  12 bytes, unit `h + 4` of a level node, units `h + 6`, `h + 7` of a const node, each under `cmpq %r9`. -/
  low : ∀ j, j < P → HalfCut sb (us.getD j 0).toNat (us'.getD j 0).toNat
  /-- **The header unit of every live node is kept** (read by `ArenaOK2.node`'s `HdrOK` on `hdrAt` and by
  `PayloadOK2.natBit2`). The text never writes unit `h`. -/
  hdr : ∀ (h : Handle) (v : Node), st.node? h = some v → us'.getD h 0 = us.getD h 0
  /-- **Word 1 of every live node that is not 12 bytes is kept** (units `h + 2`, `h + 3`): the key word of a
  fixed node (`PayloadOK2.fixW2`), a chunk's length word, a big literal's link (`PayloadOK2.bigLink2`). -/
  w1 : ∀ (h : Handle) (v : Node), st.node? h = some v → v.small = false →
    u64At us' (h + 2) = u64At us (h + 2)
  /-- **Word 3 of a node whose word 3 is key is kept** (units `h + 6`, `h + 7`; `letE`, `proj`, `n.num`). -/
  w3 : ∀ (h : Handle) (v : Node), st.node? h = some v → genKey3 v = true →
    u64At us' (h + 6) = u64At us (h + 6)
  /-- **Every key word of a live chunk is kept** (`ChunkKeyAt2`): a big literal's from unit `h + 8`, a level list's
  and a string's from unit `h + 4`. -/
  chunk : ∀ (h : Handle) (v : Node), st.node? h = some v → genVar v = true →
    ∀ j, j < (genKeyWords v).length →
      u64At us' (h + 2 * (genOff v + 1 + j)) = u64At us (h + 2 * (genOff v + 1 + j))
  /-- **Word 2 of a live name node is kept** (units `h + 4`, `h + 5`: the declaration row's offset). A name's tag
  is above 20, so it never reaches the arms that write unit `h + 4`. -/
  decl : ∀ (h : Handle) (nm : NodeN), st.node? h = some (.n nm) → u64At us' (h + 4) = u64At us (h + 4)
  /-- **Word 3 of a live big literal is kept** (units `h + 6`, `h + 7`: `T_NAT`, read by `PayloadOK2.bigLink2`).
  Only `cap_rehash__const` (tag 4) writes unit `h + 6`. -/
  big : ∀ (h : Handle) (n : Nat), st.node? h = some (.e (.natLit n)) → 2 ^ 64 ≤ n →
    u64At us' (h + 6) = u64At us (h + 6)
  /-- **NEW: the header's high unit of a node that is not 12 bytes is kept**. The text never writes byte 4 of any node. -/
  hdrHi : ∀ (h : Handle) (v : Node), st.node? h = some v → v.small = false →
    us'.getD (h + 1) 0 = us.getD (h + 1) 0
  /-- **NEW: the two children of a 12-byte node are kept** (units `h + 1`, `h + 2`; `FieldsOK2`, and the key the
  hot table is probed with). With `hdr`, every unit of a 12-byte node is kept: `cap_rehash__bin` writes none, and the header comment's "zeroes OFF_T1" is not what the code does. -/
  kids : ∀ (h : Handle) (v : Node), st.node? h = some v → v.small = true →
    us'.getD (h + 1) 0 = us.getD (h + 1) 0 ∧ us'.getD (h + 2) 0 = us.getD (h + 2) 0
  nodes : ∀ h : Handle, NodeCutF2 st P sb us us' h

/-! ## What the four tables hold afterwards -/

structure TablesCut2 (st' : Store) (img img' : StoreImg2) (g g' : GenImg) : Prop where
  tapp : ConLecheX86.Hand.Prove.Store.HotNear.HotOKx (ConLecheX86.Hand.Prove.Store.HomeRange.keyAppL img'.tapp)
    (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx placeApp) st' img'.tapp
  tlam : ConLecheX86.Hand.Prove.Store.HotNear.HotOKx keyLam (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx placeApp) st' img'.tlam
  tpi : ConLecheX86.Hand.Prove.Store.HotNear.HotOKx keyPi (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx placeApp) st' img'.tpi
  tgen : GenOKx st' g'
  base_app : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg
  base_lam : img'.tlam.base = img.tlam.base ∧ img'.tlam.lg = img.tlam.lg
  base_pi : img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg
  base_gen : g'.base = g.base ∧ g'.lg = g.lg

/-! ## The machine contract -/

structure Args2 where
  /-- The store as the flush finds it. -/
  st : Store
  /-- That store cut to the persistent tier (`CutAt st P st'`). -/
  st' : Store
  img : StoreImg2
  g : GenImg
  /-- `S_PROMO_TOP`, in units. -/
  P : Nat
  /-- `S_SCR_BASE`, in units. -/
  sb : Nat

section Contract

variable [XHost]

def capRehashC2 : Contract Args2 where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    GenCells t.regs.r14.toBitVec x.g ∗ TierCells t.regs.r14.toBitVec x.P x.sb
  args x _ := GenImgsOK2 x.st x.img x.g ∧ CutAt x.st x.P x.st' ∧ TiledTo2 x.st x.img.us x.P ∧
    ZeroOK2 x.img x.g ∧ x.P ≤ x.sb ∧ x.P ≤ x.img.top ∧ x.sb < 2 ^ 64 ∧ 2 ≤ x.P ∧
    enterCount x.st x.P keyApp ≤ x.img.tapp.limit ∧ enterCount x.st x.P keyLam ≤ x.img.tlam.limit ∧
    enterCount x.st x.P keyPi ≤ x.img.tpi.limit ∧ genEnterCount x.st x.P ≤ x.g.limit
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t _s := ∃∗ img' : StoreImg2, ∃∗ g' : GenImg,
    ⌜TablesCut2 x.st' x.img img' x.g g' ∧ ArenaCut2 x.st' x.P x.sb x.img.us img'.us ∧
      ArenaOK2 x.st' img'.us ∧ PayloadOK2 x.st' img'.us ∧
      img'.top = x.img.top ∧ img'.limit = x.img.limit⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g' ∗
      TierCells t.regs.r14.toBitVec x.P x.sb)
  ends _ t a s := ConLecheX86.Prove.F1.GiveUpAt t a s

abbrev CapRehashMeets2 : Prop := capRehashC2.Meets 16 (Kraken.Labels.label! "cap_rehash")

/-- The contract's `pre`, as a rewrite. -/
theorem capRehashC2_pre (x : Args2) (t : MachineData) :
    capRehashC2.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      GenCells t.regs.r14.toBitVec x.g ∗ TierCells t.regs.r14.toBitVec x.P x.sb) := rfl

/-- The contract's `acc`, as a rewrite. -/
theorem capRehashC2_acc (x : Args2) (t : MachineData) :
    capRehashC2.acc x t = (StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g) := rfl

/-- The contract's `post`, as a rewrite. -/
theorem capRehashC2_post (x : Args2) (t s : MachineData) :
    capRehashC2.post x t s = (∃∗ img' : StoreImg2, ∃∗ g' : GenImg,
      ⌜TablesCut2 x.st' x.img img' x.g g' ∧ ArenaCut2 x.st' x.P x.sb x.img.us img'.us ∧
        ArenaOK2 x.st' img'.us ∧ PayloadOK2 x.st' img'.us ∧
        img'.top = x.img.top ∧ img'.limit = x.img.limit⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g' ∗
        TierCells t.regs.r14.toBitVec x.P x.sb)) := rfl

end Contract

/-! ## The stage view and the claim -/

variable {I : Iface}

structure RehashView2 [XHost] (I : Iface) (F : FlushI I) (W : BvarView I) where
  /-- the image of the arena (units) and the three hot tables -/
  img : BitVec 64 → BitVec 64 → I.P.St → I.G → StoreImg2
  /-- the image of T_GEN -/
  gen : BitVec 64 → BitVec 64 → I.P.St → I.G → GenImg
  /-- the value of `S_PROMO_TOP` (a unit handle) -/
  pt : BitVec 64 → BitVec 64 → I.P.St → I.G → Nat
  /-- the rest of `W.VR` (T1M and T2M among it: `cap_rehash` touches neither) -/
  VT : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp
  v_tab : ∀ S B s g, W.VR S B s g =
    (StoreCells2 B S (img S B s g) ∗ GenCells S (gen S B s g) ∗ PromoTopCell S (pt S B s g) ∗ VT S B s g)
  /-- the images stand for the state's store, under the interface's invariant -/
  ok : ∀ S B s g, F.Tiled s g → I.Inv s g → GenImgsOK2 (W.store s) (img S B s g) (gen S B s g)
  /-- the flush's tiling fact at this promotion top, second form: nodes and pads tile units `[2, pt)` -/
  tiled : ∀ S B s g, F.Tiled s g → I.Inv s g → TiledTo2 (W.store s) (img S B s g).us (pt S B s g)
  /-- the promotion top is inside the arena's live part -/
  pt_le : ∀ S B s g, F.Tiled s g → I.Inv s g → pt S B s g ≤ (img S B s g).top
  /-- the scratch tier starts at or above the promotion top -/
  pt_scr : ∀ S B s g, F.Tiled s g → I.Inv s g → pt S B s g ≤ (W.scr S B s g).toNat
  /-- **the persistent tier begins at unit 2** (units 0 and 1 are not a node, `ArenaOK2.unit0`/`unit1`,
  `Store.WF2.top_two`): the scan starts at 2 and stops at the first unit not below the promotion top -/
  pt_pos : ∀ S B s g, F.Tiled s g → 2 ≤ pt S B s g
  /-- the arena's and the tables' bytes are writable, read off the view's memory -/
  acc_of : ∀ S B s g (m : Mem 64) (F : SepProp), I.Acc S B → m ⊨ W.VR S B s g ∗ F →
    StoreAcc2 B S (img S B s g) ∧ GenAcc (gen S B s g)
  /-- the four tables' geometry, read off the view's memory -/
  zero_of : ∀ S B s g (m : Mem 64) (F : SepProp), m ⊨ W.VR S B s g ∗ F → ZeroOK2 (img S B s g) (gen S B s g)

def M2_2 [XHost] (F : FlushI I) (W : BvarView I) (V : RehashView2 I F W) : StageV I := fun S B d s g =>
  ⌜F.Tiled s g⌝ ∗ ⌜I.Inv s g⌝ ∗ ⌜BvarOKBelow (W.store s) (sweepScr (W.bv S B s g) (W.scr S B s g).toNat)
      (W.scr S B s g).toNat⌝ ∗
    (∃∗ img' : StoreImg2, ∃∗ g' : GenImg,
      ⌜TablesCut2 (cutTo (W.store s) (V.pt S B s g)) (V.img S B s g) img' (V.gen S B s g) g' ∧
        ArenaCut2 (cutTo (W.store s) (V.pt S B s g)) (V.pt S B s g) (W.scr S B s g).toNat
          (V.img S B s g).us img'.us ∧
        ArenaOK2 (cutTo (W.store s) (V.pt S B s g)) img'.us ∧
        PayloadOK2 (cutTo (W.store s) (V.pt S B s g)) img'.us ∧
        img'.top = (V.img S B s g).top ∧ img'.limit = (V.img S B s g).limit⌝ ∗
      (DeclCells S d ∗ BvarCells S (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) ∗
        ((S + 2048#64) ↦₆₄ W.scr S B s g) ∗ StoreCells2 B S img' ∗ GenCells S g' ∗
        PromoTopCell S (V.pt S B s g) ∗ V.VT S B s g))

def CapRehashClaim2 [XHost] (F : FlushI I) (W : BvarView I) (V : RehashView2 I F W) : Prop :=
  (partC I (M1 F W) (M2_2 F W V) rehashStep).Meets 0 (Kraken.Labels.label! "cap_rehash")

end ConLecheX86.F2.Flush.Rehash
