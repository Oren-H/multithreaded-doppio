import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.G4T.MSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P4

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.IbTargetMajorOf (MajRest ShapeHdrOK MsNCtors ParamLvlsAt)

/-! ## KEY records (rows KEY_*, 3 words: cname | lvls, ds address, nds | npc) -/

/-- The KEY words `kw` stand for the keys (name, levels, the count of ds; `KEY_NPC` is not read). -/
def KeysOK (keys : List ClassKey) (kw : List (BitVec 64)) : Prop :=
  kw.length = 3 * keys.length ∧ ∀ i (hi : i < keys.length),
    (lo32 kw (3 * i)).toNat = (keys[i]).ind ∧ (hi32 kw (3 * i)).toNat = (keys[i]).lvls ∧
      (lo32 kw (3 * i + 2)).toNat = (keys[i]).ds.length

/-- Each key's ds list, read-only, at its `KEY_DS` word. -/
def keyDsRO [XHost] : List (BitVec 64) → List ClassKey → SepProp
  | _ :: a :: _ :: kw, k :: ks => HsRO a k.ds ∗ keyDsRO kw ks
  | _, _ => emp

/-! ## The ghost -/

/-- The ghost of a call: the check mode, the block `p` and its SHAPE (address `pA`, header `hdr` with
`SH_LVLS = lv`, member array `mw`), the block's canonical parameters `params` at `L`, the keys at `K` (words `kw`),
the out array `O`. -/
structure MjA where
  mode : ConLeche.CheckMode
  p : BlockShape
  lv : Handle
  pA : BitVec 64
  hdr : List (BitVec 64)
  mw : List (BitVec 64)
  L : BitVec 64
  params : List Handle
  K : BitVec 64
  keys : List ClassKey
  kw : List (BitVec 64)
  O : BitVec 64
  /-- the environment's image of the call's knot view (`L.img a.x.env`, the entry fact of `mjC`); the knot
  callees keep it (`KGeom`), so it is `ib_target_major_of`'s `E` at every key -/
  E : ConLecheX86.Prove.Env.EnvImg

/-- The arguments of `ib_target_major_of` at a key whose type is `mty` (`pfvs = fvs = params`). -/
def MjA.ma (x : MjA) (mty : Handle) : G4T.IbTargetMajorOf.Args :=
  ⟨x.mode, x.p, x.lv, x.pA, x.hdr, x.mw, x.L, x.params, x.L, x.params, mty, x.E⟩

/-- The registers and what the function asks of the records and the model state: the fields `ib_target_major_of`
reads (as its pre asks them), the keys' words, every key's name a name node, its levels a level list, its ds live
expression nodes; the out array fits. -/
def MjA.regs (σ : RState) (x : MjA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.pA ∧ t.regs.rsi.toBitVec = x.L ∧ t.regs.rdx.toBitVec.toNat = x.params.length ∧
    t.regs.rcx.toBitVec = x.K ∧ t.regs.r8.toBitVec.toNat = x.keys.length ∧ t.regs.r9.toBitVec = x.O ∧
    ShapeHdrOK x.p x.lv x.hdr ∧ MsNames x.p x.mw ∧ MsNIdx x.p x.mw ∧ MsNCtors x.p x.mw ∧
    x.p.nP ≤ x.params.length ∧ x.params.length < 2 ^ 32 ∧
    ParamLvlsAt σ.store x.p.lps x.lv ∧ (σ.store.decodeL x.p.resSort).isSome ∧
    KeysOK x.keys x.kw ∧
    (∀ k ∈ x.keys, (σ.store.decodeN k.ind).isSome ∧ (σ.store.decodeLs k.lvls).isSome ∧
      ∀ d ∈ k.ds, LiveE σ.store d) ∧
    x.O.toNat + 64 * x.keys.length ≤ 2 ^ 64 ∧
    (∀ ms ∈ x.p.members, ∃ D, ms.nIdx ≤ D ∧ 3 * D < 2 ^ 32)

/-! ## The answer -/

/-- **The room's segments**, one per key from `r` to `r'`: the TMAJ words `tm` `ib_target_major_of` made at the
segment's start (with the facts of its post), its lists (`MajRest`, up to `q`), the bytes the family check made
(`[q, q2)`), then the next segment; the last one ends at `r'`. -/
def majSegs (x : MjA) : List TargetMajor → List (List (BitVec 64)) → BitVec 64 → BitVec 64 → SepProp
  | [], [], r, r' => ⌜r = r'⌝
  | v :: vs, tm :: tms, r, r' => ∃∗ q : BitVec 64, ∃∗ q2 : BitVec 64,
      ⌜TmOK v tm ∧ tmPfvs tm = x.L ∧ tmNfs tm = 0#64 ∧ v.pfvs = x.params ∧ v.nfs = [] ∧
        r.toNat + 64 ≤ q.toNat ∧ q.toNat ≤ q2.toNat⌝ ∗
      ((r ↦₆₄* tm) ∗ MajRest (x.ma 0) v tm (r + 64#64) q ∗ memRegion q (q2.toNat - q.toNat) ∗
        majSegs x vs tms q2 r')
  | _, _, _, _ => ⌜False⌝

/-- **What the function hands out**: the TMAJ words of the answer `v` at `out` (key order), the room's new bytes
as `majSegs`. -/
def mjOut (x : MjA) (v : List TargetMajor) (_s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ∃∗ tms : List (List (BitVec 64)), ⌜tms.length = x.keys.length ∧ v.length = x.keys.length⌝ ∗
    (X86WP.Heap.pointsToWords64 x.O tms.flatten ∗ majSegs x v tms rt rt')

variable [XHost]

/-- The signature (`need` = the frame's 88 bytes, the call's return slot and the callees' `nd`). -/
def mjSig (nd : Nat) : ISig MjA (List TargetMajor) where
  regs := MjA.regs
  res v σ' _ := ∀ M ∈ v, (∀ h ∈ M.ds, LiveE σ'.store h) ∧ (∃ w, σ'.store.node? M.ind = some (.n w)) ∧
    (M.member = none → (σ'.store.lsLen? M.lvls).isSome) ∧ (∃ D, M.nIdx ≤ D ∧ 3 * D < 2 ^ 32) ∧
    (M.member = none → ∀ c ∈ M.ctors, 3 * c.2 < 2 ^ 32)
  xcells x := G4T.IbTargetMajorOf.cells (x.ma 0) ∗ (x.K ↦₆₄ᵣ* x.kw) ∗ keyDsRO x.kw x.keys
  xacc x := G4T.IbTargetMajorOf.acc (x.ma 0) ∧ RdOK x.K (8 * x.kw.length) ∧ WrOK x.O (64 * x.keys.length)
  out := mjOut
  need := nd + 96

variable (T : TierI)

end ConLecheX86.Prove.F11.G4.P4
