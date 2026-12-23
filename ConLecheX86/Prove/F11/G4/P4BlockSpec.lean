import ConLecheX86.Prove.F11.G4.P4Spec
import ConLecheX86.Prove.F11.DreadSpec
import ConLecheX86.Prove.F11.TierPos

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P4

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.IbTargetMajorOf (MajRest ShapeHdrOK MsNCtors ParamLvlsAt)
open ConLecheX86.Prove.F11.Dread (RsRead readOut)

/-- The ghost of a call of `ib_check_block_classes`: the check mode, the block `p`, its SHAPE record at `pA` (header
`hdr` with `SH_LVLS = lv`, member array `mw`, RS array `rs`), the parameters `params` (u32 handles at `L`). -/
structure CbA where
  mode : ConLeche.CheckMode
  p : BlockShape
  lv : Handle
  pA : BitVec 64
  hdr : List (BitVec 64)
  mw : List (BitVec 64)
  rs : List (BitVec 64)
  L : BitVec 64
  params : List Handle
  /-- the environment's image of the call's knot view (the entry fact of `cbcC`) -/
  E : ConLecheX86.Prove.Env.EnvImg

def CbA.regs (σ : RState) (x : CbA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.pA ∧ t.regs.rsi.toBitVec = x.L ∧ t.regs.rdx.toBitVec.toNat = x.params.length ∧
    ShapeHdrOK x.p x.lv x.hdr ∧ ShNR x.p x.hdr ∧ MsNames x.p x.mw ∧ MsNIdx x.p x.mw ∧ MsNCtors x.p x.mw ∧
    RsRead x.p x.rs ∧ (∀ rc ∈ x.p.recs, LiveE σ.store rc.cvR.type) ∧
    x.p.nP ≤ x.params.length ∧ x.params.length < 2 ^ 32 ∧ (∀ q ∈ x.params, LiveE σ.store q) ∧
    ParamLvlsAt σ.store x.p.lps x.lv ∧ (σ.store.decodeL x.p.resSort).isSome ∧
    (∀ ms ∈ x.p.members, ∃ D, ms.nIdx ≤ D ∧ 3 * D < 2 ^ 32)

/-- The `ib_class_majors` ghost this call makes: the KEY array at `K` (words `kw`, keys `keys`), the MS at `O`;
`E` is the environment's image at the call of `ib_class_majors` (the entry fact of `mjC` there). -/
def CbA.mj (x : CbA) (E : ConLecheX86.Prove.Env.EnvImg) (K : BitVec 64) (keys : List ClassKey)
    (kw : List (BitVec 64)) (O : BitVec 64) : MjA :=
  ⟨x.mode, x.p, x.lv, x.pA, x.hdr, x.mw, x.L, x.params, K, keys, kw, O, E⟩

variable [XHost]

/-- **The classes' ds lists in the room**, from `q` to `q'`: per KEY (words `_ :: a :: _`) any bytes up to `a`, the
key's ds as u32 cells at `a` (ib_alloc's `round8 (4 |ds|)` bytes), then any bytes (what `ib_replace_fvars` made). -/
def keySegs : List (BitVec 64) → List ClassKey → BitVec 64 → BitVec 64 → SepProp
  | [], [], q, q' => ⌜q = q'⌝
  | _ :: a :: _ :: kw, k :: ks, q, q' => ∃∗ q2 : BitVec 64,
      ⌜q.toNat ≤ a.toNat ∧ a.toNat + round8 (4 * k.ds.length) ≤ q2.toNat ∧ ∀ d ∈ k.ds, d < 2 ^ 32⌝ ∗
      (memRegion q (a.toNat - q.toNat) ∗ IbList a (k.ds.map (BitVec.ofNat 32)) ∗
        memRegion (a + BitVec.ofNat 64 (4 * k.ds.length)) (q2.toNat - a.toNat - 4 * k.ds.length) ∗
        keySegs kw ks q2 q')
  | _, _, _, _ => ⌜False⌝

def cbcOut (x : CbA) (v : ClassRead × List TargetMajor) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ∃∗ RD : BitVec 64, ∃∗ q1 : BitVec 64, ∃∗ K : BitVec 64, ∃∗ q2 : BitVec 64, ∃∗ O : BitVec 64,
  ∃∗ keys : List ClassKey, ∃∗ kw : List (BitVec 64), ∃∗ tms : List (List (BitVec 64)),
  ∃∗ E : ConLecheX86.Prove.Env.EnvImg,
    ⌜s.regs.rax.toBitVec = RD ∧ s.regs.rdx.toBitVec = O ∧ rt.toNat ≤ RD.toNat ∧ RD.toNat + 32 ≤ q1.toNat ∧
      q1.toNat ≤ K.toNat ∧ K.toNat + 24 * keys.length ≤ q2.toNat ∧ q2.toNat ≤ O.toNat ∧
      keys.map (·.ind) = (ClassRead.classes v.1.slots).map (·.ind) ∧
      keys.map (·.lvls) = (ClassRead.classes v.1.slots).map (·.lvls) ∧
      keys.map (·.ds.length) = (ClassRead.classes v.1.slots).map (·.ds.length) ∧
      KeysOK keys kw ∧ tms.length = keys.length ∧ v.2.length = keys.length ∧
      O.toNat + 64 * keys.length ≤ rt'.toNat⌝ ∗
    (memRegion rt (RD.toNat - rt.toNat) ∗ readOut RD (some v.1) (RD + 32#64) q1 ∗ ((RD + 24#64) ↦₆₄ O) ∗
      memRegion q1 (K.toNat - q1.toNat) ∗ (K ↦₆₄* kw) ∗
      keySegs kw keys (K + BitVec.ofNat 64 (24 * keys.length)) q2 ∗ memRegion q2 (O.toNat - q2.toNat) ∗
      pointsToWords64 O tms.flatten ∗
      majSegs (x.mj E K keys kw O) v.2 tms (O + BitVec.ofNat 64 (64 * keys.length)) rt')

/-- The signature of `ib_check_block_classes` (`need` = `nd` + its frame 136 and the return slot). -/
def cbcSig (nd : Nat) : ISig CbA (ClassRead × List TargetMajor) where
  regs := CbA.regs
  res v σ' _ := ∀ M ∈ v.2, (∀ h ∈ M.ds, LiveE σ'.store h) ∧
    (∃ w, σ'.store.node? M.ind = some (.n w)) ∧ (M.member = none → (σ'.store.lsLen? M.lvls).isSome) ∧
    (∃ D, M.nIdx ≤ D ∧ 3 * D < 2 ^ 32) ∧ (M.member = none → ∀ c ∈ M.ctors, 3 * c.2 < 2 ^ 32)
  xcells x := (x.pA ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.mw) ∗ (shRecs x.hdr ↦₆₄ᵣ* x.rs) ∗ HsRO x.L x.params
  xacc x := RdOK x.pA (8 * x.hdr.length) ∧ RdOK (shMembers x.hdr) (8 * x.mw.length) ∧
    RdOK (shRecs x.hdr) (8 * x.rs.length)
  out := cbcOut
  need := nd + 144

variable (T : TierI)

end ConLecheX86.Prove.F11.G4.P4
