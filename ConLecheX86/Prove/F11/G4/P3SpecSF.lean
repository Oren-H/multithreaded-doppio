import ConLecheX86.Prove.F11.G4.P3Spec
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.M4b.Positivity
import ConLecheX86.Prove.F11.RoomRegain
import ConLecheX86.Prove.F11.Nest.EnvKeep
import ConLecheX86.Prove.F11.Nest.EForm

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Exit ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P3

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G2

variable [XHost]

/-! ## `ib_class_seeds` -/

namespace ClassSeeds

/-- **The NCTX words the text reads**, read-only: `NC_K` = |names| (word 0 low), `NC_NP`
(word 0 high), `NC_NAMES` (word 1: the names), `NC_PARAMS` (word 4: the `nP` canonical parameters), `NC_LVLS`
(word 7 high: the level list). -/
def NctxRO (cA : BitVec 64) (cw : List (BitVec 64)) (ctx : NestCtx) : SepProp :=
  ⌜cw.length = 8 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
      (hi32 cw 7).toNat = ctx.lvls ∧ ctx.params.length = ctx.nP ∧ RdOK cA 64⌝ ∗
    (cA ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ HsRO (cw.getD 4 0#64) ctx.params

/-- The ghosts: the NCTX (address, words, the context), the holes (u32 list), the classes (MS). -/
structure Args where
  cA : BitVec 64
  cw : List (BitVec 64)
  ctx : NestCtx
  hA : BitVec 64
  holes : List Handle
  msA : BitVec 64
  ms : List TargetMajor

/-- **One TMAJ as `ib_class_seeds` reads it** (its text reads words 0, 4, 8, 16 and, for an outside class, word 24's
ds list; never the CS array, the pfvs or the NFS table): the 8 words read-only and, for `member = none`, the ds. -/
def TmajSeedRO (a : BitVec 64) (M : TargetMajor) : SepProp :=
  ∃∗ tm : List (BitVec 64), ⌜TmOK M tm ∧ RdOK a 64⌝ ∗ (a ↦₆₄ᵣ* tm) ∗
    (match M.member with
     | none => HsRO (tmDs tm) M.ds
     | some _ => emp)

/-- **The MS as `ib_class_seeds` reads it**: TMAJ `i` at `a + 64 i` (`TmajSeedRO`). -/
def msSeedRO (a : BitVec 64) : List TargetMajor → SepProp
  | [] => emp
  | M :: ms => TmajSeedRO a M ∗ msSeedRO (a + 64#64) ms

/-- The cells read, handed back: the NCTX, the holes, the classes (as the text reads them, `msSeedRO`). -/
def cells (a : Args) : SepProp := NctxRO a.cA a.cw a.ctx ∗ HsRO a.hA a.holes ∗ msSeedRO a.msA a.ms

/-- The registers and what the callees ask of the inputs; the last conjunct: the context's parameters and the
holes live, the handles of `ib_replace_fvars`'s key map (`FvMapOK` of `.keyMap ctx.params holes`, B80). -/
def regs (σ : RState) (a : Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.cA ∧ t.regs.rsi.toBitVec = a.hA ∧ t.regs.rdx.toBitVec.toNat = a.holes.length ∧
    t.regs.rcx.toBitVec = a.msA ∧ t.regs.r8.toBitVec.toNat = a.ms.length ∧ a.ms.length < 2 ^ 32 ∧
    (σ.store.decodeLs a.ctx.lvls).isSome ∧ (∀ M ∈ a.ms, AllLiveH σ.store M.ds) ∧
    (∀ M ∈ a.ms, M.member = none → (∃ w, σ.store.node? M.ind = some (.n w)) ∧ (σ.store.lsLen? M.lvls).isSome) ∧
    ∀ q ∈ a.ctx.params ++ a.holes, LiveE σ.store q

/-- **A KEY made**: word 0 `KEY_CNAME` | `KEY_LVLS` << 32, word 1 `KEY_DS` (the
address `dA` of the `ds` u32 list), word 2 `KEY_NPC` | `KEY_NDS` << 32; the list at `dA`. -/
def KeyMade (k : BitVec 64) (sd : NestKey × Nat) (dA : BitVec 64) : SepProp :=
  ∃∗ kw : List (BitVec 64), ⌜kw.length = 3 ∧ (lo32 kw 0).toNat = sd.1.cname ∧ (hi32 kw 0).toNat = sd.1.lvls ∧
      kw.getD 1 0#64 = dA ∧ (lo32 kw 2).toNat = sd.1.ds.length ∧ (hi32 kw 2).toNat = sd.2⌝ ∗
    (k ↦₆₄* kw) ∗ ∃∗ vs : List (BitVec 32), ⌜vs.map BitVec.toNat = sd.1.ds⌝ ∗ IbList dA vs

/-- The KEYs made, from `k`, 24 bytes apart, with their lists' addresses. -/
def SeedsMade : BitVec 64 → List (NestKey × Nat) → List (BitVec 64) → SepProp
  | k, sd :: v, dA :: ds => KeyMade k sd dA ∗ SeedsMade (k + 24#64) v ds
  | _, [], [] => emp
  | _, _, _ => ⌜False⌝

/-- The end of the SEEDS record of `n` KEY slots at `rt` (`8 + 24 n` bytes). -/
def seedsEnd (rt : BitVec 64) (n : Nat) : BitVec 64 := rt + 8#64 + BitVec.ofNat 64 (24 * n)

def SeedsGaps : BitVec 64 → List (NestKey × Nat) → List (BitVec 64) → BitVec 64 → SepProp
  | e, [], [], rt' => ⌜e.toNat ≤ rt'.toNat⌝ ∗ RoomBytes e (rt'.toNat - e.toNat)
  | e, sd :: v, dA :: ds, rt' => ⌜e.toNat ≤ dA.toNat⌝ ∗ RoomBytes e (dA.toNat - e.toNat) ∗
      SeedsGaps (dA + BitVec.ofNat 64 (4 * sd.1.ds.length)) v ds rt'
  | _, _, _, _ => ⌜False⌝

def out (a : Args) (v : List (NestKey × Nat)) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ⌜s.regs.rax.toBitVec = rt⌝ ∗
    (∃∗ dAs : List (BitVec 64), ⌜dAs.length = v.length ∧ rt.toNat + 8 + 24 * a.ms.length ≤ rt'.toNat ∧
        v.length ≤ a.ms.length ∧
        ∀ p ∈ v.zip dAs, rt.toNat ≤ p.2.toNat ∧ p.2.toNat + 4 * p.1.1.ds.length ≤ rt'.toNat⌝ ∗ (rt ↦₆₄ BitVec.ofNat 64 v.length) ∗
      SeedsMade (rt + 8#64) v dAs ∗
      memRegion (rt + 8#64 + BitVec.ofNat 64 (24 * v.length)) (24 * (a.ms.length - v.length)) ∗
      SeedsGaps (seedsEnd rt a.ms.length) v dAs rt')

/-- The signature: the frame of 104 bytes below the return address, the callees' need. -/
def sig (nd : Nat) : ISig Args (List (NestKey × Nat)) where
  regs := regs
  res := fun v σ' _ => ∀ s ∈ v, ConLecheX86.Prove.F11.NestN.KeyLive σ'.store s.1
  xcells := cells
  out := out
  need := nd + 112

end ClassSeeds

/-! ## `ib_class_fe_r` -/

namespace ClassFeR

/-- The ghosts: the SHAPE (address, words), its RS records' words (`SH_RECS`, 6 words each), the CVG array
(address, words: 2 per entry, `CVG_NAME` | `CVG_TYPE` << 32, `CVG_LPS`), the shape, the recursors' constant
values and classes, BLOCK, the chunks and word records the LPS lists lie in. -/
structure Args where
  pA : BitVec 64
  hdr : List (BitVec 64)
  rs : List (BitVec 64)
  cvA : BitVec 64
  cvw : List (BitVec 64)
  p : BlockShape
  cvGs : List CValH
  recCls : List Nat
  b : Blk
  R : RO
  W : WR

/-- The cells read, handed back. -/
def cells (a : Args) : SepProp :=
  (a.pA ↦₆₄ᵣ* a.hdr) ∗ ((a.hdr.getD 8 0#64) ↦₆₄ᵣ* a.rs) ∗ (a.cvA ↦₆₄ᵣ* a.cvw) ∗ a.b.cells ∗ ROCells a.R ∗
    WRCells a.W

/-- Their access facts. -/
def acc (a : Args) : Prop :=
  RdOK a.pA (8 * a.hdr.length) ∧ RdOK (a.hdr.getD 8 0#64) (8 * a.rs.length) ∧ RdOK a.cvA (8 * a.cvw.length) ∧
    a.b.acc ∧ ROAcc a.R ∧ WRAcc a.W

def regs (σ : RState) (a : Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.pA ∧ t.regs.rsi.toBitVec = a.cvA ∧ a.hdr.length = shWords ∧
    (lo32 a.hdr 1).toNat = a.cvGs.length ∧ a.recCls.length = a.cvGs.length ∧
    a.rs.length = 6 * a.cvGs.length ∧ a.cvw.length = 2 * a.cvGs.length ∧
    (∀ m (h : m < a.cvGs.length),
      (lo32 a.rs (6 * m + 1)).toNat = a.p.majorIdxAt m ∧ (hi32 a.rs (6 * m + 1)).toNat = a.p.rulePrefixAt m ∧
      (lo32 a.cvw (2 * m)).toNat = a.cvGs[m].name ∧ (hi32 a.cvw (2 * m)).toNat = a.cvGs[m].type ∧
      ListIn a.b a.R a.W (a.cvw.getD (2 * m + 1) 0#64) a.cvGs[m].lps ∧ CVLiveN σ.store a.cvGs[m]) ∧
    a.b.top ≤ a.b.bw.length

/-- **The answer**: `rax` = `L` = the room's top at the entry, the `nR` names (u32) there; the descriptors after
it (contents any). -/
def out (a : Args) (_ : List (Handle × Option CInfoH)) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ∃∗ vs : List (BitVec 32), ⌜s.regs.rax.toBitVec = rt ∧ vs.map BitVec.toNat = a.cvGs.map (·.name) ∧
      rt'.toNat = rt.toNat + round8 (4 * a.cvGs.length) + 64 * a.cvGs.length⌝ ∗
    IbList rt vs ∗ memRegion (rt + BitVec.ofNat 64 (4 * a.cvGs.length)) (round8 (4 * a.cvGs.length) - 4 * a.cvGs.length) ∗
    memRegion (rt + BitVec.ofNat 64 (round8 (4 * a.cvGs.length))) (64 * a.cvGs.length)

/-- The signature: the frame of 40 bytes below the return address, the callees' need. -/
def sig (nd : Nat) : ISig Args (List (Handle × Option CInfoH)) where
  regs := regs
  res := fun _ _ _ => True
  xcells := cells
  xacc := acc
  out := out
  view := fun a fe _ => (classFeR a.p a.cvGs a.recCls fe).1
  need := nd + 48

end ClassFeR

end ConLecheX86.Prove.F11.G4.P3
