import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.Records
import ConLecheX86.M4b.Positivity

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F11.Rfv

open ConLecheX86.Prove.F11

variable [XHost]

/-! ## The records, read-only -/

/-- **NCTX at `C`**, words 0-10 only (R0 `NC_*`; the state words 11-15, `NC_KEYS`..`NC_KFLAT`, are not part: the
nest cycle writes them, and a caller frames them out) standing for `ctx`: `NC_K` = `|names|` (u32 at 0), `NC_NP` = `nP` (u32 at
4), `NC_NAMES` the names' list (word 1), `NC_PARAMS` the parameters' list (word 4, `nP` of them), `NC_LVLS` the
level list (u32 at 60 = the high half of word 7). -/
def NctxRO (C : BitVec 64) (ctx : NestCtx) : SepProp :=
  ∃∗ cw : List (BitVec 64), ⌜cw.length = 11 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
      ctx.params.length = ctx.nP ∧ (hi32 cw 7).toNat = ctx.lvls ∧ RdOK C 88⌝ ∗
    (C ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ HsRO (cw.getD 4 0#64) ctx.params

/-- **One PROG hole at `H`** (R0 `PH_*`, 4 words): `PH_CNAME` (u32 at 0), `PH_LVLS` (u32 at 4), `PH_DS` the
arguments' list (word 1), `PH_NDS` their count (word 2). -/
def HoleRO (H : BitVec 64) (hl : NestHole) : SepProp :=
  ∃∗ hw : List (BitVec 64), ⌜hw.length = 4 ∧ (lo32 hw 0).toNat = hl.key.cname ∧ (hi32 hw 0).toNat = hl.key.lvls ∧
      (hw.getD 2 0#64).toNat = hl.key.ds.length ∧ RdOK H 32⌝ ∗
    (H ↦₆₄ᵣ* hw) ∗ HsRO (hw.getD 1 0#64) hl.key.ds

/-- The holes of a PROG from `H` on, 32 bytes each (`PH_BYTES`). -/
def HolesRO : BitVec 64 → List NestHole → SepProp
  | _, [] => emp
  | H, hl :: hs => HoleRO H hl ∗ HolesRO (H + 32#64) hs

/-- **The FVMAP record at `M`** (R0 `FM_*`, 5 words) standing for the map `f` at the top level: `FM_KIND` (word 0:
`FMK_HOLE` 0, `FMK_KEY` 1, `FMK_ERASE` 2, `FMK_CANON` 3) and its arguments `FM_A1..FM_A4` (words 1-4). The PROG's
holes start at `PG_HOLES` = 8. -/
def FvRO (M : BitVec 64) : FvMap → SepProp
  | .holeImg ctx prog n =>
    ∃∗ mw : List (BitVec 64), ⌜mw.length = 5 ∧ mw.getD 0 0#64 = 0#64 ∧ (mw.getD 3 0#64).toNat = n ∧ RdOK M 40⌝ ∗
      (M ↦₆₄ᵣ* mw) ∗ NctxRO (mw.getD 1 0#64) ctx ∗ HolesRO (mw.getD 2 0#64 + 8#64) prog
  | .keyMap ds holes =>
    ∃∗ mw : List (BitVec 64), ⌜mw.length = 5 ∧ mw.getD 0 0#64 = 1#64 ∧ (mw.getD 2 0#64).toNat = ds.length ∧
        (mw.getD 4 0#64).toNat = holes.length ∧ RdOK M 40⌝ ∗
      (M ↦₆₄ᵣ* mw) ∗ HsRO (mw.getD 1 0#64) ds ∗ HsRO (mw.getD 3 0#64) holes
  | .erase =>
    ∃∗ mw : List (BitVec 64), ⌜mw.length = 5 ∧ mw.getD 0 0#64 = 2#64 ∧ RdOK M 40⌝ ∗ (M ↦₆₄ᵣ* mw)
  | .canon pfvs =>
    ∃∗ mw : List (BitVec 64), ⌜mw.length = 5 ∧ mw.getD 0 0#64 = 3#64 ∧ (mw.getD 2 0#64).toNat = pfvs.length ∧
        RdOK M 40⌝ ∗
      (M ↦₆₄ᵣ* mw) ∗ HsRO (mw.getD 1 0#64) pfvs

/-- **The FVMAP record at `M`, its five words OWNED**, its lists and the records they reach read-only as in `FvRO`:
the form of a record on its caller's STACK (`ib_nest_frame`'s and the root's FRAME at `FR_FM`, `ib_nest_ctor_nf`'s
map), which the caller passes and gets back unchanged. The knot form `replaceFVarsK` takes this one: no lending
across a knot call (`meets_lend` asks NoRO of everything the caller keeps of the callee's post). -/
def FvOwn (M : BitVec 64) : FvMap → SepProp
  | .holeImg ctx prog n =>
    ∃∗ mw : List (BitVec 64), ⌜mw.length = 5 ∧ mw.getD 0 0#64 = 0#64 ∧ (mw.getD 3 0#64).toNat = n ∧ RdOK M 40⌝ ∗
      (M ↦₆₄* mw) ∗ NctxRO (mw.getD 1 0#64) ctx ∗ HolesRO (mw.getD 2 0#64 + 8#64) prog
  | .keyMap ds holes =>
    ∃∗ mw : List (BitVec 64), ⌜mw.length = 5 ∧ mw.getD 0 0#64 = 1#64 ∧ (mw.getD 2 0#64).toNat = ds.length ∧
        (mw.getD 4 0#64).toNat = holes.length ∧ RdOK M 40⌝ ∗
      (M ↦₆₄* mw) ∗ HsRO (mw.getD 1 0#64) ds ∗ HsRO (mw.getD 3 0#64) holes
  | .erase =>
    ∃∗ mw : List (BitVec 64), ⌜mw.length = 5 ∧ mw.getD 0 0#64 = 2#64 ∧ RdOK M 40⌝ ∗ (M ↦₆₄* mw)
  | .canon pfvs =>
    ∃∗ mw : List (BitVec 64), ⌜mw.length = 5 ∧ mw.getD 0 0#64 = 3#64 ∧ (mw.getD 2 0#64).toNat = pfvs.length ∧
        RdOK M 40⌝ ∗
      (M ↦₆₄* mw) ∗ HsRO (mw.getD 1 0#64) pfvs

end ConLecheX86.Prove.F11.Rfv

namespace ConLecheX86.Prove.F11.Nest

open ConLecheX86.Prove.F11

variable [XHost]

/-! ## The fixed part of the NCTX -/

/-- A list of u32 numbers read-only at `L` (as `HsRO`, for numbers that are not handles: `NC_NIDXS`). -/
abbrev NsRO (L : BitVec 64) (ns : List Nat) : SepProp := HsRO L ns

/-- **The NCTX at `C`, words 0-10, read-only**, standing for `ctx` and the hole fvars `holes`: `NC_K` (u32 at 0)
= `|names|`, `NC_NP` (u32 at 4) = `nP`, `NC_NAMES` (word 1) the names, `NC_LPS` (word 2) the COUNTED lps list,
`NC_NLPS` (word 3) its length, `NC_PARAMS` (word 4) the `nP` parameters, `NC_NIDXS` (word 5) the index counts,
`NC_FORMERS` (word 6) the formers' types, `NC_SORT` (u32 at 56) the sort, `NC_LVLS` (u32 at 60) the level list,
`NC_BOUND` (word 8) 0/1, `NC_HOLES` (word 9) the hole fvars, `NC_PROG0` (word 10) 0 (the empty PROG at `C + 80`). -/
def NctxFix (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) : SepProp :=
  ∃∗ cw : List (BitVec 64), ⌜cw.length = 11 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
      ctx.params.length = ctx.nP ∧ ctx.nIdxs.length = ctx.names.length ∧
      ctx.formers.length = ctx.names.length ∧ holes.length = ctx.names.length ∧
      (cw.getD 3 0#64).toNat = ctx.lps.length ∧ (lo32 cw 7).toNat = ctx.sort ∧ (hi32 cw 7).toNat = ctx.lvls ∧
      cw.getD 8 0#64 = (if ctx.bound then 1#64 else 0#64) ∧ cw.getD 10 0#64 = 0#64 ∧ RdOK C 88⌝ ∗
    (C ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ LpsRO (cw.getD 2 0#64) ctx.lps ∗
    HsRO (cw.getD 4 0#64) ctx.params ∗ NsRO (cw.getD 5 0#64) ctx.nIdxs ∗
    HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) holes

/-! ## The state: KEY cells, NFS cells, the four words -/

/-- **A KEY at `A`** (R0 `KEY_*`, 24 bytes, read-only) standing for `k`: `KEY_CNAME` (u32 at 0), `KEY_LVLS` (u32 at
4), `KEY_DS` (word 1) the ds list, `KEY_NDS` (u32 at 16) its length; `KEY_NPC` (u32 at 20) is not part of the
model's key (a seed's `nPc`). -/
def KeyRO (A : BitVec 64) (k : NestKey) : SepProp :=
  ∃∗ kw : List (BitVec 64), ⌜kw.length = 3 ∧ (lo32 kw 0).toNat = k.cname ∧ (hi32 kw 0).toNat = k.lvls ∧
      (lo32 kw 2).toNat = k.ds.length ∧ RdOK A 24⌝ ∗
    (A ↦₆₄ᵣ* kw) ∗ HsRO (kw.getD 1 0#64) k.ds

/-- **A chain of KEY cells from `h`** (R0 `KC_*`, 32 bytes each: `KC_NEXT` word 0, the KEY inline at 8), read-only,
standing for the keys `ks` in chain order; `0` ends it. -/
def KChain : BitVec 64 → List NestKey → SepProp
  | h, [] => ⌜h = 0#64⌝
  | h, k :: ks => ∃∗ nx : BitVec 64, ⌜h ≠ 0#64 ∧ RdOK h 32⌝ ∗ (h ↦₆₄ᵣ nx) ∗ KeyRO (h + 8#64) k ∗ KChain nx ks

def NfsChain : BitVec 64 → List NestCtorNf → SepProp
  | h, [] => ⌜h = 0#64⌝
  | h, nf :: rest => ∃∗ nw : List (BitVec 64), ⌜h ≠ 0#64 ∧ NfsOK nf nw ∧ RdOK h 40⌝ ∗
      (h ↦₆₄ᵣ* nw) ∗ HsRO (nw.getD 2 0#64) nf.ds ∗ NfsChain (nw.getD 0 0#64) rest

/-- **The NestState in the NCTX at `C`**: the four state words (written in place) and the chains they head
(read-only): `NC_KEYS` (word 11) heads `keys` reversed, `NC_ACTIVE` (word 12) `active` in order, `NC_NFS` (word 13)
`ctorNfs` reversed, `NC_NNFS` (word 14) its length. -/
def NsCells (C : BitVec 64) (ns : NestState) : SepProp :=
  ∃∗ kh : BitVec 64, ∃∗ ah : BitVec 64, ∃∗ nh : BitVec 64, ∃∗ nn : BitVec 64,
    ⌜nn.toNat = ns.ctorNfs.size⌝ ∗
    ((C + 88#64) ↦₆₄ kh) ∗ ((C + 96#64) ↦₆₄ ah) ∗ ((C + 104#64) ↦₆₄ nh) ∗ ((C + 112#64) ↦₆₄ nn) ∗
    KChain kh ns.keys.toList.reverse ∗ KChain ah ns.active ∗ NfsChain nh ns.ctorNfs.toList.reverse

/-- The access facts of the state words: written. -/
def NsAcc (C : BitVec 64) : Prop := WrOK (C + 88#64) 32

/-- **The `out` of a nest function** (in `ibWC`'s `sig.out`): the state the model returns, the room's new bytes
given up (the chains' new cells are read-only copies inside `NsCells`). -/
def nsOut (C : BitVec 64) (ns' : NestState) : SepProp := NsCells C ns' ∗ anyHeap

/-- **The room bounds the NFS count**: every NFS record is a W_IB block of at least 40 bytes (`NFS_BYTES`), made
by `ib_nest_ctor_nf` at the room's top, and the top never falls; so `40 |ctorNfs|` is at most the top. A nest
contract asks it of the entry's `rt` and gives it of the exit's `rt'`. It bounds `NC_NNFS` (bumped with `addq`,
read by `NsCells` with `toNat`, and by `ib_nest_tbl` as a table length). -/
def NsRoomOK (ns : NestState) (rt : BitVec 64) : Prop := 40 * ns.ctorNfs.size ≤ rt.toNat

theorem NsRoomOK.mono {ns : NestState} {rt rt' : BitVec 64} (h : NsRoomOK ns rt) (hr : rt.toNat ≤ rt'.toNat) :
    NsRoomOK ns rt' := Nat.le_trans h hr

theorem NsRoomOK.of_empty {ns : NestState} (h : ns.ctorNfs.size = 0) (rt : BitVec 64) : NsRoomOK ns rt := by
  unfold NsRoomOK; omega

/-- The count is below `2^59`: `NC_NNFS + 1` does not wrap, and an 8-byte table of it fits. -/
theorem NsRoomOK.size_lt {ns : NestState} {rt : BitVec 64} (h : NsRoomOK ns rt) : ns.ctorNfs.size < 2 ^ 59 := by
  unfold NsRoomOK at h; have := rt.isLt; omega

/-- A push whose record ends at most at the new top. -/
theorem NsRoomOK.push {ns : NestState} {nf : NestCtorNf} {rt a rt' : BitVec 64} (h : NsRoomOK ns rt)
    (ha : rt.toNat ≤ a.toNat) (hb : a.toNat + 40 ≤ rt'.toNat) :
    NsRoomOK { ns with ctorNfs := ns.ctorNfs.push nf } rt' := by
  unfold NsRoomOK at h ⊢; simp only [Array.size_push]; omega

/-! ## PROG segments (read-only), with the holes' base and index count -/

/-- **One PROG hole at `H`** (R0 `PH_*`, 4 words, read-only) with ALL its fields: `Rfv.HoleRO`'s facts and
`PH_BASE` (u32 at 24) = `base`, `PH_NIDX` (u32 at 28) = `nIdx`. -/
def HoleNRO (H : BitVec 64) (hl : NestHole) : SepProp :=
  ∃∗ hw : List (BitVec 64), ⌜(hw.length = 4 ∧ (lo32 hw 0).toNat = hl.key.cname ∧ (hi32 hw 0).toNat = hl.key.lvls ∧
      (hw.getD 2 0#64).toNat = hl.key.ds.length ∧ RdOK H 32) ∧
      (lo32 hw 3).toNat = hl.base ∧ (hi32 hw 3).toNat = hl.nIdx⌝ ∗
    (H ↦₆₄ᵣ* hw) ∗ HsRO (hw.getD 1 0#64) hl.key.ds

/-- The holes of a PROG from `H` on, 32 bytes each, with all their fields. -/
def HolesNRO : BitVec 64 → List NestHole → SepProp
  | _, [] => emp
  | H, hl :: hs => HoleNRO H hl ∗ HolesNRO (H + 32#64) hs

/-- **A PROG segment at `P`** (R0 `PG_*`, W_IB or `NC_PROG0`, read-only) standing for `prog` (outermost first):
`PG_LEN` (word 0) its length, the holes from `PG_HOLES` = 8. -/
def ProgRO (P : BitVec 64) (prog : List NestHole) : SepProp :=
  ∃∗ w : BitVec 64, ⌜w.toNat = prog.length ∧ RdOK P 8⌝ ∗ (P ↦₆₄ᵣ w) ∗ HolesNRO (P + 8#64) prog

theorem HoleNRO.weaken (H : BitVec 64) (hl : NestHole) : HoleNRO H hl ⊢ Rfv.HoleRO H hl := by
  intro h hh
  rw [HoleNRO, holds_sepExists_iff] at hh
  obtain ⟨hw, hh⟩ := hh
  rw [Rfv.HoleRO, holds_sepExists_iff]
  refine ⟨hw, ?_⟩
  rw [pure_sepConj] at hh ⊢
  exact ⟨hh.1.1, hh.2⟩

/-- The holes with all their fields give the replace walk's view (`Rfv.HolesRO`). -/
theorem HolesNRO.weaken : ∀ (H : BitVec 64) (prog : List NestHole), HolesNRO H prog ⊢ Rfv.HolesRO H prog
  | _, [] => by rw [HolesNRO, Rfv.HolesRO]; exact Entails.refl _
  | H, hl :: hs => by
    rw [HolesNRO, Rfv.HolesRO]; exact sepConj_mono (HoleNRO.weaken H hl) (HolesNRO.weaken (H + 32#64) hs)

/-! ## GRP and CTS (W_IB or BLOCK, read-only) -/

/-- **A GRP at `G`** (R0 `GRP_*`/`GE_*`, read-only) standing for M4b's group `grp` (`nestGrowGroup`'s list of
`(name, instantiated former type)`): `GRP_N` (word 0) the count, the entries from 8, one word each: `GE_NAME` the
low half, `GE_TY` the high half; `8 (|grp| + 1)` bytes, not wrapping. -/
def GrpRO (G : BitVec 64) (grp : List (Handle × Handle)) : SepProp :=
  ∃∗ ws : List (BitVec 64), ⌜ws.length = grp.length ∧
      (∀ i (hi : i < grp.length), (lo32 ws i).toNat = (grp[i]).1 ∧ (hi32 ws i).toNat = (grp[i]).2) ∧
      RdOK G (8 * (grp.length + 1)) ∧ 8 * (grp.length + 1) ≤ 2 ^ 64⌝ ∗
    (G ↦₆₄ᵣ BitVec.ofNat 64 grp.length) ∗ ((G + 8#64) ↦₆₄ᵣ* ws)

def CtsRO (X : BitVec 64) (cs : List (CValH × Nat)) : SepProp :=
  ⌜cs.length < 2 ^ 64 ∧ RdOK X 8 ∧ 24 * cs.length + 8 < 2 ^ 64⌝ ∗ (X ↦₆₄ᵣ BitVec.ofNat 64 cs.length) ∗ CsRO (X + 8#64) cs

/-! ## FRAME (a stack record of its builder: owned) -/

/-- What a FRAME stands for: `nestCtors`' arguments besides `ctx`, `prog` and the constructors. -/
structure NFrame where
  hi : Nat
  us : Handle
  ds : List Handle
  names : List Handle
  holes : List Handle
  fuel : Nat
  root : Bool

/-- **A FRAME at `F`** (R0 `FR_*`, 128 bytes, on its builder's stack: `ib_nest_frame`'s, the root's), its words
OWNED (handed to `ib_nest_ctors`, `ib_nest_fields`, `ib_nest_ctor_nf` and back unchanged), its lists read-only:
`FR_CTX` = `C`, `FR_PROG` = `P`, `FR_HI`, `FR_US`, `FR_DS`/`FR_NDS`, `FR_NAMES`/`FR_NNAMES`, `FR_HOLES` (one per
name), `FR_FUEL`, `FR_ROOT` 0/1, and the FVMAP `keyMap ds holes` inline at `FR_FM` = 88 (`Rfv.FvOwn`, for
`ib_nest_crest`). -/
def FrameCells (F C P : BitVec 64) (fr : NFrame) : SepProp :=
  ∃∗ fw : List (BitVec 64), ⌜fw.length = 11 ∧ fw.getD 0 0#64 = C ∧ fw.getD 1 0#64 = P ∧
      (fw.getD 2 0#64).toNat = fr.hi ∧ (fw.getD 3 0#64).toNat = fr.us ∧ (fw.getD 5 0#64).toNat = fr.ds.length ∧
      (fw.getD 7 0#64).toNat = fr.names.length ∧ fr.holes.length = fr.names.length ∧
      (fw.getD 9 0#64).toNat = fr.fuel ∧ fw.getD 10 0#64 = (if fr.root then 1#64 else 0#64) ∧ RdOK F 128⌝ ∗
    (F ↦₆₄* fw) ∗ HsRO (fw.getD 4 0#64) fr.ds ∗ HsRO (fw.getD 6 0#64) fr.names ∗ HsRO (fw.getD 8 0#64) fr.holes ∗
    Rfv.FvOwn (F + 88#64) (.keyMap fr.ds fr.holes)

/-! ## OUTS (written by `ib_nest_ctors`: owned) -/

/-- The field kind codes (R0 `NK_*`: the value, the argument `<< NK_SHIFT` = 8). -/
def nkCode : NestFieldKind → Nat
  | .ordinary => 0
  | .recursive t => 1 + t * 256
  | .reflexive t => 2 + t * 256
  | .inProgress => 3
  | .nested r => 4 + (if r then 256 else 0)

def OutsCells : BitVec 64 → List (List NestFieldKind × Handle) → SepProp
  | _, [] => emp
  | O, (ks, closed) :: rest => ∃∗ w0 : BitVec 64, ∃∗ kp : BitVec 64,
      ⌜(lo32 [w0, kp] 0).toNat = closed ∧ (hi32 [w0, kp] 0).toNat = ks.length ∧ WrOK kp (4 * ks.length)⌝ ∗
      (O ↦₆₄* [w0, kp]) ∗ ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map (fun k => BitVec.ofNat 32 (nkCode k))) ∗
        OutsCells (O + 16#64) rest

/-! ## Two more records -/

/-- **A KEY at `A` with its `KEY_NPC`** (u32 at 20, the high half of word 2) = `nPc`: `KeyRO`'s facts and that one. -/
def KeyPRO (A : BitVec 64) (k : NestKey) (nPc : Nat) : SepProp :=
  ∃∗ kw : List (BitVec 64), ⌜(kw.length = 3 ∧ (lo32 kw 0).toNat = k.cname ∧ (hi32 kw 0).toNat = k.lvls ∧
      (lo32 kw 2).toNat = k.ds.length ∧ RdOK A 24) ∧ (hi32 kw 2).toNat = nPc⌝ ∗
    (A ↦₆₄ᵣ* kw) ∗ HsRO (kw.getD 1 0#64) k.ds

theorem KeyPRO.weaken (A : BitVec 64) (k : NestKey) (nPc : Nat) : KeyPRO A k nPc ⊢ KeyRO A k := by
  intro h hh
  rw [KeyPRO, holds_sepExists_iff] at hh
  obtain ⟨kw, hh⟩ := hh
  rw [KeyRO, holds_sepExists_iff]
  refine ⟨kw, ?_⟩
  rw [pure_sepConj] at hh ⊢
  exact ⟨hh.1.1, hh.2⟩

/-- **The arguments descriptor at `D`** (`ib_nest_pos`' stack slots 56/64: the address `a` of the u32 arguments and
their count), OWNED, with the u32 arguments at `a` (`ib_nest_pos`' spine buffer, on its stack), owned. The address is
a parameter, not hidden, so that the caller gets back the buffer it carved out of its own stack. -/
def ArgsOwn (D a : BitVec 64) (args : List Handle) : SepProp :=
  ⌜args.length < 2 ^ 64 ∧ (∀ x ∈ args, x < 2 ^ 32) ∧ RdOK D 16 ∧ RdOK a (4 * args.length)⌝ ∗
    (D ↦₆₄* [a, BitVec.ofNat 64 args.length]) ∗ X86WP.Heap.pointsToWords32 a (args.map (BitVec.ofNat 32))

end ConLecheX86.Prove.F11.Nest
