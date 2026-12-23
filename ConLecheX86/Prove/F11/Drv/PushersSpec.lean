import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F11.Drv.CheckIndsCode
import ConLecheX86.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.BlockInstall

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv

/-! ## `ib_cons_recs_bare` -/

/-- The OE entries' names (`OE_NAME`, the low half of word 0): what `ib_cons_recs_bare` reads besides `OeIn`. -/
def OeNames (R : RO) (o : BitVec 64) (gs : List (CValH × TargetMajor × List Handle)) : Prop :=
  ∀ j (hj : j < gs.length), ∃ e, InRO R (o + BitVec.ofNat 64 (8 + 32 * j)) e ∧ 1 ≤ e.length ∧
    (lo32 e 0).toNat = gs[j].1.name

/-- The ghost of `ib_cons_recs_bare(rdi p, rsi OUT)`: the chunks, BLOCK, the SHAPE and OUT addresses, the block, the
generated family. -/
structure CrbA where
  R : RO
  b : Blk
  sh : BitVec 64
  o : BitVec 64
  p : BlockShape
  gs : List (CValH × TargetMajor × List Handle)

/-- What a pushed recursor needs: its name a NAME node (`ovl_push`), its common data live (`ib_crec_make`); BLOCK's
top within its words. -/
def CrbA.regs (σ : RState) (x : CrbA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.sh ∧ t.regs.rsi.toBitVec = x.o ∧ RecsIn x.R x.sh x.o x.p.recs x.gs ∧ OeNames x.R x.o x.gs ∧
    (∀ g ∈ x.gs, G2.CVLiveN σ.store g.1 ∧ ∃ v, σ.store.node? g.1.name = some (.n v)) ∧ x.b.top ≤ x.b.bw.length

variable [XHost] (T : TierI)

def crbIC (nd : Nat) : Contract (IArgs T CrbA) :=
  ibC T { regs := CrbA.regs, res := fun _ _ _ => True,
          xcells := fun x => ROCells x.R ∗ x.b.cells, xacc := fun x => ROAcc x.R ∧ x.b.acc,
          view := fun x fe _ => (consBlockRecsBareTemp x.p 0 x.gs fe []).1, need := 48 + nd }
    (fun x fe => @bumpLGenN RState T.I (consBlockRecsBareTemp x.p 0 x.gs fe []).2.length)

/-! ## `ib_check_inds` -/

/-- `declared` and `cvT` agree on name and level parameters (`readBlock` makes `declared = cvT`; `reduceMember`
changes the type only). -/
def DeclAgree (p : BlockShape) : Prop :=
  ∀ ms ∈ p.members, ms.declared.name = ms.cvT.name ∧ ms.declared.levelParams = ms.cvT.levelParams

/-- The ghost of `ib_with_sort(rdi p, esi s)`. -/
structure WsA extends G2.ShA where
  s : Handle

def withSortIC (nd : Nat) : Contract (IArgs T WsA) :=
  ibC T { regs := fun σ x t => x.toShA.regs σ t ∧ (t.regs.rsi.toBitVec.setWidth 32).toNat = x.s ∧
            (σ.store.decodeL x.s).isSome ∧ x.s < 2 ^ 32,
          res := fun _ _ _ => True,
          xcells := fun x => ROCells x.R ∗ x.b.cells, xacc := fun x => ROAcc x.R ∧ x.b.acc,
          out := fun x p1 s rt rt' => ∃∗ hdr : List (BitVec 64), ∃∗ hdr1 : List (BitVec 64),
            ⌜s.regs.rax.toBitVec = rt ∧ rt.toNat + 72 ≤ rt'.toNat ∧ InRO x.R x.pa hdr ∧ G2.ShapeHdr x.R x.b x.p hdr ∧
              hdr1.length = 9 ∧
              (∀ j, j ≠ 2 → j ≠ 3 → hdr1.getD j 0#64 = hdr.getD j 0#64) ∧ lo32 hdr1 2 = lo32 hdr 2 ∧
              (hi32 hdr1 2).toNat = p1.resSort ∧ hi32 hdr1 3 = hi32 hdr 3 ∧
              (lo32 hdr1 3).getLsbD 1 = p1.isProp ∧
              (∀ i, i ≠ 1 → (lo32 hdr1 3).getLsbD i = (lo32 hdr 3).getLsbD i)⌝ ∗
            ((rt ↦₆₄* hdr1) ∗ memRegion (rt + 72#64) (rt'.toNat - (rt.toNat + 72))),
          need := nd }
    (fun x _ => @BlockShape.withSort RState T.I x.p x.s)

/-- The ghost of `ib_check_inds(rdi p, esi isRec)`. -/
structure CiA extends G2.ShA where
  isRec : Bool

/-- **What `ib_flags_at` reads of the new SHAPE**: `FA` holds of every header `hdr1` at
`r1` that `ib_with_sort` may make from `p`'s header `hdr` (`withSortIC`'s out: a copy with `SH_RESSORT` = `s` and
`SH_BITS` bit 1 = `b`), with the new header as one more chunk; `ib_caps_at` (`G2.capsSig`) asks `FA` of the
SHAPE it is called with, the new one. -/
def FAKept (FA : RO → BitVec 64 → BlockShape → Prop) (x : CiA) : Prop :=
  ∀ (r1 : BitVec 64) (hdr hdr1 : List (BitVec 64)) (s : Handle) (b : Bool), InRO x.R x.pa hdr →
    G2.ShapeHdr x.R x.b x.p hdr → hdr1.length = 9 →
    (∀ j, j ≠ 2 → j ≠ 3 → hdr1.getD j 0#64 = hdr.getD j 0#64) → lo32 hdr1 2 = lo32 hdr 2 →
    (hi32 hdr1 2).toNat = s → hi32 hdr1 3 = hi32 hdr 3 → (lo32 hdr1 3).getLsbD 1 = b →
    (∀ i, i ≠ 1 → (lo32 hdr1 3).getLsbD i = (lo32 hdr 3).getLsbD i) →
    FA ((r1, hdr1) :: x.R) r1 { x.p with resSort := s, isProp := b }

def CiA.regs (FA : RO → BitVec 64 → BlockShape → Prop) (σ : RState) (x : CiA) (t : MachineData) : Prop :=
  x.toShA.regs σ t ∧ (t.regs.rsi.toBitVec.setWidth 32).toNat = x.isRec.toNat ∧ DeclAgree x.p ∧
    (∀ ms ∈ x.p.members, ∃ v, σ.store.node? ms.cvT.name = some (.n v)) ∧ FAKept FA x ∧ x.b.top ≤ x.b.bw.length

/-- **The contract of `ib_check_inds`**: M4b's `checkBlockInds mode fe p isRec` at `T.I`; the answer `(fe₁, p₁)`:
the view `fe₁` (the `k` formers pushed), `p₁` live at the return, `p₁`'s SHAPE at `rax`, made in the room by `ib_with_sort` (`withSortIC`'s
out, the rest any bytes: the descriptors, the capability lists). The new header is handed back READ-ONLY: `ib_caps_at` reads the SHAPE through read-only chunks only, and a writable header lent to it
cannot be regained past callees whose posts hold the view's own cells. `need`: the frame (four pushes, a local) and a
call's return cell, plus `nd` (the sorts' buffer is room-tested against the limit word, so the callees run above
it). -/
def ciIC (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (IArgs T CiA) :=
  ibC T { regs := CiA.regs FA,
          res := fun v σ' _ => G2.ShapeLive σ'.store v.2 ∧ ∀ ms ∈ v.2.members, 3 * (v.2.nP + ms.nIdx) < 2 ^ 32,
          xcells := fun x => ROCells x.R ∗ x.b.cells, xacc := fun x => ROAcc x.R ∧ x.b.acc,
          out := fun x v s rt rt' => ∃∗ r1 : BitVec 64, ∃∗ r2 : BitVec 64, ∃∗ hdr : List (BitVec 64),
            ∃∗ hdr1 : List (BitVec 64),
            ⌜rt.toNat ≤ r1.toNat ∧ r1.toNat + 72 ≤ r2.toNat ∧ r2.toNat ≤ rt'.toNat ∧ s.regs.rax.toBitVec = r1 ∧
              InRO x.R x.pa hdr ∧ hdr.length = 9 ∧ hdr1.length = 9 ∧
              (∀ j, j ≠ 2 → j ≠ 3 → hdr1.getD j 0#64 = hdr.getD j 0#64) ∧ lo32 hdr1 2 = lo32 hdr 2 ∧
              (hi32 hdr1 2).toNat = v.2.resSort ∧ hi32 hdr1 3 = hi32 hdr 3 ∧
              (lo32 hdr1 3).getLsbD 1 = v.2.isProp ∧
              (∀ i, i ≠ 1 → (lo32 hdr1 3).getLsbD i = (lo32 hdr 3).getLsbD i)⌝ ∗
            (memRegion rt (r1.toNat - rt.toNat) ∗ (r1 ↦₆₄ᵣ* hdr1) ∗
              memRegion (r1 + 72#64) (rt'.toNat - (r1.toNat + 72))),
          view := fun _ _ v => v.1, need := 48 + nd }
    (fun x fe => @checkBlockInds RState T.I x.mode fe x.p x.isRec)

end ConLecheX86.Prove.F11.Drv
