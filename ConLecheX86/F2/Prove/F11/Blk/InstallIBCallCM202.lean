import ConLecheX86.F2.Prove.F11.Blk.InstallIBCallCM
import ConLecheX86.F2.Prove.F11.Blk.InstallIBModel
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Prove.F11.Blk.InstallIBCallCM202

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk.Part202
open_if_ns ConLecheX86.Prove.F11.Blk.Part202
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.Part202

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk

/-! ## The model: what `ib_caps_at` answers -/

/-! ## The two descriptor words `ib_caps_at` writes, as the numbers `DescAtG` asks for -/

/-! ## The ten conjuncts of `DescAtG`'s IND arm -/

/-- **`wpS_callICM`'s `hregs`, ready to hand over** (`cmSig`'s four register facts at the call entry, with
`Dsc := DescAtG` as `crecMakeGIC` fixes it). A region supplies the two register equations, the liveness and
the descriptor's words as plain facts about `y.a.dw`, and does no `DescAtG` reasoning of its own. -/
theorem crec_hregs_ind {T : TierI} {s : MachineData} {y : IArgs T CmA} {cv : CValH}
    {caps : IndCapsH}
    (hrdi : ((callEntry s 0).noMem.regs.rdi.toBitVec.setWidth 32).toNat = 0)
    (hrsi : (callEntry s 0).noMem.regs.rsi.toBitVec = y.a.D)
    (hc : y.a.c = .indInfo cv caps) (hlive : CInfoLive y.σ.store y.a.c)
    (hlen : y.a.dw.length = 8)
    (h0 : y.a.dw.getD 0 0#64 = G2.capsW0 caps) (hfl : caps.flags = none)
    (h1lo : (lo32 y.a.dw 1).toNat = cv.name) (h1hi : (hi32 y.a.dw 1).toNat = cv.type)
    (h2 : ListIn y.a.b y.a.R y.a.W (y.a.dw.getD 2 0#64) cv.lps)
    (h3 : y.a.dw.getD 3 0#64 = G2.capsW3 caps)
    (hnp : caps.nparams < 2 ^ 32) (hni : caps.nIdx < 2 ^ 32)
    (h4 : ListIn y.a.b y.a.R y.a.W (y.a.dw.getD 4 0#64) caps.all)
    (h5 : ListIn y.a.b y.a.R y.a.W (y.a.dw.getD 5 0#64) caps.ctors) :
    ((callEntry s 0).noMem.regs.rdi.toBitVec.setWidth 32).toNat = 0 ∧
      (callEntry s 0).noMem.regs.rsi.toBitVec = y.a.D ∧
      DescAtG y.a.b y.a.R y.a.W y.a.dw y.a.c ∧ CInfoLive y.σ.store y.a.c := by
  refine ⟨hrdi, hrsi, ?_, hlive⟩
  rw [hc]
  exact ConLecheX86.Prove.F11.Blk.Part202.descAtG_ind_of hlen h0 hfl h1lo h1hi h2 h3 hnp hni h4 h5

/-! ## The word record extended by the room's two new runs -/

/-! ## The eight descriptor cells as one word list -/

/-! ## The call itself -/

section CallInd

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

theorem wpS_crec_call_ind {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {f : Int64} {nd : Nat} {cv : CValH} {caps : IndCapsH}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (cm0 W K I hI hN DescAtG nd).Meets 0 f) (y : IArgs (envTier W K I hI hN) CmA)
    (hmem : P ⊢ IAt (envTier W K I hI hN) y y.x y.φ y.rt
      ((cmSig DescAtG nd).xcells y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : ((callEntry s 0).noMem.regs.rdi.toBitVec.setWidth 32).toNat = 0)
    (hrsi : (callEntry s 0).noMem.regs.rsi.toBitVec = y.a.D)
    (hcc : y.a.c = .indInfo cv caps) (hlive : CInfoLive y.σ.store y.a.c)
    (hlen : y.a.dw.length = 8)
    (h0 : y.a.dw.getD 0 0#64 = G2.capsW0 caps) (hfl : caps.flags = none)
    (h1lo : (lo32 y.a.dw 1).toNat = cv.name) (h1hi : (hi32 y.a.dw 1).toNat = cv.type)
    (h2 : ListIn y.a.b y.a.R y.a.W (y.a.dw.getD 2 0#64) cv.lps)
    (h3 : y.a.dw.getD 3 0#64 = G2.capsW3 caps)
    (hnp : caps.nparams < 2 ^ 32) (hni : caps.nIdx < 2 ^ 32)
    (h4 : ListIn y.a.b y.a.R y.a.W (y.a.dw.getD 4 0#64) caps.all)
    (h5 : ListIn y.a.b y.a.R y.a.W (y.a.dw.getD 5 0#64) caps.ctors)
    (hrep : KRep (envTier W K I hI hN).V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl)
    (hA : Area0Facts y.x.env y.a.b)
    (hacc : KAcc (envTier W K I hI hN).V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl)
    (hxacc : RdOK y.a.D (8 * y.a.dw.length) ∧ y.a.b.acc ∧ ROAcc y.a.R ∧ WRAcc y.a.W)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (x' : KImg (envTier W K I hI hN).V) (φ' : Nat)
        (rt' : BitVec 64),
      KRep (envTier W K I hI hN).V y.fe x' y.σ → IGeom (envTier W K I hI hN) y.x x' →
      KAcc (envTier W K I hI hN).V y.S y.B x' →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store y.σ.store y.x.img x'.img →
      y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      CR0 x'.env (afterCall s s').noMem.regs.rax.toBitVec y.a.c →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt (envTier W K I hI hN) y x' φ' rt'
          ((cmSig DescAtG nd).xcells y.a ∗
            (cmSig DescAtG nd).out y.a () (afterCall s s').noMem y.rt rt')
          s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) :=
  wpS_callICM htgt hc y hmem h14 h15
    (crec_hregs_ind hrdi hrsi hcc hlive hlen h0 hfl h1lo h1hi h2 h3 hnp hni h4 h5)
    hrep htop hlo hneed hroom hA hacc hracc hxacc harea hal hdf hret hend

end CallInd

section XAcc

open ConLecheX86.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.F2.Prove.F11.Blk.IIns

theorem crec_xacc [XHost] {T : TierI} {a : IArgs T InA} {dl : BitVec 64} {g : Mid T}
    {aw cw : List (BitVec 64)} {rt1 : BitVec 64}
    (hroomW : WrOK a.rt (a.rl.toNat - a.rt.toNat))
    (hdlrt : dl = a.rt)
    (hmrt : (midRt T dl g).toNat = dl.toNat + 8 * g.dws.length + 8 * g.rws.length)
    (hwrl : WRLay (dl + BitVec.ofNat 64 (8 * g.dws.length)) g.wrs g.rws)
    (hrt1 : rt1.toNat = (midRt T dl g).toNat + 8 * aw.length + 8 * cw.length)
    (hrl : rt1.toNat ≤ a.rl.toNat) :
    WRAcc (g.wrs ++ [(midRt T dl g, aw)] ++
      [(midRt T dl g + BitVec.ofNat 64 (8 * aw.length), cw)]) := by
  subst hdlrt
  have hmlt : (midRt T a.rt g).toNat < 2 ^ 64 := (midRt T a.rt g).isLt
  have h1lt : rt1.toNat < 2 ^ 64 := rt1.isLt
  have hrllt : a.rl.toNat < 2 ^ 64 := a.rl.isLt
  have hoff0 : (a.rt + BitVec.ofNat 64 (8 * g.dws.length) - a.rt).toNat
      = (8 * g.dws.length) % 2 ^ 64 := by
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  have hoffA : (midRt T a.rt g - a.rt).toNat
      = (8 * g.dws.length + 8 * g.rws.length) % 2 ^ 64 := by
    show (a.rt + BitVec.ofNat 64 (8 * g.dws.length + 8 * g.rws.length) - a.rt).toNat = _
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  have hoffC : (midRt T a.rt g + BitVec.ofNat 64 (8 * aw.length) - a.rt).toNat
      = (8 * g.dws.length + 8 * g.rws.length + 8 * aw.length) % 2 ^ 64 := by
    show (a.rt + BitVec.ofNat 64 (8 * g.dws.length + 8 * g.rws.length)
      + BitVec.ofNat 64 (8 * aw.length) - a.rt).toNat = _
    rw [ConLecheX86.Prove.F11.Blk.Part202.ofs_add_part202, bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  refine ConLecheX86.Prove.F11.Blk.Part202.wrAcc_append _ _ (ConLecheX86.Prove.F11.Blk.Part202.wrAcc_append _ _ ?_ ?_) ?_
  · exact ConLecheX86.Prove.F11.Blk.Part202.wrLay_acc_part202 g.wrs _ g.rws hwrl (RdOK.within_wr hroomW (by rw [hoff0]; omega))
  ·
    refine ⟨RdOK.within_wr hroomW ?_, trivial⟩
    show (midRt T a.rt g - a.rt).toNat + 8 * aw.length ≤ a.rl.toNat - a.rt.toNat
    rw [hoffA]
    omega
  · refine ⟨RdOK.within_wr hroomW ?_, trivial⟩
    show (midRt T a.rt g + BitVec.ofNat 64 (8 * aw.length) - a.rt).toNat + 8 * cw.length
      ≤ a.rl.toNat - a.rt.toNat
    rw [hoffC]
    omega

end XAcc

end ConLecheX86.F2.Prove.F11.Blk.Part202
