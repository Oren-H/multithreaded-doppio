import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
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
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.Prove.F11.TierCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2

section CallCM

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

/-- **THE CALL RULE OF `cm0`** (`ib_crec_make`'s contract at area 0): `wpS_callIX` with the `Area0Facts` of
the ghost, which `cm0` adds to `ibXC`'s `args`.

`hret` is asked for ONE model state, `y.σ`, and not for every `σ'` with `y.σ.store.Ext σ'.store`: `cm0`'s post
is `ibXC .. (fun _ _ => pure ()) ..` (`hpost` in the proof, by `rfl`), so `ibXC`'s first post component reads
`pure () y.σ = .ok (v, σ')` and pins `σ' = y.σ` for every descriptor. That makes this rule STRONGER - a
continuation that had to serve every reachable state now serves the one the call returns - and it is what the
back edge of the ind band needs: the cut it builds carries `blockCapsAt`'s state, which no universally
quantified `σ'` can be identified with. -/
theorem wpS_callICM {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {Dsc : Blk → RO → WR → List (BitVec 64) → CInfoH → Prop} {nd : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (cm0 W K I hI hN Dsc nd).Meets 0 f) (y : IArgs (envTier W K I hI hN) CmA)
    (hmem : P ⊢ IAt (envTier W K I hI hN) y y.x y.φ y.rt
      ((cmSig Dsc nd).xcells y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : ((callEntry s 0).noMem.regs.rdi.toBitVec.setWidth 32).toNat = 0 ∧
      (callEntry s 0).noMem.regs.rsi.toBitVec = y.a.D ∧ Dsc y.a.b y.a.R y.a.W y.a.dw y.a.c ∧
      CInfoLive y.σ.store y.a.c)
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
          ((cmSig Dsc nd).xcells y.a ∗
            (cmSig Dsc nd).out y.a () (afterCall s s').noMem y.rt rt')
          s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KCells (envTier W K I hI hN).V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗
        IbRoom y.S y.rb y.rt y.rl ∗
        ((cmSig Dsc nd).xcells y.a) ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [IAt]
    rw [hsplit]
    xent
  ·
    exact ⟨⟨by rw [F7.callEntry_r14]; exact h14, by rw [F7.callEntry_r15]; exact h15, hregs, hrep, htop,
      hlo, by
        have h : y.lo.toNat + (cmSig Dsc nd).need + 8 ≤ s.regs.rsp.toBitVec.toNat := hneed
        rw [hsp, hsub]; omega, hroom⟩, hA⟩
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    have hpost : (cm0 W K I hI hN Dsc nd).post =
        (ibXC (envTier W K I hI hN) (cmSig Dsc nd) (fun _ _ => pure ())
          (fun a _ s x' => CR0 x'.env s.regs.rax.toBitVec a.a.c)).post := rfl
    rw [hpost] at hh1
    delta ConLecheX86.F2.Prove.F11.G2.ibXC at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', rt', hh1⟩ := hh1
    cases v
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨⟨hM, -, hrep', hgeom, hacc', -, hφ, hpk, hrt, hroom'⟩, hx⟩, hh1⟩ := hh1
    obtain rfl : σ' = y.σ := by
      change Except.ok ((), y.σ) = Except.ok ((), σ') at hM
      cases hM; rfl
    refine hret s' x' φ' rt' hrep' hgeom hacc' hφ hpk hrt hroom' hx mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [IAt]
    delta Reg64s.get64
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  ·
    refine ⟨hacc, hracc, hxacc, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end CallCM

end ConLecheX86.F2.Prove.F11.Blk
