import ConLecheX86.F2.Prove.F11.Nest.LendDrop
import ConLecheX86.Prove.F11.Nest.LendImg
import ConLecheX86.Prove.F11.NestState.RoomOut
import ConLecheX86.Prove.F11.Nest.FrameForms
import ConLecheX86.F2.Prove.F11.Nest.ContREntry
import ConLecheX86.Prove.F11.Nest.GrowGroupLemmas
import ConLecheX86.Prove.F11.Nest.GroupCtors
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CtorResidCode
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupKC
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.NestOccCode
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Cont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest

/-! ## The call of `ib_nest_inst_type` with the KEY lent -/

section Call

variable (T : TierI) [XHost]

/-- **`instTypeC` with the KEY lent**.  The caller holds the KEY it
wrote in the W_IB room WRITABLE (`KeyOwn`) and hands `ib_nest_inst_type` the read-only view its `xcells` asks
for; the bytes are not taken back, and they are not needed: what comes back is the callee's own
`itSig.xcells`, whose KEY half is `KeyIn true = KeyPRO`, which is exactly what the next call
(`ib_nest_cont_key`, `nkSig.xcells`) wants.

The pure factor `⌜x.a.ro = true⌝` in `Q` is what fixes the read-only door: `KeyIn false` is the OWNED word
list (`ib_nest_grow_group` rewrites its KEY between calls and needs that form), and a lend can only produce
the read-only one.  The KEY's `KEY_NPC` word is the `IT` field `nPc`, so the lent and
the returned KEY name the same count and the caller needs no parameter of its own. -/
def instTypeLentC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T IT) :=
  lendImgC (instTypeKC T mode nd)
    (fun x _ => KeyW x.a.K x.a.key x.a.nPc)
    (fun x t => ⌜x.a.ro = true⌝ ∗ (KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗
      IbRoom x.S x.rb x.rt x.rl ∗ (NctxFix x.a.C x.a.ctx x.a.holes ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))))
    (fun x => x.a.K) (fun x => 24 + 4 * x.a.nPc)

theorem instTypeLent_meets {mode : ConLeche.CheckMode} {nd : Nat} {e : Int64}
    (h : (instTypeKC T mode nd).Meets 0 e) : (instTypeLentC T mode nd).Meets 0 e := by
  refine meets_lend_img h _ (fun x _ => KeyPRO x.a.K x.a.key x.a.nPc) _ _ _
    (fun x _ => lends_KeyW x.a.K x.a.key x.a.nPc) (fun x _ => keyW_room x.a.K x.a.key x.a.nPc) ?_
  intro x t
  rw [sepConj_pure_left_comm]
  refine Entails.pure_left fun hro => ?_
  delta instTypeKC ibEC ibC
  dsimp only [itSig]
  rw [hro, keyIn_true]
  exact Entails.of_eq (move_in2 (KeyPRO x.a.K x.a.key x.a.nPc) (KCells T.V x.S x.B x.x)
    (KnotWords x.S x.lim x.φ false) (IbRoom x.S x.rb x.rt x.rl) (NctxFix x.a.C x.a.ctx x.a.holes)
    (memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)))

/-- **The call rule of `instTypeLentC`** (`wpS_callI` with the KEY handed in writable and not taken back): the
caller holds `NctxFix ∗ KeyOwn` where `ibC` holds `itSig.xcells`; the return is `instTypeC`'s (`itSig.xcells`, the
read-only KEY, and the room's new bytes). -/
theorem wpS_callIL {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {mode : ConLeche.CheckMode} {nd : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (instTypeLentC T mode nd).Meets 0 f) (y : IArgs T IT) (hro : y.a.ro = true)
    (hmem : P ⊢ IAt T y y.x y.φ y.rt (NctxFix y.a.C y.a.ctx y.a.holes ∗ KeyW y.a.K y.a.key y.a.nPc)
      s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : (itSig nd).regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : Nat × Handle) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      @nestInstTypeF2 RState T.I mode y.fe y.a.ctx y.a.hi y.a.key y.σ = .ok (v, σ') →
      (itSig nd).res v σ' (afterCall s s').noMem →
      KRep T.V y.fe x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl → x'.env = y.x.env →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt T y x' φ' rt'
          (((itSig nd).xcells y.a ∗ (itSig nd).out y.a v (afterCall s s').noMem y.rt rt') ∗
            RoomBytes y.a.K (24 + 4 * y.a.nPc)) s.regs.rsp.toBitVec F)))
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
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KeyW y.a.K y.a.key y.a.nPc ∗ (⌜y.a.ro = true⌝ ∗ (KCells T.V y.S y.B y.x ∗
        KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗ (NctxFix y.a.C y.a.ctx y.a.holes ∗
          memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat))))) ∗ F)
    rw [pure_sepConj_of_true hro]
    simp only [IAt]
    rw [hsplit]
    xent
  ·
    refine ⟨⟨?_, ?_, hregs, hrep, htop, hlo, ?_, hroom⟩, trivial⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · show y.lo.toNat + nd ≤ (callEntry s 0).noMem.regs.rsp.toBitVec.toNat
      rw [hsp, hsub]; omega
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    delta instTypeLentC lendImgC instTypeKC ibEC ibC at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', rt', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨⟨hm, hres, hrep', hgeom, hacc', hext, hφ, hext_pk, hrt, hroom'⟩, henv⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' rt' hm hres hrep' hgeom hacc' hext hφ hext_pk hrt hroom' henv mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [IAt]
    delta Reg64s.get64
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · refine ⟨hacc, hracc, trivial, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end Call

/-! ## The room handed back at the return -/

variable [XHost] in
/-- **The room `ib_nest_cont` used, handed back**: `ncSig.out` is
`nsOutR` and owes every byte of `[a, f)`.  Five spans in a row: the container's bytes `[a, b)` (the cut table's
`Spent`), the KEY's words `[b, c)` (the image `lendImgC` hands back), the KEY's padding `[c, d)`,
`ib_nest_inst_type`'s room `[d, e)`, and the tail call's `nsOutR` at `[e, f)`. -/
theorem cont_span4 (C : BitVec 64) (ns : NestState) {a b c d e f : BitVec 64} {l2 l3 l4 : Nat}
    (hab : a.toNat ≤ b.toNat) (hbc : b.toNat ≤ c.toNat) (hcd : c.toNat ≤ d.toNat)
    (hde : d.toNat ≤ e.toNat) (hef : e.toNat ≤ f.toNat)
    (e2 : l2 = c.toNat - b.toNat) (e3 : l3 = d.toNat - c.toNat) (e4 : l4 = e.toNat - d.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ RoomBytes b l2 ∗ memRegion c l3 ∗ memRegion d l4 ∗ nsOutR C ns e f ⊢
      nsOutR C ns a f := by
  subst e2 e3 e4
  have hdf := Nat.le_trans hde hef
  have hcf := Nat.le_trans hcd hdf
  have hbf := Nat.le_trans hbc hcf
  have j4 : memRegion d (e.toNat - d.toNat) ∗ nsOutR C ns e f ⊢ nsOutR C ns d f :=
    entails_trans (sepConj_mono_left (roomSpan_of_mem _ _)) (nsOutR_join_left hde hef)
  have j3 : memRegion c (d.toNat - c.toNat) ∗ nsOutR C ns d f ⊢ nsOutR C ns c f :=
    entails_trans (sepConj_mono_left (roomSpan_of_mem _ _)) (nsOutR_join_left hcd hdf)
  have j2 : RoomBytes b (c.toNat - b.toNat) ∗ nsOutR C ns c f ⊢ nsOutR C ns b f :=
    nsOutR_join_left hbc hcf
  have j1 : memRegion a (b.toNat - a.toNat) ∗ nsOutR C ns b f ⊢ nsOutR C ns a f :=
    entails_trans (sepConj_mono_left (roomSpan_of_mem _ _)) (nsOutR_join_left hab hbf)
  exact entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right j4)))
    (entails_trans (sepConj_mono_right (sepConj_mono_right j3)) (entails_trans (sepConj_mono_right j2) j1))

end ConLecheX86.F2.Prove.F11.Nest.Cont
