import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Prove.F9.ClFixed
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.Values.PartFrSideM
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.ClCheckJoinAssemble
import ConLecheX86.F2.Prove.F10.FrMainTwinC16
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Model.Layout
import ConLecheX86Text.F2
import ConLecheX86.Compose.FrPost.FrMainBlockJ5M

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout (W_STACK_LO W_STACK_HI_SM)
open ConLecheX86.Check (Code CallArgs SliceOk bytesOf textImage)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK RO3 GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.Prove.F10.BiInit (RoCells)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args)
open ConLecheX86.F2.Prove.F10.FrMainC16.Twin (frMainCT)
open ConLecheX86.F2.Prove.F9.ClCheck.Fix (RoFix)
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.Compose.FrPost.FrMainBlockJ (sigC sigC_meets)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5 xgJ5_ok xgJ5_vi)
open ConLecheX86.F2.Compose.ValueM (MapAt)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M (FAM CM frxM frxM_ok FrPreJ5Stmt)
open ConLecheX86.Compose.FrPost.FrMainBlockJ5M (sigC_pre_mk)

namespace ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5MT

variable [XHost]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The member of the contract family at a map. -/
abbrev CMT (room : ConLecheX86.Model.Parse.Room) (preB : List (BitVec 8)) (D : Nat) (HK : hoistV.Img → hoistV.Img → Prop) (mp : MapAt) :
    Contract (Args (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) hoistV × BitVec 64) :=
  withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) room hoistV preB HK) (D + 16)

theorem CMT_pre (room : ConLecheX86.Model.Parse.Room) (preB : List (BitVec 8)) (D : Nat)
    (HK : hoistV.Img → hoistV.Img → Prop) (mp : MapAt) :
    (CMT room preB D HK mp).pre = (CM room preB D mp).pre := rfl

/-- **`fr_main`'s block at stage 5, indexed by `MapAt`**: `frMainBlockJ5`'s fields at the ghost `frxM a`, which is
`xgJ5 a` at its own map (`frxM_ok`); `fm` at every map the layout chooses. -/
def frMainBlockJ5MT {code ro : Program} (M : CallArgs → TopModel) (k0 k1 : Nat)
    {room : ConLecheX86.Model.Parse.Room} {preB : List (BitVec 8)} {D : Nat}
    (HK : hoistV.Img → hoistV.Img → Prop) (hpre : FrPreJ5Stmt)
    (h2 : ∀ a, ElOK a → D + 16 ≤ (mapOf a).stackHi - 8 - W_STACK_LO)
    (fm : ∀ mp : MapAt, (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT mp.M) (lineFc mp.M.cStrbuf) room
      hoistV preB HK).Meets (D + 16) (Kraken.Labels.label! "fr_main"))
    (hdup : textImage code ro k0 k1 ⊢ RoFix preB ∗ textImage code ro k0 k1)
    (hrc : ∀ a, RO3 code ro k0 k1 a ⊢ RoCells (xgJ5 a).bi.ws (xgJ5 a).bi.bs ∗ RO3 code ro k0 k1 a)
    (hdeps : ∀ a, RO3 code ro k0 k1 a ⊢ (depsA ↦ᵣ depsBytes) ∗ RO3 code ro k0 k1 a)
    (hfrro : ∀ a, RO3 code ro k0 k1 a ⊢ ConLecheX86.Compose.FrPost.FrRO a ∗ anyHeap)
    (hargs : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 →
      (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room hoistV preB HK).args (xgJ5 a) e)
    (hacc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.work a.wlen →
      GrantAcc code ro k0 k1 a →
      (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room hoistV preB HK).acc (xgJ5 a) e)
    (hpost : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc code ro k0 k1 a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV preB HK) (D + 16)).res (xgJ5 a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e e' → ConLecheX86.Hand.Own.PinCells.PinsAt a →
      (withArea (frMainCT (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room
        hoistV preB HK) (D + 16)).post (xgJ5 a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e e' ∗ FrFJ5 a ⊢
        FrontOut (M a).I a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗ anyHeap) :
    ConLecheX86.F2.Prove.F9.ClCheckJoin.FrSideJ code ro M k0 k1 where
  FA := FAM
  frC := sigC (CMT room preB D HK)
  fr := sigC_meets (fun mp => meets_area (fm mp))
  frx := frxM
  FrF := FrFJ5
  fr_pre := fun a e h14 h15 hsp hok hb hw _ => by
    rw [frxM_ok hok, sigC_pre_mk, CMT_pre]
    exact hpre (D + 16) a e (xgJ5 a) hb hok hw h14 h15 hsp
      (xgJ5_ok a).ids (xgJ5_ok a).wi (xgJ5_ok a).o (xgJ5_ok a).hi (xgJ5_ok a).i0 (xgJ5_ok a).pa (xgJ5_ok a).pl
      (xgJ5_ok a).c0 (xgJ5_ok a).d0 (xgJ5_ok a).bimg (xgJ5_ok a).bhs (xgJ5_ok a).bbt (xgJ5_ok a).bbf
      (xgJ5_vi a) (xgJ5_ok a).tb (xgJ5_ok a).pb (xgJ5_ok a).inA (xgJ5_ok a).inB
      hdup (hrc a) (hdeps a) (hfrro a)
  fr_args := by
    intro a e h14 h15 hsp hok hb hi hp hw hbs _
    rw [frxM_ok hok]
    exact ⟨hargs a e h14 h15 hsp hok hb hi hp hw hbs, by
      rw [hsp]; exact ConLecheX86.F2.Compose.ValuesM.w287_fr_room a hb hok hw (h2 a hok)⟩
  fr_acc := by
    intro a e h14 h15 hsp hok hb hw hg _
    rw [frxM_ok hok]
    exact ⟨hacc a e h14 h15 hsp hok hb hw hg, by
      rw [hsp]; exact (ConLecheX86.F2.Prove.F9.ClCheck.ELM.stk a hb hok hw hg.2.2.2.1).1⟩
  fr_ends := fun _ _ _ _ h => h
  fr_post := by
    intro a e e' h14 h15 hsp hok hb hi hp hw hbs hpbs hg hres hPA
    rw [frxM_ok hok] at hres ⊢
    exact hpost a e e' h14 h15 hsp hok hb hi hp hw hbs hpbs hg hres hPA

end ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5MT

/-! ## The axioms of what this file adds -/
