import ConLecheX86.F2.Compose.Supply.FrSideC16
import ConLecheX86.F2.Compose.Values.FrAccM
import ConLecheX86.F2.Compose.Bridge.FrPreIdsM
import ConLecheX86.F2.Compose.Bridge.FarPlace
import ConLecheX86.F2.Compose.Values.FrPreDeclM
import ConLecheX86.Compose.Values.PartFrAcc

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.FrAccC16

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Model.Prep
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.F2.Prove.F1.Lines
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16 ConLecheX86.F2.Prove.F1.PgView
open ConLecheX86.Prove.F1.PsView (nilBytes LineAt LinesAt)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs biInitC BiCells NameW2)
open ConLecheX86.Prove.F10.BiInit (HCells RoCells HRel boolW)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec)
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.F2.Prove.F10.FrMainC16
open ConLecheX86.Prove.F10.FrMainC16 (preA preLenA)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK top B stk lo)

variable [XHost] {T : BiTabs} {F : RestFam} {room : Room} {H : HoistSpec} {preB : List (BitVec 8)} {D : Nat}

/-- A write run shortens: `WrOK` is `∀ j, j < n → XHost.wr …`. -/
theorem wr_mono {A : BitVec 64} {n m : Nat} (h : WrOK A n) (hm : m ≤ n) : WrOK A m := by
  intro j hj
  exact h j (Nat.lt_of_lt_of_le hj hm)

section Fixed

variable {code ro : Program} {k0 k1 : Nat}

/-- `htbw` at the ghost size: TAIL may be written for `(xOf a).pb` bytes, the field being at most the map's
TAIL region. -/
theorem tb_wr_pb (xOf : CallArgs → Args T F H)
    (h_tb : ∀ a, (xOf a).tb = Wof a + BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tail)
    (h_pb : ∀ a, (xOf a).pb ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cPbuf) :
    ∀ a, ElOK a → BootOK a → SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a →
      WrOK (xOf a).tb (xOf a).pb :=
  fun a hok hb _ hg =>
    wr_mono (h_tb a ▸ ConLecheX86.F2.Compose.Values.FrAccM.tail_wr hb hok hg.2.2.2.1) (h_pb a)

/-- `htbr` at the ghost size. -/
theorem tb_rd_pb (xOf : CallArgs → Args T F H)
    (h_tb : ∀ a, (xOf a).tb = Wof a + BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tail)
    (h_pb : ∀ a, (xOf a).pb ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cPbuf) :
    ∀ a, ElOK a → BootOK a → SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a →
      RdOK (xOf a).tb (xOf a).pb :=
  fun a hok hb hs hg => RdOK.of_wr (tb_wr_pb xOf h_tb h_pb a hok hb hs hg)

/-- The line reader's memory (behind `S + 2 MiB`) lies in the work region. -/
theorem rdMemAcc_wof {a : CallArgs} (hok : ElOK a) (hb : BootOK a) (hg : GrantAcc code ro k0 k1 a) :
    ConLecheX86.F2.Prove.F1.PsLines2.RdMemAcc (Wof a) := by
  have hM := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok
  have h1 : 67108864 + ConLecheX86.F2.Model.Layout.C_OVLREC ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).endB :=
    hM.inside (67108864, ConLecheX86.F2.Model.Layout.C_OVLREC)
      (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas,
        ConLecheX86.F2.Model.Layout.W_OVLREC, List.mem_append, List.mem_cons, true_or, or_true])
  have h2 := hM.endB_le
  have hw := @ConLecheX86.Compose.Values.PartFrAcc.work_wr _ a hb hg.2.2.2.1
  exact ⟨⟨hw (off := 2097152) (by omega), hw (off := 3112960) (by omega)⟩, hw (off := 2425088) (by omega), hw (off := 2425240) (by omega), hw (off := 2425560) (by omega), hw (off := 2428928) (by omega)⟩

/-- The list's words and its area lie in the work region. -/
theorem farMemAcc_wof {a : CallArgs} (hok : ElOK a) (hb : BootOK a) (hg : GrantAcc code ro k0 k1 a) :
    ConLecheX86.F2.Prove.F1.Gap.FarMemAcc (Wof a) (ConLecheX86.Compose.OuterCap.smallBit (ConLecheX86.Prove.F9.ClCheck.Lof a)) := by
  have hM := ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok
  have hle := hM.ok.endB_le
  have hw := @ConLecheX86.Compose.Values.PartFrAcc.work_wr _ a hb hg.2.2.2.1 0 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).endB (by omega)
  exact ConLecheX86.F2.Compose.Bridge.FarPlace.farMemAcc_of hM (BitVec.add_zero (Wof a) ▸ hw)

end Fixed

theorem fr_acc_of_lanes {code ro : Program} {k0 k1 : Nat} (xOf : CallArgs → Args T F H)
    (hbiacc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
      ElOK a → BootOK a → SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a →
      ConLecheX86.F2.Prove.F10.BiInit.ArgsAcc (xOf a).bi e)
    (hfacc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → ElOK a → BootOK a →
      SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a → F.acc e.regs.r14.toBitVec (xOf a).wi)
    (hordacc : ∀ a, ElOK a → BootOK a → SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a →
      OrderAcc (xOf a).o)
    (hhacc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → ElOK a → BootOK a →
      SliceOk a.work a.wlen → GrantAcc code ro k0 k1 a → H.acc e.regs.r14.toBitVec (xOf a).hi)
    (h_ids : ∀ a, (xOf a).ids = ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsImg0
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size))
    (h_decl : ∀ a, F.d (xOf a).wi = ConLecheX86.F2.Compose.Values.FrPreDeclM.declImg0
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (Wof a))
    (h_tb : ∀ a, (xOf a).tb = Wof a + BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tail)
    (h_pb : ∀ a, (xOf a).pb ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cPbuf)
    (h_in : ∀ a, (xOf a).inA = a.inp ∧ (xOf a).inB.length = a.b.size)
    (h_sm : ∀ a, (xOf a).sm = ConLecheX86.Compose.OuterCap.smallBit (ConLecheX86.Prove.F9.ClCheck.Lof a))
    (h_nil : ∀ j, j < 16 → ConLecheX86.Check.V2.ImageSet code ro k0 k1
      ((ConLecheX86.Prove.F1.PfNat.nilAddr.toNat + j) % 2 ^ 64))
    (h_pre : ∀ j, j < preB.length → ConLecheX86.Check.V2.ImageSet code ro k0 k1
      ((preA.toNat + j) % 2 ^ 64))
    (h_preLen : ∀ j, j < 8 → ConLecheX86.Check.V2.ImageSet code ro k0 k1
      ((preLenA.toNat + j) % 2 ^ 64))
    (h_pnLen : RdOK ConLecheX86.Hand.Own.PinConst.pnLenA 8) :
    ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
      e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen →
      GrantAcc code ro k0 k1 a →
      (ConLecheX86.Compose.Bridge.withArea (frMainC T F room H preB) D).acc (xOf a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e :=
  ConLecheX86.F2.Compose.Supply.FrSideC16.fr_acc_of xOf hbiacc
    (fun a hok hb _ hg => by
      rw [h_ids a]
      exact ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idAcc_of_call a hb hok hg.2.2.2.1 (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM_ok _ _))
    (fun a e h14 hok hb _ hg => by
      rw [h14, h_decl a]
      exact ConLecheX86.F2.Compose.Values.FrPreDeclM.declAcc_init a hg.2.2.2.1 hok)
    hfacc
    (tb_rd_pb xOf h_tb h_pb)
    (tb_wr_pb xOf h_tb h_pb)
    (fun _ hg => ConLecheX86.Compose.Values.PartFrAcc.rd_of_image hg h_nil)
    (fun _ hg => ConLecheX86.Compose.Values.PartFrAcc.rd_of_image hg h_pre)
    (fun _ hg => ConLecheX86.Compose.Values.PartFrAcc.rd_of_image hg h_preLen)
    (fun a hg => by
      rw [(h_in a).1, (h_in a).2]
      exact hg.1)
    hordacc hhacc (fun _ _ => h_pnLen)
    (fun _ _ h14 hok hb _ hg => by
      rw [h14, h_sm]; exact ⟨rdMemAcc_wof hok hb hg, farMemAcc_wof hok hb hg⟩)

end ConLecheX86.F2.Compose.Supply.FrAccC16
