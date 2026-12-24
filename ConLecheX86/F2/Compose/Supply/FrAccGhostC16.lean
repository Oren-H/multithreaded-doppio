import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Supply.FrAccC16
import ConLecheX86.F2.Compose.Bridge.FrPreGhostC16
import ConLecheX86.F2.Compose.Bridge.FrAccBiHbM
import ConLecheX86.F2.Compose.Bridge.FrPreHcellsM
import ConLecheX86.F2.Compose.Bridge.FrPreHcellsRo
import ConLecheX86.F2.Compose.Bridge.FrPreViM
import ConLecheX86.F2.Compose.Values.FrPreM
import ConLecheX86.F2.Prove.F9.FrPreLCellsM
import ConLecheX86.F2.Prove.F10.BiInit.Whole
import ConLecheX86.Compose.Values.PartFrAcc
import ConLecheX86Text.Checker3C16
import ConLecheX86Text.Checker5
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Own.PinText
import ConLecheX86.Compose.ValuePrelude
import ConLecheX86.Compose.RoSplit249
import ConLecheX86.F2.Compose.Bridge.FrAccBiRo
import ConLecheX86.Prove.F9.ClFixed
import ConLecheX86.F2.Compose.Bridge.FrPreHcellsRoText
import ConLecheX86.Hand.Own.PinCarveV4Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse
open ConLecheX86.Check (CallArgs SliceOk Code isInstrDir)
open ConLecheX86.Engine (xhostOf)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc)
open ConLecheX86.Prove.F10.Prep (OrderAcc)
open ConLecheX86.F2.Prove.F10.BiInit (wholeT)
open ConLecheX86.F2.Prove.F1.PgView (lineF)
open ConLecheX86.F2.Prove.F10.Hoist (hoistV)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK top B lo mapOf mapOf_is)

namespace ConLecheX86.F2.Compose.Supply.FrAccGhostC16

open ConLecheX86.Text.Version26 (rodata)

theorem cPbuf_lt_mapOf (a : CallArgs) : (mapOf a).cPbuf < 2 ^ 32 := by
  show (ConLecheX86.F2.Prove.F0.LayoutMap.ofL (Lof a)).cPbuf < 2 ^ 32
  unfold ConLecheX86.F2.Prove.F0.LayoutMap.ofL
  split
  · exact (by decide : ConLecheX86.F2.Model.Layout.C_PBUF < 2 ^ 32)
  · exact (by decide : ConLecheX86.F2.Model.Layout.C_PBUF_SM < 2 ^ 32)

variable {room : Room} {preB : List (BitVec 8)} {D : Nat}

theorem fr_acc_xgC [Host] {code : Program} {k0 k1 : Nat} {a₀ : CallArgs} {t₀ : MachineData}
    (hro : Code rodata k1) (hdata : ∀ d ∈ rodata, isInstrDir d = false)
    [inst : XHost] {Q : Nat → Prop} (hX : inst = (xhostOf code rodata k0 k1 a₀ t₀).narrow Q)
    {code' ro' : Program} {k0' k1' : Nat}
    (htab : ConLecheX86.Prove.F1.PgTables.TabAcc)
    (hdesc : ConLecheX86.Prove.F1.Desc.DescAcc)
    (hcls : RdOK ConLecheX86.Prove.F1.PsStr.clsAddr 512)
    (h_nil : ∀ j, j < 16 → @ConLecheX86.Check.V2.ImageSet inst.toHost code' ro' k0' k1'
      ((ConLecheX86.Prove.F1.PfNat.nilAddr.toNat + j) % 2 ^ 64))
    (h_pre : ∀ j, j < preB.length → @ConLecheX86.Check.V2.ImageSet inst.toHost code' ro' k0' k1'
      ((ConLecheX86.Prove.F10.FrMainC16.preA.toNat + j) % 2 ^ 64))
    (h_preLen : ∀ j, j < 8 → @ConLecheX86.Check.V2.ImageSet inst.toHost code' ro' k0' k1'
      ((ConLecheX86.Prove.F10.FrMainC16.preLenA.toNat + j) % 2 ^ 64)) :
    ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = B a →
      e.regs.rsp.toBitVec = top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.work a.wlen →
      GrantAcc code' ro' k0' k1' a →
      (ConLecheX86.Compose.Bridge.withArea
          (ConLecheX86.F2.Prove.F10.FrMainC16.frMainC wholeT lineF room hoistV preB) D).acc
        (ConLecheX86.F2.Compose.Bridge.FrPreGhostC16.xgC16 (mapOf a) (cPbuf_lt_mapOf a) wholeT
            ConLecheX86.F2.Compose.Bridge.FrPreViM.xvi a,
          ConLecheX86.F2.Compose.Bridge.StackMasks.loR a) e := by
  have hpn : RdOK (@ConLecheX86.Hand.Own.PinConst.pnLenA (@instLabelsOfHost inst.toHost)) 8 := by
    subst hX
    exact ConLecheX86.Hand.Own.PinCarve.V4.len_rdOK hro hdata
  have hdeps : RdOK ConLecheX86.Prove.F10.Hoist.depsA 120 := by
    subst hX
    exact ConLecheX86.F2.Compose.Bridge.FrPreHcellsRo.deps_rdOK hro hdata
  have hbi := ConLecheX86.F2.Compose.Bridge.FrAccBiHbM.hbiacc_xg (code' := code') (ro' := ro') (k0' := k0')
    (k1' := k1') hro hdata hX
  exact ConLecheX86.F2.Compose.Supply.FrAccC16.fr_acc_of_lanes (room := room) (preB := preB) (D := D)
    (fun a => ConLecheX86.F2.Compose.Bridge.FrPreGhostC16.xgC16 (mapOf a) (cPbuf_lt_mapOf a) wholeT
      ConLecheX86.F2.Compose.Bridge.FrPreViM.xvi a)
    (fun a e h14 h15 hel hb hs hg => hbi a e h14 h15 hel hb hs hg)
    (fun a e h14 hel hb hs hg => by
      rw [h14]
      have hM := mapOf_is hel
      have hend := hM.ok.endB_le
      have hwr : WrOK (Wof a) (mapOf a).endB := by
        have h0 : (0 : Nat) + (mapOf a).endB ≤ Lof a := by omega
        simpa using ConLecheX86.Compose.Values.PartFrAcc.work_wr hb hg.2.2.2.1 h0
      exact ConLecheX86.F2.Prove.F9.FrPreLCellsM.lacc_wiOf hM (Wof a) _
        (ConLecheX86.F2.Prove.F9.FrPreLCellsM.noWrap_of_call a hs hb hel) hwr htab hdesc hcls)
    (fun a hel hb _ hg => by
      show OrderAcc (ConLecheX86.F2.Compose.Values.FrPreM.orderGhost (mapOf a) (Wof a))
      have hok := (mapOf_is hel).ok
      have hin : (mapOf a).order + 4 * (mapOf a).cDecl ≤ (mapOf a).endB :=
        hok.inside ((mapOf a).order, 4 * (mapOf a).cDecl)
          (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas,
            List.mem_append, List.mem_cons, true_or, or_true])
      have hk := ConLecheX86.Compose.Values.PartFrAcc.work_wr hb hg.2.2.2.1 (Nat.le_trans hin hok.endB_le)
      simpa only [OrderAcc, ConLecheX86.F2.Compose.Values.FrPreM.orderGhost, List.length_replicate]
        using hk)
    (fun a e h14 hel hb hs hg => by
      rw [h14]
      exact ConLecheX86.F2.Compose.Bridge.FrPreHcellsM.hacc_of_eq a hel hb hs hg rfl hdeps)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun _ => Nat.le_refl _)
    (fun a => ⟨rfl, ConLecheX86.Prove.F9.ClCheck.Fix.bytesOf_length a.b⟩)
    (fun _ => rfl)
    h_nil h_pre h_preLen hpn

theorem hacc_xgC [Host] {code : Program} {k0 k1 : Nat} {a₀ : CallArgs} {t₀ : MachineData}
    (hro : Code rodata k1) (hdata : ∀ d ∈ rodata, isInstrDir d = false)
    [inst : XHost] {Q : Nat → Prop} (hX : inst = (xhostOf code rodata k0 k1 a₀ t₀).narrow Q)
    {code' ro' : Program} {k0' k1' : Nat}
    (htab : ConLecheX86.Prove.F1.PgTables.TabAcc)
    (hdesc : ConLecheX86.Prove.F1.Desc.DescAcc)
    (hcls : RdOK ConLecheX86.Prove.F1.PsStr.clsAddr 512)
    (h_nil : ∀ j, j < 16 → @ConLecheX86.Check.V2.ImageSet inst.toHost code' ro' k0' k1'
      ((ConLecheX86.Prove.F1.PfNat.nilAddr.toNat + j) % 2 ^ 64))
    (h_pre : ∀ j, j < preB.length → @ConLecheX86.Check.V2.ImageSet inst.toHost code' ro' k0' k1'
      ((ConLecheX86.Prove.F10.FrMainC16.preA.toNat + j) % 2 ^ 64))
    (h_preLen : ∀ j, j < 8 → @ConLecheX86.Check.V2.ImageSet inst.toHost code' ro' k0' k1'
      ((ConLecheX86.Prove.F10.FrMainC16.preLenA.toNat + j) % 2 ^ 64)) :
    ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = B a →
      e.regs.rsp.toBitVec = top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.work a.wlen →
      GrantAcc code' ro' k0' k1' a →
      (ConLecheX86.F2.Prove.F10.FrMainC16.frMainC wholeT lineF room hoistV preB).acc
        (ConLecheX86.F2.Compose.Bridge.FrPreGhostC16.xgC16 (mapOf a) (cPbuf_lt_mapOf a) wholeT
          ConLecheX86.F2.Compose.Bridge.FrPreViM.xvi a) e :=
  fun a e h14 h15 hrsp hel hb hs hg =>
    (fr_acc_xgC (room := room) (preB := preB) (D := 0) hro hdata hX htab hdesc hcls h_nil h_pre h_preLen
      a e h14 h15 hrsp hel hb hs hg).1

end ConLecheX86.F2.Compose.Supply.FrAccGhostC16

/-! Axiom prints, guarded. -/
