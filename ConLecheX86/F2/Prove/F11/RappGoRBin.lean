import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F11.RappGoCall
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RappGoCuts
import ConLecheX86.F2.Prove.F11.RappPolicy
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rapp.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp ConLecheX86.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rapp

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells Place IsPlace wnWords oWn numW)
open ConLecheX86.F2.Prove.Walk.Wn (keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (putK)
open ConLecheX86.Hand.Kept.WkTab (WkAcc WkSt WkOK)

variable [XHost]

omit [XHost] in
theorem bin_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h a b tag : Nat}
    (ht : tag = 5 ∨ tag = 6 ∨ tag = 7) (hv : st.viewE? h = some (binK tag a b)) :
    img.us.getD (h + 1) 0 = BitVec.ofNat 32 a ∧ img.us.getD (h + 2) 0 = BitVec.ofNat 32 b ∧
      (st.decodeE a).isSome ∧ (st.decodeE b).isSome ∧
      h + 3 ≤ img.us.length ∧ (Node.e (binK tag a b)).units = 3 ∧
      ConLecheX86.Prove.Store.tagOf (.e (binK tag a b)) = tag := by
  have hf := viewE_fields hok.arena hv
  have hs := (viewE_span hok.wf2 hok.arena hv).2
  rcases ht with rfl | rfl | rfl
  · have hk := kids_app hok.wf hv
    exact ⟨hf.1, hf.2, hk.1, hk.2, hs, rfl, rfl⟩
  · have hk := kids_lam hok.wf hv
    exact ⟨hf.1, hf.2, hk.1, hk.2, hs, rfl, rfl⟩
  · have hk := kids_forallE hok.wf hv
    exact ⟨hf.1, hf.2, hk.1, hk.2, hs, rfl, rfl⟩

omit [XHost] in
theorem unit_grow {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hg : Grow2 img img') {h : Handle}
    {v : NodeE} (hv : st.viewE? h = some v) {j : Nat} (hj : j < (Node.e v).units) :
    img'.us.getD (h + j) 0 = img.us.getD (h + j) 0 := by
  obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
  obtain ⟨_, hspan⟩ := hok.wf2.span h ent hent
  rw [hev] at hspan
  have ht := hok.top
  simp only [Handle] at hspan
  exact hg.old (h + j) (by lia)

omit [XHost] in
theorem kid_unit {us : List (BitVec 32)} {n a : Nat} (hf : us.getD n 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD n 0#32)).toNat = a := by
  rw [show (0#32 : BitVec 32) = 0 from rfl, hf]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

set_option maxHeartbeats 4000000 in
theorem r_bin {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsCode.code k) (V : Tables2) (dm dd : Nat) (hc : Callees V dm dd)
    (x : PA V) (R : SepProp) (ra : Int64) (t : MachineData) (tag a b : Nat) (g : GS V) :
    (ConLecheX86.F2.Prove.F11.Rapp.GoM.cuts V dm dd x R ra t).Region (RappOut V dm dd x R ra t) (.bin tag a b g) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hB⟩, hdi, ⟨hgst, ha, hb, htag3, hv, hrA⟩, hg⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hiok, hvok, hrbp, hr12, hus, hr13, hnl, hmemo, hmk, hpl, hlim48, hres⟩ := hB.entry
  obtain ⟨hwS, hvacc, hr56, hwT, hwK⟩ := hB.acc
  have hrun := hrA x.st hiok.wf (Ext.refl _)
  have hrG := hrA
  rw [← hgst] at hrG
  have hkn := keyA_node (x := x) (t := t) hB.h32 hmemo.pos hmemo.lt
  have hgd := hB.guard
  have hdd48 : 48 + dm ≤ dd := by have := hres hgd; lia
  have hd64 := hB.dd64
  obtain ⟨hf1, hf2, hda, hdb, hspan, hw3, htg⟩ := bin_facts hiok htag3 hv
  have hf1g : g.img.us.getD (hOf t + 1) 0 = BitVec.ofNat 32 a := by
    rw [unit_grow hiok hg.grow hv (j := 1) (by lia)]; exact hf1
  have hlenG : hOf t + 1 < g.img.us.length := by rw [hg.grow.len]; lia
  have hga32 := (MkApp.kid_facts2 hiok hda).2.2
  have hgb32 := (MkApp.kid_facts2 hiok hdb).2.2
  have haccG : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec g.img := by
    rw [h14, h15]; exact hwS.of_geom hg.grow.len hg.grow.tabs hg.grow.keep
  obtain ⟨hwS1, hwS2, -, -, -⟩ := id haccG
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hB.stk (n := 24) (by lia)
  rw [ht, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hrs hws
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  rw [← hrdi] at hlenG hf1g
  simp only [Mem3, GCells, PCells, StoreCells2, HotCells, RCells]
  rw [ht, ← h14, ← h15, ← hbx]
  xnormt
  have hlo := kid_unit hf1g hga32
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    have := hB.al; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hstk32 : StackAt (dd - 32) (s.regs.rsp.toBitVec - 8) := by rw [hq]; exact stk_below hB.stk (by lia)
  have hslack : ∀ q : BitVec 64, q = s.regs.rsp.toBitVec - 8 → x.lim.toNat ≤ q.toNat →
      q.toNat + 48 + dm ≤ dd - 32 + x.lim.toNat := by
    intro q hq' _
    have e : q.toNat = t.regs.rsp.toBitVec.toNat - 32 := by rw [hq', hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have := hres hgd
    lia
  as_aux_lemma =>
    xrunH hk
    refine wpS_callGo (x := (ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub x g)) (F := ?F) (by xtgt) (hc.go hdd48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
    case F =>
      exact (s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec ∗ (s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyA x t ∗
        (s.regs.rsp.toBitVec + 8#64) ↦₆₄ slotA x t ∗ memRegion s.regs.rsp.toBitVec 4 ∗
        memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗ R
    case hd => lia
    case hmem =>
      simp only [rgoC, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, PCells, StoreCells2, HotCells, RCells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      xnormt
      xent
    case hal => exact hal0
    case hdf => exact hdf
    case hargs =>
      simp only [rgoC, PEntry, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hg.img, hg.vok, by rw [hbp]; exact hrbp, by rw [h12]; exact hr12, hus, by rw [h13]; exact hr13, hnl,
        hg.memo, hg.mark, hpl, hlim48, hslack _ rfl⟩, by rw [hlo]; exact hga32, by rw [hlo, hgst]; exact hda⟩
    case hacc =>
      simp only [rgoC, PAcc, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨haccG, by rw [h14]; exact hg.vacc, by rw [h14]; exact hr56, by rw [h14]; exact hwT, by rw [h14]; exact hwK⟩
    case hstk => exact hstk32
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
    case hway =>
      intro m ra' s' hw
      exact Runs.done (Or.inl (go_left hw (by lia) hd64 hg ht rfl hbx h14 h15 (entails_refl _) (entails_refl _) hlo (fun stp hl => by rw [← hgst]; exact left_two1 hrG hg.img.wf hl)))
    case hret =>
      intro s2 _
      rw [rgoC_post]
      refine oE fun st1 => oE fun img1 => oE fun vi1 => oE fun ws1 => oP fun hφ => ?_
      obtain ⟨hrun1, hp1⟩ := hφ
      simp only [ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun1 hp1
      rw [hlo] at hrun1
      rw [h14] at hp1
      obtain ⟨hg1, hdr1, hx1⟩ := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.after_go hg (by rw [hgst]; exact hda) hrun1 hp1
      have hlen1 : t.regs.rdi.toBitVec.toNat + 2 < img1.us.length := by
        rw [hg1.grow.len]; have := hspan; simp only [hOf] at this; lia
      have hacc1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 := by
        rw [h14, h15]; exact hwS.of_geom hg1.grow.len hg1.grow.tabs hg1.grow.keep
      obtain ⟨-, hwS2', -, -, -⟩ := id hacc1
      have hf11 : img1.us.getD (t.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := by
        rw [unit_grow hiok hg1.grow hv (j := 2) (by lia)]; exact hf2
      have hhi := kid_unit hf11 hgb32
      have hdb1 : (st1.decodeE b).isSome := isSome_ext hg1.ext hdb
      have hr1 := (MkApp.kid_facts2 hg1.img hdr1).2.2
      simp only [PCells, StoreCells2, HotCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      xnormt
      xstep 2
      rw [hkn]
      xrunH hk
      refine wpS_callGo (x := (ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub x ⟨st1, img1, vi1, ws1⟩)) (F := ?F) (by xtgt) (hc.go hdd48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case F =>
        exact (s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec ∗ (s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyA x t ∗
          (s.regs.rsp.toBitVec + 8#64) ↦₆₄ slotA x t ∗ s.regs.rsp.toBitVec ↦₃₂ BitVec.setWidth 32 s2.regs.rax.toBitVec ∗
          memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗ R
      case hd => lia
      case hmem =>
        simp only [rgoC, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, PCells, StoreCells2, HotCells, RCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        xnormt
        xent
      case hal => exact hal0
      case hdf => rfl
      case hargs =>
        simp only [rgoC, PEntry, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨hg1.img, hg1.vok, by rw [hbp]; exact hrbp, by rw [h12]; exact hr12, hus, by rw [h13]; exact hr13, hnl,
          hg1.memo, hg1.mark, hpl, hlim48, hslack _ rfl⟩, by rw [hhi]; exact hgb32, by rw [hhi]; exact hdb1⟩
      case hacc =>
        simp only [rgoC, PAcc, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hacc1, by rw [h14]; exact hg1.vacc, by rw [h14]; exact hr56, by rw [h14]; exact hwT, by rw [h14]; exact hwK⟩
      case hstk => exact hstk32
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hway =>
        intro m ra' s' hw
        exact Runs.done (Or.inl (go_left hw (by lia) hd64 hg1 ht rfl hbx h14 h15 (cell32_region _ _) (entails_refl _) hhi (fun stp hl => by rw [← hgst]; exact left_two2 hrG hg.img.wf hrun1 hl)))
      case hret =>
        intro s3 _
        rw [rgoC_post]
        refine oE fun st2 => oE fun img2 => oE fun vi2 => oE fun ws2 => oP fun hφ => ?_
        obtain ⟨hrun2, hp2⟩ := hφ
        simp only [ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun2 hp2
        rw [hhi] at hrun2
        rw [h14] at hp2
        obtain ⟨hg2, hdr2, hx2⟩ := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.after_go hg1 hdb1 hrun2 hp2
        have hlen2 : t.regs.rdi.toBitVec.toNat < img2.us.length := by
          rw [hg2.grow.len]; have := hspan; simp only [hOf] at this; lia
        have hacc2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 := by
          rw [h14, h15]; exact hwS.of_geom hg2.grow.len hg2.grow.tabs hg2.grow.keep
        obtain ⟨-, hwS2'', -, -, -⟩ := id hacc2
        have hX : BitVec.setWidth 8 (img2.us.getD t.regs.rdi.toBitVec.toNat 0#32) = BitVec.ofNat 8 tag := by
          have e := unit_grow hiok hg2.grow hv (j := 0) (by lia)
          simp only [Nat.add_zero] at e
          have e2 := tag_hdr hiok hv
          rw [htg] at e2
          exact (congrArg (BitVec.setWidth 8) e).trans e2
        have hr2 := (MkApp.kid_facts2 hg2.img hdr2).2.2
        have hdr1' : (st2.decodeE s2.regs.rax.toBitVec.toNat).isSome := isSome_ext hx2 hdr1
        simp only [PCells, StoreCells2, HotCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, afterCall, Reg64s.get64,
          Reg64s.set64]
        xnormt
        xstep 3
        rw [hkn]
        xrunH hk
        ·
          have hn5 : (BitVec.setWidth 8 (img2.us.getD t.regs.rdi.toBitVec.toNat 0#32) == 5#8) = false := by
            assumption
          have hn6 : (BitVec.setWidth 8 (img2.us.getD t.regs.rdi.toBitVec.toNat 0#32) == 6#8) = false := by
            assumption
          rw [hX] at hn5 hn6
          have h7 : tag = 7 := by
            rcases htag3 with rfl | rfl | rfl
            · exact absurd hn5 (by decide)
            · exact absurd hn6 (by decide)
            · rfl
          subst h7
          xcallHe (hc.pi hdd48) with (⟨st2, img2, s2.regs.rax.toBitVec.toNat, s3.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := FP)
          case FP =>
            exact (s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec ∗ (s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyA x t ∗
              (s.regs.rsp.toBitVec + 8#64) ↦₆₄ slotA x t ∗ s.regs.rsp.toBitVec ↦₃₂ BitVec.setWidth 32 s2.regs.rax.toBitVec ∗
              memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗ V.cells s.regs.r14.toBitVec vi2 ∗
              ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗ NumCells s.regs.r14.toBitVec ws2) ∗ HsRO s.regs.rbx.toBitVec x.names ∗ R
          case hd => lia
          case hmem =>
            simp only [MkApp.mkAppC2, ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
              StoreCells2, HotCells]
            xnormt
            xent
          case hal => exact hal0
          case hdf => rfl
          case hargs =>
            simp only [MkApp.mkAppC2, ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hg2.img, hdr1', hdr2, ?_, ?_⟩
            · simp only [BitVec.toNat_setWidth]; lia
            · simp only [BitVec.toNat_setWidth]; lia
          case hacc =>
            simp only [MkApp.mkAppC2, ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact hacc2
          case hstk => exact hstk32
          case hend =>
            intro ra' a' s' hends hm'
            obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
            exact Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
              kept_trans hkept hk'⟩ hm' (by xaf)))
          case hret =>
            intro s4 _
            simp only [MkApp.mkAppC2, ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC]
            refine oE fun st3 => oE fun img3 => oP fun hφ => ?_
            obtain ⟨hmk, hok3, hgr3⟩ := hφ
            simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmk
            have hfin : rapp x.names x.us 0 x.n (hOf t) x.st = some (s4.regs.rax.toBitVec.toNat, st3) := by
              rw [hrun, desc2, ← hgst, hrun1]
              dsimp only
              rw [hrun2]
              exact hmk
            have hr3 := (handle_bounds hok3.wf (ConLecheX86.F2.Prove.Walk.internE_node hg2.img.wf hmk)).2
            have hg3 := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.after_mk hg2 (ConLecheX86.F2.Prove.Walk.internE_ext hg2.img.wf hmk) hok3 (hc.keep.pi hmk hg2.img hok3 hgr3 hg2.vok) hg2.vacc
              hgr3
            simp only [StoreCells2, HotCells, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
            xnormt
            xrunH hk
            xcut (.put s4.regs.rax.toBitVec.toNat ⟨st3, img3, vi2, ws2⟩)
            · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hkept, hB⟩, hfin, rfl, hr3, hg3⟩
            · simp only [Mem3, GCells, PCells, StoreCells2, HotCells, RCells]
              rw [ht, ← h14, ← h15, ← hbx]
              xnormt
              xsep hm
        ·
          have he : BitVec.setWidth 8 (img2.us.getD t.regs.rdi.toBitVec.toNat 0#32) = 5#8 := by assumption
          rw [hX] at he
          have h5 := tag8 htag3 (by decide) he
          subst h5
          xcallHe (hc.app hdd48) with (⟨st2, img2, s2.regs.rax.toBitVec.toNat, s3.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := FA)
          case FA =>
            exact (s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec ∗ (s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyA x t ∗
              (s.regs.rsp.toBitVec + 8#64) ↦₆₄ slotA x t ∗ s.regs.rsp.toBitVec ↦₃₂ BitVec.setWidth 32 s2.regs.rax.toBitVec ∗
              memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗ V.cells s.regs.r14.toBitVec vi2 ∗
              ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗ NumCells s.regs.r14.toBitVec ws2) ∗ HsRO s.regs.rbx.toBitVec x.names ∗ R
          case hd => lia
          case hmem =>
            simp only [MkApp.mkAppC2, ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
              StoreCells2, HotCells]
            xnormt
            xent
          case hal => exact hal0
          case hdf => rfl
          case hargs =>
            simp only [MkApp.mkAppC2, ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hg2.img, hdr1', hdr2, ?_, ?_⟩
            · simp only [BitVec.toNat_setWidth]; lia
            · simp only [BitVec.toNat_setWidth]; lia
          case hacc =>
            simp only [MkApp.mkAppC2, ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact hacc2
          case hstk => exact hstk32
          case hend =>
            intro ra' a' s' hends hm'
            obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
            exact Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
              kept_trans hkept hk'⟩ hm' (by xaf)))
          case hret =>
            intro s4 _
            simp only [MkApp.mkAppC2, ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC]
            refine oE fun st3 => oE fun img3 => oP fun hφ => ?_
            obtain ⟨hmk, hok3, hgr3⟩ := hφ
            simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmk
            have hfin : rapp x.names x.us 0 x.n (hOf t) x.st = some (s4.regs.rax.toBitVec.toNat, st3) := by
              rw [hrun, desc2, ← hgst, hrun1]
              dsimp only
              rw [hrun2]
              exact hmk
            have hr3 := (handle_bounds hok3.wf (ConLecheX86.F2.Prove.Walk.internE_node hg2.img.wf hmk)).2
            have hg3 := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.after_mk hg2 (ConLecheX86.F2.Prove.Walk.internE_ext hg2.img.wf hmk) hok3 (hc.keep.app hmk hg2.img hok3 hgr3 hg2.vok) hg2.vacc
              hgr3
            simp only [StoreCells2, HotCells, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
            xnormt
            xrunH hk
            xcut (.put s4.regs.rax.toBitVec.toNat ⟨st3, img3, vi2, ws2⟩)
            · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hkept, hB⟩, hfin, rfl, hr3, hg3⟩
            · simp only [Mem3, GCells, PCells, StoreCells2, HotCells, RCells]
              rw [ht, ← h14, ← h15, ← hbx]
              xnormt
              xsep hm
        ·
          have he : BitVec.setWidth 8 (img2.us.getD t.regs.rdi.toBitVec.toNat 0#32) = 6#8 := by assumption
          rw [hX] at he
          have h6 := tag8 htag3 (by decide) he
          subst h6
          xcallHe (hc.lam hdd48) with (⟨st2, img2, s2.regs.rax.toBitVec.toNat, s3.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := FL)
          case FL =>
            exact (s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec ∗ (s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyA x t ∗
              (s.regs.rsp.toBitVec + 8#64) ↦₆₄ slotA x t ∗ s.regs.rsp.toBitVec ↦₃₂ BitVec.setWidth 32 s2.regs.rax.toBitVec ∗
              memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗ V.cells s.regs.r14.toBitVec vi2 ∗
              ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗ NumCells s.regs.r14.toBitVec ws2) ∗ HsRO s.regs.rbx.toBitVec x.names ∗ R
          case hd => lia
          case hmem =>
            simp only [MkApp.mkAppC2, ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
              StoreCells2, HotCells]
            xnormt
            xent
          case hal => exact hal0
          case hdf => rfl
          case hargs =>
            simp only [MkApp.mkAppC2, ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hg2.img, hdr1', hdr2, ?_, ?_⟩
            · simp only [BitVec.toNat_setWidth]; lia
            · simp only [BitVec.toNat_setWidth]; lia
          case hacc =>
            simp only [MkApp.mkAppC2, ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact hacc2
          case hstk => exact hstk32
          case hend =>
            intro ra' a' s' hends hm'
            obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
            exact Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
              kept_trans hkept hk'⟩ hm' (by xaf)))
          case hret =>
            intro s4 _
            simp only [MkApp.mkAppC2, ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC]
            refine oE fun st3 => oE fun img3 => oP fun hφ => ?_
            obtain ⟨hmk, hok3, hgr3⟩ := hφ
            simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmk
            have hfin : rapp x.names x.us 0 x.n (hOf t) x.st = some (s4.regs.rax.toBitVec.toNat, st3) := by
              rw [hrun, desc2, ← hgst, hrun1]
              dsimp only
              rw [hrun2]
              exact hmk
            have hr3 := (handle_bounds hok3.wf (ConLecheX86.F2.Prove.Walk.internE_node hg2.img.wf hmk)).2
            have hg3 := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.after_mk hg2 (ConLecheX86.F2.Prove.Walk.internE_ext hg2.img.wf hmk) hok3 (hc.keep.lam hmk hg2.img hok3 hgr3 hg2.vok) hg2.vacc
              hgr3
            simp only [StoreCells2, HotCells, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
            xnormt
            xrunH hk
            xcut (.put s4.regs.rax.toBitVec.toNat ⟨st3, img3, vi2, ws2⟩)
            · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hkept, hB⟩, hfin, rfl, hr3, hg3⟩
            · simp only [Mem3, GCells, PCells, StoreCells2, HotCells, RCells]
              rw [ht, ← h14, ← h15, ← hbx]
              xnormt
              xsep hm

end ConLecheX86.F2.Prove.F11.Rapp.GoM
