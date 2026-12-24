import ConLecheX86.F2.Prove.F11.RappGoCall
import ConLecheX86.F2.Store.Facts2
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
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.RBitsIntern
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rapp.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp ConLecheX86.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rapp

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells Place IsPlace wnWords oWn numW)
open ConLecheX86.F2.Prove.Walk.Wn (keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (putK)
open ConLecheX86.Hand.Kept.WkTab (WkAcc WkSt WkOK)

variable [XHost]

/-- The words of a viewed letE node in any image grown from the image of its store: word 1 (units `h + 2`, `h + 3`)
packs `ty v`, word 3 (units `h + 6`, `h + 7`) packs `b 0`, all eight units inside the arena. -/
theorem rapp_letR_words {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    {h ty v b : Nat} (hv : st.viewE? h = some (.letE ty v b)) :
    u64At img'.us (h + 2) = pack ty v ∧ u64At img'.us (h + 6) = pack b 0 ∧ h + 8 ≤ img'.us.length := by
  obtain ⟨f1, f3⟩ := (ConLecheX86.F2.Prove.F11.viewE_fields hok.arena hv : FieldsOK2 img.us h (.e (.letE ty v b)))
  obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
  have hsp := (hok.wf2.span h ent hent).2
  rw [hev] at hsp
  simp only [Node.units, Node.small, Node.words, Handle, Bool.false_eq_true, ↓reduceIte, Nat.reduceMul] at hsp
  have htop := hok.top
  have hcap := hok.wf2.top_le
  have hlen := hok.arena.len
  refine ⟨?_, ?_, by rw [hg.len]; lia⟩
  · unfold u64At at f1 ⊢
    rw [hg.old (h + 2) (by lia), hg.old (h + 2 + 1) (by lia)]; exact f1
  · unfold u64At at f3 ⊢
    rw [hg.old (h + 6) (by lia), hg.old (h + 6 + 1) (by lia)]; exact f3

theorem rapp_let_units {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    {h ty v b : Nat} (hv : st.viewE? h = some (.letE ty v b)) (ht : ty < 2 ^ 32) (hv32 : v < 2 ^ 32)
    (hb : b < 2 ^ 32) {r : Nat} (hr : r = h) :
    img'.us.getD (r + 2) 0 = BitVec.ofNat 32 ty ∧ img'.us.getD (r + 3) 0 = BitVec.ofNat 32 v ∧
      img'.us.getD (r + 6) 0 = BitVec.ofNat 32 b ∧ r + 8 ≤ img'.us.length := by
  subst r
  obtain ⟨w1, w3, hlen⟩ := rapp_letR_words hok hg hv
  obtain ⟨u2, u3⟩ := u64At_pack w1 ht hv32
  obtain ⟨u6, -⟩ := u64At_pack w3 hb (by decide)
  exact ⟨u2, u3, u6, hlen⟩

theorem rapp_let_mk {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF2)
    (hi : st.internE2 v = some (r, st')) : st'.node? r = some (.e v) ∧ Ext st st' := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact ⟨(hwf.index _ r).mp hidx, Ext.refl _⟩
  · exact ⟨ConLecheX86.Link.addNode2_node_place st _, ConLecheX86.Link.addNode2_ext hwf.toWF _⟩

set_option maxHeartbeats 4000000 in
theorem r_let {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsCode.code k) (V : Tables2) (dm dd : Nat) (hc : Callees V dm dd)
    (x : PA V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Nat) :
    (cuts V dm dd x R ra t).Region (RappOut V dm dd x R ra t) (.lett ty v b) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hB⟩, hdi, hv⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hiok, hvok, hrbp, hr12, hus, hr13, hnl, hmemo, hmk, hpl, hlim48, hres⟩ := hB.entry
  obtain ⟨hwS, hvacc, hr56, hwT, hwK⟩ := hB.acc
  have hkn := keyA_node (x := x) (t := t) hB.h32 hmemo.pos hmemo.lt
  have hg := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.ofA hB.entry hB.acc
  have hgd := hB.guard
  have hdd48 : 48 + dm ≤ dd := by have := hres hgd; lia
  have hd64 := hB.dd64
  obtain ⟨hdty, hdv, hdb⟩ := kids_letE hiok.wf hv
  have hty32 := (MkApp.kid_facts2 hiok hdty).2.2
  have hv32 := (MkApp.kid_facts2 hiok hdv).2.2
  have hb32 := (MkApp.kid_facts2 hiok hdb).2.2
  have hlt1 : ty < hOf t := kid_lt hiok.wf hv (c := ty) (by simp [Node.kids])
  have hlt2 : v < hOf t := kid_lt hiok.wf hv (c := v) (by simp [Node.kids])
  have hlt3 : b < hOf t := kid_lt hiok.wf hv (c := b) (by simp [Node.kids])
  have hrA : ∀ stp : Store, stp.WF → Ext x.st stp →
      ConLecheX86.F2.Prove.F11.Replace.rapp x.names x.us 0 x.n (hOf t) stp = desc3 (ConLecheX86.F2.Prove.F11.Replace.rapp x.names x.us 0 x.n) NodeE.letE ty v b stp :=
    fun stp _ hx => by rw [rapp_let_d x.names x.us 0 x.n (hx.viewE? hv), ite_eq_left hlt1, ite_eq_left hlt2, ite_eq_left hlt3]
  have haccG : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by rw [h14, h15]; exact hwS
  obtain ⟨hwS1, hwS2, -, -, -⟩ := id haccG
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hB.stk (n := 24) (by lia)
  rw [ht, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hrs hws
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  obtain ⟨hu2s, -, -, hlenS8⟩ := rapp_let_units hiok (Grow2.refl _) hv hty32 hv32 hb32 hrdi
  have hlenS : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by lia
  have hspan' : t.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := by have e := hrdi; simp only [hOf] at e; lia
  simp only [Mem3, GCells, PCells, StoreCells2, HotCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
  rw [ht, ← h14, ← h15, ← hbx]
  xnormt
  have hlo := unit_val hu2s hty32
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
    xrun hk
    refine wpS_callGo (x := (ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub x (ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA x))) (F := ?F) (by xtgt) (hc.go hdd48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
    case F =>
      exact (s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec ∗ (s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyA x t ∗
        (s.regs.rsp.toBitVec + 8#64) ↦₆₄ slotA x t ∗ memRegion s.regs.rsp.toBitVec 4 ∗
        memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗ R
    case hd => lia
    case hmem =>
      simp only [rgoC, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA, PCells, StoreCells2, HotCells, RCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      xnormt
      xent
    case hal => exact hal0
    case hdf => exact hdf
    case hargs =>
      simp only [rgoC, PEntry, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hiok, hvok, by rw [hbp]; exact hrbp, by rw [h12]; exact hr12, hus, by rw [h13]; exact hr13, hnl,
        hmemo, hmk, hpl, hlim48, hslack _ rfl⟩, by rw [hlo]; exact hty32, by rw [hlo]; exact hdty⟩
    case hacc =>
      simp only [rgoC, PAcc, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨haccG, by rw [h14]; exact hvacc, by rw [h14]; exact hr56, by rw [h14]; exact hwT, by rw [h14]; exact hwK⟩
    case hstk => exact hstk32
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
    case hway =>
      intro m ra' s' hw
      exact Runs.done (Or.inl (go_left hw (by lia) hd64 hg ht rfl hbx h14 h15 (entails_refl _) (entails_refl _) hlo (fun stp hl => left_three1 hrA hiok.wf hl)))
    case hret =>
      intro s2 _
      rw [rgoC_post]
      refine oE fun st1 => oE fun img1 => oE fun vi1 => oE fun ws1 => oP fun hφ => ?_
      obtain ⟨hrun1, hp1⟩ := hφ
      simp only [ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun1 hp1
      rw [hlo] at hrun1
      rw [h14] at hp1
      obtain ⟨hg1, hdr1, hx1⟩ := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.after_go hg hdty hrun1 hp1
      obtain ⟨-, hu3', -, hl1⟩ := rapp_let_units (img' := img1) hiok hg1.grow hv hty32 hv32 hb32 (r := t.regs.rdi.toBitVec.toNat) rfl
      have hlen1 : t.regs.rdi.toBitVec.toNat + 3 < img1.us.length := by lia
      have hacc1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 := by
        rw [h14, h15]; exact hwS.of_geom hg1.grow.len hg1.grow.tabs hg1.grow.keep
      obtain ⟨-, hwS2', -, -, -⟩ := id hacc1
      have hhi := unit_val hu3' hv32
      have hdv1 : (st1.decodeE v).isSome := isSome_ext hg1.ext hdv
      have hr1 := (MkApp.kid_facts2 hg1.img hdr1).2.2
      simp only [PCells, StoreCells2, HotCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      xnormt
      xstep 2
      rw [hkn]
      xrun hk
      refine wpS_callGo (x := (ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub x ⟨st1, img1, vi1, ws1⟩)) (F := ?F2) (by xtgt) (hc.go hdd48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case F2 =>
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
          hg1.memo, hg1.mark, hpl, hlim48, hslack _ rfl⟩, by rw [hhi]; exact hv32, by rw [hhi]; exact hdv1⟩
      case hacc =>
        simp only [rgoC, PAcc, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hacc1, by rw [h14]; exact hg1.vacc, by rw [h14]; exact hr56, by rw [h14]; exact hwT, by rw [h14]; exact hwK⟩
      case hstk => exact hstk32
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hway =>
        intro m ra' s' hw
        exact Runs.done (Or.inl (go_left hw (by lia) hd64 hg1 ht rfl hbx h14 h15 (cell32_region _ _) (entails_refl _) hhi (fun stp hl => left_three2 hrA hiok.wf hrun1 hl)))
      case hret =>
        intro s3 _
        rw [rgoC_post]
        refine oE fun st2 => oE fun img2 => oE fun vi2 => oE fun ws2 => oP fun hφ => ?_
        obtain ⟨hrun2, hp2⟩ := hφ
        simp only [ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun2 hp2
        rw [hhi] at hrun2
        rw [h14] at hp2
        obtain ⟨hg2, hdr2, hx2⟩ := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.after_go hg1 hdv1 hrun2 hp2
        obtain ⟨-, -, hu6', hl2⟩ := rapp_let_units (img' := img2) hiok hg2.grow hv hty32 hv32 hb32 (r := t.regs.rdi.toBitVec.toNat) rfl
        have hlen2 : t.regs.rdi.toBitVec.toNat + 6 < img2.us.length := by lia
        have hacc2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 := by
          rw [h14, h15]; exact hwS.of_geom hg2.grow.len hg2.grow.tabs hg2.grow.keep
        obtain ⟨-, hwS2'', -, -, -⟩ := id hacc2
        have hlo3 := unit_val hu6' hb32
        have hdb2 : (st2.decodeE b).isSome := isSome_ext hg2.ext hdb
        have hr2 := (MkApp.kid_facts2 hg2.img hdr2).2.2
        simp only [PCells, StoreCells2, HotCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, afterCall, Reg64s.get64,
          Reg64s.set64]
        xnormt
        xstep 2
        rw [hkn]
        xrun hk
        refine wpS_callGo (x := (ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub x ⟨st2, img2, vi2, ws2⟩)) (F := ?F3) (by xtgt) (hc.go hdd48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
        case F3 =>
          exact (s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec ∗
            (s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyA x t ∗
            (s.regs.rsp.toBitVec + 8#64) ↦₆₄ slotA x t ∗
            s.regs.rsp.toBitVec ↦₃₂ BitVec.setWidth 32 s2.regs.rax.toBitVec ∗
            (s.regs.rsp.toBitVec + 4#64) ↦₃₂ BitVec.setWidth 32 s3.regs.rax.toBitVec ∗ R
        case hd => lia
        case hmem =>
          simp only [rgoC, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, PCells, StoreCells2, HotCells, RCells, callEntry, MachineData.noMem,
            Reg64s.get64, Reg64s.set64]
          xnormt
          xent
        case hal => exact hal0
        case hdf => rfl
        case hargs =>
          simp only [rgoC, PEntry, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨⟨hg2.img, hg2.vok, by rw [hbp]; exact hrbp, by rw [h12]; exact hr12, hus, by rw [h13]; exact hr13,
            hnl, hg2.memo, hg2.mark, hpl, hlim48, hslack _ rfl⟩, by rw [hlo3]; exact hb32,
            by rw [hlo3]; exact hdb2⟩
        case hacc =>
          simp only [rgoC, PAcc, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hacc2, by rw [h14]; exact hg2.vacc, by rw [h14]; exact hr56, by rw [h14]; exact hwT, by rw [h14]; exact hwK⟩
        case hstk => exact hstk32
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
        case hway =>
          intro m ra' s' hw
          exact Runs.done (Or.inl (go_left hw (by lia) hd64 hg2 ht rfl hbx h14 h15 (cell32_region _ _) (cell32_region _ _) hlo3 (fun stp hl => left_three3 hrA hiok.wf hrun1 hrun2 hl)))
        case hret =>
          intro s4 _
          rw [rgoC_post]
          refine oE fun st3 => oE fun img3 => oE fun vi3 => oE fun ws3 => oP fun hφ => ?_
          obtain ⟨hrun3, hp3⟩ := hφ
          simp only [ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun3 hp3
          rw [hlo3] at hrun3
          rw [h14] at hp3
          obtain ⟨hg3, hdr3, hx3⟩ := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.after_go hg2 hdb2 hrun3 hp3
          have hacc3 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img3 := by
            rw [h14, h15]; exact hwS.of_geom hg3.grow.len hg3.grow.tabs hg3.grow.keep
          have hr3 := (MkApp.kid_facts2 hg3.img hdr3).2.2
          have hdr1' : (st3.decodeE s2.regs.rax.toBitVec.toNat).isSome := isSome_ext hx3 (isSome_ext hx2 hdr1)
          have hdr2' : (st3.decodeE s3.regs.rax.toBitVec.toNat).isSome := isSome_ext hx3 hdr2
          simp only [PCells, StoreCells2, HotCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, afterCall, Reg64s.get64,
            Reg64s.set64]
          xnormt
          have e1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = s2.regs.rax.toBitVec.toNat := by
            simp only [BitVec.toNat_setWidth]; lia
          have e2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = s3.regs.rax.toBitVec.toNat := by
            simp only [BitVec.toNat_setWidth]; lia
          have e3 : (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = s4.regs.rax.toBitVec.toNat := by
            simp only [BitVec.toNat_setWidth]; lia
          xrun hk
          xcallHe (hc.letE hdd48) with (⟨st3, img3, vi3⟩ : MkArgs2 V) (frame := FM)
          case FM =>
            exact (s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec ∗
              (s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyA x t ∗
              (s.regs.rsp.toBitVec + 8#64) ↦₆₄ slotA x t ∗
              s.regs.rsp.toBitVec ↦₃₂ BitVec.setWidth 32 s2.regs.rax.toBitVec ∗
              (s.regs.rsp.toBitVec + 4#64) ↦₃₂ BitVec.setWidth 32 s3.regs.rax.toBitVec ∗
              ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗ NumCells s.regs.r14.toBitVec ws3) ∗ HsRO s.regs.rbx.toBitVec x.names ∗ R
          case hd => lia
          case hmem =>
            simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2, HotCells,
              sepConj_emp]
            xnormt
            xent
          case hal => exact hal0
          case hdf => rfl
          case hargs =>
            simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact ⟨hg3.img, hg3.vok, by rw [e1]; exact hdr1', by rw [e2]; exact hdr2', by rw [e3]; exact hdr3⟩
          case hacc =>
            simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact ⟨hacc3, by rw [h14]; exact hg3.vacc, trivial⟩
          case hstk => exact hstk32
          case hend =>
            intro ra' a' s' hends hm'
            obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
            exact Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15,
              hdf', kept_trans hkept hk'⟩ hm' (by xaf)))
          case hret =>
            intro s5 _
            simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2]
            refine oE fun st4 => oE fun img4 => oE fun vi4 => oP fun hφ => ?_
            obtain ⟨hmk, hok4, hvok4, hvacc4, hgr4, -⟩ := hφ
            simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmk hvacc4
            rw [e1, e2, e3] at hmk
            rw [h14] at hvacc4
            have hfin : ConLecheX86.F2.Prove.F11.Replace.rapp x.names x.us 0 x.n (hOf t) x.st = some (s5.regs.rax.toBitVec.toNat, st4) := by
              rw [rapp_let_d x.names x.us 0 x.n hv, if_pos hlt1, if_pos hlt2, if_pos hlt3, desc3, hrun1]
              dsimp only
              rw [hrun2]
              dsimp only
              rw [hrun3]
              exact hmk
            have hr5 := (handle_bounds hok4.wf ((rapp_let_mk hg3.img.wf2 hmk).1)).2
            have hg4 := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.after_mk hg3 (rapp_let_mk hg3.img.wf2 hmk).2 hok4 hvok4 hvacc4 hgr4
            simp only [StoreCells2, HotCells, sepConj_emp, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
            xnormt
            xrun hk
            xcut (.put s5.regs.rax.toBitVec.toNat ⟨st4, img4, vi4, ws3⟩)
            · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hkept, hB⟩, hfin, rfl, hr5, hg4⟩
            · simp only [Mem3, GCells, PCells, StoreCells2, HotCells, RCells]
              rw [ht, ← h14, ← h15, ← hbx]
              xnormt
              xsep hm

end ConLecheX86.F2.Prove.F11.Rapp.GoM
