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

theorem rapp_proj_units {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    {h sn i e : Nat} (hv : st.viewE? h = some (.proj sn i e)) (hsn : sn < 2 ^ 32) (he : e < 2 ^ 32)
    {r : Nat} (hr : r = h) :
    img'.us.getD (r + 2) 0 = BitVec.ofNat 32 sn ∧ img'.us.getD (r + 3) 0 = BitVec.ofNat 32 e ∧
      u64At img'.us (r + 6) = BitVec.ofNat 64 i ∧ r + 8 ≤ img'.us.length := by
  subst r
  obtain ⟨f1, f3⟩ := (ConLecheX86.F2.Prove.F11.viewE_fields hok.arena hv : FieldsOK2 img.us h (.e (.proj sn i e)))
  obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
  have hsp := (hok.wf2.span h ent hent).2
  rw [hev] at hsp
  simp only [Node.units, Node.small, Node.words, Handle, Bool.false_eq_true, ↓reduceIte, Nat.reduceMul] at hsp
  have htop := hok.top
  have hcap := hok.wf2.top_le
  have hlen := hok.arena.len
  have g1 : u64At img'.us (h + 2) = pack sn e := by
    unfold u64At at f1 ⊢
    rw [hg.old (h + 2) (by lia), hg.old (h + 2 + 1) (by lia)]; exact f1
  have g3 : u64At img'.us (h + 6) = BitVec.ofNat 64 i := by
    unfold u64At at f3 ⊢
    rw [hg.old (h + 6) (by lia), hg.old (h + 6 + 1) (by lia)]; exact f3
  obtain ⟨u2, u3⟩ := u64At_pack g1 hsn he
  exact ⟨u2, u3, g3, by rw [hg.len]; lia⟩

theorem rapp_proj_mk {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF2)
    (hi : st.internE2 v = some (r, st')) : st'.node? r = some (.e v) ∧ Ext st st' := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact ⟨(hwf.index _ r).mp hidx, Ext.refl _⟩
  · exact ⟨ConLecheX86.Link.addNode2_node_place st _, ConLecheX86.Link.addNode2_ext hwf.toWF _⟩

set_option maxHeartbeats 4000000 in
theorem r_proj {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsCode.code k) (V : Tables2) (dm dd : Nat) (hc : Callees V dm dd)
    (x : PA V) (R : SepProp) (ra : Int64) (t : MachineData) (sn i e : Nat) :
    (cuts V dm dd x R ra t).Region (RappOut V dm dd x R ra t) (.proj sn i e) := by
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
  obtain ⟨hdsn, hde⟩ := kids_proj hiok.wf hv
  have hsn32 : sn < 2 ^ 32 := by
    have h1 : sn < t.regs.rdi.toBitVec.toNat := kid_lt hiok.wf hv (c := sn) (by simp [Node.kids])
    have h2 := hB.h32
    lia
  have he32 : e < 2 ^ 32 := (MkApp.kid_facts2 hiok hde).2.2
  have hi64 : i < 2 ^ 64 := by
    obtain ⟨ent, hent, hev⟩ := entry_of_viewE hv
    have hf := hiok.wf.fits _ ent hent
    rw [hev] at hf
    simpa [Node.fits] using hf
  have hlt : e < hOf t := kid_lt hiok.wf hv (c := e) (by simp [Node.kids])
  have hrA : ∀ stp : Store, stp.WF → Ext x.st stp →
      ConLecheX86.F2.Prove.F11.Replace.rapp x.names x.us 0 x.n (hOf t) stp = desc1 (ConLecheX86.F2.Prove.F11.Replace.rapp x.names x.us 0 x.n) (NodeE.proj sn i) e stp :=
    fun stp _ hx => by rw [rapp_proj_d x.names x.us 0 x.n (hx.viewE? hv), ite_eq_left hlt]
  have haccG : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by rw [h14, h15]; exact hwS
  obtain ⟨hwS1, hwS2, -, -, -⟩ := id haccG
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hB.stk (n := 24) (by lia)
  rw [ht, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hrs hws
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  obtain ⟨-, hu3s, -, hlenS8⟩ := rapp_proj_units hiok (Grow2.refl _) hv hsn32 he32 hrdi
  have hlenS : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by lia
  have hspan' : t.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := by have e := hrdi; simp only [hOf] at e; lia
  simp only [Mem3, GCells, PCells, StoreCells2, HotCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
  rw [ht, ← h14, ← h15, ← hbx]
  xnormt
  have hhi := unit_val hu3s he32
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
        hmemo, hmk, hpl, hlim48, hslack _ rfl⟩, by rw [hhi]; exact he32, by rw [hhi]; exact hde⟩
    case hacc =>
      simp only [rgoC, PAcc, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨haccG, by rw [h14]; exact hvacc, by rw [h14]; exact hr56, by rw [h14]; exact hwT, by rw [h14]; exact hwK⟩
    case hstk => exact hstk32
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
    case hway =>
      intro m ra' s' hw
      exact Runs.done (Or.inl (go_left hw (by lia) hd64 hg ht rfl hbx h14 h15 (entails_refl _) (entails_refl _) hhi (fun stp hl => left_one hrA hiok.wf hl)))
    case hret =>
      intro s2 _
      rw [rgoC_post]
      refine oE fun st1 => oE fun img1 => oE fun vi1 => oE fun ws1 => oP fun hφ => ?_
      obtain ⟨hrun1, hp1⟩ := hφ
      simp only [ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun1 hp1
      rw [hhi] at hrun1
      rw [h14] at hp1
      obtain ⟨hg1, hdr1, hx1⟩ := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.after_go hg hde hrun1 hp1
      obtain ⟨hu2', -, hw6, hl1⟩ := rapp_proj_units (img' := img1) hiok hg1.grow hv hsn32 he32 (r := t.regs.rdi.toBitVec.toNat) rfl
      have hlen1 : t.regs.rdi.toBitVec.toNat + 7 < img1.us.length := by lia
      have hacc1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 := by
        rw [h14, h15]; exact hwS.of_geom hg1.grow.len hg1.grow.tabs hg1.grow.keep
      obtain ⟨-, hwS2', -, -, -⟩ := id hacc1
      have hlo := unit_val hu2' hsn32
      have hw3 : (u64At img1.us (t.regs.rdi.toBitVec.toNat + 6)).toNat = i := by
        rw [hw6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
      have hr1 := (MkApp.kid_facts2 hg1.img hdr1).2.2
      have e1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = s2.regs.rax.toBitVec.toNat := by
        simp only [BitVec.toNat_setWidth]; lia
      have hdsn1 : (st1.decodeN sn).isSome := isSomeN_ext hg1.ext hdsn
      simp only [PCells, StoreCells2, HotCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.PA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      xnormt
      xstep 2
      rw [hkn]
      xrun hk
      xcallHe (hc.proj hdd48) with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := FM)
      case FM =>
        exact (s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec ∗
          (s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyA x t ∗
          (s.regs.rsp.toBitVec + 8#64) ↦₆₄ slotA x t ∗ memRegion s.regs.rsp.toBitVec 4 ∗
          memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗
          ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗ NumCells s.regs.r14.toBitVec ws1) ∗ HsRO s.regs.rbx.toBitVec x.names ∗ R
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2, HotCells,
          sepConj_emp]
        xnormt
        xent
      case hal => exact hal0
      case hdf => rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hg1.img, hg1.vok, hc.decl _ _ _ hg1.vok, by rw [hlo]; exact hdsn1, by rw [e1]; exact hdr1⟩
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hacc1, by rw [h14]; exact hg1.vacc, trivial⟩
      case hstk => exact hstk32
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
        exact Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15,
          hdf', kept_trans hkept hk'⟩ hm' (by xaf)))
      case hret =>
        intro s5 _
        simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2]
        refine oE fun st4 => oE fun img4 => oE fun vi4 => oP fun hφ => ?_
        obtain ⟨hmk, hok4, hvok4, hvacc4, hgr4, -⟩ := hφ
        simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmk hvacc4
        rw [hlo, hw3, e1] at hmk
        rw [h14] at hvacc4
        have hfin : ConLecheX86.F2.Prove.F11.Replace.rapp x.names x.us 0 x.n (hOf t) x.st = some (s5.regs.rax.toBitVec.toNat, st4) := by
          rw [rapp_proj_d x.names x.us 0 x.n hv, if_pos hlt, desc1, hrun1]
          exact hmk
        have hr5 := (handle_bounds hok4.wf ((rapp_proj_mk hg1.img.wf2 hmk).1)).2
        have hg4 := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.after_mk hg1 (rapp_proj_mk hg1.img.wf2 hmk).2 hok4 hvok4 hvacc4 hgr4
        simp only [StoreCells2, HotCells, sepConj_emp, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
        xnormt
        xrun hk
        xcut (.put s5.regs.rax.toBitVec.toNat ⟨st4, img4, vi4, ws1⟩)
        · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hkept, hB⟩, hfin, rfl, hr5, hg4⟩
        · simp only [Mem3, GCells, PCells, StoreCells2, HotCells, RCells]
          rw [ht, ← h14, ← h15, ← hbx]
          xnormt
          xsep hm

end ConLecheX86.F2.Prove.F11.Rapp.GoM
