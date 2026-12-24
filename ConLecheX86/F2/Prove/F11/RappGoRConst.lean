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
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Store2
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

/-- A name handle that decodes is a node (`GenMk.live_of_decodeN`, not imported here). -/
theorem liveN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) : ∃ v, st.node? h = some (.n v) := by
  have hne : st.viewN? h ≠ none := by
    intro h0
    rw [Store.decodeN, h0] at hd
    simp at hd
  unfold Store.viewN? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

/-- A level-list handle that decodes is a node (`GenMk.live_of_decodeLs`, not imported here). -/
theorem liveLs {st : Store} {h : Handle} (hd : (st.decodeLs h).isSome) : ∃ us, st.node? h = some (.ls us) := by
  have hne : st.viewLs? h ≠ none := by
    intro h0
    rw [Store.decodeLs, h0] at hd
    simp at hd
  unfold Store.viewLs? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

/-- **The answer of `ib_ph_app`** at a well-formed store: zero iff none, and a found pair's halves are handles. -/
theorem ph_word {st : Store} (hwf : st.WF) {e : Handle} {n : Nat} {o : Option (Handle × Handle)}
    (hd : (st.decodeE e).isSome) (hp : ConLecheX86.Prove.F11.Replace.phAppS 0 st e n = some o) :
    (o = none ↔ phW o = 0) ∧ ∀ c v : Nat, o = some (c, v) → 1 ≤ c ∧ c < 2 ^ 32 ∧ v < 2 ^ 32 := by
  obtain ⟨o', hp', hf⟩ := phAppS_ok 0 hwf n e hd
  rw [hp] at hp'
  cases hp'
  have key : ∀ c v : Nat, o = some (c, v) → 1 ≤ c ∧ c < 2 ^ 32 ∧ v < 2 ^ 32 := by
    intro c v he
    obtain ⟨hc, hv⟩ := hf c v he
    obtain ⟨_, hc'⟩ := liveN hc
    obtain ⟨_, hv'⟩ := liveLs hv
    have b12 := handle_bounds hwf hc'
    have b22 := handle_bounds hwf hv'
    exact ⟨b12.1, b12.2, b22.2⟩
  refine ⟨⟨fun h => by rw [h]; rfl, fun h => ?_⟩, key⟩
  cases o with
  | none => rfl
  | some p =>
    obtain ⟨c, v⟩ := p
    have h1 := (key c v rfl).1
    have h' := h
    simp only [phW] at h'
    simp only [Handle] at h1 h'
    exfalso
    lia

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_const {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsCode.code k) (V : Tables2) (dm dd : Nat) (hc : Callees V dm dd)
    (x : PA V) (R : SepProp) (ra : Int64) (t : MachineData) (c u : Nat) :
    (ConLecheX86.F2.Prove.F11.Rapp.GoM.cuts V dm dd x R ra t).Region ((rgoC V dm dd).Outcome dd x R ra t) (.const c u) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hB⟩, hdi, hv⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hiok, hvok, hrbp, hr12, hus, hr13, hnl, hlen, hnw, hmemo, hst, hlim48, hres⟩ := hB.entry
  obtain ⟨hwS, hvacc, hr56, hw532, hr928, hwA⟩ := hB.acc
  have hg := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.ofA hB.entry hB.acc
  have hgd := hB.guard
  have hdd48 : 48 + dm ≤ dd := by have := hres hgd; lia
  have hd64 := hB.dd64
  have h32 := hB.h32
  have hhd := hB.hd
  have ht : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]; simp
  have haccG : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by rw [h14, h15]; exact hwS
  have hstk16 : StackAt (dd - 16) (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) := stk_below hB.stk (by lia)
  have hal0 : (t.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by have := hB.al; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hrs16, hws16⟩ := stack_top hB.stk (n := 8) (by lia)
  have hws8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have := hws16.sub 0 8 (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 + BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 8#64 by
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hrs8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have := hrs16.sub 0 8 (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 + BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 8#64 by
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hrs4 : RdOK (s.regs.rsp.toBitVec - 8#64) 4 := by
    have := hrs16.sub 0 4 (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 + BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 8#64 by
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := hrs16.sub 8 8 (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec by
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  simp only [Mem0, GCells, PCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
  rw [frame1 (dd := dd) _ (by lia) hd64, ← ht, ← h14, ← h15, ← hbx]
  xnormt
  xrunH hk
  xcallHe (hc.ph16 hdd48) with (⟨x.st, x.img⟩ : PhA) (frame := F1)
  case F1 =>
    exact (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (V.cells s.regs.r14.toBitVec x.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗
        (s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen ∗ (s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase ∗
        x.wbase ↦₆₄* x.ws) ∗ HsRO s.regs.rbx.toBitVec x.names) ∗ R
  case hd => lia
  case hmem =>
    simp only [phC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2, HotCells]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; rw [ht]; exact hal0
  case hdf => exact hdf
  case hargs =>
    simp only [phC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hiok, by rw [hdi]; exact h32, by rw [hdi]; exact hhd⟩
  case hacc =>
    simp only [phC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact haccG
  case hstk =>
    show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [ht, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact hstk16
  case hend => intro ra' a' s' hends _; exact hends.elim
  case hret =>
    intro s2 _
    simp only [phC]
    refine oP fun hφ => ?_
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ
    obtain ⟨o, hph, hrax⟩ := hφ
    rw [hdi, h13, hr13] at hph
    obtain ⟨hphz, hphb⟩ := ph_word hiok.wf hhd hph
    simp only [StoreCells2, HotCells, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
    xnormt
    rcases o with _ | ⟨c', v'⟩
    · have hz : s2.regs.rax.toBitVec = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [hrax]; rfl
      have hfin : rapp x.names x.us 0 x.n (hOf t) x.st = some (hOf t, x.st) := by
        rw [rapp_const x.names x.us 0 x.n hv, appHoleS_eq, hph]
      xrun hk
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [ht]) (by first | rfl | exact hdf)
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (Nat.le_of_lt hd64) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.ws
          ⟨by
            rw [hfin]
            simp only [Option.some.injEq, Prod.mk.injEq, and_true, BitVec.toNat_setWidth]
            simp only [hOf]; rw [hdi, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))],
            hiok, hvok, hvacc, Grow2.refl _, hlen, hmemo, hst, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩)))) ?_
      simp only [PCells, StoreCells2, HotCells, WalkCells]
      rw [frame1 (dd := dd) _ (by lia) hd64, ← ht, ← h14, ← h15, ← hbx]
      xsep hm
    · obtain ⟨hc1, hc32, hv32⟩ := hphb c' v' rfl
      have hnz : ¬ s2.regs.rax.toBitVec = 0#64 := by
        intro h0
        have := congrArg BitVec.toNat h0
        rw [hrax] at this
        simp only [phW, BitVec.toNat_ofNat] at this
        lia
      xrunH hk
      xcallHe (hc.cs16 hdd48) with (⟨x.st, x.img, x.vi, x.names, c', v'⟩ : CsA V) (frame := F2)
      case F2 =>
        exact (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
          ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗ (s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen ∗
            (s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase ∗ x.wbase ↦₆₄* x.ws) ∗ R
      case hd => lia
      case hmem =>
        simp only [csC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2, HotCells]
        xnormt
        xent
      case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; rw [ht]; exact hal0
      case hdf => first | rfl | exact hdf
      case hargs =>
        simp only [csC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hiok, hvok, hrax, hc32, hv32, by rw [hbp]; exact hrbp, by rw [h12, hr12]; exact hus,
          by rw [h13, hr13]; exact hnl⟩
      case hacc =>
        simp only [csC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨haccG, by rw [h14]; exact hvacc⟩
      case hstk =>
        show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [ht, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact hstk16
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s3 _
        simp only [csC]
        refine oE fun o2 => oE fun st2 => oE fun img2 => oE fun vi2 => oP fun hφ => ?_
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ
        obtain ⟨hcs, hrax3, hok2, hvok2, hvacc2, hgr2⟩ := hφ
        rw [h12, hr12, h13, hr13] at hcs
        rw [h14] at hvacc2
        have hgrw := canonSubS_grows x.names x.us x.n hiok.wf hcs
        have hg2 := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.after_mk (g := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA x) hg hgrw.2.1 hok2 hvok2 hvacc2 hgr2
        simp only [StoreCells2, HotCells, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
        xnormt
        rcases canonSubS_cases x.names x.us x.n hiok.wf hcs with ⟨rfl, rfl⟩ | ⟨r, rfl, hgt⟩
        · have hfin : rapp x.names x.us 0 x.n (hOf t) x.st = some (hOf t, x.st) := by
            rw [rapp_const x.names x.us 0 x.n hv, appHoleS_eq, hph]; simp only; rw [hcs]
          have hz : s3.regs.rax.toBitVec = 0#64 := by
            apply BitVec.eq_of_toNat_eq; rw [hrax3]; rfl
          have hz32 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = true := by rw [hz]; rfl
          xrun hk
          xend
          refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [ht]) (by first | rfl | exact hdf)
            ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (Nat.le_of_lt hd64) ?_
          refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
            (SepProp.sepConj_mono_left (post_of x.st img2 vi2 x.ws
              ⟨by
                rw [hfin]
                simp only [Option.some.injEq, Prod.mk.injEq, and_true, BitVec.toNat_setWidth]
                simp only [hOf]; rw [hdi, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))],
                hg2.img, hg2.vok, hg2.vacc, hg2.grow, hg2.len, hg2.memo, hg2.stamps, hg2.live⟩)))) ?_
          simp only [PCells, StoreCells2, HotCells, WalkCells]
          rw [frame1 (dd := dd) _ (by lia) hd64, ← ht, ← h14, ← h15, ← hbx]
          xsep hm
        · have hfin : rapp x.names x.us 0 x.n (hOf t) x.st = some (r, st2) := by
            rw [rapp_const x.names x.us 0 x.n hv, appHoleS_eq, hph]; simp only; rw [hcs]
          have hrb : 1 ≤ r ∧ r < 2 ^ 32 := by
            obtain ⟨_, hn⟩ := live_of_decodeE hgt.2.2
            exact handle_bounds hok2.wf hn
          simp only [Handle] at hrb
          have hnz32 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by
            rw [beq_eq_false_iff_ne]
            intro h0
            have := congrArg BitVec.toNat h0
            rw [BitVec.toNat_setWidth, hrax3] at this
            simp only [Rfv.optH, BitVec.toNat_ofNat] at this
            lia
          xrunH hk
          xend
          refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [ht]) (by first | rfl | exact hdf)
            ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (Nat.le_of_lt hd64) ?_
          refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
            (SepProp.sepConj_mono_left (post_of st2 img2 vi2 x.ws
              ⟨by rw [hrax3]; exact hfin,
                hg2.img, hg2.vok, hg2.vacc, hg2.grow, hg2.len, hg2.memo, hg2.stamps, hg2.live⟩)))) ?_
          simp only [PCells, StoreCells2, HotCells, WalkCells]
          rw [frame1 (dd := dd) _ (by lia) hd64, ← ht, ← h14, ← h15, ← hbx]
          xsep hm

end ConLecheX86.F2.Prove.F11.Rapp.GoM
