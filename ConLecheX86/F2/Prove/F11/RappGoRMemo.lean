import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F11.RappGoRPut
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
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Store.MakerTail2
import ConLecheX86.F2.Store.HotLemmas2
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

open Lean Elab Tactic Meta in
/-- (debug) print the last `n` hypotheses of the goal. -/
elab "xlast" n:num : tactic => withMainContext do
  let lctx ← getLCtx
  let decls := (lctx.decls.toList.filterMap id).reverse.take n.getNat
  for d in decls do logInfo m!"{d.userName} : {d.type}"

/-- Close a branch whose taken condition (the last or the second last hypothesis) contradicts the tag fact `hal`. -/
macro "xtagno" hal:ident : tactic =>
  `(tactic| first
    | (rename_i hx; rw [$hal:ident] at hx; exact absurd hx (by decide))
    | (rename_i hx _; rw [$hal:ident] at hx; exact absurd hx (by decide)))

variable [XHost]

omit [XHost] in
/-- **The text's slot address** (`((h * HC) >> 44) & -16`, plus the area's address, plus kind 11's offset). -/
theorem slot_text (wbase : BitVec 64) (t : MachineData) :
    wbase + ((11400714819323198485#64 * t.regs.rdi.toBitVec) >>> 44 &&& 18446744073709551600#64) + 11534336#64 =
      wbase + BitVec.ofNat 64 (slotJ t) := by
  have hl := slotOf_lt t.regs.rdi.toBitVec
  have e : slotJ t = 16 * slotOf t.regs.rdi.toBitVec + 11534336 := by
    unfold slotJ kslot rappKind kSlots; omega
  have e2 : BitVec.ofNat 64 (16 * slotOf t.regs.rdi.toBitVec) + 11534336#64 = BitVec.ofNat 64 (slotJ t) := by
    rw [e]
    apply BitVec.eq_of_toNat_eq
    simp only [kSlots] at hl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [slot_off, BitVec.add_assoc, e2]

set_option maxHeartbeats 4000000 in
theorem r_memo {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsCode.code k) (V : Tables2) (dm dd : Nat) (x : PA V) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE) :
    (ConLecheX86.F2.Prove.F11.Rapp.GoM.cuts V dm dd x R ra t).Region ((rgoC V dm dd).Outcome dd x R ra t) (.memo v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hB⟩, hdi, hv, hcomp, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hJ16, hJdiv, hJlt⟩ := slotJ_facts t
  obtain ⟨hiok, hvok, hrbp, hr12, hus, hr13, hnl, hlen, hnw, hmemo, hst, hlim48, hres⟩ := hB.entry
  obtain ⟨hwS, hvacc, hr56, hw532, hr928, hwA⟩ := hB.acc
  have hlen2 : x.ws.length = 2097152 := hlen
  have hwA : WrOK x.wbase 16777216 := hwA
  have hnw : x.wbase.toNat + 16777216 ≤ 2 ^ 64 := hnw
  rw [← h14] at hw532 hr928
  simp only [Mem0, GCells, PCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
  rw [slot_split x.wbase x.ws hJ16 (by rw [hlen2]; simp only [aWords, kWords] at hJlt; omega)]
  have hrcx : (x.wbase + BitVec.ofNat 64 (slotJ t)).toNat = x.wbase.toNat + slotJ t := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [aWords, kWords] at hJlt; omega
  have ho0 : (x.wbase + BitVec.ofNat 64 (slotJ t) - x.wbase).toNat = slotJ t := by
    have e : x.wbase + BitVec.ofNat 64 (slotJ t) - x.wbase = BitVec.ofNat 64 (slotJ t) := by bv_omega
    rw [e, BitVec.toNat_ofNat]; simp only [aWords, kWords] at hJlt; omega
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]; simp
  rw [ht, ← h14, ← h15, ← hbx]
  xnormt
  xstep 7
  rw [hdi, slot_text]
  have hsplit : 16 * (slotJ t / 16) + 16 ≤ 8 * x.ws.length := by
    rw [hlen2]; simp only [aWords, kWords] at hJlt; omega
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := (stack_top hB.stk (n := 0) (Nat.zero_le _)).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, ht] at this
    exact this
  have hd64 := hB.dd64
  generalize hrc : x.wbase + BitVec.ofNat 64 (slotJ t) = rc at hrcx ho0 ⊢
  as_aux_lemma =>
    xrunH hk
    ·
      xcut (.miss v)
      · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hB⟩, rfl, hv, hcomp, hal,
          by show rc = x.wbase + BitVec.ofNat 64 (slotJ t); exact hrc.symm⟩
      · simp only [Mem0, GCells, PCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
        rw [slot_split x.wbase x.ws hJ16 (by rw [hlen2]; simp only [aWords, kWords] at hJlt; omega), hrc, ht,
          ← h14, ← h15, ← hbx]
        xsep hm
    ·
      xcut (.miss v)
      · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hB⟩, rfl, hv, hcomp, hal,
          by show rc = x.wbase + BitVec.ofNat 64 (slotJ t); exact hrc.symm⟩
      · simp only [Mem0, GCells, PCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
        rw [slot_split x.wbase x.ws hJ16 (by rw [hlen2]; simp only [aWords, kWords] at hJlt; omega), hrc, ht,
          ← h14, ← h15, ← hbx]
        xsep hm
    ·
      xend
      have hkw : wKey x.ws (slotJ t / 16) = t.regs.rdi.toBitVec := by assumption
      have hgw : wGen x.ws (slotJ t / 16) = x.gen := by assumption
      rw [hJdiv] at hkw hgw
      have hlive := memo_hit hmemo (slotOf_lt t.regs.rdi.toBitVec) hkw hgw
      have hrun := hlive (hOf t) hB.h32 (by simp)
      have hw32 := (wRes x.ws (kslot rappKind (slotOf t.regs.rdi.toBitVec))).isLt
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [ht]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        (by omega) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.ws
          ⟨by
            show rapp x.names x.us 0 x.n (hOf t) x.st =
              some ((BitVec.setWidth 64 (wRes x.ws (slotJ t / 16))).toNat, x.st)
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), hJdiv]; exact hrun,
            hiok, hvok, hvacc, Grow2.refl _, hlen, hmemo, hst, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩)))) ?_
      simp only [PCells, WalkCells]
      rw [slot_split x.wbase x.ws hJ16 (by rw [hlen2]; simp only [aWords, kWords] at hJlt; omega), hrc, ht,
        ← h14, ← h15, ← hbx]
      xsep hm

omit [XHost] in
theorem tag_app (a b : Handle) : ConLecheX86.Prove.Store.tagOf (.e (.app a b)) = 5 := rfl
omit [XHost] in
theorem tag_lam (a b : Handle) : ConLecheX86.Prove.Store.tagOf (.e (.lam a b)) = 6 := rfl
omit [XHost] in
theorem tag_pi (a b : Handle) : ConLecheX86.Prove.Store.tagOf (.e (.forallE a b)) = 7 := rfl
omit [XHost] in
theorem tag_let (a b c : Handle) : ConLecheX86.Prove.Store.tagOf (.e (.letE a b c)) = 8 := rfl
omit [XHost] in
theorem tag_proj (sn : Handle) (i : Nat) (e : Handle) : ConLecheX86.Prove.Store.tagOf (.e (.proj sn i e)) = 11 := rfl

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsCode.code k) (V : Tables2) (dm dd : Nat) (x : PA V) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE) :
    (ConLecheX86.F2.Prove.F11.Rapp.GoM.cuts V dm dd x R ra t).Region ((rgoC V dm dd).Outcome dd x R ra t) (.miss v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hB⟩, hdi, hv, hcomp, hal, hrcx⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hiok, hvok, hrbp, hr12, hus, hr13, hnl, hlen, hnw, hmemo, hst, hlim48, hres⟩ := hB.entry
  have hgd := hB.guard
  have hdd48 : 48 ≤ dd := by have := hres hgd; omega
  have hdd32 : 32 ≤ dd := by omega
  have hd64 := hB.dd64
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]; simp
  obtain ⟨hrs, hws⟩ := stack_top hB.stk (n := 16) (by omega)
  rw [ht] at hrs hws
  have hOK := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.ofA hB.entry hB.acc
  simp only [Mem0, GCells, PCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
  rw [ht, frame3 _ hdd32 hd64, ← h14, ← h15, ← hbx]
  xnormt
  have hF : Frame dm dd x t 24 { s with regs := { s.regs with rsp := ⟨s.regs.rsp.toBitVec - 24#64⟩ } } :=
    ⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [ht], ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hB⟩
  rcases v with _ | _ | _ | ⟨c, u⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | _ | _ | ⟨sn, i, e⟩ <;>
    try exact hcomp.elim
  · rw [tag_app] at hal
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno hal | skip
      xcut (.app a b)
      · exact ⟨hF, hdi, hv⟩
      · simp only [Mem3, GCells, PCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
        rw [ht, ← hrcx, ← hdi, ← h14, ← h15, ← hbx]
        xsep hm
  · rw [tag_lam] at hal
    have ha := kid_lt hiok.wf hv (c := a) (by simp [Node.kids])
    have hb := kid_lt hiok.wf hv (c := b) (by simp [Node.kids])
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno hal | skip
      xcut (.bin 6 a b (ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA x))
      · exact ⟨hF, hdi, ⟨rfl, ha, hb, Or.inr (Or.inl rfl), hv,
          by rw [rapp_lam_d x.names x.us 0 x.n hv, if_pos ha, if_pos hb]; rfl⟩, hOK⟩
      · simp only [Mem3, GCells, PCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
        rw [ht, ← hrcx, ← hdi, ← h14, ← h15, ← hbx]
        xsep hm
  · rw [tag_pi] at hal
    have ha := kid_lt hiok.wf hv (c := a) (by simp [Node.kids])
    have hb := kid_lt hiok.wf hv (c := b) (by simp [Node.kids])
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno hal | skip
      xcut (.bin 7 a b (ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA x))
      · exact ⟨hF, hdi, ⟨rfl, ha, hb, Or.inr (Or.inr rfl), hv,
          by rw [rapp_pi_d x.names x.us 0 x.n hv, if_pos ha, if_pos hb]; rfl⟩, hOK⟩
      · simp only [Mem3, GCells, PCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
        rw [ht, ← hrcx, ← hdi, ← h14, ← h15, ← hbx]
        xsep hm
  · rw [tag_let] at hal
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno hal | skip
      xcut (.lett a b c)
      · exact ⟨hF, hdi, hv⟩
      · simp only [Mem3, GCells, PCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
        rw [ht, ← hrcx, ← hdi, ← h14, ← h15, ← hbx]
        xsep hm
  · rw [tag_proj] at hal
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno hal | skip
      xcut (.proj sn i e)
      · exact ⟨hF, hdi, hv⟩
      · simp only [Mem3, GCells, PCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
        rw [ht, ← hrcx, ← hdi, ← h14, ← h15, ← hbx]
        xsep hm

end ConLecheX86.F2.Prove.F11.Rapp.GoM
