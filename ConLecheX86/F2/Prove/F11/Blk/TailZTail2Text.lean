import ConLecheX86.F2.Prove.F11.Blk.TailZTail2
import ConLecheX86.F2.Prove.F11.Blk.TailZRun2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Env.Halves (length_halves)
open ConLecheX86.Prove.Env.Halves renaming halves → halvesE
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RcLive RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail

open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove
open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 hA msA csA rsA nmA rt5 W Fx
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo ipOf mSort mElim mRecs)

section Lemma

variable [XHost] (T : TierI)

/-- A 64-bit load of word `i` of a list, stated before the step that makes it. -/
theorem wpS_wd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {b : BitVec 64} {ws : List (BitVec 64)} (i : Nat) (h : P ⊢ (b ↦₆₄* ws) ∗ F) (hi : i < ws.length)
    (hacc : RdOK (b + BitVec.ofNat 64 (8 * i)) 8)
    (k : MemRd (Satisfies P) (b + BitVec.ofNat 64 (8 * i)) .W64 (ws.getD i 0#64) → RdOK (b + BitVec.ofNat 64 (8 * i)) 8 → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := by
  refine k ?_ hacc
  have h1 := MemRd.of_words64_word (o := 0) (w := .W64) h (by decide) hi
  rw [show b + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 0 = b + BitVec.ofNat 64 (8 * i) from BitVec.add_zero _] at h1
  simpa using h1

/-- A 32-bit load at offset `off` of a read-only word list, stated before the step that makes it. -/
theorem wpS_half {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {bb ea : BitVec 64} {ws : List (BitVec 64)} (off : Nat) (h : P ⊢ (bb ↦₆₄ᵣ* ws) ∗ F) (he : ea = bb + BitVec.ofNat 64 off)
    (ho : off % 8 + 4 ≤ 8) (hi : off / 8 < ws.length) (hacc : RdOK ea 4)
    (k : MemRd (Satisfies P) ea .W32 (BitVec.setWidth 32 (ws.getD (off / 8) 0#64 >>> (8 * (off % 8)))) → RdOK ea 4 → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := by
  refine k ?_ hacc
  rw [ConLecheX86.WordArrays.wordsRO_split bb ws (off / 8) hi, ConLecheX86.WordArrays.ofNat_mul8, SepProp.sepConj_left_comm, sepConj_assoc] at h
  have h1 := MemRd.of_pts64RO_at (w := .W32) (off := off % 8) h ho
  rw [wordOfBytes_bytesW64 _ _ _ ho] at h1
  rwa [he, show BitVec.ofNat 64 off = BitVec.ofNat 64 (8 * (off / 8)) + BitVec.ofNat 64 (off % 8) by
    rw [BitVec.ofNat_add_ofNat, Nat.div_add_mod], ← BitVec.add_assoc]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem z_after_groups {k nd : Nat} (hk : XInfixAt RbCode.code k) (hnd : 64 ≤ nd)
    (hle : F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hlh : F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (han : (mkNAnonT T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    {a : IArgs T RbA} (hrun : RunSpec T.I a.a.nPd a.a.block)
    {R : SepProp} {ra : Int64} {t s : MachineData} {g : G T}
    {post : MachineState → Prop} (hpost : ∀ st, Tgt T nd a R ra t st → post st)
    (hfx : TFx T nd a t s g)
    {sv z1 lvls3 : Handle} {sg0 sg1 sg2 : RState} {eq2 : Option Bool}
    (hsort : (hi32 g.hdr 2).toNat = sv)
    (hlvlw : (hi32 g.hdr 3).toNat = lvls3)
    (hmsort : ∀ cv, (cvTs a)[0]? = some cv →
      (@mSort RState T.I a.a.nPd (g.ns.headD 0) cv.type) a.σ = .ok (sv, sg0))
    (hz1 : (@zeroLevelF2 RState T.I) sg0 = .ok (z1, sg1))
    (heq2 : (@lvlEq? RState T.I sv z1) sg1 = .ok (eq2, sg2))
    (hpl3 : (@paramLevelsMkF2 RState T.I (lps0 a)) sg2 = .ok (lvls3, g.σ))
    (hsvlive : Leaf.LiveL g.σ.store sv)
    {groups : List (List (CValH × Nat))}
    (hgroups : (@blockGroups RState T.I (names a) lvls3 a.a.nPd a.a.nT
      ((ctors a).map fun c => (c.1, c.2.2))) g.σ = .ok (groups, g.σ))
    {recsL : List RecShape}
    (hrecsL : (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, g.σ))
    {cw : List (BitVec 64)}
    (hcsw : g.cs = (csA a ↦₆₄* cw) ∗
      memRegion (csA a + BitVec.ofNat 64 (8 * cw.length)) (24 * a.a.nC - 8 * cw.length))
    (hstandsS : ∀ e : Handle,
      Stands T a g.σ.store
        ⟨membersOf T a g.ns groups, recsL, a.a.nPd, e, sv, false, ipOf eq2, blockFlagsOf a.a.block⟩
        (hdrFin (g.hdr.set 2 (halves e sv)) (bitsOf false (ipOf eq2) (presUpTo a.a.block a.a.nT)))
        g.mw cw g.rw g.rt)
    (hstandsL : ∀ e : Handle,
      Stands T a g.σ.store
        ⟨membersOf T a g.ns groups, recsL, a.a.nPd, e, sv, true, ipOf eq2, blockFlagsOf a.a.block⟩
        (hdrFin (g.hdr.set 2 (halves e sv)) (bitsOf true (ipOf eq2) (presUpTo a.a.block a.a.nT)))
        g.mw cw g.rw g.rt) :
    wpS []
      (fun s' => Runs (Host.addrOf (k + RbCode.rb0.length + RbCode.rb1.length + RbCode.rb2.length +
        RbCode.rb3.length + RbCode.rb4.length + RbCode.rb5.length + RbCode.rb6.length +
        RbCode.rb7.length + RbCode.rb8.length + RbCode.rb9.length + RbCode.rb10.length +
        RbCode.rb11.length + RbCode.rb12.length + RbCode.rb13.length + RbCode.rb14.length +
        RbCode.rb15.length + RbCode.rb16.length + RbCode.rb17.length + RbCode.rb18.length +
        RbCode.rb19.length + RbCode.rb20.length + RbCode.rb21.length + RbCode.rb22.length +
        RbCode.rb23.length + RbCode.rb24.length + RbCode.rb25.length + RbCode.rb26.length)) s' post)
      (fun l s' => Runs l s' post) s
      (SepProp.Satisfies (TMem T nd a t ra R s.regs.rsp.toBitVec
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (bitsOf false (ipOf eq2) false)) g)) := by
  have hfx0 := hfx.toFx
  obtain ⟨hsp, h14s, h15s, hdfs, hkept, hent, halt, hnT0, hnR0, hfit, hroom, hrep0, hgeo0, hacck, hphit0⟩ :=
    id hfx0
  obtain ⟨hargs0, hacc0⟩ := id hent
  obtain ⟨h14, h15, ⟨hregs0, -⟩, -, hphit, hlim, hneed0, hrok0⟩ := id hargs0
  obtain ⟨-, hracc0, hxacc, harea0⟩ := id hacc0
  obtain ⟨hrd936, hwr944, hrd952, hwrRoom⟩ := id hracc0
  obtain ⟨hbacc, hbbw⟩ := id hxacc
  have hrtrl : (rt5 a).toNat ≤ a.rl.toNat := hroom.le2
  have hrbrt : a.rb.toNat ≤ (rt5 a).toNat := hroom.le1
  have harea : StackArea a.lo t.regs.rsp.toBitVec := harea0
  have hneed : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed0
  have hsl := s.regs.rsp.toBitVec.isLt
  have htrl := t.regs.rsp.toBitVec.isLt
  have hsps : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 := by rw [hsp]; bv_omega
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 72 := by
    rw [hsps]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := rsp_al hfx0
  have hrllt := a.rl.isLt
  have hrtlt := a.rt.isLt
  have hrt5lt := (rt5 a).isLt
  have hr8 : 4 * a.a.nT ≤ round8 (4 * a.a.nT) := by unfold round8; omega
  have hfr32 : ∀ n : Nat, n ≤ 8 → WrOK (s.regs.rsp.toBitVec + 32#64) n := by
    intro n hn
    refine harea.2.2.within ?_
    have h1 := harea.1
    have h2 := harea.2.1
    have hlo := a.lo.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hwr32 : WrOK (s.regs.rsp.toBitVec + 32#64) 8 := hfr32 8 (by omega)
  have hrd32 : RdOK (s.regs.rsp.toBitVec + 32#64) 8 := RdOK.of_wr hwr32
  have hin : ∀ (d n : Nat), a.rt.toNat + d + n ≤ a.rl.toNat → WrOK (a.rt + BitVec.ofNat 64 d) n := by
    intro d n hdn
    refine hwrRoom.within ?_
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    omega
  have hin0 : ∀ n : Nat, a.rt.toNat + n ≤ a.rl.toNat → WrOK a.rt n := by
    intro n hn
    refine hwrRoom.within ?_
    rw [BitVec.toNat_sub]
    omega
  have hinR : ∀ (d n : Nat), a.rt.toNat + d + n ≤ a.rl.toNat → RdOK (a.rt + BitVec.ofNat 64 d) n :=
    fun d n h => RdOK.of_wr (hin d n h)
  have hinR0 : ∀ n : Nat, a.rt.toNat + n ≤ a.rl.toNat → RdOK a.rt n := fun n h => RdOK.of_wr (hin0 n h)
  have hrdHdr : RdOK a.rt 72 := hinR0 72 (by omega)
  have hwrEl : WrOK (a.rt + 16#64) 4 := hwrRoom.within (by
    rw [show (a.rt + 16#64 - a.rt) = 16#64 from X86WP.bv_add_sub_cancel_left _ _]
    simp only [BitVec.toNat_ofNat]; omega)
  have hrdRs : RdOK (rsA a) (48 * a.a.nR) := hinR (72 + 40 * a.a.nT + 24 * a.a.nC) (48 * a.a.nR) (by omega)
  have hbx : s.regs.rbx.toBitVec = hA a := hfx.rbx
  have hbx' : s.regs.rbx = { toBitVec := hA a } := UInt64.toBitVec_inj.mp hbx
  have hhdr : HdrN a g.hdr g.nc := hfx.hdr
  have hhlen : g.hdr.length = 9 := hhdr.len
  have hhl2 : 2 < g.hdr.length := by omega
  have hhl3 : 3 < g.hdr.length := by omega
  have hhl8 : 8 < g.hdr.length := by omega
  have hrs : RsUpTo a g.rw a.a.nR := hfx.rs
  have hrwlen : g.rw.length = 6 * a.a.nR := hrs.1
  have hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block := hregs0.2.2.2.2.1
  have htopw : a.a.b.top ≤ a.a.b.bw.length := hregs0.2.2.2.2.2.1
  have hbwlt : a.a.b.bb.toNat + 8 * a.a.b.bw.length < 2 ^ 64 := hregs0.2.2.2.2.2.2.1
  have hlive : RbLive a.σ.store a.a := hregs0.2.2.2.2.2.2.2
  have hS : s.regs.r14.toBitVec = a.S := (congrArg (·.toBitVec) hfx.r14).trans h14
  have hB : s.regs.r15.toBitVec = a.B := (congrArg (·.toBitVec) hfx.r15).trans h15
  obtain ⟨r0, hr0⟩ : ∃ r, (recs a)[0]? = some r := by
    have h0 : 0 < (recs a).length := by rw [hfx.rlen]; omega
    exact ⟨(recs a)[0], List.getElem?_eq_getElem h0⟩
  obtain ⟨cv0, hty0⟩ : ∃ cv, (cvTs a)[0]? = some cv := by
    have h0 : 0 < (cvTs a).length := by rw [hfx.tlen]; omega
    exact ⟨(cvTs a)[0], List.getElem?_eq_getElem h0⟩
  have hl : lps0 a = cv0.levelParams := lps0_eq T hty0
  have hbxU : s.regs.rbx = { toBitVec := hA a } := UInt64.toBitVec_inj.mp hfx.rbx
  have hrs0 : RbCut.RsW T a g.rw 0 r0 := hrs.2 0 r0 (by omega) hr0
  obtain ⟨l0, hl0, hl0top, hl0cnt, hl0el⟩ : ∃ l, g.rw.getD 3 0#64 = a.a.b.bb + BitVec.ofNat 64 (8 * l) ∧
      l + F1.Decl.lpsWords r0.1.levelParams.length ≤ a.a.b.top ∧
      F1.Decl.u32At a.a.b.bw l 0 = r0.1.levelParams.length ∧
      ∀ i (hi : i < r0.1.levelParams.length), F1.Decl.u32At a.a.b.bw l (i + 1) = r0.1.levelParams[i] := by
    obtain ⟨l, hl, h1, h2, h3⟩ := hrs0.lps
    exact ⟨l, hl, h1, h2, h3⟩
  obtain ⟨lb, hlb, hlbtop, hlbcnt, hlbel⟩ : ∃ l, g.hdr.getD 4 0#64 = a.a.b.bb + BitVec.ofNat 64 (8 * l) ∧
      l + F1.Decl.lpsWords (lps0 a).length ≤ a.a.b.top ∧
      F1.Decl.u32At a.a.b.bw l 0 = (lps0 a).length ∧
      ∀ i (hi : i < (lps0 a).length), F1.Decl.u32At a.a.b.bw l (i + 1) = (lps0 a)[i] := by
    obtain ⟨l, hl, h1, h2, h3⟩ := hhdr.lps
    exact ⟨l, hl, h1, h2, h3⟩
  have hlblt : lb < a.a.b.bw.length := by
    have hw : 0 < F1.Decl.lpsWords (lps0 a).length := by unfold F1.Decl.lpsWords; omega
    omega
  have hrdL4 : RdOK (a.a.b.bb + BitVec.ofNat 64 (8 * lb)) 4 := hbacc.within (by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega)
  have hrdL8 : RdOK (a.a.b.bb + BitVec.ofNat 64 (8 * lb)) 8 := hbacc.within (by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega)
  have hl0lt : l0 < a.a.b.bw.length := by
    have hw : 0 < F1.Decl.lpsWords r0.1.levelParams.length := by unfold F1.Decl.lpsWords; omega
    omega
  have hrdB4 : RdOK (a.a.b.bb + BitVec.ofNat 64 (8 * l0)) 4 := hbacc.within (by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega)
  have hrdB8 : RdOK (a.a.b.bb + BitVec.ofNat 64 (8 * l0)) 8 := hbacc.within (by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega)
  have hb0 : r0.1.levelParams.length < 2 ^ 32 := by
    rw [← hl0cnt]; unfold F1.Decl.u32At; exact Nat.mod_lt _ (by omega)
  have hbb : (lps0 a).length < 2 ^ 32 := by
    rw [← hlbcnt]; unfold F1.Decl.u32At; exact Nat.mod_lt _ (by omega)
  have h8l0 : 8 * l0 < 2 ^ 64 := by omega
  have h8lb : 8 * lb < 2 ^ 64 := by omega
  have he0 : BitVec.setWidth 32 (a.a.b.bw.getD ((BitVec.ofNat 64 (8 * l0)).toNat / 8) 0#64 >>>
      (8 * ((BitVec.ofNat 64 (8 * l0)).toNat % 8))) = BitVec.ofNat 32 r0.1.levelParams.length := by
    apply BitVec.eq_of_toNat_eq
    rw [zU32Cell h8l0, hl0cnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb0]
  have heb : BitVec.setWidth 32 (a.a.b.bw.getD ((BitVec.ofNat 64 (8 * lb)).toNat / 8) 0#64 >>>
      (8 * ((BitVec.ofNat 64 (8 * lb)).toNat % 8))) = BitVec.ofNat 32 (lps0 a).length := by
    apply BitVec.eq_of_toNat_eq
    rw [zU32Cell h8lb, hlbcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbb]
  have hacH : ∀ d : Nat, d + 8 ≤ 72 → RdOK (hA a + BitVec.ofNat 64 d) 8 := fun d hd => by
    show RdOK (a.rt + BitVec.ofNat 64 d) 8
    exact hrdHdr.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hacR : RdOK (rsA a + 24#64) 8 := hrdRs.within (by rw [X86WP.bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; omega)
  have hacE : RdOK (a.a.b.bb + BitVec.ofNat 64 (8 * l0) + 4#64) 4 := hrdB8.within (by rw [X86WP.bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; omega)
  have hwrE' : WrOK (hA a + 16#64) 4 := hwrEl
  have hm0 : (BitVec.ofNat 64 (8 * l0)).toNat = 8 * l0 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8l0]
  have hmb : (BitVec.ofNat 64 (8 * lb)).toNat = 8 * lb := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8lb]
  have hstate : s = { s with regs := { s.regs with rbx := { toBitVec := hA a } } } := by rw [← hbx']
  rw [hstate]
  simp only [TMem, Core, Frm, rbSig, Blk.cells]
  refine X86WP.Loop.nil_goto_at (X86WP.Loop.infix_right_at
    (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
      (X86WP.infix_append_left (X86WP.infix_append_left hk)))))
    (by simp only [List.length_append]; first | rfl | omega)) rfl ?_
  refine wpS_wd (b := hA a) (ws := g.hdr) 8 (by xent) (by omega) (hacH 64 (by omega)) (fun hld1 hal1 => ?_)
  xstep 1
  all_goals (try rw [hhdr.rs])
  refine wpS_wd (b := rsA a) (ws := g.rw) 3 (by xent) (by omega) hacR (fun hld2 hal2 => ?_)
  xstep 1
  all_goals (try rw [hl0])
  refine wpS_half (bb := a.a.b.bb) (ws := a.a.b.bw) (ea := a.a.b.bb + BitVec.ofNat 64 (8 * l0)) (BitVec.ofNat 64 (8 * l0)).toNat (by xent)
    (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by omega) (by omega) hrdB4 (fun hld3 hal3 => ?_)
  xstep 5
  rotate_right 1
  refine wpS_wd (b := hA a) (ws := g.hdr) 4 (by xent) (by omega) (hacH 32 (by omega)) (fun hld4 hal4 => ?_)
  xstep 1
  rw [hlb]
  refine wpS_half (bb := a.a.b.bb) (ws := a.a.b.bw) (ea := a.a.b.bb + BitVec.ofNat 64 (8 * lb)) (BitVec.ofNat 64 (8 * lb)).toNat (by xent)
    (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by omega) (by omega) hrdL4 (fun hld5 hal5 => ?_)
  xstep 2
  xrun hk stops ["ib_read_block__small", "ib_read_block__flags"]
  case ht =>
    first
      | refine X86WP.Loop.exit_runs (fun m hm => ?_)
      | skip
    rename_i af0 hcnt0
    have hcanon : SepProp.Satisfies (TMem T nd a t ra R s.regs.rsp.toBitVec
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (bitsOf false (ipOf eq2) false)) g) m := by
      simp only [TMem, Core, Frm, rbSig, Blk.cells]
      xsep hm
    have hnil : r0.1.levelParams.length = 0 := by
      have h := congrArg BitVec.toNat (he0.symm.trans hcnt0)
      simp only [BitVec.toNat_ofNat] at h
      omega
    exact zExit1Nil T nd hk hnd han hrun hfx rfl hbxU.symm rfl rfl (by first | rfl | exact hdfs)
      ⟨rfl, rfl, rfl, rfl⟩ hty0 hl hmsort hz1 heq2 hpl3 hgroups hrecsL hsort hlvlw hr0 hnil hcsw
      hstandsS hcanon hpost
  rename_i haf hcnt
  have hne0 := beq_eq_false_iff_ne.mp hcnt
  have hn0 : 1 ≤ r0.1.levelParams.length := by
    cases Nat.eq_zero_or_pos r0.1.levelParams.length with
    | inl hcc => exact absurd (by rw [he0, hcc]) hne0
    | inr hcc => exact hcc
  obtain ⟨elim0, relps0, hlp⟩ : ∃ x xs, r0.1.levelParams = x :: xs := by
    cases hm : r0.1.levelParams with
    | nil => exact absurd hn0 (by rw [hm]; simp)
    | cons x xs => exact ⟨x, xs, rfl⟩
  have hel0 : F1.Decl.u32At a.a.b.bw l0 1 = elim0 := by
    refine (hl0el 0 (by omega)).trans ?_
    simp [hlp]
  have hbdE : elim0 < 2 ^ 32 := by
    rw [← hel0]; unfold F1.Decl.u32At; exact Nat.mod_lt _ (by omega)
  have hsw : ∀ v : BitVec 32, (BitVec.setWidth 64 v).setWidth 32 = v := by
    intro v
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := v.isLt
    omega
  have helim : BitVec.setWidth 32 (a.a.b.bw.getD ((8 * l0 + 4) / 8) 0#64 >>>
      (8 * ((8 * l0 + 4) % 8))) = BitVec.ofNat 32 elim0 := by
    apply BitVec.eq_of_toNat_eq
    rw [zU32CellN (l := l0) (j := 1) (by omega), hel0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hbdE]
  have hfit0 : 2 * l0 + 1 + r0.1.levelParams.length ≤ 2 * a.a.b.bw.length := by
    have h := hl0top; unfold F1.Decl.lpsWords at h; omega
  have hfitb : 2 * lb + 1 + (lps0 a).length ≤ 2 * a.a.b.bw.length := by
    have h := hlbtop; unfold F1.Decl.lpsWords at h; omega
  have hasR : ((halvesE a.a.b.bw).drop (2 * l0 + 1 + 1)).take (r0.1.levelParams.length - 1)
      = (r0.1.levelParams.drop 1).map (BitVec.ofNat 32) := zLpsRun hfit0 hl0el
  have hbsR : ((halvesE a.a.b.bw).drop (2 * lb + 1)).take (lps0 a).length
      = (lps0 a).map (BitVec.ofNat 32) := by
    have h := zLpsRun (d := 0) hfitb hlbel
    simpa using h
  have hlen0 : (((halvesE a.a.b.bw).drop (2 * l0 + 1 + 1)).take (r0.1.levelParams.length - 1)).length
      = r0.1.levelParams.length - 1 := by rw [hasR, List.length_map, List.length_drop]
  have hlenb : (((halvesE a.a.b.bw).drop (2 * lb + 1)).take (lps0 a).length).length
      = (lps0 a).length := by rw [hbsR, List.length_map]
  have hrdA : RdOK (a.a.b.bb + BitVec.ofNat 64 (8 * l0) + 8#64)
      (4 * (r0.1.levelParams.length - 1)) := by
    refine hbacc.within ?_
    rw [show a.a.b.bb + BitVec.ofNat 64 (8 * l0) + 8#64
        = a.a.b.bb + BitVec.ofNat 64 (8 * l0 + 8) from (zAddrRun _ _ _).symm,
      X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hrdB : RdOK (a.a.b.bb + BitVec.ofNat 64 (8 * lb) + 4#64) (4 * (lps0 a).length) := by
    refine hbacc.within ?_
    rw [show a.a.b.bb + BitVec.ofNat 64 (8 * lb) + 4#64
        = a.a.b.bb + BitVec.ofNat 64 (8 * lb + 4) from (zAddrRun _ _ _).symm,
      X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hdupA : (a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ⊢
      ((a.a.b.bb + BitVec.ofNat 64 (8 * l0) + 8#64) ↦₃₂ᵣ*
        (((halvesE a.a.b.bw).drop (2 * l0 + 1 + 1)).take (r0.1.levelParams.length - 1))) ∗ anyHeap := by
    rw [zRoHalves, ← zAddrRun, ← show 4 * (2 * l0 + 1 + 1) = 8 * l0 + 8 from by omega]
    exact zRoRun32 (by rw [length_halves]; omega) _
  have hdupB : (a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ⊢
      ((a.a.b.bb + BitVec.ofNat 64 (8 * lb) + 4#64) ↦₃₂ᵣ*
        (((halvesE a.a.b.bw).drop (2 * lb + 1)).take (lps0 a).length)) ∗ anyHeap := by
    rw [zRoHalves, ← zAddrRun, ← show 4 * (2 * lb + 1) = 8 * lb + 4 from by omega]
    exact zRoRun32 (by rw [length_halves]; omega) _
  have hdup := zRoShare2 (ZPureRO.words32RO _ _) (ZPureRO.words32RO _ _) hdupA hdupB
  have hsplit8 : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - 8 - a.lo.toNat) :=
    memRegion_split_below (n := 8) (by omega)
  have hrsi : BitVec.setWidth 64 (BitVec.ofNat 32 r0.1.levelParams.length) - 1#64
      = BitVec.ofNat 64 (r0.1.levelParams.length - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hrcx : BitVec.setWidth 64 (BitVec.ofNat 32 (lps0 a).length)
      = BitVec.ofNat 64 (lps0 a).length := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [he0, heb, hrsi, hrcx]
  xcallHe hle with (⟨a.a.b.bb + BitVec.ofNat 64 (8 * l0) + 8#64,
      a.a.b.bb + BitVec.ofNat 64 (8 * lb) + 4#64,
      ((halvesE a.a.b.bw).drop (2 * l0 + 1 + 1)).take (r0.1.levelParams.length - 1),
      ((halvesE a.a.b.bw).drop (2 * lb + 1)).take (lps0 a).length⟩ : F9.LpsEq.Args) (frame := Fe)
  case hd => exact Nat.zero_le _
  case hmem =>
    simp only [F9.LpsEq.lpsEqC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      memRegion_zero]
    rw [hsplit8]
    exact entails_trans (entails_trans (by xent : _ ⊢ (a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ _)
      (sepConj_mono_left hdup)) (by xent)
  case hal => exact hal0
  case hdf => first | rfl | exact hdfs
  case hargs =>
    refine ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩
    · rw [hlen0]; rfl
    · rw [hlenb]; rfl
    · rw [hlen0]; omega
    · rw [hlenb]; omega
  case hacc =>
    refine ⟨?_, ?_⟩
    · rw [hlen0]; exact hrdA
    · rw [hlenb]; exact hrdB
  case hstk => exact stk_at hfx0 (by omega)
  case hend => intro ra' a' s' hg' hm'; exact (hg' : False).elim
  case hret =>
    intro s4 hres4
    have hbd1 : ∀ h ∈ r0.1.levelParams.drop 1, h < 2 ^ 32 := by
      intro h hh
      refine zLpsBound hl0el h ?_
      first
        | exact List.mem_of_mem_drop hh
        | exact List.drop_subset _ _ hh
        | exact List.drop_subset _ hh
    have hbd0 : ∀ h ∈ lps0 a, h < 2 ^ 32 := zLpsBound hlbel
    have h4 := hres4.1
    rw [hasR, hbsR] at h4
    by_cases hreq : r0.1.levelParams.drop 1 = lps0 a
    ·
      have hrax1 : s4.regs.rax.toBitVec = 1#64 := by
        refine Eq.trans h4 ?_
        rw [if_pos (by rw [hreq])]
      have hrax1' : s4.regs.rax = { toBitVec := 1#64 } := UInt64.toBitVec_inj.mp hrax1
      have hs4 : s4 = { s4 with regs := { s4.regs with rax := { toBitVec := 1#64 } } } := by
        rw [← hrax1']
      rw [hs4]
      refine X86WP.Loop.nil_goto_at (X86WP.Loop.infix_right_at
        (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
          (X86WP.infix_append_left hk))))
        (by simp only [List.length_append]; first | rfl | omega)) rfl ?_
      simp only [F9.LpsEq.lpsEqC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xstep 2
      refine wpS_wd (b := hA a) (ws := g.hdr) 4 (by xent) (by omega) (hacH 32 (by omega)) (fun hld6 hal6 => ?_)
      xstep 1
      rw [hlb]
      refine wpS_half (bb := a.a.b.bb) (ws := a.a.b.bw) (ea := a.a.b.bb + BitVec.ofNat 64 (8 * lb)) (BitVec.ofNat 64 (8 * lb)).toNat (by xent)
        (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by omega) (by omega) hrdL4 (fun hld7 hal7 => ?_)
      xstep 2
      refine wpS_half (bb := a.a.b.bb) (ws := a.a.b.bw) (ea := a.a.b.bb + BitVec.ofNat 64 (8 * l0) + 4#64) ((BitVec.ofNat 64 (8 * l0)).toNat + 4) (by xent)
        (by rw [← BitVec.ofNat_add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]) (by omega) (by omega) hacE (fun hld8 hal8 => ?_)
      xstep 1
      rw [heb, hrcx, hm0, helim]
      xcallHe hlh with (⟨a.a.b.bb + BitVec.ofNat 64 (8 * lb) + 4#64,
          ((halvesE a.a.b.bw).drop (2 * lb + 1)).take (lps0 a).length,
          BitVec.ofNat 32 elim0⟩ : F9.LpsHas.Args) (frame := Fh)
      case hd => exact Nat.zero_le _
      case hmem =>
        simp only [F9.LpsHas.lpsHasC, F9.LpsEq.lpsEqC, Reg64s.get64, memRegion_zero]
        xent
      case hal => exact hal0
      case hdf => first | rfl | exact hdfs
      case hargs =>
        refine ⟨rfl, ?_, ?_, ?_⟩
        · rw [hlenb]; rfl
        · exact hsw _
        · rw [hlenb]; omega
      case hacc =>
        show RdOK (a.a.b.bb + BitVec.ofNat 64 (8 * lb) + 4#64)
          (4 * (((halvesE a.a.b.bw).drop (2 * lb + 1)).take (lps0 a).length).length)
        rw [hlenb]; exact hrdB
      case hstk => exact stk_at hfx0 (by omega)
      case hend => intro ra' a' s' hg' hm'; exact (hg' : False).elim
      case hret =>
        intro s5 hres5
        have h5 := hres5.1
        rw [hbsR] at h5
        by_cases hin0 : elim0 ∈ lps0 a
        ·
          have hrax1 : s5.regs.rax.toBitVec = 1#64 := by
            refine Eq.trans h5 ?_
            rw [if_pos ((zMem32_iff hbd0 hbdE).mpr hin0)]
          have hrax1' : s5.regs.rax = { toBitVec := 1#64 } := UInt64.toBitVec_inj.mp hrax1
          have hs5 : s5 = { s5 with regs := { s5.regs with rax := { toBitVec := 1#64 } } } := by
            rw [← hrax1']
          rw [hs5]
          refine X86WP.Loop.nil_goto_at (X86WP.Loop.infix_right_at
            (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left hk)))
            (by simp only [List.length_append]; first | rfl | omega)) rfl ?_
          simp only [F9.LpsHas.lpsHasC, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          xstep 2
          refine X86WP.Loop.exit_runs (fun m hm => ?_)
          refine zExit3HeadMem T nd hk hnd han hrun hfx rfl hbxU.symm rfl rfl
            (by first | rfl | exact hdfs) ⟨rfl, rfl, rfl, rfl⟩ hty0 hl hmsort hz1 heq2 hpl3 hgroups
            hrecsL hsort hlvlw hr0 ?_ ?_ hcsw hstandsS ?_ hpost
          · rw [hlp]; simp
          · rw [hlp]; exact hin0
          ·
            simp only [TMem, Core, Frm, rbSig, Blk.cells]
            rw [hsplit8]
            refine zSatDrop (Q := (a.a.b.bb + BitVec.ofNat 64 (8 * lb) + 4#64) ↦₃₂ᵣ*
              (((halvesE a.a.b.bw).drop (2 * lb + 1)).take (lps0 a).length)) ?_
            refine zSatDrop (Q := (a.a.b.bb + BitVec.ofNat 64 (8 * l0) + 8#64) ↦₃₂ᵣ*
              (((halvesE a.a.b.bw).drop (2 * l0 + 1 + 1)).take (r0.1.levelParams.length - 1))) ?_
            exact zSatMono (by xent) hm
        ·
          have hrax0 : s5.regs.rax.toBitVec = 0#64 := by
            refine Eq.trans h5 ?_
            rw [if_neg (fun hmm => hin0 ((zMem32_iff hbd0 hbdE).mp hmm))]
          have hrax0' : s5.regs.rax = { toBitVec := 0#64 } := UInt64.toBitVec_inj.mp hrax0
          have hs5 : s5 = { s5 with regs := { s5.regs with rax := { toBitVec := 0#64 } } } := by
            rw [← hrax0']
          rw [hs5]
          refine X86WP.Loop.nil_goto_at (X86WP.Loop.infix_right_at
            (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left hk)))
            (by simp only [List.length_append]; first | rfl | omega)) rfl ?_
          simp only [F9.LpsHas.lpsHasC, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          xstep 2
          refine wpS_half (bb := a.a.b.bb) (ws := a.a.b.bw) (ea := a.a.b.bb + BitVec.ofNat 64 (8 * l0) + 4#64) ((BitVec.ofNat 64 (8 * l0)).toNat + 4) (by xent)
            (by rw [← BitVec.ofNat_add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]) (by omega) (by omega) hacE (fun hld9 hal9 => ?_)
          iterate 8
            all_goals (try rw [helim])
            all_goals (try rw [zOrLarge])
            all_goals (try xstep)
          refine X86WP.Loop.exit_runs (fun m hm => ?_)
          have hw2 : putW (g.hdr.getD 2 0#64) 0 Width.W32
              (BitVec.setWidth 32 (a.a.b.bw.getD (((BitVec.ofNat 64 (8 * l0)).toNat + 4) / 8) 0#64 >>>
                (8 * (((BitVec.ofNat 64 (8 * l0)).toNat + 4) % 8)))) = halves elim0 sv := by
            rw [show (BitVec.ofNat 64 (8 * l0)).toNat + 4 = 8 * l0 + 4 from by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8l0], helim, zPutWHalves _ _ hbdE, ← hsort]
          rw [hw2] at hm
          have hrel : relps0 = lps0 a := by
            have h := hreq
            rw [hlp] at h
            simpa using h
          refine zExit4Flags T nd hk hfx rfl hbxU.symm rfl rfl (by first | rfl | exact hdfs)
            ⟨rfl, rfl, rfl, rfl⟩ hblk hty0 hl hmsort hz1 heq2 hpl3 hgroups hrecsL hsort hr0 hlp hrel
            hin0 hbdE hfx.cnt hfx.tl hfx.cp hfx.cl hcsw (hstandsL elim0) ?_ hpost
          simp only [TMem, Core, Frm, rbSig, Blk.cells]
          rw [hsplit8]
          refine zSatDrop (Q := (a.a.b.bb + BitVec.ofNat 64 (8 * lb) + 4#64) ↦₃₂ᵣ*
            (((halvesE a.a.b.bw).drop (2 * lb + 1)).take (lps0 a).length)) ?_
          refine zSatDrop (Q := (a.a.b.bb + BitVec.ofNat 64 (8 * l0) + 8#64) ↦₃₂ᵣ*
            (((halvesE a.a.b.bw).drop (2 * l0 + 1 + 1)).take (r0.1.levelParams.length - 1))) ?_
          exact zSatMono (by xent) hm
    ·
      have hrax0 : s4.regs.rax.toBitVec = 0#64 := by
        refine Eq.trans h4 ?_
        rw [if_neg (fun hm => hreq ((zRun_eq_iff hbd1 hbd0).mp hm))]
      have hrax0' : s4.regs.rax = { toBitVec := 0#64 } := UInt64.toBitVec_inj.mp hrax0
      have hs4 : s4 = { s4 with regs := { s4.regs with rax := { toBitVec := 0#64 } } } := by
        rw [← hrax0']
      rw [hs4]
      refine X86WP.Loop.nil_goto_at (X86WP.Loop.infix_right_at
        (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
          (X86WP.infix_append_left hk))))
        (by simp only [List.length_append]; first | rfl | omega)) rfl ?_
      simp only [F9.LpsEq.lpsEqC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xstep 2
      refine X86WP.Loop.exit_runs (fun m hm => ?_)
      refine zExit2TailNe T nd hk hnd han hrun hfx rfl hbxU.symm rfl rfl
        (by first | rfl | exact hdfs) ⟨rfl, rfl, rfl, rfl⟩ hty0 hl hmsort hz1 heq2 hpl3 hgroups
        hrecsL hsort hlvlw hr0 hreq hcsw hstandsS ?_ hpost
      simp only [TMem, Core, Frm, rbSig, Blk.cells]
      rw [hsplit8]
      refine zSatDrop (Q := (a.a.b.bb + BitVec.ofNat 64 (8 * lb) + 4#64) ↦₃₂ᵣ*
        (((halvesE a.a.b.bw).drop (2 * lb + 1)).take (lps0 a).length)) ?_
      refine zSatDrop (Q := (a.a.b.bb + BitVec.ofNat 64 (8 * l0) + 8#64) ↦₃₂ᵣ*
        (((halvesE a.a.b.bw).drop (2 * l0 + 1 + 1)).take (r0.1.levelParams.length - 1))) ?_
      exact zSatMono (by xent) hm

end Lemma

end ConLecheX86.F2.Prove.F11.Blk.RbTail
