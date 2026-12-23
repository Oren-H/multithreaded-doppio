import ConLecheX86.Prove.F1.PiObjMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

variable [XHost]

/-- A word load at word `j` of a read-only word list, stated at the goal. -/
theorem wpS_rdw {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (j : Nat) {addr : BitVec 64}
    (h : ∃ F, P ⊢ (a ↦₆₄ᵣ* W) ∗ F) (hj : j < W.length) (haddr : addr = a + BitVec.ofNat 64 (8 * j))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr .W64 (W.getD j 0#64) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) :=
  let ⟨_, hF⟩ := h; k (rdRO j hF hj haddr)

omit [XHost] in
theorem areaOf_tr {k o : Nat} {c c' : Cells} (h : Tr k o c c') :
    (areaOf k c').b = (areaOf k c).b ∧ (areaOf k c').W.length = (areaOf k c).W.length := by
  unfold areaOf
  split
  · exact ⟨h.2.2.2.1.1, h.2.2.2.1.2.1⟩
  · exact ⟨h.2.2.1.1, h.2.2.1.2.1⟩

omit [XHost] in
theorem areaOf_ok {k : Nat} {c : Cells} (h : c.OK) : (areaOf k c).OK := by
  unfold areaOf; split
  · exact h.2.2
  · exact h.2.1

theorem areaOf_wr {S : BitVec 64} {k : Nat} {c : Cells} (h : ObjAcc S c) :
    X86WP.WrOK (areaOf k c).b (8 * (areaOf k c).W.length) := by
  unfold areaOf; split
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.1.1

omit [XHost] in
/-- The loop's facts do not read the fuel word, EXCEPT that the keep of the cells (`OSt.tr`, which is
`Cells.Keep`) now says the fuel word is not raised since the call, so a new fuel value
comes with its bound. Everything else - the members, the areas, the tops, the freshness - is untouched by the
fuel word, as before. -/
theorem ost_fuel {x : OArgs} {kvs : List (String × Json)} {sn : Nat} {cc : Cells} (h : OSt x kvs sn cc)
    (f : BitVec 64) (hf : f.toNat ≤ x.c.fuel.toNat) : OSt x kvs sn { cc with fuel := f } :=
  ⟨h.dec, h.mem, ⟨h.tr.1, h.tr.2.1, h.tr.2.2.1, h.tr.2.2.2.1, hf⟩, h.ok, h.top1, h.top2, fst_fuel h.fr f⟩

omit [XHost] in
theorem blockWords_pos {k : Nat} : 1 ≤ blockWords k := by
  rw [blockWords, tabOf_words]
  repeat (any_goals split)
  all_goals omega

theorem r_close {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (kvs : List (String × Json)) (sn : Nat)
    (cc : Cells) :
    (cuts r x R ra t).Region ((objC r).Outcome (dObj r) x R ra t) (.close c kvs sn cc) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hbx, hfix, hci⟩ := hpre
  have hk1 := hfix.k1
  have hk5 := hfix.k5
  have hob := hfix.ob
  have hst := hci.st
  obtain ⟨hAb, hAl⟩ := areaOf_tr hst.tr
  obtain ⟨hAn, hA64⟩ := areaOf_ok (k := x.k) hfix.ok
  have hbw : 1 ≤ blockWords x.k := blockWords_pos
  have hobW : x.ob < (areaOf x.k cc).W.length := by omega
  have hwbp : X86WP.WrOK s.regs.rbp.toBitVec 8 := by
    rw [hbp]; exact (areaOf_wr hfix.acc).within (by rw [off_toNat (by omega)]; omega)
  obtain ⟨F, e1, e2⟩ := objCells_cell x.S x.k cc hobW
  have ea : (areaOf x.k cc).b + BitVec.ofNat 64 (8 * x.ob) = s.regs.rbp.toBitVec := by rw [hAb, hbp]
  rw [FMem, e1, ea]
  have hstk := hfix.stk
  have hdo : dObj r = 80 + 96 * r := rfl
  rw [hsp] at hstk
  have hsr : X86WP.RdOK s.regs.rsp.toBitVec 48 := hstk.1.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hrd := descAcc_of ⟨hk1, hk5⟩ hfix.acc.2.2.2.2.2
  refine wpS_rdw (a := descAddr x.k) (W := descWords x.k) 1 (addr := s.regs.r12.toBitVec + 8#64)
    (desc_in hk1 hk5 (by xent)) (by have := descWords_length x.k; omega) (by rw [h12]) (fun r8 => ?_)
  rw [descWords_get1] at r8
  have hr8 : X86WP.RdOK (s.regs.r12.toBitVec + 8#64) 8 := by
    rw [h12]
    refine hrd.within ?_
    rw [off_toNat (by omega), descWords_length]
    omega
  have hsn := ost_lt hst
  xrun hk
  · xend
    exact ob_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 hdf hkept
  rename_i heq
  rw [h13] at heq
  have hreq : sn &&& (tabOf x.k).req = (tabOf x.k).req :=
    hreq_of (by omega) (by have := tab_req x.k hk1 hk5; omega) heq
  xend
  have hres := close_res hk1 hk5 hob hci hreq
  refine ob_ret (setW x.k cc x.ob (BitVec.ofNat 64 sn)) ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_ ?_
  · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp]; bv_omega
  · show ObjRes x (s.regs.rbx.toBitVec + 1#64) _
    rw [hbx]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hres
    exact hres
  · show m ⊨ _
    rw [hsp, grantO_lt r _ (by simp only [dObj]; omega), e2, ea, ← h13]
    xnormt
    xsep hm

/-- The stack cells inside the frame, from the entry's stack fact. -/
theorem stk_in {r : Nat} (_hr : r ≤ 2) {q tr : BitVec 64} (h : StackAt (dObj r) tr) (hq : tr = q + 40#64) :
    X86WP.RdOK (q - 8#64) 56 ∧ X86WP.WrOK (q - 8#64) 56 := by
  have hdo : dObj r = 80 + 96 * r := rfl
  subst hq
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;>
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem r_after {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c4 : Nat) (kvs : List (String × Json)) (sn : Nat)
    (cc : Cells) :
    (cuts r x R ra t).Region ((objC r).Outcome (dObj r) x R ra t) (.after c4 kvs sn cc) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hdx, hfix, hai⟩ := hpre
  obtain ⟨hc4L, hnolf4, hcontA, hst⟩ := hai
  have hLI := hfix.li
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hrL := hfix.rdL
  have hal : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    have := hfix.al; rw [hsp] at this; bv_omega
  obtain ⟨hsr, hsw⟩ := stk_in hr hfix.stk hsp
  have hS : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
  have hw64 : X86WP.WrOK (s.regs.r14.toBitVec + 64#64) 8 := by rw [hS]; exact hfix.acc.2.1
  have hrc : X86WP.RdOK s.regs.rdx.toBitVec (x.L.length - c4) := NatList.rd_from hrL hdx hc4L (by omega)
  rw [FMem, ObjCells, ← hS, NatList.ro_split x.p x.L hc4L, ← hdx]
  xrun hk
  xcallHe hws with (⟨s.regs.rdx.toBitVec, x.L.drop c4⟩ : LineArgs) (frame := f1)
  case hd => omega
  case hmem =>
    simp only [SkipWs.skipWsC, memRegion_zero]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨rfl, NatList.lineInv_drop hLI hnolf4⟩
  case hacc =>
    show X86WP.RdOK _ (x.L.drop c4).length
    rw [List.length_drop]; exact hrc
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsr.within (by bv_omega), hsw.within (by bv_omega)⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s2 hres2
    obtain ⟨k2, hk2, hrdx2, hrax2, hnolf2, hws2⟩ := hres2
    simp only [X86WP.afterCall] at hrdx2 hrax2 hk2 hnolf2 hws2
    simp only [List.length_drop] at hk2
    have hrd2 : X86WP.RdOK s2.regs.rdx.toBitVec (x.L.length - (c4 + k2)) :=
      NatList.rd_from hrL (by rw [hrdx2, hdx, NatList.ofNat_add2]) (by omega) (by omega)
    xrun hk
    refine NatList.wpS_rd (a := s.regs.rdx.toBitVec) (L := x.L.drop c4) k2
      (addr := s2.regs.rdx.toBitVec) (by simp only [SkipWs.skipWsC]; xent)
      (by simp only [List.length_drop]; omega) hrdx2 (fun r2 => ?_)
    have hc5L : c4 + k2 < x.L.length := by omega
    have hb2' : x.L[c4 + k2] = (x.L.drop c4).getD k2 0#8 := (NatList.getD_dropk hc5L).symm
    generalize hb2 : (x.L.drop c4).getD k2 0#8 = b2 at r2 hb2'
    have hnolf5 : 0x0A#8 ∉ x.L.take (c4 + k2) := NatList.nolf_add hnolf4 hnolf2
    have hws1 : skipWs (line (x.L.drop c4)) = line (x.L.drop (c4 + k2)) := by
      rw [← hws2, NatList.line_drop_eq (by simp only [List.length_drop]; omega) hnolf2, NatList.drop_drop']
    xrun hk
    ·
      rename_i h44
      simp only [SkipWs.skipWsC]
      rw [NatList.ro_split s.regs.rdx.toBitVec (x.L.drop c4) (c := k2 + 1)
        (by simp only [List.length_drop]; omega), NatList.drop_drop', show c4 + (k2 + 1) = c4 + k2 + 1 by omega]
      have hnolf6 : 0x0A#8 ∉ x.L.take (c4 + k2 + 1) :=
        NatList.nolf_succ hnolf5 hc5L (by rw [hb2', h44]; decide)
      have hcomma : line (x.L.drop (c4 + k2)) = 0x2C :: line (x.L.drop (c4 + k2 + 1)) := by
        rw [NatList.line_cons_of hc5L hb2' (by rw [h44]; decide), h44]; rfl
      xcallHe hws with (⟨s.regs.rdx.toBitVec + BitVec.ofNat 64 (k2 + 1), x.L.drop (c4 + k2 + 1)⟩ : LineArgs)
        (frame := f3)
      case hd => omega
      case hmem =>
        simp only [SkipWs.skipWsC, memRegion_zero]
        xnormt
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨?_, NatList.lineInv_drop hLI hnolf6⟩
        show s2.regs.rdx.toBitVec + 1#64 = _
        rw [hrdx2, NatList.ofNat_add2 _ k2 1]
      case hacc =>
        show X86WP.RdOK _ (x.L.drop (c4 + k2 + 1)).length
        rw [List.length_drop]
        exact NatList.rd_from hrL (by rw [hdx, NatList.ofNat_add2, show c4 + (k2 + 1) = c4 + k2 + 1 by omega])
          (by omega) (by omega)
      case hstk =>
        show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
        exact ⟨hsr.within (by bv_omega), hsw.within (by bv_omega)⟩
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s3 hres3
        obtain ⟨k3, hk3, hrdx3, hrax3, hnolf7, hws3⟩ := hres3
        simp only [X86WP.afterCall] at hrdx3 hrax3 hk3 hnolf7 hws3
        simp only [List.length_drop] at hk3
        have hws4 : skipWs (line (x.L.drop (c4 + k2 + 1))) = line (x.L.drop (c4 + k2 + 1 + k3)) := by
          rw [← hws3, NatList.line_drop_eq (by simp only [List.length_drop]; omega) hnolf7, NatList.drop_drop']
        xrun hk
        ·
          xend
          exact ob_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 rfl hkept
        xcut (.member (c4 + k2 + 1 + k3) kvs sn { cc with fuel := cc.fuel - 1#64 })
        · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, ?_, hfix, ?_⟩
          · show s3.regs.rdx.toBitVec = _
            rw [hrdx3, hdx, NatList.ofNat_add2, NatList.ofNat_add2,
              show c4 + (k2 + 1 + k3) = c4 + k2 + 1 + k3 by omega]
          · refine ⟨by omega, NatList.nolf_add hnolf6 hnolf7, contA_comma hcontA hws1 hcomma hws4,
              ost_fuel hst _ ?_⟩
            have hle : cc.fuel.toNat ≤ x.c.fuel.toNat := Obj.Cells.Keep.fuel_le hst.tr
            have hcf : cc.fuel.ult 1#64 = false := by assumption
            have hf1 : (cc.fuel - 1#64).toNat ≤ cc.fuel.toNat := by
              simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.lt_def] at hcf
              rw [BitVec.toNat_sub]
              have := cc.fuel.isLt
              simp only [BitVec.toNat_ofNat] at hcf ⊢
              omega
            omega
        · simp only [SkipWs.skipWsC] at hm
          simp only [FMem, ObjCells]
          rw [← hS, NatList.ro_split x.p x.L hc4L, ← hdx,
            NatList.ro_split s.regs.rdx.toBitVec (x.L.drop c4) (c := k2 + 1)
              (by simp only [List.length_drop]; omega), NatList.drop_drop',
            show c4 + (k2 + 1) = c4 + k2 + 1 by omega]
          xnormt
          xsep hm
        · show 4 * (x.L.length + 1 - (c4 + k2 + 1 + k3)) + 3 < 4 * (x.L.length + 1 - c4) + 1
          omega
    ·
      xend
      exact ob_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 rfl hkept
    ·
      rename_i _ h125
      have hnolf6 : 0x0A#8 ∉ x.L.take (c4 + k2 + 1) :=
        NatList.nolf_succ hnolf5 hc5L (by rw [hb2', h125]; decide)
      have hcl : line (x.L.drop (c4 + k2)) = 0x7D :: line (x.L.drop (c4 + k2 + 1)) := by
        rw [NatList.line_cons_of hc5L hb2' (by rw [h125]; decide), h125]; rfl
      xcut (.close (c4 + k2) kvs sn cc)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, ?_, hfix, ?_⟩
        · show s2.regs.rdx.toBitVec = _
          rw [hrdx2, hdx, NatList.ofNat_add2]
        · exact ⟨hc5L, hnolf6, contA_close hcontA hws1 hcl, hst⟩
      · simp only [SkipWs.skipWsC] at hm
        simp only [FMem, ObjCells]
        rw [← hS, NatList.ro_split x.p x.L hc4L, ← hdx]
        xnormt
        xsep hm
      · show 0 < 4 * (x.L.length + 1 - c4) + 1
        omega

end ConLecheX86.Prove.F1.PiObj
