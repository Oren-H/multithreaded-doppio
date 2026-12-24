import ConLecheX86.Hand.Prove.F5c.ILPXTop2Cuts
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F5c.ILPGoConst

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (LPLists ULoc u32Of StackCells StackFit WalkCells kILP)
open ConLecheX86.F2.Prove.F5c (LPArgs LPMem LPPre LPAcc ilpC ilpGoC)
open ConLecheX86.F2.Prove.F5c.ILPTop (IdPair lpMem_eq zext32 rdU32 rdW64RO rdBuf rd32buf rdTagU rdNameU u32Of_lt
  uloc_cases lvl_fact getD_mem_take setW64 tag20 wt_id_min)
open ConLecheX86.Hand.Lx (LXArgs ilpXC ilpGXC LxOK LxCells LxPairs LxAcc oOvlN oLxBase keyW lxWordsN)

namespace ConLecheX86.Hand.Prove.F5c.ILPXTop2

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in the arena and `vs` in the arena. -/
theorem r_idl_aa {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .arena q) (hvsl : x.L.vs = .arena q') :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_a
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_a
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in the arena and `vs` in the caller's extra word list. -/
theorem r_idl_ae {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .arena q) (hvsl : x.L.vs = .ext q') :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_e
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_a
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in the arena and `vs` in a read-only word list of its own. -/
theorem r_idl_ar {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {va : BitVec 64}
    {vws : List (BitVec 64)} {q' : Nat}
    (hksl : x.L.ks = .arena q) (hvsl : x.L.vs = .ro va vws q') :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_r
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_a
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in the arena and `vs` in a caller's buffer of u32 cells. -/
theorem r_idl_ab {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {va : BitVec 64}
    {vcs : List (BitVec 32)}
    (hksl : x.L.ks = .arena q) (hvsl : x.L.vs = .buf va vcs) :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_b
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_a
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in the caller's extra word list and `vs` in the arena. -/
theorem r_idl_ea {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .ext q) (hvsl : x.L.vs = .arena q') :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_a
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_e
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in the caller's extra word list and `vs` in the caller's extra word list. -/
theorem r_idl_ee {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .ext q) (hvsl : x.L.vs = .ext q') :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_e
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_e
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in the caller's extra word list and `vs` in a read-only word list of its own. -/
theorem r_idl_er {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {va : BitVec 64}
    {vws : List (BitVec 64)} {q' : Nat}
    (hksl : x.L.ks = .ext q) (hvsl : x.L.vs = .ro va vws q') :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_r
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_e
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in the caller's extra word list and `vs` in a caller's buffer of u32 cells. -/
theorem r_idl_eb {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {q : Nat} {va : BitVec 64}
    {vcs : List (BitVec 32)}
    (hksl : x.L.ks = .ext q) (hvsl : x.L.vs = .buf va vcs) :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_b
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_e
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in a read-only word list of its own and `vs` in the arena. -/
theorem r_idl_ra {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kws : List (BitVec 64)}
    {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .ro ka kws q) (hvsl : x.L.vs = .arena q') :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_a
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_r
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in a read-only word list of its own and `vs` in the caller's extra word list. -/
theorem r_idl_re {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kws : List (BitVec 64)}
    {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .ro ka kws q) (hvsl : x.L.vs = .ext q') :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_e
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_r
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in a read-only word list of its own and `vs` in a read-only word list of its own. -/
theorem r_idl_rr {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kws : List (BitVec 64)}
    {q : Nat} {va : BitVec 64} {vws : List (BitVec 64)} {q' : Nat}
    (hksl : x.L.ks = .ro ka kws q) (hvsl : x.L.vs = .ro va vws q') :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_r
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_r
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in a read-only word list of its own and `vs` in a caller's buffer of u32 cells. -/
theorem r_idl_rb {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kws : List (BitVec 64)}
    {q : Nat} {va : BitVec 64} {vcs : List (BitVec 32)}
    (hksl : x.L.ks = .ro ka kws q) (hvsl : x.L.vs = .buf va vcs) :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_b
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_r
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in a caller's buffer of u32 cells and `vs` in the arena. -/
theorem r_idl_ba {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kcs : List (BitVec 32)}
    {q' : Nat}
    (hksl : x.L.ks = .buf ka kcs) (hvsl : x.L.vs = .arena q') :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_a
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_b
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in a caller's buffer of u32 cells and `vs` in the caller's extra word list. -/
theorem r_idl_be {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kcs : List (BitVec 32)}
    {q' : Nat}
    (hksl : x.L.ks = .buf ka kcs) (hvsl : x.L.vs = .ext q') :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_e
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_b
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in a caller's buffer of u32 cells and `vs` in a read-only word list of its own. -/
theorem r_idl_br {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kcs : List (BitVec 32)}
    {va : BitVec 64} {vws : List (BitVec 64)} {q' : Nat}
    (hksl : x.L.ks = .buf ka kcs) (hvsl : x.L.vs = .ro va vws q') :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_r
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_b
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

set_option maxHeartbeats 4000000 in
/-- The region `idl i` with `ks` in a caller's buffer of u32 cells and `vs` in a caller's buffer of u32 cells. -/
theorem r_idl_bb {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) {ka : BitVec 64} {kcs : List (BitVec 32)}
    {va : BitVec 64} {vcs : List (BitVec 32)}
    (hksl : x.L.ks = .buf ka kcs) (hvsl : x.L.vs = .buf va vcs) :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, hr8, hin, hall⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks0, hvs0, hn⟩, hcx32, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb,
    hov, hna⟩, ⟨⟨hacc, hVA, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hnm, hks, hvs, hdec, hxb⟩ := id hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  have hvacc := hLacc.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  have hbx : s.regs.rdi.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb := by rw [hdi, h15]; exact hks0
  have hbp : s.regs.rsi.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb := by rw [hsi, h15]; exact hvs0
  have hdxN : s.regs.rdx.toBitVec.toNat = x.n := by rw [hdx, hn]
  clear hks0 hvs0 hmem
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, LPLists.cells]
  rw [← h15, ← hsp]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ConLecheX86.Prove.F5c.ULoc.addr] at hbx hbp
  simp only [ConLecheX86.Prove.F5c.ULoc.acc] at hkacc hvacc
  simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hvs
  simp only [hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  xstep 2
  xstep 1
  ·
    have hieq : i = x.n := by
      have := congrArg BitVec.toNat ‹s.regs.r8.toBitVec = s.regs.rdx.toBitVec›; lia
    obtain ⟨hsr, -⟩ := harea.guard (slack := 48) hfit
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    refine top_retX x.st x.img x.vi x.gen x.ws x.lxws ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hok, hvok, hVA, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
        fun _ => LiveFrom.refl _ _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [wt_id_min hnm (fun j hj => hall j (hieq ▸ hj))]
      show some (t.regs.rcx.toBitVec.toNat, x.st) = some (s.regs.rax.toBitVec.toNat, x.st)
      rw [hax, zext32 hcx32]
    · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
      simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
      rw [← h15, ← hsp]
      idl_join
      xsep hm
  · have hilt : i < x.n := by
      have h := ‹(s.regs.r8.toBitVec == s.regs.rdx.toBitVec) = false›
      have : s.regs.r8.toBitVec.toNat ≠ s.regs.rdx.toBitVec.toNat := by
        intro he; simp [BitVec.eq_of_toNat_eq he] at h
      lia
    have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
      rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
      rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
    obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hok (hdec _ (getD_mem_take hilt (by lia)))
    ldv_b
    xstep 1
    clear hrdV hokV
    try clear heaV
    rw [setW64 hvlt]
    generalize hw : BitVec.ofNat 64 (x.L.vsL.getD i 0) = w9
    have hw9 : w9.toNat = x.L.vsL.getD i 0 := by rw [← hw, BitVec.toNat_ofNat]; lia
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32)) =
        BitVec.ofNat 32 (tagOf (.l lv)) := by
      rw [hw9]; exact tagXu ((fld_hdrAt_tag _ _).trans htag) (by cases lv <;> simp [tagOf])
    have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.L.vsL.getD i 0 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
    have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
      (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD w9.toNat 0#32))
      (rdTagU (F := ?_) (by xent) hw9 (by lia) (by lia)) (fun hrdT => ?_)
    xstep 1
    clear hrdT hokT heaT
    xstep 1
    xstep 1
    ·
      rename_i hb
      xcut .walk
      · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
        unfold IdPair at hp
        rw [hview] at hp
        cases hp
        rw [hX] at hb
        simp only [tagOf] at hb
        exact absurd hb (by decide)
      · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
        simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h15, ← hsp]
        idl_join
        xsep hm
      · lia
    ·
      rename_i hb
      rw [hX] at hb
      obtain ⟨nm, rfl⟩ := tag20 hb
      obtain ⟨hnmv, hu2⟩ := hpar nm rfl
      have hu2' : x.img.us.getD (x.L.vsL.getD i 0 + 2) 0#32 = BitVec.ofNat 32 nm := hu2
      have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat =
          4 * x.L.vsL.getD i 0 + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]; lia
      have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; lia)
      refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro
        (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 nm)
        (rdNameU (F := ?_) (by xent) hw9 (by lia) (by lia) hu2') (fun hrdN => ?_)
      xstep 1
      clear hrdN hokN heaN
      ldk_b
      xstep 1
      clear hrdK hokK
      try clear heaK
      xstep 1
      ·
        rename_i hc
        have hne : nm ≠ x.L.ksL.getD i 0 := fun h => by rw [h] at hc; simp at hc
        xcut .walk
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, i, hilt, fun hp => ?_⟩
          unfold IdPair at hp
          rw [hview] at hp
          cases hp
          exact hne rfl
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia
      ·
        rename_i hc
        have heq : nm = x.L.ksL.getD i 0 :=
          (ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj (Nat.lt_trans hnmv hv32) hklt).mp hc
        have hn64 := s.regs.rdx.toBitVec.isLt
        xrun hk
        xcut (.idl (i + 1))
        · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hax, hl, hov0, hr11⟩, ?_, hilt, ?_⟩
          · show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hall j hj
            · subst hj; unfold IdPair; rw [hview, heq]
        · first | rw [ilpXC_pre, lpMem_eq] | rw [lpMem_eq]
          simp only [StoreCells2, LPLists.cells, hksl, hvsl, ConLecheX86.Prove.F5c.ULoc.cells, emp_sepConj, sepConj_emp]
          rw [← h15, ← hsp]
          idl_join
          xsep hm
        · lia

/-- `inst_lparams_x__idl` meets its cut, wherever the two lists lie. -/
theorem r_idl {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.idl i) := by
  rcases uloc_cases x.L.ks with ⟨q, hksl⟩ | ⟨q, hksl⟩ | ⟨ka, kws, q, hksl⟩ | ⟨ka, kcs, hksl⟩ <;>
    rcases uloc_cases x.L.vs with ⟨q', hvsl⟩ | ⟨q', hvsl⟩ | ⟨va, vws, q', hvsl⟩ | ⟨va, vcs, hvsl⟩
  · exact r_idl_aa hk x R ra t i hksl hvsl
  · exact r_idl_ae hk x R ra t i hksl hvsl
  · exact r_idl_ar hk x R ra t i hksl hvsl
  · exact r_idl_ab hk x R ra t i hksl hvsl
  · exact r_idl_ea hk x R ra t i hksl hvsl
  · exact r_idl_ee hk x R ra t i hksl hvsl
  · exact r_idl_er hk x R ra t i hksl hvsl
  · exact r_idl_eb hk x R ra t i hksl hvsl
  · exact r_idl_ra hk x R ra t i hksl hvsl
  · exact r_idl_re hk x R ra t i hksl hvsl
  · exact r_idl_rr hk x R ra t i hksl hvsl
  · exact r_idl_rb hk x R ra t i hksl hvsl
  · exact r_idl_ba hk x R ra t i hksl hvsl
  · exact r_idl_be hk x R ra t i hksl hvsl
  · exact r_idl_br hk x R ra t i hksl hvsl
  · exact r_idl_bb hk x R ra t i hksl hvsl

end ConLecheX86.Hand.Prove.F5c.ILPXTop2
