import ConLecheX86.Hand.Prove.F5c.ILPXTop2Lend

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
open ConLecheX86.F2.Prove.F5c.ILPTop (IdPair lpMem_eq zext32)
open ConLecheX86.Hand.Lx (LXArgs GXArgs ilpXC ilpAskC LxOK LxCells LxTCells LxPairs LxPairsG LxAcc oOvlN oLxBase
  keyW lxWordsN LHC poolBase tblWs poolWs PoolCells TblCells PoolGot PoolOK RecOK recN namesAt bumpOf LxShape LxDec
  lxImg LxAll poolWordsN lxTblWordsN poolBytes poolLimit NaP)

namespace ConLecheX86.Hand.Prove.F5c.ILPXTop2

variable [XHost]

/-- The ghost value of the call of `inst_lparams_ask` at `npok`: the caller's, with the pool's words `pws` at the
pool base `pb` as the lists' extra words and the names at the pool's u32 cell `pa`; the table's words `tws`. -/
def gxArgs {V : Tables2} (x : LXArgs V) (pb : BitVec 64) (tws pws : List (BitVec 64)) (pa : Nat) : GXArgs V :=
  ⟨⟨x.st, x.img, x.vi, ⟨pb, pws, .ext pa, x.L.vs, x.L.ksL, x.L.vsL⟩, x.n, x.ws, x.wbase, x.gen, x.lim, x.lo⟩,
    x.lxb, tws, x.us, pa⟩

section
omit [XHost]
variable {V : Tables2} (x : LXArgs V) (pb : BitVec 64) (tws pws : List (BitVec 64)) (pa : Nat)
theorem gx_xb : (gxArgs x pb tws pws pa).L.xb = pb := rfl
theorem gx_xws : (gxArgs x pb tws pws pa).L.xws = pws := rfl
theorem gx_ks : (gxArgs x pb tws pws pa).L.ks = .ext pa := rfl
theorem gx_vs : (gxArgs x pb tws pws pa).L.vs = x.L.vs := rfl
theorem gx_lxb : (gxArgs x pb tws pws pa).lxb = x.lxb := rfl
theorem gx_tws : (gxArgs x pb tws pws pa).tws = tws := rfl
theorem gx_img : (gxArgs x pb tws pws pa).img = x.img := rfl
theorem gx_vi : (gxArgs x pb tws pws pa).vi = x.vi := rfl
theorem gx_lim : (gxArgs x pb tws pws pa).lim = x.lim := rfl
theorem gx_gen : (gxArgs x pb tws pws pa).gen = x.gen := rfl
theorem gx_wbase : (gxArgs x pb tws pws pa).wbase = x.wbase := rfl
theorem gx_ws : (gxArgs x pb tws pws pa).ws = x.ws := rfl
theorem gx_lo : (gxArgs x pb tws pws pa).lo = x.lo := rfl
theorem gx_st : (gxArgs x pb tws pws pa).st = x.st := rfl
theorem gx_n : (gxArgs x pb tws pws pa).n = x.n := rfl
theorem gx_us : (gxArgs x pb tws pws pa).us = x.us := rfl
end

omit [XHost] in
theorem own_ext (q : Nat) : ULoc.own (.ext q) = emp := rfl

omit [XHost] in
theorem own_arena (q : Nat) : ULoc.own (.arena q) = emp := rfl

/-- The lists' access facts of the call: the pool's words may be read. -/
theorem gx_acc {V : Tables2} {x : LXArgs V} {pb : BitVec 64} {tws pws : List (BitVec 64)} {pa : Nat}
    (hvs : x.L.vs = .arena (x.us + 4)) (h : RdOK pb (8 * pws.length)) : (gxArgs x pb tws pws pa).L.acc := by
  refine ⟨h, trivial, ?_⟩
  show ULoc.acc x.L.vs
  rw [hvs]; trivial

omit [XHost] in
theorem got_fit {pb : BitVec 64} {pws0 pws : List (BitVec 64)} {n : Nat} {ks : List Handle} {pa : Nat}
    (hgot : PoolGot pb pws0 pws n ks pa) : pa + n ≤ 2 * pws.length := by
  obtain ⟨-, ⟨hpl, hb, -⟩, hpa, ⟨-, -, hrec, -⟩, hn, -⟩ := hgot
  rw [hn] at hrec
  rw [hpl]
  rcases hb with hb | ⟨-, hb, -⟩
  · rw [hb] at hrec; lia
  · simp only [poolLimit] at hb; simp only [poolWordsN]; lia

omit [XHost] in
/-- The pool's words lie in the address space. -/
theorem pool_fit {lxb : BitVec 64} {pws : List (BitVec 64)} (hxb : lxb.toNat + 8 * lxWordsN ≤ 2 ^ 64)
    (hl : pws.length = poolWordsN) : (poolBase lxb).toNat + 8 * pws.length ≤ 2 ^ 64 := by
  rw [hl]
  simp only [lxWordsN] at hxb
  simp only [poolWordsN]
  unfold poolBase; simp only [poolBytes]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The pool's words may be read: they lie in LX's window. -/
theorem pool_rd {lxb : BitVec 64} {pws : List (BitVec 64)} (hw : WrOK lxb (8 * lxWordsN))
    (hl : pws.length = poolWordsN) : RdOK (poolBase lxb) (8 * pws.length) := by
  refine RdOK.within_wr hw ?_
  rw [hl]
  have e : (poolBase lxb - lxb).toNat = 16777216 := by
    unfold poolBase; simp only [poolBytes]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]
  show 16777216 + 16777216 ≤ 33554432
  lia

omit [XHost] in
/-- The lists of the call: the names at `pa` in the pool, the levels as the caller's. -/
theorem gx_lists {V : Tables2} {x : LXArgs V} {pb : BitVec 64} {tws pws0 pws : List (BitVec 64)} {pa : Nat}
    (hL : ConLecheX86.F2.Prove.F5c.LPLists.OK x.L x.st x.img x.n) (hvs : x.L.vs = .arena (x.us + 4))
    (hgot : PoolGot pb pws0 pws x.n (x.L.ksL.take x.n) pa) (hfit : pb.toNat + 8 * pws.length ≤ 2 ^ 64) :
    ConLecheX86.F2.Prove.F5c.LPLists.OK (gxArgs x pb tws pws pa).L x.st x.img x.n := by
  obtain ⟨hn, -, hv, hd, -⟩ := hL
  have hfit' := got_fit hgot
  obtain ⟨-, ⟨hpl, -⟩, -, -, -, hnm⟩ := hgot
  dsimp only [gxArgs]
  refine ⟨hn, ⟨hfit', fun i hi => ?_⟩, ?_, hd, hfit⟩
  · have hi' : i < (namesAt pws pa x.n).length := by
      simp only [namesAt, List.length_map, List.length_range]; exact hi
    have e1 : (namesAt pws pa x.n)[i] = u32Of pws (pa + i) := by
      simp only [namesAt, List.getElem_map, List.getElem_range]
    have hk : i < x.L.ksL.length := by lia
    have e2 : (x.L.ksL.take x.n)[i]'(by rw [← hnm]; exact hi') = x.L.ksL.getD i 0 := by
      rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    rw [← e1, ← e2]
    simp only [hnm]
  · rw [hvs] at hv ⊢; exact hv

omit [XHost] in
/-- The pairs of the call. -/
theorem gx_pairs {V : Tables2} {x : LXArgs V} {pb : BitVec 64} {tws pws0 pws : List (BitVec 64)} {pa : Nat}
    (hp : LxPairs x) (hpb : poolBase x.lxb = pb) (hgot : PoolGot pb pws0 pws x.n (x.L.ksL.take x.n) pa) :
    LxPairsG (gxArgs x pb tws pws pa) := by
  obtain ⟨hvs, hv, hus, hus32, hn1, hn32⟩ := hp
  obtain ⟨-, hpool, hpa, hrec, hrn, -⟩ := hgot
  exact ⟨hpb.symm, rfl, hvs, hv, hpool, hpa, hrec, hrn, hus, hus32, hn1, hn32⟩

/-- The return of `inst_lparams_x` at `npok`: LX's words are the table the walk leaves followed by the pool, the
area's lower part, the return slot and the three words the walk pushed. -/
theorem npok_ret {V : Tables2} {p : Prop} {x : LXArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {pb : BitVec 64}
    (hpb : poolBase x.lxb = pb) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (tws' pws : List (BitVec 64))
    (a b c : BitVec 64) (hfit : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : instLPWTF2 memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat =
        some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img')
    (hlen : x.ws.length = aWords) (hsl : StampsLe x.gen x.ws) (hpl : pws.length = poolWordsN)
    (hsh : LxShape st' pb tws' pws) (hpok : PoolOK pb pws) (hna : NaP x.nmOf pb pws) (hall : LxAll st' (lxImg pb tws' pws))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((((t.regs.r14.toBitVec + oOvlN) ↦₆₄ᵣ x.ovl) ∗ ((((t.regs.r14.toBitVec + oLxBase) ↦₆₄ x.lxb) ∗
          ((x.lxb ↦₆₄* tws') ∗ (pb ↦₆₄* pws))) ∗
        (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ (V.cells t.regs.r14.toBitVec vi' ∗
          (x.L.cells ∗ (LimitCell t.regs.r14.toBitVec x.lim ∗ (WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗
            (StackCells x.lo (t.regs.rsp.toBitVec - 32#64) ∗ (memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
              (((t.regs.rsp.toBitVec - 24#64) ↦₆₄ a) ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ b) ∗
                ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ c)))))))))))) ∗ R)) :
    (ilpXPC V p).Outcome 0 x R ra t ⟨st, ra⟩ := by
  subst hpb
  have htl : tws'.length = lxTblWordsN := hsh.1
  have hlen' : (tws' ++ pws).length = 4194304 := by rw [List.length_append, htl, hpl]; rfl
  refine top_retX st' img' vi' x.gen x.ws (tws' ++ pws) hrsp hdf hsaved hkept
    ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2, hlen, hsl,
      ConLecheX86.Hand.Lx.LxOK.ofParts hpl hsh hpok hall, by
        unfold ConLecheX86.Hand.Lx.NaOK; rw [ConLecheX86.Hand.Lx.poolWs_append htl]; exact hna, fun _ => LiveFrom.refl _ _ _⟩ (Satisfies.mono ?_ hm)
  rw [lxCells_eq, ConLecheX86.Hand.Lx.lxCells_split _ hlen', ConLecheX86.Hand.Lx.tblWs_append htl,
    ConLecheX86.Hand.Lx.poolWs_append htl, lpMem_eq]
  exact sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (ConLecheX86.Prove.F5c.ILPTop.stack_close hfit a b c)))))))))

set_option maxHeartbeats 4000000 in
/-- `r_npok` with the pool base `pb` and the table's words `tws` as variables. -/
theorem r_npok_at {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (hask : (ilpAskC V).Meets 0 (Kraken.Labels.label! "inst_lparams_ask"))
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (pws : List (BitVec 64)) (pa : Nat)
    (pb : BitVec 64) (tws : List (BitVec 64)) (hpb : poolBase x.lxb = pb) (htws : tblWs x.lxws = tws) :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.npok pws pa) := by
  xenter hk
  obtain ⟨⟨hrsp, hrdi, hrsi, hrdx, hrcx, h12, h13, h14, h15, hdfs, hF, hl, hov0, hne⟩, hgot, hna, hbx⟩ := hpre
  obtain ⟨hdf, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks, hvs, hn⟩, hcx, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb, hov, -⟩,
    ⟨⟨hacc, hvacc, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have hp : LxPairs x := ((hov hov0).resolve_right (fun h0 => by obtain ⟨j, hj, -⟩ := hne; lia)).1
  obtain ⟨hvsq, -, -, hus32, -, hn32⟩ := id hp
  obtain ⟨hnm, -⟩ := id hLok
  have hd : (x.st.decodeE t.regs.rcx.toBitVec.toNat).isSome := by rw [hE]; rfl
  have hfitT : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 48) hfit
  have e : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = t.regs.rcx.toBitVec.toNat := by
    rw [hrcx]; exact zext32 hcx
  have hr8 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr32 : (t.regs.rsp.toBitVec - 32#64).toNat = t.regs.rsp.toBitVec.toNat - 32 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨-, hsh0, -, hent0⟩ := ConLecheX86.Hand.Lx.LxOK.parts hlx
  have hpl : pws.length = poolWordsN := hgot.2.1.1
  have hsh : LxShape x.st (poolBase x.lxb) (tblWs x.lxws) pws := ConLecheX86.Hand.Lx.LxShape_poolExt hsh0 hgot.1
  have hall0 : LxAll x.st (lxImg (poolBase x.lxb) (tblWs x.lxws) pws) := by
    rw [ConLecheX86.Hand.Lx.lxImg_poolExt hsh0 hgot.1]; exact hent0
  have hfitp := pool_fit hlxb hpl
  have hrdp := pool_rd hlxacc.1 hpl
  simp only [NpMem, ConLecheX86.Hand.Lx.PoolIntern.pm, NpFrame]
  rw [hpb] at hgot hna hbx hsh hall0 hfitp hrdp
  rw [htws] at hsh hall0
  rw [hpb, htws]
  xrun hk
  xcallRe (gxOwn_meets hask) with (gxArgs x pb tws pws pa)
  case room => exact 8
  case frame =>
    exact ((t.regs.r14.toBitVec + 536#64) ↦₆₄ᵣ x.ovl) ∗ (x.L.cells ∗
      (((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)))))
  case hroom => lia
  case hD => decide
  case hdf => exact hdfs
  case hmem =>
    have e32 : t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [gxOwn_pre]
    simp only [gxOwn, gxQ, LxTCells, TblCells, gx_xb, gx_xws, gx_ks, gx_vs, gx_lxb, gx_tws, gx_img, gx_vi, gx_lim,
      gx_gen, gx_wbase, gx_ws, gx_lo, hvsq, own_ext, own_arena, sepConj_emp, oLxBase,
      callEntry, Reg64s.get64, Reg64s.set64, h14, h15, hrsp, e32, ConLecheX86.Prove.F5c.ILPTop.sub24_8']
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hargs =>
    show (ilpAskC V).args (gxArgs x pb tws pws pa) _
    simp only [ilpAskC, callEntry, Reg64s.get64, Reg64s.set64, gx_xb, gx_xws, gx_ks, gx_vs, gx_lxb, gx_tws,
      gx_st, gx_us, gx_n, gx_lo, gx_lim]
    refine ⟨⟨hok, hvok, gx_lists hLok hvsq hgot hfitp, hlen, hwb, hsl⟩, gx_pairs hp hpb hgot, hsh,
      ConLecheX86.Hand.Lx.LxAll.dec hok.wf2 hall0, hlxb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hbx
    · rw [hrsi, h15, hvs, hvsq]; rfl
    · apply keyW_of _ _ hus32 hn32
      · rw [hrsi, h15, hvs, hvsq]
        have := t.regs.r15.toBitVec.isLt
        simp only [ULoc.addr, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      · rw [hrdx]; exact hn
    · rw [e]; exact hcx
    · rw [e]; exact ⟨E, hE⟩
    · rw [e]; exact hl
    · refine ⟨hlim, ?_⟩
      rw [hr8, hr32]; lia
  case hacc =>
    show (ilpAskC V).acc (gxArgs x pb tws pws pa) _
    simp only [ilpAskC, callEntry, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    have h32 := harea.below (n := 32) (by lia)
    refine ⟨⟨hacc, hvacc, gx_acc hvsq hrdp, hwacc, ?_⟩, hlxacc⟩
    rw [hr8]; exact h32
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨hg, h14', h15', hdf', -⟩ := hends
    replace hm' := ConLecheX86.Prove.F5c.ILPGo.any_absorb (ConLecheX86.Prove.F5c.ILPGo.any_absorb
      (ConLecheX86.Prove.F5c.ILPGo.any_absorb (ConLecheX86.Prove.F5c.ILPGo.any_absorb
        (ConLecheX86.Prove.F5c.ILPGo.any_absorb (ConLecheX86.Prove.F5c.ILPGo.any_absorb hm')))))
    exact Runs.done (Or.inl (top_exhX hg (h14'.trans h14) (h15'.trans h15) hdf' Kept.intro hm'))
  case hret =>
    intro s' _
    have hR : s.regs.rsp = ⟨t.regs.rsp.toBitVec - 24#64⟩ := by rw [← hrsp]
    rw [gxOwn_post]
    simp only [gxQ']
    refine wpS_openO fun st' => wpS_openO fun img' => wpS_openO fun vi' => wpS_openO fun tws' =>
      wpS_pureO fun hφ => ?_
    obtain ⟨hgo, hok', hvok', hvacc', hstep, hsh', -⟩ := hφ
    simp only [callEntry, Reg64s.get64, Reg64s.set64] at hgo hvacc'
    rw [e] at hgo
    rw [h14] at hvacc'
    obtain ⟨hres, hall', -⟩ := ConLecheX86.Hand.Lx.instLPWTF2_of_gx hok.wf2
      (ConLecheX86.F2.Prove.F5c.ILPGo.lvOK_of_OK hLok) hd hl
      (ConLecheX86.F2.Prove.F5c.ILPTop.lpIdPairs_false_min hnm hne)
      (ConLecheX86.Hand.Lx.keyOK_of_pairs (gx_pairs hp hpb hgot) (gx_lists hLok hvsq hgot hfitp)) hall0 hgo
    have hq0 : RdOK t.regs.rsp.toBitVec 8 := hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hq8 : RdOK (t.regs.rsp.toBitVec - 8#64) 8 := hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hq16 : RdOK (t.regs.rsp.toBitVec - 16#64) 8 := hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hq24 : RdOK (t.regs.rsp.toBitVec - 24#64) 8 := hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    rw [hR]
    xrun hk
    xend
    refine npok_ret hpb st' img' vi' tws' pws t.regs.r12.toBitVec t.regs.rbp.toBitVec t.regs.rbx.toBitVec
      hfitT ?_ (by first | rfl | exact hdfs) ?_ Kept.intro
      ⟨hres, hok', hvok', hvacc', hstep⟩ hlen hsl hpl hsh' hgot.2.1 hna hall' ?_
    · rfl
    · exact ⟨rfl, rfl, rfl, h13, h14, h15⟩
    · simp only [gxOwn, LxTCells, TblCells, gx_xb, gx_xws, gx_ks, gx_vs, gx_lxb, gx_lim, gx_gen, gx_wbase, gx_ws,
        gx_lo, hvsq, own_ext, own_arena, sepConj_emp, h14, h15] at hm
      simp only [oOvlN, oLxBase]
      xsep hm

theorem r_npok {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (hask : (ilpAskC V).Meets 0 (Kraken.Labels.label! "inst_lparams_ask"))
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (pws : List (BitVec 64)) (pa : Nat) :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.npok pws pa) :=
  r_npok_at hk hask x R ra t pws pa (poolBase x.lxb) (tblWs x.lxws) rfl rfl

end ConLecheX86.Hand.Prove.F5c.ILPXTop2
