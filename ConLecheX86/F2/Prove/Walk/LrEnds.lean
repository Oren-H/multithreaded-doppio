import ConLecheX86.F2.Prove.Walk.LrKid
import ConLecheX86.F2.Prove.Walk.LrMake
import ConLecheX86.F2.Prove.Walk.GoMOut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (node_at frame3 fold3)
open ConLecheX86.F2.Prove.Walk.Wn (keyN slotN nPut nRes wnWords oWn)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

/-- The visited node has level names, in the value's words. -/
theorem lp_of {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} (hd : st.decodeE h = some E) (hl : st.hasLP h = true) :
    E.hasLevelParam = true := by rw [← hasLP_spec hwf hd]; exact hl

/-- **The put of the visit's answer keeps the stage.** -/
theorem LOK.put {x : LrArgs V Λ} {t : MachineData} {B S : BitVec 64} {c : LSt V Λ} (hc : LOK x B S c)
    (he : hOf t < 2 ^ 32) (hd16 : dOf t < 2 ^ 16) (hkn : x.k = x.vs.length) (hdec : x.st.decodeE (hOf t) = some x.E)
    (hl : x.E.hasLevelParam = true) {r : Nat} {res : BitVec 32} (hres : res.toNat = r)
    (hfix : Fix (go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t)) c.st r) (hdr : (c.st.decodeE r).isSome) :
    LOK x B S { c with ws := c.ws.put (hOf t) (dOf t) res } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc.memo
  refine ⟨hc.ok, hc.vok, hc.vacc, hc.grow, hc.wlen, ⟨h1.put he hd16 res, h2, h3, ?_, h5⟩, hc.stamps, hc.ext, hc.args, hc.lok, hc.lacc⟩
  rw [← h2] at h4 ⊢
  rw [hkn, ← hres] at hfix
  rw [← hres] at hdr
  exact num_put h4 h1.len h1.num he hd16 (decodeE_ext hc.ext hdec) hl hfix hdr

/-- The table behind the two stores. -/
theorem put_num {x : LrArgs V Λ} {t : MachineData} {B S : BitVec 64} {c : LSt V Λ} (hc : LOK x B S c) (res : BitVec 32) :
    (c.ws.put (hOf t) (dOf t) res).nst = { c.ws.nst with wn := nPut c.ws.nst.wn (slotN (keyL x t)) (keyL x t) res } := by
  have h : c.ws.nst.num = x.gen.toNat := hc.memo.2.1
  simp only [GoN.MemN.put, Wn.NumSt.put, keyL, h]

variable [XHost]

/-- **A return of the walk**: the answer and the stage reached, the grant whole again. -/
theorem lr_ret {dm dd : Nat} {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t st : MachineData} (hdd : dd < 2 ^ 64)
    (c : LSt V Λ) {v : BitVec 64} (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hd : GoDone x t st.regs.rax.toBitVec.toNat c.st)
    (hdr : (c.st.decodeE st.regs.rax.toBitVec.toNat).isSome) (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ v) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R)) : PostL V Λ dm dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, Kept.intro, trivial⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right c (SepProp.pure_intro ⟨hd.1, hd.2, hdr, hc⟩)

set_option maxHeartbeats 16000000 in
/-- **The entry.** -/
theorem r_entry {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hdi⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hP, hdi32, hdecT, hlpT, hdl, hcutT, hr13, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hwT, hla⟩ := id G.acc
  have hstk := G.stk
  have hdd := G.dd64
  simp only [MachineData.noMem] at hdi32 hdecT hlpT hdl hcutT hr13 hrsp hsa hva hwT hla
  have hc0 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) := LOK.init hP hva hla
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hno, hnum, hg1, hni, hold⟩ := hc0.memo
  have hd16 : dOf t < 2 ^ 16 := by have : satLbr = 65535 := rfl; show t.regs.rbp.toBitVec.toNat < _; lia
  have hkey : s.regs.r13.toBitVec + s.regs.rdi.toBitVec = keyL x t := by
    rw [h13, hdi]; exact Wn.keyN_add hr13 rfl
  have hj := Wn.slotN_lt (keyL x t)
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1.sub dd 8 (by lia)
    rwa [BitVec.sub_add_cancel, ← hsp'] at this
  have hwT' : WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords) := by rw [h14]; exact hwT
  simp only [lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells]
  rw [← h14, ← h15, ← hsp']
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyL x t := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : BitVec 64, Y = BitVec.ofNat 64 (16 * slotN K) := ⟨_, rfl⟩
  rw [← hK] at hkey hj
  xstep 5
  rw [hkey, Wn.slotN_reg, ← hY]
  refine Wn.wpS_ncmp (c := x.ws.nst) (j := slotN K) (F := ?F) (S := s.regs.r14.toBitVec) rfl hno.len hj hY hwT' ?hF ?_
  case hF => simp only [GoN.OldPart]; xent
  xstep 1
  ·
    xcut .miss
    · exact ⟨hsp, hsaved, hdf, hdi, hK, by rw [hY, hK]⟩
    · rw [hsp', h14, h15] at hm
      simp only [lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells, GoN.OldPart]
      xsep hm
  ·
    rename_i hke
    refine Wn.wpS_nload (c := x.ws.nst) (j := slotN K) (F := ?F) (S := s.regs.r14.toBitVec) rfl hno.len hj hY hwT' ?hF ?_
    case hF => xent
    obtain ⟨W, hW⟩ : ∃ W : BitVec 64, W = x.ws.nst.wn.getD (2 * slotN K + 1) 0#64 := ⟨_, rfl⟩
    rw [← hW]
    have hst := num_hit hni hdi32 hd16 (by rw [hK] at hke; exact hke) hdecT (lp_of hP.ok.wf hdecT hlpT)
    rw [show nRes (LSt.init x).ws.nst.wn (slotN (keyN t.regs.rdi.toBitVec.toNat (dOf t) x.gen.toNat)) = BitVec.setWidth 32 W by rw [hW, hK]; rfl] at hst
    have hres : (BitVec.setWidth 64 (BitVec.setWidth 32 W)).toNat = (BitVec.setWidth 32 W).toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.setWidth 32 W).isLt (by decide))
    have hgd : GoDone x t (BitVec.setWidth 32 W).toNat x.st := by
      show go _ _ _ _ x.k _ _ _ = _ ∧ Fix (go _ _ _ _ x.k _ _) _ _
      rw [hP.kn]
      exact ⟨hst.1 _ ⟨hP.ok.wf2, hP.ok.wf2, Ext.refl _⟩, hst.1⟩
    xrun hk
    xend
    refine lr_ret (v := ra.toBitVec) hdd (LSt.init x) ?_ hdf hsaved ?_ ?_ hc0 ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp']
    · rw [show _ = _ from hres]; exact hgd
    · rw [show _ = _ from hres]; exact hst.2
    · rw [hsp', h14, h15] at hm
      simp only [lrCells, LSt.init, GoN.WalkCellsM, GoN.WalkCells, GoN.OldPart]
      xsep hm

/-- The way out: the frame popped, the visit's place written, the return. -/
def outT : Program := ⸨prog|
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx)
  movl %eax, 278921224(%r14,%rcx)
  retq⸩

set_option maxHeartbeats 16000000 in
theorem out_tail {Q : MachineData → Prop} {n : Nat} {dm dd : Nat} {x : LrArgs V Λ}
    {R : SepProp} {ra : Int64} {t : MachineData} (G : Given V Λ dm dd x t) (c : LSt V Λ) (r : Nat) {s : MachineData}
    (hpre : ((cuts V Λ dd x R ra t).pre (.out c r)) s) {z : Program} :
    wpS (outT ++ z) Q (fun a s' => Runs a s' ((cuts V Λ dd x R ra t).Tgt (PostL V Λ dm dd x R ra t) n)) s
      (Satisfies (frameL x t ra dd ⟨0, 0, .bvar 0, 0, 0, 0⟩ 24 ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))) := by
  obtain ⟨⟨hsp, -, hbp, h12, h13, h14, h15, hdf, hg⟩, hax, hrun, hfix, hdr, hc⟩ := hpre
  obtain ⟨hP, hdi32, hdecT, hlpT, hdl, hcutT, hr13, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hwT, hla⟩ := id G.acc
  have hstk := G.stk
  have hdd := G.dd64
  simp only [MachineData.noMem] at hdi32 hdecT hlpT hdl hcutT hr13 hrsp hsa hva hwT hla
  have hroom := hrsp.2
  have hd16 : dOf t < 2 ^ 16 := by have : satLbr = 65535 := rfl; show t.regs.rbp.toBitVec.toNat < _; lia
  have hr32 : r < 2 ^ 32 := handle_lt32' hc.ok hdr
  replace hwT : WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords) := by rw [h14]; exact hwT
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hsp.symm
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsl := Wn.slotN_lt (keyL x t)
  have hwn : c.ws.nst.wn.length = wnWords := hc.memo.1.len
  have hres : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = r := by
    rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt hr32
  have hpw := put_num (t := t) hc (BitVec.setWidth 32 s.regs.rax.toBitVec)
  simp only [frameL, ite_true, frame3, lrCells, GoN.WalkCellsM, GoN.WalkCells]
  rw [e24, e16, e8, e0, ← h14, ← h15]
  simp only [outT, List.cons_append, List.nil_append]
  xstep 3
  refine Wn.wpS_nput (c := c.ws.nst) (j := slotN (keyL x t)) (F := ?F) (S := s.regs.r14.toBitVec) rfl hwn hsl ?hcx hwT ?hF ?_
  case hcx => rfl
  case hF => simp only [GoN.OldPart]; xent
  xstep
  xend
  refine lr_ret (v := ra.toBitVec) hdd { c with ws := c.ws.put (hOf t) (dOf t) (BitVec.setWidth 32 s.regs.rax.toBitVec) } ?_ hdf
    ⟨rfl, ?_, h12, ?_, h14, h15⟩ ?_ ?_ ?_ ?_
  · show s.regs.rsp.toBitVec + 32#64 = _
    rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · exact UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hbp)
  · exact UInt64.toBitVec_inj.mp (h13.trans hr13.symm)
  · show GoDone x t s.regs.rax.toBitVec.toNat c.st
    rw [hax]; exact ⟨hrun, hfix⟩
  · show (c.st.decodeE s.regs.rax.toBitVec.toNat).isSome
    rw [hax]; exact hdr
  · exact hc.put hdi32 hd16 hP.kn hdecT (lp_of hP.ok.wf hdecT hlpT) hres hfix hdr
  · rw [← e0, ← e16, ← e8, ← e24, h14, h15] at hm
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left
      (fold3 (r0 := t.regs.rsp.toBitVec) (a := keyL x t) (b := slotL x t) (c := t.regs.rbx.toBitVec) (by lia) hdd))) ?_
    simp only [lrCells, GoN.WalkCellsM, GoN.WalkCells, GoN.OldPart, hpw]
    simp only [GoN.MemN.put]
    xsep hm

/-- The way out at its label. -/
theorem r_out {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (c : LSt V Λ) (r : Nat) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.out c r) := by
  xenter hk
  xstep 1
  exact out_tail G (R := R) (ra := ra) c r hpre (z := [])

end ConLecheX86.F2.Prove.Walk.Lr
