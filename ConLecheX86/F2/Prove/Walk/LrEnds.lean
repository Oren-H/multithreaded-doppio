import ConLecheX86.F2.Prove.Walk.LrKid
import ConLecheX86.F2.Prove.Walk.LrMake
import ConLecheX86.F2.Prove.Walk.GoMOut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (node_at frame3 slot_off key_regs3 fold3 wPut_sets stamps_put_slot)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

/-- The visited node has level names, in the value's words. -/
theorem lp_of {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} (hd : st.decodeE h = some E) (hl : st.hasLP h = true) :
    E.hasLevelParam = true := by rw [← hasLP_spec hwf hd]; exact hl

/-- **A hit of the memo is the visit's answer.** -/
theorem memo_hit_lr {ks us : List Handle} {args : Array Handle} {n : Nat} {st : Store} {gen : BitVec 32} {ws : List (BitVec 64)}
    (hm : MemoInv (lrRest ks us args n) args n st gen ws) {e d k : Nat} {E : Expr} (hdE : st.decodeE e = some E)
    (hl : E.hasLevelParam = true) (he : e < 2 ^ 32) (hd : d < 2 ^ 16) (hk : KOK n k)
    (hkey : wKey ws (slotOf (mkKey e d k)) = mkKey e d k) (hgen : wGen ws (slotOf (mkKey e d k)) = gen) :
    Fix (go ks us args n k e d) st (wRes ws (slotOf (mkKey e d k))).toNat ∧
      (st.decodeE (wRes ws (slotOf (mkKey e d k))).toNat).isSome := by
  have h0 : kslot 0 (slotOf (mkKey e d k)) = slotOf (mkKey e d k) := by show 0 * kSlots + _ = _; omega
  have hp := memo_hit hm (slotOf_lt (mkKey e d k)) (k := 0) (key := mkKey e d k) (by rw [h0]; exact hkey)
    (by rw [h0]; exact hgen)
  rw [h0] at hp
  obtain ⟨E', hE', h⟩ := hp e d k rfl he hd hk
  obtain rfl : E' = E := Option.some.inj (hE'.symm.trans hdE)
  rw [show (lrRest ks us args n).other E' = true from by simp [Rest.other, lrRest, hl], ite_eq_left rfl] at h
  exact h

/-- **The put of the visit's answer keeps the stage.** -/
theorem LOK.put {x : LrArgs V Λ} {t : MachineData} {B S : BitVec 64} {c : LSt V Λ} (hc : LOK x B S c)
    (he : hOf t < 2 ^ 32) (hd16 : dOf t < 2 ^ 16) (hk : KOK x.vs.length x.k) (hdec : x.st.decodeE (hOf t) = some x.E)
    (hl : x.E.hasLevelParam = true) {r : Nat} {res : BitVec 32} (hres : res.toNat = r)
    (hfix : Fix (go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t)) c.st r) (hdr : (c.st.decodeE r).isSome) :
    LOK x B S { c with ws := wPut c.ws (slotOf (keyL x t)) (keyL x t) c.gen res } := by
  refine ⟨hc.ok, hc.vok, hc.vacc, hc.grow, by rw [length_wPut]; exact hc.wlen, ?_, stamps_put_slot hc.stamps hc.wlen _ _,
    hc.ext, hc.args, hc.lok, hc.lacc⟩
  have h0 : kslot 0 (slotOf (keyL x t)) = slotOf (keyL x t) := by show 0 * kSlots + _ = _; omega
  have hp : RevSlot (lrRest Λ.ks Λ.us x.args x.vs.length) x.args x.vs.length c.st (keyL x t) res := by
    intro e' d' k' hk' he' hd' hk''
    obtain ⟨rfl, rfl, rfl⟩ := ConLecheX86.F2.Prove.Walk.GoM.mkKey_inj he hd16 hk he' hd' hk'' hk'
    refine ⟨x.E, decodeE_ext hc.ext hdec, ?_⟩
    rw [show (lrRest Λ.ks Λ.us x.args x.vs.length).other x.E = true from by simp [Rest.other, lrRest, hl], ite_eq_left rfl]
    show Fix _ _ res.toNat ∧ (c.st.decodeE res.toNat).isSome
    rw [hres]; exact ⟨hfix, hdr⟩
  have := memo_put hc.memo hc.wlen (by decide) (slotOf_lt (keyL x t)) hp
  rw [h0] at this
  exact this

variable [XHost]

/-- **A return of the walk**: the answer and the stage reached, the grant whole again. -/
theorem lr_ret {dm dd : Nat} {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t st : MachineData} (hdd : dd < 2 ^ 64)
    (c : LSt V Λ) {v : BitVec 64} (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Pin.SavedPin t st) (hd : GoDone x t st.regs.rax.toBitVec.toNat c.st)
    (hdr : (c.st.decodeE st.regs.rax.toBitVec.toNat).isSome) (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c)
    (h13 : st.regs.r13.toBitVec = BitVec.setWidth 64 c.gen)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ v) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c x.c48 ∗ R)) : PostL V Λ dm dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, hrsp, hdf, hsaved, ?_⟩
  apply Pin.sysv_pin_mem (by omega)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right c (SepProp.pure_intro ⟨hd.1, hd.2, hdr, hc, h13⟩)

set_option maxHeartbeats 16000000 in
/-- **The entry.** -/
theorem r_entry {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hdi⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hP, hdi32, hdecT, hlpT, hdl, hcutT, hc48, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hla⟩ := id G.acc
  have hstk := G.stk
  have hdd := G.dd64
  simp only [MachineData.noMem] at hdi32 hdecT hlpT hdl hcutT hc48 hrsp hsa hva hla
  have hr13 : s.regs.r13.toBitVec = BitVec.setWidth 64 x.gen := by rw [h13]; exact hP.r13
  have hlo13 : BitVec.setWidth 32 s.regs.r13.toBitVec = x.gen := by
    rw [hr13]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := x.gen.isLt
    omega
  have hc0 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) := LOK.init hP hva hla
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hwB : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.2.1
  have hwW' : WrOK x.wbase 16777216 := hwW
  have hwl' : x.ws.length = 2097152 := hP.wlen
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hd16 : dOf t < 2 ^ 16 := by have : satLbr = 65535 := rfl; show t.regs.rbp.toBitVec.toNat < _; omega
  have hbpN : BitVec.ofNat 64 t.regs.rbp.toBitVec.toNat = s.regs.rbp.toBitVec := by
    rw [hbp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hkey : x.c48 ||| s.regs.rdi.toBitVec = keyL x t := by
    rw [hc48, kd48, k48, hbpN, key_regs3 rfl rfl (by rw [hdi]; exact hdi32) (by rw [hbp]; exact hd16), hdi, hbp]
  simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp']
  xrun hk
  rw [hkey]
  obtain ⟨Y, hY, hYe⟩ : ∃ Y : BitVec 64, Y.toNat = 16 * slotOf (keyL x t) ∧
      (11400714819323198485#64 * keyL x t) >>> 44 &&& 18446744073709551600#64 = Y :=
    ⟨_, slot_off _, rfl⟩
  rw [hYe]
  have hj16 : slotOf (keyL x t) < 2 ^ 16 := slotOf_lt _
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1.sub dd 8 (by omega)
    rwa [BitVec.sub_add_cancel, ← hsp'] at this
  have hcx : x.wbase + Y = slotL x t :=
    congrArg (x.wbase + ·) (BitVec.eq_of_toNat_eq (by rw [hY, BitVec.toNat_ofNat]; omega))
  xrun hk
  ·
    xcut .miss
    · exact ⟨hsp, hsaved, hdf, hdi, rfl, hcx⟩
    · rw [hsp', h14, h15] at hm
      simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      first | exact hm | xsep hm
  ·
    xcut .miss
    · exact ⟨hsp, hsaved, hdf, hdi, rfl, hcx⟩
    · rw [hsp', h14, h15] at hm
      simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      first | exact hm | xsep hm
  ·
    rename_i hke hge
    try rw [hlo13] at hge
    have hkw : wKey x.ws (slotOf (keyL x t)) = keyL x t := by
      unfold wKey; rw [show 2 * slotOf (keyL x t) = Y.toNat / 8 by omega]; exact hke
    have hgw : wGen x.ws (slotOf (keyL x t)) = x.gen := by
      have hY8 : (Y + 8#64).toNat = Y.toNat + 8 := by
        have := Y.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      unfold wGen
      first
      | (rw [show 2 * slotOf (keyL x t) + 1 = (Y.toNat + 8) / 8 by omega]
         rw [show (Y.toNat + 8) % 8 = 0 by omega, Nat.mul_zero, BitVec.ushiftRight_zero] at hge
         exact hge)
      | (rw [show 2 * slotOf (keyL x t) + 1 = (Y + 8#64).toNat / 8 by omega]; exact hge)
    have hst := memo_hit_lr hP.memo hdecT (lp_of hP.ok.wf hdecT hlpT) hdi32 hd16 hP.kok hkw hgw
    have hres : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.ws.getD ((Y.toNat + 12) / 8) 0#64 >>> (8 * ((Y.toNat + 12) % 8))))).toNat =
        (wRes x.ws (slotOf (keyL x t))).toNat := by
      rw [show (Y.toNat + 12) / 8 = 2 * slotOf (keyL x t) + 1 by omega, show (Y.toNat + 12) % 8 = 4 by omega]
      unfold wRes
      simp only [BitVec.toNat_setWidth, Nat.reduceMul]
      omega
    have hgd : GoDone x t (wRes x.ws (slotOf (keyL x t))).toNat x.st :=
      ⟨hst.1 _ ⟨hP.ok.wf2, hP.ok.wf2, Ext.refl _⟩, hst.1⟩
    xend
    refine lr_ret (v := ra.toBitVec) hdd (LSt.init x) ?_ hdf ⟨hbx, hbp, h12, h14, h15⟩ ?_ ?_ hc0 hr13 ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp']
    · rw [show _ = _ from hres]; exact hgd
    · rw [show _ = _ from hres]; exact hst.2
    · rw [hsp', h14, h15] at hm
      simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      first | exact hm | xsep hm

set_option maxHeartbeats 16000000 in
/-- **The way out.** -/
theorem r_out {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (c : LSt V Λ) (r : Nat) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.out c r) := by
  xenter hk
  obtain ⟨⟨hsp, -, hbp, h12, h13, h14, h15, hdf, hg⟩, hax, hrun, hfix, hdr, hc⟩ := hpre
  obtain ⟨hP, hdi32, hdecT, hlpT, hdl, hcutT, hc48, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hla⟩ := id G.acc
  have hstk := G.stk
  have hdd := G.dd64
  simp only [MachineData.noMem] at hdi32 hdecT hlpT hdl hcutT hc48 hrsp hsa hva hla
  have hroom := hrsp hg
  have hwl := hP.wlen
  have hwb := hP.wbase
  have hd16 : dOf t < 2 ^ 16 := by have : satLbr = 65535 := rfl; show t.regs.rbp.toBitVec.toNat < _; omega
  have hlo13 : BitVec.setWidth 32 s.regs.r13.toBitVec = c.gen := by
    rw [h13]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := c.gen.isLt
    omega
  have hr32 : r < 2 ^ 32 := handle_lt32' hc.ok hdr
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by omega) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hsp.symm
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; bv_omega
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; bv_omega
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; bv_omega
  have hsl := slotOf_lt (keyL x t)
  have hAw : aWords = 2097152 := rfl
  have hKs : kSlots = 65536 := rfl
  have hJ : 2 * slotOf (keyL x t) + 1 < c.ws.length := by
    rw [hc.wlen]; simp only [aWords, kWords, kSlots] at hsl ⊢; omega
  have hW : 16 * slotOf (keyL x t) + 16 < 2 ^ 64 := by simp only [kSlots] at hsl; omega
  obtain ⟨Y, hY, hYe⟩ : ∃ Y : BitVec 64, Y.toNat = 16 * slotOf (keyL x t) ∧ slotL x t = x.wbase + Y :=
    ⟨BitVec.ofNat 64 (16 * slotOf (keyL x t)), by rw [BitVec.toNat_ofNat]; omega, rfl⟩
  have ho0 : (x.wbase + Y - x.wbase).toNat = 16 * slotOf (keyL x t) := by bv_omega
  have ho8 : (x.wbase + Y + 8#64 - x.wbase).toNat = 16 * slotOf (keyL x t) + 8 := by bv_omega
  have ho12 : (x.wbase + Y + 12#64 - x.wbase).toNat = 16 * slotOf (keyL x t) + 12 := by bv_omega
  simp only [frameL, ite_true, frame3, lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [e24, e16, e8, e0, ← h14, ← h15, hYe]
  xrun hk
  xend
  have hres : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = r := by
    rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt hr32
  refine lr_ret (v := ra.toBitVec) hdd
    { c with ws := wPut c.ws (slotOf (keyL x t)) (keyL x t) c.gen (BitVec.setWidth 32 s.regs.rax.toBitVec) } ?_ hdf
    ⟨rfl, ?_, h12, h14, h15⟩ ?_ ?_ ?_ h13 ?_
  · show s.regs.rsp.toBitVec + 32#64 = _
    rw [e0]; bv_omega
  · exact UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hbp)
  · show GoDone x t s.regs.rax.toBitVec.toNat c.st
    rw [hax]; exact ⟨hrun, hfix⟩
  · show (c.st.decodeE s.regs.rax.toBitVec.toNat).isSome
    rw [hax]; exact hdr
  · exact hc.put hdi32 hd16 hP.kok hdecT (lp_of hP.ok.wf hdecT hlpT) hres hfix hdr
  · have i0 : Y.toNat / 8 = 2 * slotOf (keyL x t) := by omega
    have i8 : (Y.toNat + 8) / 8 = 2 * slotOf (keyL x t) + 1 := by omega
    have i12 : (Y.toNat + 12) / 8 = 2 * slotOf (keyL x t) + 1 := by omega
    have r8 : (Y.toNat + 8) % 8 = 0 := by omega
    have r12 : (Y.toNat + 12) % 8 = 4 := by omega
    rw [i0, i8, i12, r8, r12, ← e0, ← e16, ← e8, ← e24, h14, h15] at hm
    try rw [hlo13] at hm
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left
      (fold3 (r0 := t.regs.rsp.toBitVec) (a := keyL x t) (b := x.wbase + Y) (c := t.regs.rbx.toBitVec)
        (by omega) hdd))) ?_
    rw [show x.c48 = cw x (dOf t) from hc48]
    simp only [lrCells, wPut, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    first | exact hm | xsep hm

end ConLecheX86.F2.Prove.Walk.Lr
