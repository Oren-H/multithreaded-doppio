import ConLecheX86.Prove.F1.PaIndBuildFacts
import ConLecheX86.Prove.F1.PaIndBuildFactsL
import ConLecheX86.Prove.F1.GivenStep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (Bnd Look lpCv lpTy lpCt lpRc end_mem wn Rsv namesR exprsR rawR TysAt CtsAt RcsAt TyAt CtAt RcAt ListAt CountsOK
  OptBoolAt flagsMask)

namespace ConLecheX86.Prove.F1.PaIndBuild

open ConLecheX86.Prove.F1.Apply

variable [XHost]

omit [XHost] in
/-- A resolved id is a 32-bit handle (the map's cells are 32 bits). -/
theorem ct_lt32 {a : Array Handle} (h : ∀ (k h : Nat), a[k]? = some h → h < 2 ^ 32) {k w : Nat}
    (hk : a[k]? = some w) : w < 2 ^ 32 := h k w hk

omit [XHost] in
theorem ct_mod32 {a b : Nat} (h : a < 2 ^ 32) : (a + 2 ^ 32 * b) % 2 ^ 32 = a := by lia

omit [XHost] in
theorem ct_div32 {a b : Nat} (h : a < 2 ^ 32) : (a + 2 ^ 32 * b) / 2 ^ 32 = b := by lia

/-- A box for facts the stepping does not need (its side goals run `omega` over the whole context). -/
structure ct_Box (p : Prop) : Prop where
  unbox : p

omit [XHost] in
/-- BLOCK after one CTOR member: its four words at `q` over `pa_lps`'s result `ws1`. -/
theorem ct_blk {x : Args} {ws ws1 : List (BitVec 64)} {tp tp1 : Nat} {done : List CInfoH} {cv : CValH}
    {nP nF T : Nat} {w1 w2 w3 : BitVec 64}
    (hb : Blk x ws tp done)
    (hq4 : x.d.top + 1 + membersWords done + 4 ≤ x.d.top + nW x)
    (hkeep : BlkKeep ws ws1 tp) (htp : tp ≤ tp1) (htp1 : tp1 ≤ x.d.bcap)
    (hlps : LpsAt ws1 tp1 tp cv.lps)
    (hw1 : w1.toNat = cv.name + 2 ^ 32 * tp) (hw2 : w2.toNat = cv.type + 2 ^ 32 * T)
    (hw3 : w3.toNat = nP + 2 ^ 32 * nF) (hnP : nP < 2 ^ 32) (hname : @LT.lt Nat _ cv.name (2 ^ 32))
    (htype : @LT.lt Nat _ cv.type (2 ^ 32)) :
    Blk x ((((ws1.set (x.d.top + 1 + membersWords done + 1) w1).set (x.d.top + 1 + membersWords done + 2) w2).set
      (x.d.top + 1 + membersWords done + 3) w3).set (x.d.top + 1 + membersWords done) 2#64) tp1
      (done ++ [.ctorInfo cv nP nF T]) := by
  have hb0 := hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb0
  have hl1 : ws1.length = x.d.bcap := hkeep.1.trans h1
  have hS := sets4 ws1 (x.d.top + 1 + membersWords done) 2#64 w1 w2 w3 (by lia)
  obtain ⟨e0, e1, e2, e3, el, hA⟩ := hS
  refine Blk.step hb (by lia)
    (Agree.trans (Agree.of_keep hkeep) (hA tp _ hq4) (Nat.le_refl _) (Nat.le_refl _))
    (el.trans hkeep.1) htp htp1 ?_ ?_
  · refine ⟨by rw [e0]; rfl, ⟨?_, ?_, ?_⟩, ?_, ?_, hnP⟩
    · rw [e1, hw1]; exact ct_mod32 hname
    · rw [e1, hw1, show (cv.name + 2 ^ 32 * tp) / 2 ^ 32 = tp by lia]
      exact LpsAt.agree hlps (Nat.le_refl _) (hA tp1 tp (by lia)) (Nat.le_refl _)
    · rw [e2, hw2]; lia
    · rw [e2, hw2]; exact ct_div32 htype
    · rw [e3, hw3]
  · rw [e1, hw1, show (cv.name + 2 ^ 32 * tp) / 2 ^ 32 = tp by lia]; exact h4

omit [XHost] in
theorem ct_words (types cs : List CInfoH) (m : CInfoH) (hm : ciWords m = 4) (n : Nat)
    (h : membersWords (types ++ cs) = 4 * n) : membersWords (types ++ (cs ++ [m])) = 4 * (n + 1) := by
  rw [← List.append_assoc, membersWords_append, h]; simp [membersWords, hm]; lia

omit [XHost] in
theorem ct_words' (types cs : List CInfoH) (cv : CValH) (nP nF T n : Nat)
    (h : membersWords (types ++ cs) = 4 * n) :
    membersWords (types ++ (cs ++ [.ctorInfo cv nP nF T])) = 4 * (n + 1) :=
  ct_words types cs (.ctorInfo cv nP nF T) rfl n h

omit [XHost] in
theorem ct_sp8 {a b : BitVec 64} (h : a = b - 40#64) : a - 8#64 = b - 48#64 := by subst h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem ct_tp32 {tp w cap k : Nat} (h1 : tp + (k + 2) / 2 ≤ tp + w) (h2 : tp + w ≤ cap) (h3 : cap ≤ 2 ^ 32) :
    tp < 2 ^ 32 := by lia

omit [XHost] in
theorem ct_rbp {a : BitVec 64} {n i : Nat} (h : a.toNat = n - i) (hi : i < n) :
    (a - 1#64).toNat = n - (i + 1) := by
  have := a.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem ct_rbx {a ob : BitVec 64} {i n L : Nat} (h : a = ob + BitVec.ofNat 64 (16 * i))
    (hob : ob.toNat + 8 * L < 2 ^ 64) (hL : 2 * n ≤ L) (hi : i < n) :
    a + 16#64 = ob + BitVec.ofNat 64 (16 * (i + 1)) := by
  subst h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem ct_r12 {a bb : BitVec 64} {p tp cap : Nat} (h : a.toNat = bb.toNat + 8 * p) (hp : p + 4 ≤ tp)
    (htp : tp ≤ cap) (hbb : bb.toNat + 8 * cap < 2 ^ 64) : a + 32#64 = bb + BitVec.ofNat 64 (8 * (p + 4)) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h]; lia

omit [XHost] in
theorem ct_mpos (x : Args) (n i : Nat) : mpos x (n + (i + 1)) 0 = mpos x (n + i) 0 + 4 := by
  simp only [mpos]; lia

omit [XHost] in
theorem ct_meas {n i : Nat} (hi : i < n) : 2 ^ 58 + (n - (i + 1)) < 2 ^ 58 + (n - i) := by
  lia

set_option maxHeartbeats 4000000 in
theorem r_ct {k : Nat} (hk : XInfixAt code k) (hlps : PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (ws : List (BitVec 64)) (tp : Nat) :
    (cuts x R ra t).Region (buildC.Outcome 48 x R ra t) (.ct i ws tp) := by
  xenter hk
  obtain ⟨hc, hrl, hi, hbp, hbx, h12, types, cs, htypes, hcs, hmw, hblk⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc, a1, a2, a3⟩ := hc
  have hacc0 := hacc
  obtain ⟨hDA, hNM, hLR, hOW, hIW, hLW, hUW, hNA⟩ := hacc
  have hSW : WrOK (t.regs.rsp.toBitVec - 48#64) 56 := hstk.2
  have hSW' : WrOK s.regs.rsp.toBitVec 8 := hSW.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hty := hin.tys.1
  have hct := hin.cts.1
  have hib := hin.ib64
  have hob := hin.ob64
  have hlrl := hin.lrl
  have howl := hin.ord.owl
  have hbxn : s.regs.rbx.toBitVec.toNat = x.ob.toNat + 16 * i := by
    rw [hbx, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hLR' : RdOK s.regs.r13.toBitVec (8 * x.LR.length) := by rw [h13]; exact hLR
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hDA.1
  simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
  rw [← h14, ← h13, ← hsp]
  have hbl := hblk.1
  have hb32 := hin.decls.bcap32
  have hbb := hin.bb64
  by_cases hil : i < x.cts.length
  · obtain ⟨y, ti, hy, hti, hord, hO0, hO1⟩ := hin.ord.ent i hil
    have hCt := hin.cts.2 y hy
    obtain ⟨hcnt, off, hptr, hoff, hvals⟩ := hCt.lps
    have hptr' : x.IW.getD (x.oc + 10 * y + 4) 0#64 = x.lb + BitVec.ofNat 64 (8 * off) := hptr
    have hcnt' : (x.IW.getD (x.oc + 10 * y + 5) 0#64).toNat = x.cts[y].cv.levelParams.length := hcnt
    have hI0 : (s.regs.rbx.toBitVec - x.ob).toNat / 8 = 2 * i := by
      simp only [BitVec.toNat_sub]; lia
    have hidl := ids_length (LW := x.LW) (off := off) (n := x.cts[y].cv.levelParams.length) (by lia)
    rw [PaLps.words_split3 x.lb x.LW off x.cts[y].cv.levelParams.length (by lia), WordList.ofNat_mul8]
    xnorm
    refine Given.wpS_frame (A := (x.ob ↦₆₄* x.OW) ∗ (x.ib ↦₆₄* x.IW)) (by xent) (fun F0 hF0 => ?_)
    xstep 4
    rotate_left 1
    · rw [hI0, hO0]
      have r4 : (x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * y)) + 32#64 - x.ib).toNat = 8 * (x.oc + 10 * y + 4) := by
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have r5 : (x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * y)) + 40#64 - x.ib).toNat = 8 * (x.oc + 10 * y + 5) := by
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have c4 := Given.acc_to (n := 8) hIW r4 (by lia)
      have c5 := Given.acc_to (n := 8) hIW r5 (by lia)
      refine Given.wpS_rd (Given.rd_to (a := x.ib) (ws := x.IW) (by xent) r4 (by lia)) (fun _ => ?_)
      xstep 1
      refine Given.wpS_rd (Given.rd_to (a := x.ib) (ws := x.IW) (by xent) r5 (by lia)) (fun _ => ?_)
      xrun hk
      subst hF0
      xcallHe hlps with (⟨x.m, dImg x ws tp, (x.LW.drop off).take x.cts[y].cv.levelParams.length, x.p.names⟩ :
        PaLps.Args) (frame := F1)
      case hd => lia
      case hmem =>
        simp only [PaLps.lpsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, IdCells, DeclCells, dImg,
          hptr']
        rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        simp only [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        refine ⟨?_, hin.names.len, hbl, hblk.2.2.2.2.1, hb32, hin.cap32, hin.tab⟩
        simp only [callEntry, Reg64s.get64, Reg64s.set64, hcnt', hidl]
      case hacc =>
        refine ⟨⟨hS, hDA.2.1, ?_⟩, hNM, ?_, by simp only [callEntry, h14]; exact hNA⟩
        · show WrOK x.d.bb (8 * ws.length); rw [hbl, ← hin.decls.blen]; exact hDA.2.2
        · simp only [callEntry, Reg64s.get64, Reg64s.set64, hptr', hidl]
          exact hLW.within (by
            rw [show x.lb + BitVec.ofNat 64 (8 * off) - x.lb = BitVec.ofNat 64 (8 * off) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              BitVec.toNat_ofNat]
            have := hin.lb64; lia)
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8)
        rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact ib_stk48 hstk
      case hend =>
        intro ra' a' s' hends hm'
        simp only [← SepProp.sepConj_assoc] at hm'
        exact Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
          ib_kept_trans hkept hends.2.2.2.2⟩, give_mem hm'⟩))
      case hret =>
        intro s' hres0
        simp only [PaLps.lpsC]
        refine ib_wpS_lps (fun own hφ => ?_)
        obtain ⟨-, hrax, hk32, hroom, hidsb⟩ := hφ
        simp only [afterCall, dImg] at hrax hroom
        have hkeep := PaLps.lpsOut_keep ⟨x.m, dImg x ws tp,
          List.take x.cts[y].cv.levelParams.length (List.drop off x.LW), x.p.names⟩ (by simp only [dImg]; lia)
        have hat := PaLps.lpsOut_at ⟨x.m, dImg x ws tp,
          List.take x.cts[y].cv.levelParams.length (List.drop off x.LW), x.p.names⟩ (by simp only [dImg]; lia) hk32
        dsimp only [dImg] at hkeep hat
        have hlen1 := hkeep.1
        have hBB1 : WrOK x.d.bb (8 * (PaLps.lpsOut ⟨x.m, dImg x ws tp,
            List.take x.cts[y].cv.levelParams.length (List.drop off x.LW), x.p.names⟩).length) := by
          dsimp only [dImg]; rw [hlen1, hbl, ← hin.decls.blen]; exact hDA.2.2
        dsimp only [dImg] at hBB1
        have hnW := hblk.2.2.2.1
        have hmp : mpos x (x.tys.length + i) 0 + 4 ≤ tp := by simp only [mpos, nW] at hnW ⊢; lia
        have h12n : s.regs.r12.toBitVec.toNat = x.d.bb.toNat + 8 * mpos x (x.tys.length + i) 0 := by
          rw [h12, BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [mpos] at hmp ⊢; lia
        have hmapM := PaLps.lps_mapM ⟨x.m, dImg x ws tp,
          List.take x.cts[y].cv.levelParams.length (List.drop off x.LW), x.p.names⟩ hin.names hidsb
        dsimp only at hmapM
        rw [ids_map hoff hvals] at hmapM
        have hcv := cv_ok hCt.name hCt.type hmapM
        have hn32 : wn x.IW (x.oc + 10 * y + 6) < 2 ^ 32 := ct_lt32 hin.names32 hCt.name
        have ht32 : wn x.IW (x.oc + 10 * y + 9) < 2 ^ 32 := ct_lt32 hin.exprs32 hCt.type
        have hT32 : wn x.IW (x.o + 20 * ti + 10) < 2 ^ 32 := ct_lt32 hin.names32 (hin.tys.2 ti hti).name
        have hcnt2 := hin.counts.2.1 x.cts[y] (List.getElem_mem hy)
        have hol := hin.ord.len
        have hil' : i < x.ord.length := by lia
        have hordi : x.ord[i] = (x.cts[y], wn x.IW (x.o + 20 * ti + 10)) := by
          rw [List.getElem?_eq_getElem hil'] at hord; exact Option.some.inj hord
        have hct1 : ctInfo x.p x.w x.ord[i] = .ok (.ctorInfo ⟨wn x.IW (x.oc + 10 * y + 6), PaLps.hsOf
            ⟨x.m, dImg x ws tp, List.take x.cts[y].cv.levelParams.length (List.drop off x.LW), x.p.names⟩,
            wn x.IW (x.oc + 10 * y + 9)⟩ x.cts[y].numParams x.cts[y].numFields (wn x.IW (x.o + 20 * ti + 10))) := by
          rw [hordi]; first | (simp only [ctInfo, hcv]; rfl) | simp [ctInfo, hcv]
        have hcs1 := mapM_take_succ hil' hcs hct1
        have hq4 : x.d.top + 1 + membersWords (types ++ cs) + 4 ≤ x.d.top + nW x := by
          rw [hmw]; simp only [nW]; lia
        have hQ : ∀ c : Nat, c < 4 → ∀ e : BitVec 64, e.toNat = 8 * c →
            (s.regs.r12.toBitVec + e - x.d.bb).toNat / 8 = x.d.top + 1 + membersWords (types ++ cs) + c := by
          intro c hc e he
          simp only [BitVec.toNat_sub, BitVec.toNat_add, he]; simp only [mpos] at h12n hmp; lia
        have hQ0 : (s.regs.r12.toBitVec - x.d.bb).toNat / 8 = x.d.top + 1 + membersWords (types ++ cs) := by
          simp only [BitVec.toNat_sub]; simp only [mpos] at h12n hmp; lia
        have q1 := hQ 1 (by lia) 8#64 rfl
        have q2 := hQ 2 (by lia) 16#64 rfl
        have q3 := hQ 3 (by lia) 24#64 rfl
        have hI1 : (s.regs.rbx.toBitVec + 8#64 - x.ob).toNat / 8 = 2 * i + 1 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        have hLR2 := hin.w2
        have htpc := hblk.2.2.2.2.1
        have eI : ∀ (c : Nat) (e : BitVec 64), c < 10 → e.toNat = 8 * c →
            (x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * y)) + e - x.ib).toNat = 8 * (x.oc + 10 * y + c) := by
          intro c e hc he; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, he]; lia
        have IL : ∀ (c : Nat) (e : BitVec 64), c < 10 → e.toNat = 8 * c → ∀ {P F : SepProp}, (P ⊢ (x.ib ↦₆₄* x.IW) ∗ F) →
            X86WP.MemRd (Satisfies P) (x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * y)) + e) .W64
              (x.IW.getD (x.oc + 10 * y + c) 0#64) :=
          fun c e hc he _ _ h => Given.rd_to h (eI c e hc he) (by lia)
        have eT : (x.ib + BitVec.ofNat 64 (8 * x.o) + BitVec.ofNat 64 ti * 160#64 + 80#64 - x.ib).toNat =
            8 * (x.o + 20 * ti + 10) := by
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
        have TL : ∀ {P F : SepProp}, (P ⊢ (x.ib ↦₆₄* x.IW) ∗ F) →
            X86WP.MemRd (Satisfies P) (x.ib + BitVec.ofNat 64 (8 * x.o) + BitVec.ofNat 64 ti * 160#64 + 80#64) .W64
              (x.IW.getD (x.o + 20 * ti + 10) 0#64) :=
          fun h => Given.rd_to h eT (by lia)
        have dT : RdOK (x.ib + BitVec.ofNat 64 (8 * x.o) + BitVec.ofNat 64 ti * 160#64 + 80#64) 8 := Given.acc_to hIW eT (by lia)
        have d6 : RdOK (x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * y)) + 48#64) 8 := Given.acc_to hIW (eI 6 _ (by decide) rfl) (by lia)
        have d7 : RdOK (x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * y)) + 56#64) 8 := Given.acc_to hIW (eI 7 _ (by decide) rfl) (by lia)
        have d8 : RdOK (x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * y)) + 64#64) 8 := Given.acc_to hIW (eI 8 _ (by decide) rfl) (by lia)
        have d9 : RdOK (x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * y)) + 72#64) 8 := Given.acc_to hIW (eI 9 _ (by decide) rfl) (by lia)
        simp only [callEntry, Reg64s.get64, Reg64s.set64, IdCells, DeclCells, PaLps.lpsD, dImg, hptr']
        generalize hWN : PaLps.wN (⟨x.m, { x.d with bw := ws, top := tp },
          List.take x.cts[y].cv.levelParams.length (List.drop off x.LW), x.p.names⟩ : PaLps.Args) = wN0
          at hroom hat ⊢
        generalize hWS : PaLps.lpsOut (⟨x.m, { x.d with bw := ws, top := tp },
          List.take x.cts[y].cv.levelParams.length (List.drop off x.LW), x.p.names⟩ : PaLps.Args) = ws1
          at hkeep hat hlen1 hBB1 ⊢
        have hL := ct_Box.mk (And.intro hrl (And.intro hi (And.intro hbp (And.intro hbx (And.intro h12 (And.intro htypes (And.intro hcs (And.intro hmw (And.intro hblk (And.intro hsp (And.intro h13 (And.intro h14 (And.intro h15 (And.intro hdf (And.intro hkept (And.intro hal (And.intro hstk (And.intro hin (And.intro hacc0 (And.intro hDA (And.intro hNM (And.intro hLR (And.intro hLW (And.intro hUW (And.intro hSW (And.intro hSW' (And.intro hS (And.intro hord (And.intro hCt (And.intro hcnt (And.intro hptr (And.intro hoff (And.intro hvals (And.intro hptr' (And.intro hcnt' (And.intro hidl (And.intro hres0 (And.intro hrax (And.intro hk32 (And.intro hroom (And.intro hidsb (And.intro hkeep (And.intro hat (And.intro hmapM (And.intro hcv (And.intro hn32 (And.intro ht32 (And.intro hT32 (And.intro hcnt2 (And.intro hol (And.intro hil' (And.intro hordi (And.intro hct1 (And.intro hcs1 (And.intro hq4 (And.intro hQ (And.intro hQ0 (And.intro q1 (And.intro q2 (And.intro q3 (And.intro hWN hWS)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
        clear hWS hWN q3 q2 q1 hQ0 hQ hq4 hcs1 hct1 hordi hol hcnt2 hT32 ht32 hn32 hcv hmapM hat hkeep hidsb hroom hk32 hrax hres0 hidl hcnt' hptr' hvals hoff hptr hcnt hCt hord hS hSW' hSW hUW hLW hLR hNM hDA hacc0 hin hstk hal hkept hdf h15 h14 h13 hsp hblk hmw hcs htypes h12 hbx hbp hi hrl
        xnorm
        refine Given.wpS_frame (A := (x.d.bb ↦₆₄* ws1) ∗ (x.ob ↦₆₄* x.OW) ∗ (s.regs.r13.toBitVec ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* x.IW))
          (by xent) (fun F0 hF0 => ?_)
        xstep 1
        rw [hI0, hO0]
        xstep 1
        refine Given.wpS_rd (IL 6 48#64 (by lia) rfl (by xent)) (fun _ => ?_)
        xstep 2
        xstep 1
        rw [hI1, hO1]
        xstep 2
        rw [hLR2]
        xnorm
        refine Given.wpS_rd (TL (by xent)) (fun _ => ?_)
        xstep 2
        refine Given.wpS_rd (IL 9 72#64 (by lia) rfl (by xent)) (fun _ => ?_)
        xstep 2
        refine Given.wpS_rd (IL 7 56#64 (by lia) rfl (by xent)) (fun _ => ?_)
        xstep 2
        refine Given.wpS_rd (IL 8 64#64 (by lia) rfl (by xent)) (fun _ => ?_)
        xrun hk
        subst hF0
        obtain ⟨hrl, hi, hbp, hbx, h12, htypes, hcs, hmw, hblk, hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc0,
          hDA, hNM, hLR, hLW, hUW, hSW, hSW', hS, hord, hCt, hcnt, hptr, hoff, hvals, hptr', hcnt', hidl, hres0,
          hrax, hk32, hroom, hidsb, hkeep, hat, hmapM, hcv, hn32, ht32, hT32, hcnt2, hol, hil', hordi, hct1, hcs1,
          hq4, hQ, hQ0, q1, q2, q3, hWN, hWS⟩ := hL.unbox
        have htp32 : tp < 2 ^ 32 := ct_tp32 hat.1 hroom hb32
        have hw1 := w1_toNat (w := x.IW.getD (x.oc + 10 * y + 6) 0#64) hrax htp32 hn32
        have hw2 := w1_toNat (a := x.IW.getD (x.o + 20 * ti + 10) 0#64) (w := x.IW.getD (x.oc + 10 * y + 9) 0#64)
          (tp := wn x.IW (x.o + 20 * ti + 10)) rfl hT32 ht32
        have e7 := hCt.numFields
        have e8 := hCt.numParams
        simp only [wn] at e7 e8
        have hw3 := w1_toNat (a := x.IW.getD (x.oc + 10 * y + 7) 0#64) (w := x.IW.getD (x.oc + 10 * y + 8) 0#64)
          e7 hcnt2.2.1 (by rw [e8]; exact hcnt2.1)
        rw [e8] at hw3
        have hB := ct_blk (cv := ⟨wn x.IW (x.oc + 10 * y + 6), PaLps.hsOf (⟨x.m, { x.d with bw := ws, top := tp },
            List.take x.cts[y].cv.levelParams.length (List.drop off x.LW), x.p.names⟩ : PaLps.Args),
            wn x.IW (x.oc + 10 * y + 9)⟩) (T := wn x.IW (x.o + 20 * ti + 10))
          hblk hq4 hkeep (Nat.le_add_right tp wN0) hroom hat hw1 hw2 hw3 hcnt2.1 hn32 ht32
        xcut (.ct (i + 1) ((((ws1.set (x.d.top + 1 + membersWords (types ++ cs) + 1)
            (s'.regs.rax.toBitVec <<< 32 ||| x.IW.getD (x.oc + 10 * y + 6) 0#64)).set
            (x.d.top + 1 + membersWords (types ++ cs) + 2)
            (x.IW.getD (x.o + 20 * ti + 10) 0#64 <<< 32 ||| x.IW.getD (x.oc + 10 * y + 9) 0#64)).set
            (x.d.top + 1 + membersWords (types ++ cs) + 3)
            (x.IW.getD (x.oc + 10 * y + 7) 0#64 <<< 32 ||| x.IW.getD (x.oc + 10 * y + 8) 0#64)).set
            (x.d.top + 1 + membersWords (types ++ cs)) 2#64) (tp + wN0))
        · refine ⟨⟨hsp, h13, h14, h15, (by first | rfl | exact hdf), hkept, hal, hstk, hin, hacc0, a1, a2, a3⟩, hrl,
            hil, ?_, ?_, ?_, types, _, htypes, hcs1, ?_, by rw [← List.append_assoc]; exact hB⟩
          · exact ct_rbp hbp hil
          · exact ct_rbx hbx hob howl hil
          · rw [ct_mpos]; exact ct_r12 h12n hmp htpc hbb
          · exact (ct_words' types cs _ _ _ _ _ hmw).trans (by rw [Nat.add_assoc])
        · rw [ct_sp8 hsp] at hm
          simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
          rw [← h14, ← h13, ← hsp]
          rw [PaLps.words_split3 x.lb x.LW off x.cts[y].cv.levelParams.length (Nat.le_trans (Nat.le_add_right _ _) hoff), WordList.ofNat_mul8]
          simp only [q1, q2, q3, hQ0] at hm
          xsep hm
        · exact ct_meas hil
    · exfalso; rename_i hb; rw [hb] at hbp; simp at hbp; lia
  · have hin' : i = x.cts.length := by lia
    subst hin'
    have hw6 := hin.w6
    have hw7 := hin.w7
    xnorm
    refine Given.wpS_frame (A := s.regs.r13.toBitVec ↦₆₄* x.LR) (by xent) (fun F0 hF0 => ?_)
    xstep 3
    rotate_left 1
    focus skip
    rotate_left 1
    focus xrun hk
    rotate_left 1
    all_goals subst hF0
    · exfalso; rename_i hb
      have : s.regs.rbp.toBitVec = 0#64 := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; lia
      simp [this] at hb
    · xcut (.rc 0 ws tp)
      · have hol := hin.ord.len
        have hcs' : x.ord.mapM (ctInfo x.p x.w) = .ok cs := by
          rw [List.take_of_length_le (by lia)] at hcs; exact hcs
        refine ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc0, a1, a2, a3⟩, hrl, Nat.zero_le _,
          by simp only [hw7, BitVec.toNat_ofNat]; lia, by simp only [hw6],
          by simpa [mpos, rulesBefore] using h12,
          types, cs, [], htypes, hcs', rfl, by simpa [rulesBefore] using hmw, by simpa using hblk⟩
      · simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
        rw [← h14, ← h13, ← hsp]
        xsep hm
      · show 2 ^ 56 + 2 ^ 34 * (x.rcs.length - 0) < 2 ^ 58 + (x.cts.length - x.cts.length); lia

end ConLecheX86.Prove.F1.PaIndBuild
