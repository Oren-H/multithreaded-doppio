import ConLecheX86.F2.Prove.F1.PsLines2FnH
import ConLecheX86.F2.Prove.F1.PsLines2Made

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

inductive RMCut where
  | entry

/-- The cut table of the step, from one state `s0`. -/
def rmcuts (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (q' : PImg V (withTab W)) (g : Rd)
    (s0 : MachineData) : Cuts RMCut where
  lab
    | .entry => "ps_lines__run_made"
  pre
    | .entry => fun s => s = s0
  mem
    | .entry => fun s => Satisfies (LoopMem dc x R ra t q' g s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 1

set_option maxHeartbeats 4000000 in
theorem rm_entry {k : Nat} (hk : XInfixAt code k) (LG : LGT) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W))
    {T : MachineState → Prop} (hon : ∀ p' q', ReH LG room dc x R ra t (j + 1) p' q' T) (hcarry : ∀ p' q', CarryH LG room dc x R ra t (j + 1) p' q' T)
    (g : Rd) (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W)) (s0 : MachineData)
    (hC : LoopCore (fun _ => LG p') room dc x t j p q g s0) (hM : MadeOK room x t.regs.r14.toBitVec j p q e h p' q') (hcv : MCov q.ids p'.st g.macc h)
    (hnc : p.exprs.size < q.ids.cap) (hj1 : j + 1 < x.ls.length) (hw6 : Win (bytesU x.L) (off x.ls (j + 1)) kApp6)
    (hbx : s0.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1))) (hrax : s0.regs.rax.toBitVec.toNat = h)
    (h10 : s0.regs.r10.toBitVec = g.off.signExtend 64) (hmid : MidSt p.exprs.size s0.regs.r13.toBitVec g.off g.ie g.fn)
    (hlive : ∃ n, 3 ≤ n ∧ n ≤ 9 ∧ LiveN n p.exprs.size s0.regs.r13.toBitVec g)
    (hcn0 : CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) g.cnt) :
    (rmcuts dc x R ra t q' g s0).Region (fun st => Runs st.pc st.data T) .entry := by
  xenter hk
  have hs0 : s = s0 := hpre
  subst hs0
  have hC' : LoopCore (fun _ T t v n k => p.exprs.size < q.ids.cap → LG p' T t v n k) room dc x t j p q g s := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := hC
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst.mono fun _ _ _ _ hg _ => hg, h20.lim, h20.bare⟩⟩
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩ := hC
  have hsz := hok.1.ex.size
  have hlen := hok.1.ex.len
  have hcap := hok.1.cap
  have hids := hM.ids
  have hnc' : q.ids.ne < q.ids.cap := by omega
  have hcn : CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q'.ids.ne + 1) (min q'.ids.cap q'.ids.xl) g.cnt := by
    rw [hids]; exact hcn0
  have hS := hacc.1.state
  rw [← h14] at hS
  have hEx := acc_ex hacc
  have hXA := acc_xm hacc
  have hTA : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab hacc
  have hxl := xlen2 hok.1
  have hv : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = h := by
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hM.img hM.dec).2.2
    rw [BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt h32]
  have hix : (q.ids.ex.base + BitVec.ofNat 64 q.ids.ne * 4#64 - q.ids.ex.base).toNat = 4 * q.ids.ne := by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have k1 : WrOK (q.ids.ex.base + BitVec.ofNat 64 q.ids.ne * 4#64) 4 := hEx.within (by rw [hix]; omega)
  have i4 : (BitVec.ofNat 64 q.ids.ne * 4#64).toNat / 4 = q.ids.ne := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have i1 : BitVec.ofNat 64 q.ids.ne + 1#64 = BitVec.ofNat 64 (q.ids.ne + 1) := by rw [BitVec.ofNat_add]
  have hsz' : p'.exprs.size = p.exprs.size + 1 := by rw [hM.exprs, Array.size_push]
  have h11 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) =
      (exAt (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec) g.macc).ids (p'.exprs.size - 1)).setWidth 64 := by
    show _ = BitVec.setWidth 64 ((q'.ids.ex.cells.set q'.ids.ne _).getD _ 0#32)
    rw [hids, hsz', Nat.add_sub_cancel, ← hsz, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  have hcore := fun (s' : MachineData) hrsp h14 h15 hdf hk hbp => MadeOK.core (s' := s') hC' hM hnc' hv hcv g.fn g.ie g.off g.cnt 0#32 hrsp h14 h15 hdf hk hbp
  have hne64 : (BitVec.ofNat 64 q.ids.ne).toNat = q.ids.ne := by rw [BitVec.toNat_ofNat]; omega
  simp only [LoopMem, PCells, IdCells, rdCells_mk, toW]
  rw [← h14, ← h15, hids]
  refine wpS_get (xl_rd (S := s.regs.r14.toBitVec) (by xent)) fun rx => ?_
  xstep 4
  clear rx
  refine wpS_jae_r8 rfl (Satisfies (LoopMem dc x R ra t (q'.ahead q.ids.ne g.macc) g s.regs.rsp.toBitVec)) (fun hge m hm => ?_) (fun h hlt => ?_) fun v => ?_
  · have hge' : q.ids.xl ≤ q.ids.ne := ult_ge hne64 hxl.2 hge
    simp only [LoopMem, PCells, IdCells, rdCells_mk, toW, PImg.ahead]
    rw [← h14, ← h15, hids, List.set_eq_of_length_le (by omega)]
    xsep hm
  · have hlt' : q.ids.ne < q.ids.xl := ult_lt hne64 hxl.2 hlt
    refine wpS_get (mk_acc_rd (S := s.regs.r14.toBitVec) (by xent)) fun r1 => ?_
    xstep 1
    clear r1
    have k2 := xm_ok (idx := BitVec.ofNat 64 q.ids.ne) hXA hxl.2 (by omega)
    refine wpS_put (xm_wr (S := s.regs.r14.toBitVec) (e := q.ids.ex.base) (idx := BitVec.ofNat 64 q.ids.ne) (k := g.macc) (by xent) hxl (by omega)) fun w1 => ?_
    xrun hk stops ["ps_lines__xmask1"]
    clear w1 k2
    refine exitS_mono (h _) fun m hm => ?_
    simp only [LoopMem, PCells, IdCells, rdCells_mk, toW, PImg.ahead]
    rw [← h14, ← h15, hids]
    rw [hne64] at hm
    xsep hm
  clear hTA
  simp only [LoopMem, PCells, IdCells, rdCells_mk, MkCells, toW, PImg.ahead]
  rw [← h14, ← h15, hids]
  xrun hk stops ["ps_lines__app_re", "ps_lines__carry"]
  · rename_i hu
    refine exit_end fun m hm => hon p' (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec) g.macc) { g with fn := g.fn, ie := g.ie, off := g.off, cnt := g.cnt, macc := 0#32 } _
      ⟨⟨hcore _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hbp, hbx, fun _ => ⟨by omega, h11⟩, ?_⟩, hj1, hw6, by decide, h10, hcn⟩ ?_ ?_
    · rw [hsz']; exact hmid.one hu
    · rw [hsz']; exact hlive.elim fun n h => ⟨n, h.1, h.2.1, h.2.2.one h.1 hu⟩
    · simp only [LoopMem, PCells, IdCells, rdCells_mk, MkCells, RdTs, toW]
      rw [← h14, ← h15, hids]
      rw [i4, i1] at hm
      simp only [RdTs] at hm
      xsep hm
  · rename_i hu
    refine exit_end fun m hm => hcarry p' (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec) g.macc) { g with fn := g.fn, ie := g.ie, off := g.off, cnt := g.cnt, macc := 0#32 } _
      ⟨hcore _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hbp, hbx, ⟨by omega, h11⟩, ?_⟩ hcn rfl (ult_not_add hu) ?_
    · rw [hsz', Nat.add_sub_cancel]; exact hmid
    · simp only [LoopMem, PCells, IdCells, rdCells_mk, MkCells, RdTs, toW]
      rw [← h14, ← h15, hids]
      rw [i4, i1] at hm
      simp only [RdTs] at hm
      xsep hm

/-- **A line whose node was made in place, to the next line.** -/
theorem runMade_runs {k : Nat} (hk : XInfixAt code k) (LG : LGT) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W))
    {T : MachineState → Prop} (hon : ∀ p' q', ReH LG room dc x R ra t (j + 1) p' q' T)
    (hcarry : ∀ p' q', CarryH LG room dc x R ra t (j + 1) p' q' T) : RunMadeH LG room dc x R ra t j p q T := by
  intro g e h p' q' s hC hM hcv hnc hj1 hw6 hbx hrax h10 hmid hlive hcn hm
  have hR : ∀ c, (rmcuts dc x R ra t q' g s).Region (fun st => Runs st.pc st.data T) c
    | .entry => rm_entry hk LG room dc x R ra t j p q hon hcarry g e h p' q' s hC hM hcv hnc hj1 hw6 hbx hrax h10 hmid hlive hcn
  exact runs_trans ((rmcuts dc x R ra t q' g s).runs_label hR .entry rfl rfl hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines2
