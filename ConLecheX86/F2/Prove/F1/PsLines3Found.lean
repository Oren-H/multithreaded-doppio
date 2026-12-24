import ConLecheX86.F2.Prove.F1.PsLines3Node
import ConLecheX86.F2.Prove.F1.PsLines2AppStep
import ConLecheX86.F2.Prove.F1.PsLines3Line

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
open ConLecheX86.Hand.Prove.Store.HotSeq (slotSeq_lt seqLen4 left4 left4_succ left4_zero runKey4)
open ConLecheX86.F2.Prove.Store.MkApp (NotApp NotBehind Before Walk u64At_key_iff notApp_of_ne64 zext_toNat
  slot_ne_of_beq hit_facts hdr3_fold hdrApp5 hdrApp5_ok hdrApp5_fvr room_sub1 sw32_ofNat put_base put_count put_limit put_near put_slots
  step_on step_ring step_key step_near step_far)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

section
variable {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
  {t : MachineData} {nd j : Nat} {p : PState} {q : PImg V (withTab W)} {kw : List UInt8} {g : Rd} {a f : Nat} {s : MachineData}

/-- The word at `20(%rsp)` says nothing. -/
theorem LnF.scr (h : LnF LG room dc x t nd j p q kw g a f s) (l : BitVec 32) : LnF LG room dc x t nd j p q kw { g with w20 := l } a f s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h.core
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst, h20.lim, h20.bare⟩⟩,
    h.due, h.r10, h.lt, h.step, h.next, h.win, h.a_lt, h.f_lt, h.rsi, h.rdi, h.rbx, h.arena, h.slot, h.id, h.low, h.cnt, h.cov⟩

/-- The last node's handle fits 32 bits. -/
theorem LnF.last32 (h : LnF LG room dc x t nd j p q kw g a f s) {r : BitVec 64} (hr : r.toNat + 3 = q.img.top) : (BitVec.setWidth 32 r).toNat + 3 = q.img.top := by
  have h1 := h.arena
  have h2 := h.img.st.limit
  have h3 := h.img.st.wf2.cap_le
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hr

/-- The counter behind the line. -/
theorem LnF.found_cnt (h : LnF LG room dc x t nd j p q kw g a f s) (v k : BitVec 32) : LoopCnt x (j + 1) (exPush q v k) g := by
  have e := lpCnt_toInt (N := p.exprs.size) h.low.1 h.low.2
  have e2 : (lpCnt g p.exprs.size - 2#64).toInt = (lpCnt g p.exprs.size).toInt - 2 := by
    have := h.low.1; have := h.low.2
    rw [BitVec.toInt_sub, show (2#64 : BitVec 64).toInt = 2 from rfl, Int.bmod_eq_of_le] <;> omega
  exact CntOK.less (h.cnt.mono (Nat.le_add_right _ _) (Nat.sub_le _ _)) h.low.1 (by rw [e2, e]; omega)

/-- **The node stood already**: `h` its handle, now behind the id map. What `ps_lines__step` asks at line `j + 1`. -/
theorem LnF.found (hLG : LGKeep LG) (hV : TablesKeep2 V) (h : LnF LG room dc x t nd j p q kw g a f s) (h3 : 3 ≤ nd) (h9 : nd ≤ 9) {v : BitVec 32}
    (hmk : p.st.mkApp2 (exAt q.ids f).toNat (exAt q.ids a).toNat = some (v.toNat, p.st)) {s' : MachineData}
    (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hk : Kept s s')
    (hbp : s'.regs.rbp = s.regs.rbp) (hbx : s'.regs.rbx = s.regs.rbx) (h13 : s'.regs.r13 = s.regs.r13) (h11 : s'.regs.r11.toBitVec = v.setWidth 64) :
    StepRegs LG room dc x t (j + 1) { p with exprs := p.exprs.push v.toNat } (exPush q v (lpM p q)) g s' := by
  obtain ⟨hC, hM, hcv⟩ := h.stands hLG hV hmk h.img.st (Grow2.refl _)
  have hio := h.img
  have hsz := hio.ex.size
  have hlen := hio.ex.len
  have hcap := hio.cap
  have hid := h.id
  have hb := h.core.2.2.2.2.2.2.1
  have hC' : LoopCore (fun _ T t' v' n k => p.exprs.size < q.ids.cap → LG { p with exprs := p.exprs.push v.toNat } T t' v' n k) room dc x t j p q g s := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := hC
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst.mono fun _ _ _ _ hg _ => hg, h20.lim, h20.bare⟩⟩
  have hcore := MadeOK.core hC' hM (by omega) (v := v) rfl hcv g.fn g.ie g.off g.cnt g.macc hrsp h14 h15 hdf hk (by rw [hbp]; exact hb)
  have hsz' : ({ p with exprs := p.exprs.push v.toNat } : PState).exprs.size = p.exprs.size + 1 := Array.size_push _
  have hget : exAt (exPush q v (lpM p q)).ids (p.exprs.size + 1 - 1) = v := by
    show (q.ids.ex.cells.set q.ids.ne _).getD _ 0#32 = _
    rw [Nat.add_sub_cancel, ← hsz, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  refine ⟨hcore, by rw [hbx]; exact h.rbx, ⟨by rw [hsz']; omega, by rw [hsz', hget]; exact h11⟩, ?_⟩
  rw [hsz', Nat.add_sub_cancel, h13]
  obtain ⟨d1, d2, e1, e2, e3, -, -, e4, e5⟩ := h.due
  exact MidSt.live nd d1 d2 h3 h9 e1 e2 e3 e4 e5

end

end ConLecheX86.F2.Prove.F1.PsLines2
