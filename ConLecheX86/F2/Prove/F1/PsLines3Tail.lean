import ConLecheX86.F2.Prove.F1.PsLines3Cuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.Masks (Covers NamesOf)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)
open ConLecheX86.F2.Prove.F1.Masks (Covers NamesOf)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

/-- The last byte of a live image (six digits or more) is the id's last digit. -/
theorem LiveN.last {n N : Nat} {r : BitVec 64} {g : Rd} (h : LiveN n N r g) (h4 : 4 ≤ n) : byteAt r 7 = 48 + N % 10 := by
  obtain ⟨-, -, -, -, -, -, -, hd, -⟩ := h
  cases hd with
  | img pre hpre h1 h2 h =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨q, a, b, c, hN, ha, hb, hc⟩ := dig3_ex N
    have hu := imgW_upper hpre hN ha hb hc
    rw [h, hu.2.2.1]; omega
  | dead h3 => omega

theorem byte7_lt {r : BitVec 64} (h : r.ult 4107282860161892352#64 = true) : byteAt r 7 < 57 := by
  rw [ult_nat (by decide)] at h
  unfold byteAt
  rw [show 2 ^ (8 * 7) = 72057594037927936 from rfl]
  generalize r.toNat = N at *
  omega

theorem byte7_ge {r : BitVec 64} (h : r.ult 4107282860161892352#64 = false) : 57 ≤ byteAt r 7 := by
  have hr := r.isLt
  have h' : ¬ r.toNat < 4107282860161892352 := by
    intro hc; rw [(ult_nat (by decide)).2 hc] at h; exact Bool.noConfusion h
  unfold byteAt
  rw [show 2 ^ (8 * 7) = 72057594037927936 from rfl]
  generalize r.toNat = N at *
  omega

/-- The compare behind the addition tells the last digit. -/
theorem LiveN.nine {n N : Nat} {r : BitVec 64} {g : Rd} (h : LiveN n N r g) (h4 : 4 ≤ n) :
    ((r + 72057594037927936#64).ult 4179340454199820288#64 = true ↔ N % 10 ≠ 9) := by
  have hl := h.last h4
  have h57 : byteAt r 7 ≤ 57 := by omega
  constructor
  · intro hu; have := byte7_lt (ult_of_add h57 hu); omega
  · intro hn
    cases hc : (r + 72057594037927936#64).ult 4179340454199820288#64 with
    | true => rfl
    | false => have := byte7_ge (ult_not_add hc); omega

theorem lpCnt_step {g : Rd} {N : Nat} (h : N % 10 ≠ 9) : lpCnt g N - 2#64 = lpCnt g (N + 1) := by
  unfold lpCnt
  have e : 2 * (10 - N % 10) = 2 * (10 - (N + 1) % 10) + 2 := by omega
  rw [e, BitVec.ofNat_add, ← BitVec.add_assoc]; exact BitVec.add_sub_cancel _ _

theorem lpCnt_nine {g : Rd} {N : Nat} (h : N % 10 = 9) : lpCnt g N - 2#64 = g.cnt := by
  unfold lpCnt
  rw [h]; exact BitVec.add_sub_cancel _ _

variable {V : Tables2} {W : RestView} [XHost]

/-- What the four instructions behind the node leave: the handle `r11` in the map, the registers of the next line. -/
structure TailR (nd : Nat) (N : Nat) (q : PImg V (withTab W)) (s s' : MachineData) : Prop where
  rsp : s'.regs.rsp = s.regs.rsp
  r14 : s'.regs.r14 = s.regs.r14
  r15 : s'.regs.r15 = s.regs.r15
  df : s'.df = s.df
  kept : Kept s s'
  rbp : s'.regs.rbp = s.regs.rbp
  rbx : s'.regs.rbx = s.regs.rbx
  r10 : s'.regs.r10 = s.regs.r10
  r8 : s'.regs.r8.toBitVec = q.ids.ex.base
  r9 : s'.regs.r9.toBitVec = BitVec.ofNat 64 (N + 1)
  r11 : s'.regs.r11 = s.regs.r11
  r12 : s'.regs.r12 = s.regs.r13
  r13 : s'.regs.r13.toBitVec = s.regs.r13.toBitVec + 72057594037927936#64

section
variable {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {nd j : Nat}
  {p p' : PState} {q q' : PImg V (withTab W)} {g : Rd} {e : ExprRec} {h : Handle} {s s' : MachineData}

/-- The state behind the line, whatever the last digit. -/
theorem lp_core (hC : LoopCore (fun _ => LG p') room dc x t j p q g s) (hM : MadeOK room x t.regs.r14.toBitVec j p q e h p' q')
    (hcv : Covers q.ids.tab (lpM p q) (NamesOf p'.st h)) (hnc : p.exprs.size < q.ids.cap) (h11 : s.regs.r11.toBitVec.toNat = h) (hT : TailR nd p.exprs.size q s s') :
    LoopCore LG room dc x t (j + 1) p' (exPush q' (BitVec.setWidth 32 s.regs.r11.toBitVec) (lpM p q)) g s' ∧ p'.exprs.size = p.exprs.size + 1 ∧
      s'.regs.r11.toBitVec = (exAt (exPush q' (BitVec.setWidth 32 s.regs.r11.toBitVec) (lpM p q)).ids (p'.exprs.size - 1)).setWidth 64 := by
  have hok := hC.2.2.2.2.2.2.2.2.2.1
  have hbp := hC.2.2.2.2.2.2.1
  have hsz := hok.1.ex.size
  have hlen := hok.1.ex.len
  have hC' : LoopCore (fun _ T t v n k => p.exprs.size < q.ids.cap → LG p' T t v n k) room dc x t j p q g s := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := hC
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst.mono fun _ _ _ _ hg _ => hg, h20.lim, h20.bare⟩⟩
  have h32 := (ConLecheX86.Prove.Store.kid_facts2 hM.img hM.dec).2.2
  have hv : (BitVec.setWidth 32 s.regs.r11.toBitVec).toNat = h := by
    rw [BitVec.toNat_setWidth, h11, Nat.mod_eq_of_lt h32]
  have hsz' : p'.exprs.size = p.exprs.size + 1 := by rw [hM.exprs, Array.size_push]
  refine ⟨MadeOK.core hC' hM (by omega) hv hcv g.fn g.ie g.off g.cnt g.macc hT.rsp hT.r14 hT.r15 hT.df hT.kept (by rw [hT.rbp]; exact hbp), hsz', ?_⟩
  rw [hT.r11]
  have e : s.regs.r11.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hv, h11]; omega
  have hget : exAt (exPush q' (BitVec.setWidth 32 s.regs.r11.toBitVec) (lpM p q)).ids (p'.exprs.size - 1) = BitVec.setWidth 32 s.regs.r11.toBitVec := by
    show (q'.ids.ex.cells.set q'.ids.ne _).getD _ 0#32 = _
    rw [hM.ids, hsz', Nat.add_sub_cancel, ← hsz, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  rw [hget]; exact e

/-- **No nine: the loop's state at the next line**, whose first bytes are `kw`; the node is the arena's last. -/
theorem lp_on {kw : List UInt8} (hC : LoopCore (fun _ => LG p') room dc x t j p q g s) (hM : MadeOK room x t.regs.r14.toBitVec j p q e h p' q')
    (hcv : Covers q.ids.tab (lpM p q) (NamesOf p'.st h)) (hnc : p.exprs.size < q.ids.cap) (hj1 : j + 1 < x.ls.length) (hw : Win (bytesU x.L) (off x.ls (j + 1)) kw)
    (hbx : s.regs.rbx.toBitVec = lpAt x (j + 1) 0) (h11 : s.regs.r11.toBitVec.toNat = h) (htop : h + 3 = q'.img.top) (h10 : s.regs.r10.toBitVec = g.off.signExtend 64)
    (hd : LiveN nd p.exprs.size s.regs.r13.toBitVec g) (h4 : 4 ≤ nd) (hl0 : 0 ≤ g.cnt.toInt) (hl1 : g.cnt.toInt + 20 < 2 ^ 63)
    (hcn : CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (lpCnt g p.exprs.size - 2#64))
    (hT : TailR nd p.exprs.size q s s') (hu : s'.regs.r13.toBitVec.ult 4179340454199820288#64 = true) :
    LpStW kw LG room dc x t nd (j + 1) p' (exPush q' (BitVec.setWidth 32 s.regs.r11.toBitVec) (lpM p q)) g s' := by
  obtain ⟨hcore, hsz', hr11⟩ := lp_core hC hM hcv hnc h11 hT
  rw [hT.r13] at hu
  have h9 := (hd.nine h4).1 hu
  refine { core := hcore, lt := hj1, win := hw, rbx := by rw [hT.rbx]; exact hbx, r8 := ?_, r9 := by rw [hsz']; exact hT.r9, r10 := by rw [hT.r10]; exact h10,
           r11 := ⟨by omega, hr11⟩, top := by rw [hT.r11, h11]; exact htop, due := ?_, last := ?_, low := ⟨hl0, hl1⟩, cnt := ?_ }
  · rw [hT.r8]; show q.ids.ex.base = q'.ids.ex.base; rw [hM.ids]
  · rw [hsz', hT.r13]; exact hd.one (by omega) hu
  · rw [hsz', Nat.add_sub_cancel, hT.r12]
    obtain ⟨d1, d2, a1, a2, a3, a4, a5, a6, a7⟩ := hd
    exact ⟨a6, fun hn => ⟨d1, a2, a7 hn⟩⟩
  · rw [hsz', ← lpCnt_step h9]
    show CntOK _ _ q'.img.top q'.img.limit _ (q'.ids.ne + 1) (min q'.ids.cap q'.ids.xl) _
    rw [hM.ids]; exact hcn

/-- **A nine: what the wrap asks.** -/
theorem lp_wrap {kw : List UInt8} (hC : LoopCore (fun _ => LG p') room dc x t j p q g s) (hM : MadeOK room x t.regs.r14.toBitVec j p q e h p' q')
    (hcv : Covers q.ids.tab (lpM p q) (NamesOf p'.st h)) (hnc : p.exprs.size < q.ids.cap) (hj1 : j + 1 < x.ls.length) (hw : Win (bytesU x.L) (off x.ls (j + 1)) kw)
    (hbx : s.regs.rbx.toBitVec = lpAt x (j + 1) 0) (h11 : s.regs.r11.toBitVec.toNat = h) (htop : h + 3 = q'.img.top) (h10 : s.regs.r10.toBitVec = g.off.signExtend 64)
    (hd : LiveN nd p.exprs.size s.regs.r13.toBitVec g) (h4 : 4 ≤ nd) (hl0 : 0 ≤ g.cnt.toInt) (hl1 : g.cnt.toInt + 20 < 2 ^ 63)
    (hcn : CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (lpCnt g p.exprs.size - 2#64))
    (hT : TailR nd p.exprs.size q s s') (hu : s'.regs.r13.toBitVec.ult 4179340454199820288#64 = false) :
    LpWrapW kw LG room dc x t nd (j + 1) p' (exPush q' (BitVec.setWidth 32 s.regs.r11.toBitVec) (lpM p q)) g s' := by
  obtain ⟨hcore, hsz', hr11⟩ := lp_core hC hM hcv hnc h11 hT
  rw [hT.r13] at hu
  have h9 : p.exprs.size % 10 = 9 := by
    rcases Decidable.em (p.exprs.size % 10 = 9) with h | h
    · exact h
    · rw [(hd.nine h4).2 h] at hu; exact Bool.noConfusion hu
  refine ⟨⟨hcore, hj1, by rw [hT.rbx]; exact hbx, ?_, by rw [hsz']; exact hT.r9, by rw [hT.r10]; exact h10, by omega, hr11, by rw [hT.r11, h11]; exact htop⟩, hw, ?_, ?_, ?_,
    hl0, hl1, ?_⟩
  · rw [hT.r8]; show q.ids.ex.base = q'.ids.ex.base; rw [hM.ids]
  · rw [hsz', Nat.add_sub_cancel, hT.r12]; exact hd
  · rw [hT.r13, hT.r12]
  · rw [hT.r12, hd.last h4]; omega
  · rw [lpCnt_nine h9] at hcn
    show CntOK _ _ q'.img.top q'.img.limit _ (q'.ids.ne + 1) (min q'.ids.cap q'.ids.xl) _
    rw [hM.ids]; exact hcn

end

/-- The four instructions behind the node, whose handle is `r11`. -/
def c_ltail : Program := ⸨prog|
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r13, %r12
  addq 2425096(%r14), %r13⸩

set_option maxHeartbeats 4000000 in
/-- **The node's handle into the id map, the images one id on**: `c0`, `t0` are the stale words in the state. -/
theorem ltail_wpS {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp}
    {ra : Int64} {t s : MachineData} {nd N c0 t0 : Nat} {q q' : PImg V (withTab W)} {g : Rd} {w : BitVec 32} {v : BitVec 64}
    (h14 : s.regs.r14 = t.regs.r14) (h8 : s.regs.r8.toBitVec = q.ids.ex.base) (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64 N) (hids : q'.ids = q.ids)
    (hN : N = q.ids.ne) (hlt : N < q.ids.cap) (hcap : q.ids.cap ≤ 2 ^ 32) (hlen : q.ids.cap ≤ q.ids.ex.cells.length)
    (hEx : WrOK q.ids.ex.base (4 * q.ids.cap)) (hW : RdOK (s.regs.r14.toBitVec + 2425096#64) 8)
    (hQ : ∀ s' : MachineData, TailR nd N q s s' → wpS rest Q E s' (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t
      (qSt (exPush q' (BitVec.setWidth 32 s.regs.r11.toBitVec) (q.ids.exm.getD N 0#32)) c0 t0) g s.regs.rsp.toBitVec))) :
    wpS (c_ltail ++ rest) Q E s (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec)) := by
  have hN9 : s.regs.r9.toBitVec.toNat = N := by rw [h9, BitVec.toNat_ofNat]; omega
  have hix : (s.regs.r8.toBitVec + s.regs.r9.toBitVec * 4#64 - s.regs.r8.toBitVec).toNat = 4 * N := by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, hN9, BitVec.toNat_ofNat]; omega
  rw [← h8] at hEx
  have k1 : WrOK (s.regs.r8.toBitVec + s.regs.r9.toBitVec * 4#64) 4 := hEx.within (by rw [hix]; omega)
  have i4 : (s.regs.r9.toBitVec * 4#64).toNat / 4 = N := by
    rw [BitVec.toNat_mul, hN9, BitVec.toNat_ofNat]; omega
  have i1 : s.regs.r9.toBitVec + 1#64 = BitVec.ofNat 64 (N + 1) := by rw [h9, BitVec.ofNat_add]
  clear hEx
  unfold c_ltail
  simp only [List.cons_append, List.nil_append]
  simp only [LoopMem, PCells, IdCells, toW, LpWords, hids]
  rw [← h14, ← h8]
  xstep 4
  refine X86WP.wpS_conseq ?_ (hQ _ ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, h8, i1, rfl, rfl, rfl⟩)
  intro m hm
  rw [i4] at hm
  have hne : q'.ids.ne = N := by rw [hids]; exact hN.symm
  have he : q.ids.exm.set N (q.ids.exm.getD N 0#32) = q.ids.exm := ConLecheX86.F2.Prove.F1.Masks.set_getD_self _ _
  simp only [LoopMem, PCells, IdCells, toW, LpWords, hids]
  rw [← h14, ← h8, ← hN, he]
  xsep hm

end ConLecheX86.F2.Prove.F1.PsLines2
