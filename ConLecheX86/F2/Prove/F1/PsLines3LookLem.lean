import ConLecheX86.F2.Prove.F1.PsLines3OldX
import ConLecheX86.F2.Prove.F1.PsLines3Top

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
open ConLecheX86.Hand.Prove.Store.HotSeq (slotSeq_lt seqLen4)
open ConLecheX86.F2.Prove.Store.MkApp (NotBehind Before hdr3_fold hdrApp5 hdrApp5_ok hdrApp5_fvr room_sub1 sw32_ofNat put_base put_count put_limit put_near put_slots)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

def c_lkmk : Program := ⸨prog|
  addq $3, %r11
  movl %r11d, (%rcx,%rdx,4)
  movq %r12, 4(%r15,%r11,4)
  subq $1, 152(%r14)
  movl 0(%r15,%rdi,4), %edi
  movl %edi, %ecx
  movl 0(%r15,%rsi,4), %esi
  orl %esi, %ecx
  andl $3840, %ecx
  movl %edi, %eax
  cmpl %esi, %edi
  cmovbl %esi, %eax
  cmpw %si, %di
  cmovbl %esi, %edi
  andl $61440, %edi
  addw $4096, %di
  cmovbl 2360(%r14), %edi
  leal 5(%rcx,%rdi), %ecx
  movw %cx, %ax
  movl %eax, 0(%r15,%r11,4)⸩

set_option maxHeartbeats 4000000 in
theorem lkmiss_wpS {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {LG : LGT}
    (hLG : LGKeep LG) (hV : TablesKeep2 V) {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t s : MachineData}
    {nd j c0 t0 : Nat} {p : PState} {q : PImg V (withTab W)} {kw : List UInt8} {g : Rd} {a f : Nat} {w : BitVec 32} {v : BitVec 64}
    (hF : LnF LG room dc x t nd j p q kw g a f s) (h4 : 4 ≤ nd) (h8 : s.regs.r8.toBitVec = q.ids.ex.base)
    (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size) (ht11 : s.regs.r11.toBitVec.toNat + 3 = q.img.top)
    (hr12 : s.regs.r12.toBitVec = (runX p q a f).k) (hcx : s.regs.rcx.toBitVec = q.img.tapp.base) (hdx : s.regs.rdx.toBitVec.toNat = (runX p q a f).slotAt 0)
    (hz : q.img.tapp.slot ((runX p q a f).slotAt 0) = 0) (hnb : NotBehind (runX p q a f)) (hW : X86WP.RdOK (s.regs.r14.toBitVec + 2425096#64) 8)
    (hQ : ∀ (s' : MachineData) (p' : PState) (q' : PImg V (withTab W)), s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 →
      (s'.regs.r13.toBitVec.ult 4179340454199820288#64 = true → LpStW kw LG room dc x t nd (j + 1) p' q' g s') →
      (s'.regs.r13.toBitVec.ult 4179340454199820288#64 = false → LpWrapW kw LG room dc x t nd (j + 1) p' q' g s') →
      wpS rest Q E s' (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec))) :
    wpS (c_lkmk ++ (c_ltail ++ rest)) Q E s (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) := by
  have h14 := hF.r14
  have h15 := hF.r15
  have hio := hF.img
  have hok := hio.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hlim := hF.slot
  have harena := hF.arena
  obtain ⟨hf2, hfw, hf32⟩ := MkApp.kid_facts2 hok hF.fd
  obtain ⟨ha2, haw, ha32⟩ := MkApp.kid_facts2 hok hF.ad
  have hdi := hF.di
  have hsi := hF.si
  have hwT : WrOK s.regs.rcx.toBitVec (4 * q.img.tapp.n) := by rw [hcx]; exact hwA
  have hwl : (runX p q a f).slotAt 0 < q.img.tapp.n := slotSeq_lt _ _ _
  have hlen : q.img.tapp.slots.length = q.img.tapp.n := hok.tapp.len
  have hws : q.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hpow : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hidx : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = (runX p q a f).slotAt 0 := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    lia
  have hl := hok.tapp.limit_lt
  have hlimw : q.img.limit = q.img.us.length := hok.limit.trans hok.arena.len.symm
  have htop3 : q.img.top + 3 ≤ q.img.us.length := by lia
  have htop2 : 2 ≤ q.img.top := by have h2 := hok.wf2.top_two; have ht := hok.top; lia
  have htopN : (BitVec.ofNat 64 q.img.top).toNat = q.img.top := by
    rw [BitVec.toNat_ofNat]; lia
  have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 q.img.top * 4#64) (4 * (q.img.us.length - q.img.top)) := hwP.2.unit htopN hok.floor (by lia) hws
  have hTW4 : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 q.img.top * 4#64 + 4#64) 8 := WrOK.sub hTW 4 8 (by lia)
  have hTW0 : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 q.img.top * 4#64) 4 := wr_less hTW (by lia)
  have h11 := top_w ht11
  have hmiss := ConLecheX86.Prove.Store.HotOKs.miss_app2 hok.wf hok.arena hok.tapp hf32 ha32 hnb hz (fun e he => absurd he (Nat.not_lt_zero e))
  have hroom' : p.st.top + 3 ≤ p.st.cap := by
    rw [← hok.top, ← hok.arena.len]; exact htop3
  obtain ⟨st', hmk, hok'⟩ := hok.miss_app hF.fd hF.ad hmiss hroom' hz (fun e he => absurd he (Nat.not_lt_zero e)) hlim
    (hdrApp5_ok hok.arena hF.fd hF.ad) (hdrApp5_fvr _ _ _)
  obtain ⟨hC, hM, hcv⟩ := hF.stands hLG hV hmk hok' (Grow2.miss _ _ _ _ _)
  rw [loopMem_store, ← h14, ← h15]
  generalize hFr : LoopFr dc x (LpWords s.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0).vi (qSt q c0 t0).ids (qSt q c0 t0).wi g s.regs.rsp.toBitVec = Fr
  unfold c_lkmk
  simp only [List.cons_append, List.nil_append]
  simp only [StoreCells2, HotCellsApp2]
  rw [← hcx]
  xstep 2
  rw [h11]
  xstep 18
  subst_vars
  have hkf := kid_below_top hok hF.fd
  have hka := kid_below_top hok hF.ad
  have hsz := hio.ex.size
  have hacc := hF.core.2.2.2.2.2.2.2.2.2.2.1
  have hcn : CntOK x.ls (j + 1) (q.img.top + 3) q.img.limit (q.img.tapp.limit - (q.img.tapp.count + 1)) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (lpCnt g p.exprs.size - 2#64) :=
    CntOK.mono hF.cnt (Nat.le_refl _) (by lia)
  have hg : ∀ (A B : BitVec 32) (i : Nat), i < q.img.top → ((q.img.us.set (q.img.top + 1) A).set (q.img.top + 1 + 1) B).getD i 0#32 = q.img.us.getD i 0#32 :=
    fun A B i hi => by rw [X86WP.Heap.getD_set_ne _ _ _ (by lia), X86WP.Heap.getD_set_ne _ _ _ (by lia)]
  refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t
    (qSt (⟨missImg2 q.img (exAt q.ids f).toNat (exAt q.ids a).toNat ((runX p q a f).slotAt 0) (hdrApp5 (q.img.us.getD (exAt q.ids f).toNat 0) (q.img.us.getD (exAt q.ids a).toNat 0)),
      q.vi, q.ids, q.wi⟩ : PImg V (withTab W)) c0 t0) g s.regs.rsp.toBitVec)) ?_
    (ltail_wpS (nd := nd) (N := p.exprs.size) (q := q)
      (q' := ⟨missImg2 q.img (exAt q.ids f).toNat (exAt q.ids a).toNat ((runX p q a f).slotAt 0) (hdrApp5 (q.img.us.getD (exAt q.ids f).toNat 0) (q.img.us.getD (exAt q.ids a).toNat 0)),
        q.vi, q.ids, q.wi⟩) (c0 := c0) (t0 := t0) h14 h8 h9 rfl hsz.symm hF.id hio.cap hio.ex.len (acc_ex hacc) hW ?_)
  · intro m hm
    rw [hr12, pack_loU, pack_hiU hf32, hdi, hsi, htopN] at hm
    simp only [hg _ _ _ (show (exAt q.ids f).toNat < q.img.top by lia), hg _ _ _ (show (exAt q.ids a).toNat < q.img.top by lia)] at hm
    rw [hdr3_fold, hidx, sw32_ofNat (by lia), hcx, room_sub1 hlim (by lia), List.set_comm _ _ (by lia : q.img.top + 1 + 1 ≠ q.img.top),
      List.set_comm _ _ (by lia : q.img.top + 1 ≠ q.img.top)] at hm
    rw [loopMem_store, ← h14, ← h15]
    simp only [StoreCells2, HotCellsApp2, missImg2, HotImg.put_n, put_base, put_count, put_limit, put_near, put_slots]
    xsep hm
  intro s' hT
  refine hQ s' { p with st := st', exprs := p.exprs.push p.st.top } (exPush ⟨missImg2 q.img (exAt q.ids f).toNat (exAt q.ids a).toNat ((runX p q a f).slotAt 0)
    (hdrApp5 (q.img.us.getD (exAt q.ids f).toNat 0) (q.img.us.getD (exAt q.ids a).toNat 0)), q.vi, q.ids, q.wi⟩ (BitVec.setWidth 32 (BitVec.ofNat 64 q.img.top)) (lpM p q)) hT.rsp hT.r14
    (fun hu => ?_) (fun hu => ?_)
  · refine lp_on ?_ hM hcv hF.id hF.next hF.win ?_ ?_ ?_ ?_ ?_ h4 hF.low.1 hF.low.2 hcn hT hu
    · exact hC.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl
    · exact hF.rbx
    · exact htopN.trans hok.top
    · show p.st.top + 3 = q.img.top + 3
      rw [hok.top]
    · exact hF.r10
    · exact hF.due
  · refine lp_wrap ?_ hM hcv hF.id hF.next hF.win ?_ ?_ ?_ ?_ ?_ h4 hF.low.1 hF.low.2 hcn hT hu
    · exact hC.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl
    · exact hF.rbx
    · exact htopN.trans hok.top
    · show p.st.top + 3 = q.img.top + 3
      rw [hok.top]
    · exact hF.r10
    · exact hF.due

end ConLecheX86.F2.Prove.F1.PsLines2
