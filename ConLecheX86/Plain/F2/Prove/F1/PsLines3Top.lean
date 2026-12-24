import ConLecheX86.Plain.F2.Prove.F1.PsLines3Tail
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Node
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Node

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- `r11` moves on to the node made, then the four instructions behind it. -/
def c_lnext : Program := (⸨prog| addq $3, %r11⸩ : Program) ++ c_ltail

set_option maxHeartbeats 4000000 in
/-- **The node behind the last one and the instructions behind it**: line `j + 1` begins with `kw`. -/
theorem lnode_wpS {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop}
    (hLG : LGKeep LG) (hV : TablesKeep2 V) {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t s : MachineData}
    {nd j c0 t0 : Nat} {p : PState} {q : PImg V (withTab W)} {kw : List UInt8} {g : Rd} {a f : Nat} {w : BitVec 32} {v : BitVec 64}
    (hF : LnF LG room dc x t nd j p q kw g a f s) (h4 : 4 ≤ nd) (h8 : s.regs.r8.toBitVec = q.ids.ex.base)
    (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size) (h11 : s.regs.r11.toBitVec.toNat + 3 = q.img.top)
    (htop : max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 = q.img.top) (hW : X86WP.RdOK (s.regs.r14.toBitVec + 2425096#64) 8)
    (hQ : ∀ (s' : MachineData) (p' : PState) (q' : PImg V (withTab W)), s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 →
      (s'.regs.r13.toBitVec.ult 4179340454199820288#64 = true → LpStW kw LG room dc x t nd (j + 1) p' q' g s') →
      (s'.regs.r13.toBitVec.ult 4179340454199820288#64 = false → LpWrapW kw LG room dc x t nd (j + 1) p' q' g s') →
      wpS rest Q E s' (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec))) :
    wpS (c_mk ++ (c_lnext ++ rest)) Q E s (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) := by
  have h14 := hF.r14
  have h15 := hF.r15
  have hio := hF.img
  have hacc := hF.core.2.2.2.2.2.2.2.2.2.2.1
  rw [loopMem_store, ← h14, ← h15]
  generalize hFr : LoopFr dc x (LpWords s.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0).vi (qSt q c0 t0).ids (qSt q c0 t0).wi g s.regs.rsp.toBitVec = Fr
  refine mk_wpS (st := p.st) (img := q.img) (f := (exAt q.ids f).toNat) (a := (exAt q.ids a).toNat) (t0 := t0) (Fr := Fr) hio.st hF.fd hF.ad hF.di hF.si h11 htop hF.arena hF.acc ?_
  intro st' w' s1 hmk hok' e2 e3 e4 e12 e13 e5 e1 e6 e7 e8 e9 e10 e11
  obtain ⟨hC, hM⟩ := hF.stands hLG hV hmk hok' (Grow2.new _ _ _ _)
  have hkp : Kept s s1 := by
    have h : Kept s { s1 with zmms := s.zmms } := ⟨rfl, rfl, rfl, rfl⟩
    rw [← e11] at h; exact h
  have hC1 := hC.same e3 e8 e9 e10 hkp e4
  have hsz := hio.ex.size
  have hr0 : s1.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [e3]
  have hcn : CntOK x.ls (j + 1) (q.img.top + 3) q.img.limit (q.img.tapp.limit - q.img.tapp.count) (q.ids.ne + 1) q.ids.cap (lpCnt g p.exprs.size - 2#64) :=
    CntOK.mono hF.cnt (Nat.le_refl _) (Nat.sub_le _ _)
  have hlt : q.img.top < 2 ^ 64 := by
    have h1 := hio.st.limit
    have h2 := hio.st.wf2.cap_le
    have h3 := hF.arena
    omega
  unfold c_lnext
  simp only [List.cons_append]
  xstep 1
  have hn : (s1.regs.r11.toBitVec + 3#64).toNat = q.img.top := by
    rw [e1, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t
    (qSt (⟨newImg2 q.img (exAt q.ids f).toNat (exAt q.ids a).toNat w', q.vi, q.ids, q.wi⟩ : PImg V (withTab W)) c0 t0) g s1.regs.rsp.toBitVec)) ?_
    (ltail_wpS (nd := nd) (N := p.exprs.size) (q := q) (q' := ⟨newImg2 q.img (exAt q.ids f).toNat (exAt q.ids a).toNat w', q.vi, q.ids, q.wi⟩) (c0 := c0) (t0 := t0)
      (e8.trans h14) (by show s1.regs.r8.toBitVec = _; rw [e12]; exact h8) (by show s1.regs.r9.toBitVec = _; rw [e13]; exact h9) rfl hsz.symm hF.id hio.cap hio.ex.len
      hacc.2.2.1.2.2.1 (by show X86WP.RdOK (s1.regs.r14.toBitVec + 2425096#64) 8; rw [e8]; exact hW) ?_)
  · intro m hm
    rw [hr0, loopMem_store, ← h14, ← h15]
    subst hFr
    exact hm
  intro s' hT
  rw [hr0]
  have hT' : TailR nd p.exprs.size q { s1 with regs := { s1.regs with r11 := ⟨s1.regs.r11.toBitVec + 3#64⟩ } } s' :=
    ⟨hT.rsp, hT.r14, hT.r15, hT.df, hT.kept, hT.rbp, hT.rbx, hT.r10, hT.r8, hT.r9, hT.r11, hT.r12, hT.r13⟩
  have hC2 := hC1.same (s' := { s1 with regs := { s1.regs with r11 := ⟨s1.regs.r11.toBitVec + 3#64⟩ } }) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl
  refine hQ s' { p with st := st', exprs := p.exprs.push q.img.top }
    (exPush ⟨newImg2 q.img (exAt q.ids f).toNat (exAt q.ids a).toNat w', q.vi, q.ids, q.wi⟩ (BitVec.setWidth 32 (s1.regs.r11.toBitVec + 3#64))) (hT.rsp.trans e3) (hT.r14.trans e8)
    (fun hu => ?_) (fun hu => ?_)
  · exact lp_on hC2 hM hF.id hF.next hF.win (by show s1.regs.rbx.toBitVec = _; rw [e2]; exact hF.rbx) hn rfl (by show s1.regs.r10.toBitVec = _; rw [e5]; exact hF.r10)
      (by show LiveN nd _ s1.regs.r13.toBitVec g; rw [e7]; exact hF.due) h4 hF.low.1 hF.low.2 hcn hT' hu
  · exact lp_wrap hC2 hM hF.id hF.next hF.win (by show s1.regs.rbx.toBitVec = _; rw [e2]; exact hF.rbx) hn rfl (by show s1.regs.r10.toBitVec = _; rw [e5]; exact hF.r10)
      (by show LiveN nd _ s1.regs.r13.toBitVec g; rw [e7]; exact hF.due) h4 hF.low.1 hF.low.2 hcn hT' hu

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
