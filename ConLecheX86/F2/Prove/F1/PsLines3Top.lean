import ConLecheX86.F2.Prove.F1.PsLines3NMade

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- What the making of the node gives, in the line's terms. -/
theorem LnF.stands {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} (hLG : LGKeep LG) (hV : TablesKeep2 V) {room : Room} {dc : Nat}
    {x : LsArgs V (withTab W)} {t : MachineData} {nd j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {a f : Nat} {s : MachineData}
    (h : LnF LG room dc x t nd j p q g a f s) {n : Handle} {st' : Store} {img' : StoreImg2}
    (hmk : p.st.mkApp2 (exAt q.ids f).toNat (exAt q.ids a).toNat = some (n, st')) (hok' : StoreImgOK2 st' img') (hgr : Grow2 q.img img') :
    LoopCore (fun _ => LG { p with st := st', exprs := p.exprs.push n }) room dc x t j p q g s ∧
      MadeOK room x t.regs.r14.toBitVec j p q (.app f a) n { p with st := st', exprs := p.exprs.push n } ⟨img', q.vi, q.ids, q.wi⟩ := by
  have hio := h.img
  have hf := h.f_lt
  have ha := h.a_lt
  have hcap := hio.cap
  have hid := h.id
  have hco := h.core
  obtain ⟨-, -, -, -, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := hco
  rw [show (exAt q.ids f).toNat = p.exprs[f] from hio.ex.cell f hf, show (exAt q.ids a).toNat = p.exprs[a] from hio.ex.cell a ha] at hmk
  obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 (hio.exDec _ (Array.getElem_mem hf))
  obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 (hio.exDec _ (Array.getElem_mem ha))
  obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hio.st.wf hef hea hmk
  have hentry : p.exprs.size < q.ids.cap → exprEntryF2 p p.exprs.size (.app f a) = .ok { p with st := st', exprs := p.exprs.push n } := fun hc =>
    ConLecheX86.F2.Prove.F1.Apply.exprEntryF2_app rfl (by omega) hf ha hmk
  have hM : MadeOK room x t.regs.r14.toBitVec j p q (.app f a) n { p with st := st', exprs := p.exprs.push n } ⟨img', q.vi, q.ids, q.wi⟩ :=
    { lt := h.lt, step := h.step, entry := hentry, exprs := rfl, names := rfl, levels := rfl, img := hok'
      vok := hV.app hmk hio.st hok' hgr hok.2.1, vacc := hacc.2.1, dec := by rw [hdec]; rfl, ids := rfl, wi := rfl, grow := hgr }
  have hs : lineStep room p (x.ls[j]'h.lt) = .ok { p with st := st', exprs := p.exprs.push n } := (h.step h.lt).trans (hentry hid)
  have hcore : LoopCore (fun _ => LG { p with st := st', exprs := p.exprs.push n }) room dc x t j p q g s := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h.core
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst.mono fun t v n ht => hLG (POK.inv h10) hs t v n ht, h20.lim, h20.bare⟩⟩
  exact ⟨hcore, hM⟩

set_option maxHeartbeats 4000000 in
theorem lnode_wpS {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop}
    (hLG : LGKeep LG) (hV : TablesKeep2 V) {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t s : MachineData}
    {nd j c0 : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {a f : Nat} {w : BitVec 32} {v : BitVec 64}
    (hF : LnF LG room dc x t nd j p q g a f s) (h4 : 4 ≤ nd) (h8 : s.regs.r8.toBitVec = q.ids.ex.base)
    (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size) (hax : s.regs.rax.toBitVec.toNat = q.img.top)
    (htop : max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 = q.img.top) (hW : X86WP.RdOK (s.regs.r14.toBitVec + 2425096#64) 8)
    (hQ : ∀ (s' : MachineData) (p' : PState) (q' : PImg V (withTab W)), s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 →
      (s'.regs.r13.toBitVec.ult 4179340454199820288#64 = true → LpSt LG room dc x t nd (j + 1) p' q' g s') →
      (s'.regs.r13.toBitVec.ult 4179340454199820288#64 = false → LpStep LG room dc x t (j + 1) p' q' g s' ∧ LiveN nd (p'.exprs.size - 1) s'.regs.r12.toBitVec g ∧
        s'.regs.r13.toBitVec = s'.regs.r12.toBitVec + cOne ∧ byteAt s'.regs.r12.toBitVec 7 = 57 ∧ 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 10 < 2 ^ 63 ∧ LoopCnt x (j + 1) q' g) →
      wpS rest Q E s' (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q' c0) g s.regs.rsp.toBitVec))) :
    wpS (c_top ++ (c_ltail ++ rest)) Q E s (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q c0) g s.regs.rsp.toBitVec)) := by
  have h14 := hF.r14
  have h15 := hF.r15
  have hio := hF.img
  have hacc := hF.core.2.2.2.2.2.2.2.2.2.2.1
  rw [loopMem_store, ← h14, ← h15]
  generalize hFr : LoopFr dc x (LpWords s.regs.r14.toBitVec w v ∗ R) ra t (qNe q c0).vi (qNe q c0).ids (qNe q c0).wi g s.regs.rsp.toBitVec = Fr
  refine top_wpS' (st := p.st) (img := q.img) (f := (exAt q.ids f).toNat) (a := (exAt q.ids a).toNat) (Fr := Fr) hio.st hF.fd hF.ad hF.di hF.si hax htop hF.arena hF.acc ?_
  intro st' w' s2 hmk hok' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  obtain ⟨hC, hM⟩ := hF.stands hLG hV hmk hok' (Grow2.new _ _ _ _)
  have hkp : Kept s s2 := by
    have h : Kept s { s2 with zmms := s.zmms } := ⟨rfl, rfl, rfl, rfl⟩
    rw [← e11] at h; exact h
  have hC2 := hC.same e3 e8 e9 e10 hkp e4
  have hsz := hio.ex.size
  have hr0 : s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [e3]
  have hcn : CntOK x.ls (j + 1) (q.img.top + 3) q.img.limit (q.img.tapp.limit - q.img.tapp.count) (q.ids.ne + 1) q.ids.cap (lpCnt g p.exprs.size - 1#64) :=
    CntOK.mono hF.cnt (Nat.le_refl _) (Nat.sub_le _ _)
  refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t
    (qNe (⟨newImg2 q.img (exAt q.ids f).toNat (exAt q.ids a).toNat w', q.vi, q.ids, q.wi⟩ : PImg V (withTab W)) c0) g s2.regs.rsp.toBitVec)) ?_
    (ltail_wpS (nd := nd) (N := p.exprs.size) (q := q) (q' := ⟨newImg2 q.img (exAt q.ids f).toNat (exAt q.ids a).toNat w', q.vi, q.ids, q.wi⟩) (c0 := c0)
      (e8.trans h14) (by rw [e12]; exact h8) (by rw [e13]; exact h9) rfl hsz.symm hF.id hio.cap hio.ex.len hacc.2.2.1.2.2 (by rw [e8]; exact hW) ?_)
  · intro m hm
    rw [hr0, loopMem_store, ← h14, ← h15]
    subst hFr
    exact hm
  intro s' hT
  rw [hr0]
  refine hQ s' { p with st := st', exprs := p.exprs.push q.img.top }
    (exPush ⟨newImg2 q.img (exAt q.ids f).toNat (exAt q.ids a).toNat w', q.vi, q.ids, q.wi⟩ (BitVec.setWidth 32 s2.regs.rax.toBitVec)) (hT.rsp.trans e3) (hT.r14.trans e8) (fun hu => ?_) (fun hu => ?_)
  · exact lp_on hC2 hM hF.id hF.next hF.win (by rw [e2]; exact hF.rbx) (by rw [e1]; exact hax) (by rw [e5]; exact hF.r10) (by rw [e7]; exact hF.due) h4
      hF.low.1 hF.low.2 hcn hT hu
  · obtain ⟨b0, b1, b2, b3, b4⟩ := lp_wrap hC2 hM hF.id hF.next hF.win (by rw [e2]; exact hF.rbx) (by rw [e1]; exact hax) (by rw [e5]; exact hF.r10)
      (by rw [e7]; exact hF.due) h4 hcn hT hu
    exact ⟨b0, b1, b2, b3, hF.low.1, hF.low.2, b4⟩

end ConLecheX86.F2.Prove.F1.PsLines2
