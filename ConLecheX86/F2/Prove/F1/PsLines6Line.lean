import ConLecheX86.F2.Prove.F1.PsLines6Cuts
import ConLecheX86.F2.Prove.F1.PsLines3Tail
import ConLecheX86.F2.Prove.F1.PsLines2AppIe
import ConLecheX86.F2.Prove.F1.PsLines6Node
import ConLecheX86.F2.Prove.F1.PaPi

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.Masks (Covers NamesOf)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The step on to the new node. -/
def c_add3 : Program := ⸨prog|
  addq $3, %r11⸩

/-- **The node of line `j` was made as the arena's last**, its handle in `r11`; the map does not have it yet. -/
structure LmMade (e : ExprRec) (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (n j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (p' : PState) (q' : PImg V (withTab W)) (s : MachineData) : Prop where
  core : LoopCore (fun _ => LG p') room dc x t j p q g s
  made : MadeOK room x t.regs.r14.toBitVec j p q e q.img.top p' q'
  /-- the word at the next number's place covers the node -/
  cov : Covers q.ids.tab (lpM p q) (NamesOf p'.st q.img.top)
  id : p.exprs.size < q.ids.cap
  rbx : s.regs.rbx.toBitVec = lpAt x (j + 1) 0
  r8 : s.regs.r8.toBitVec = q.ids.ex.base
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size
  r10 : s.regs.r10.toBitVec = g.off.signExtend 64
  r11 : s.regs.r11.toBitVec.toNat = q.img.top
  top : q.img.top + 3 = q'.img.top
  due : LiveN n p.exprs.size s.regs.r13.toBitVec g
  low : 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 20 < 2 ^ 63
  cnt : CntOK x.ls (j + 1) (q.img.top + 3) q.img.limit (q.img.tapp.limit - q.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (lpCnt g p.exprs.size - 2#64)
  lim : q'.img.limit = q.img.limit
  tapp : q'.img.tapp = q.img.tapp

section
variable {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {n j : Nat}
  {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}

/-- There is room for the line's node and its id. -/
theorem LmLine.rooms {e : ExprRec} {ty : Nat} (h : LmLine e LG room dc x t n j p q g ty s) : q.img.top + 3 ≤ q.img.limit ∧ p.exprs.size < q.ids.cap ∧
    CntOK x.ls (j + 1) (q.img.top + 3) q.img.limit (q.img.tapp.limit - q.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (lpCnt g p.exprs.size - 2#64) := by
  obtain ⟨hj, h12, h128⟩ := h.len
  have hLA : LinesAt x.ls x.L := h.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL : (ConLecheX86.Prove.F1.Lines.enc x.ls).length < 2 ^ 64 := by have := hLA.2.2.1; have := hLA.2.2.2; omega
  have hsz := h.core.2.2.2.2.2.2.2.2.2.1.1.ex.size
  have e := lpCnt_toInt (N := p.exprs.size) h.low.1 h.low.2
  have hc : 2 ≤ (lpCnt g p.exprs.size).toInt := by rw [e]; have := h.low.1; omega
  have c2 := h.cnt.arena (by omega)
  have c4 := h.cnt.ids (by omega)
  exact ⟨by omega, by omega, CntOK.sub 2 h.cnt hL hj (by omega) (fun _ => ⟨by omega, rfl, by omega, by omega, by omega⟩)⟩

set_option maxHeartbeats 4000000 in
/-- **A lambda line's node.** -/
theorem lmL_made {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (hLG : LGKeep LG) (hV : TablesKeep2 V)
    {nm ty : Nat} {bi : BinderInfoRec} {R : SepProp} {ra : Int64} {c0 t0 : Nat}
    (h : LmLine (.lam nm bi ty (p.exprs.size - 1)) LG room dc x t n j p q g ty s)
    (hQ : ∀ (s' : MachineData) (p' : PState) (q' : PImg V (withTab W)), s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 →
      LmMade (.lam nm bi ty (p.exprs.size - 1)) LG room dc x t n j p q g p' q' s' →
      wpS rest Q E s' (Satisfies (LoopMem dc x R ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec))) :
    wpS (c_lmL ++ (c_add3 ++ rest)) Q E s (Satisfies (LoopMem dc x R ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) := by
  obtain ⟨hroom, hid, hcn⟩ := h.rooms
  have hco := h.core
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := hco
  have hio := hok.1
  have hcap := hio.cap
  obtain ⟨hpos, h11⟩ := h.r11
  have hb : p.exprs.size - 1 < p.exprs.size := by omega
  have hty := h.ty_lt
  have et : (exAt q.ids ty).toNat = p.exprs[ty] := hio.ex.cell ty hty
  have eb : (exAt q.ids (p.exprs.size - 1)).toNat = p.exprs[p.exprs.size - 1] := hio.ex.cell _ hb
  have hfd := hio.exDec _ (Array.getElem_mem hty)
  have had := hio.exDec _ (Array.getElem_mem hb)
  have hdi : s.regs.rdi.toBitVec.toNat = p.exprs[ty] := by
    rw [h.rdi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (exAt q.ids ty).isLt; omega)]; exact et
  have hr11 : s.regs.r11.toBitVec.toNat = p.exprs[p.exprs.size - 1] := by
    rw [h11, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (exAt q.ids (p.exprs.size - 1)).isLt; omega)]; exact eb
  have htop := h.top
  rw [hr11] at htop
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
  rw [loopMem_store, ← h14, ← h15]
  generalize hFr : LoopFr dc x R ra t (qSt q c0 t0).vi (qSt q c0 t0).ids (qSt q c0 t0).wi g s.regs.rsp.toBitVec = Fr
  refine lmL_wpS (st := p.st) (img := q.img) (f := p.exprs[ty]) (a := p.exprs[p.exprs.size - 1]) (t0 := t0) (Fr := Fr) hio.st hfd had hdi hr11 htop hroom hsa ?_
  intro st' w' s2 hmk hok' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hfd
  obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 had
  obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLam2_spec hio.st.wf hef hea hmk
  have hcv : Covers q.ids.tab (lpM p q) (NamesOf st' q.img.top) := mcov_lam hio.st.wf hfd had hmk (by rw [← et]; exact h.cov.1) (by rw [← eb]; exact h.cov.2)
  have hentry : p.exprs.size < q.ids.cap → exprEntryF2 p p.exprs.size (.lam nm bi ty (p.exprs.size - 1)) =
      .ok { p with st := st', exprs := p.exprs.push q.img.top } := fun hc => ConLecheX86.F2.Prove.F1.Apply.exprEntryF2_lam (n := nm) (bi := bi) rfl (by omega) hty hb hmk
  have hgr : Grow2 q.img (newImgBin2 .lam q.img p.exprs[ty] p.exprs[p.exprs.size - 1] w') := Grow2.newBin _ _ _ _ _
  have hM : MadeOK room x t.regs.r14.toBitVec j p q (.lam nm bi ty (p.exprs.size - 1)) q.img.top { p with st := st', exprs := p.exprs.push q.img.top }
      ⟨newImgBin2 .lam q.img p.exprs[ty] p.exprs[p.exprs.size - 1] w', q.vi, q.ids, q.wi⟩ :=
    { lt := h.len.1, step := h.step, entry := hentry, exprs := rfl, names := rfl, levels := rfl, img := hok'
      vok := hV.lam hmk hio.st hok' hgr hok.2.1, vacc := hacc.2.1, dec := by rw [hdec]; rfl, ids := rfl, wi := rfl, grow := hgr }
  have hs : lineStep room p (x.ls[j]'h.len.1) = .ok { p with st := st', exprs := p.exprs.push q.img.top } := (h.step h.len.1).trans (hentry hid)
  have hC : LoopCore (fun _ => LG { p with st := st', exprs := p.exprs.push q.img.top }) room dc x t j p q g s := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h.core
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst.mono fun t v n k ht => hLG (POK.inv h10) hs (.refl _) t v n k ht, h20.lim, h20.bare⟩⟩
  have hkp : Kept s s2 := by
    have h : Kept s { s2 with zmms := s.zmms } := ⟨rfl, rfl, rfl, rfl⟩
    rw [← e13] at h; exact h
  have e3r : (s2.regs.r11.toBitVec + 3#64).toNat = q.img.top := by
    rw [e7, BitVec.toNat_add, hr11, BitVec.toNat_ofNat]
    have := hio.st.limit; have := hio.st.wf2.cap_le
    omega
  unfold c_add3
  simp only [List.cons_append, List.nil_append]
  xstep 1
  refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x R ra t
    (qSt (⟨newImgBin2 .lam q.img p.exprs[ty] p.exprs[p.exprs.size - 1] w', q.vi, q.ids, q.wi⟩ : PImg V (withTab W)) c0 t0) g s.regs.rsp.toBitVec)) ?_
    (hQ _ { p with st := st', exprs := p.exprs.push q.img.top } ⟨newImgBin2 .lam q.img p.exprs[ty] p.exprs[p.exprs.size - 1] w', q.vi, q.ids, q.wi⟩ (by show s2.regs.rsp = _; exact e2) (by show s2.regs.r14 = _; exact e10) ?_)
  · intro m hm
    rw [loopMem_store, ← h14, ← h15]
    subst hFr
    exact hm
  have g1 : s2.regs.rbx.toBitVec = lpAt x (j + 1) 0 := by rw [e1]; exact h.rbx
  have g2 : s2.regs.r8.toBitVec = q.ids.ex.base := by rw [e4]; exact h.r8
  have g3 : s2.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size := by rw [e5]; exact h.r9
  have g4 : s2.regs.r10.toBitVec = g.off.signExtend 64 := by rw [e6]; exact h.r10
  have g5 : LiveN n p.exprs.size s2.regs.r13.toBitVec g := by rw [e9]; exact h.due
  exact ⟨hC.same e2 e10 e11 e12 hkp e3, hM, hcv, hid, g1, g2, g3, g4, e3r, rfl, g5, h.low, hcn, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **An arrow line's node.** -/
theorem lmP_made {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (hLG : LGKeep LG) (hV : TablesKeep2 V)
    {nm ty : Nat} {bi : BinderInfoRec} {R : SepProp} {ra : Int64} {c0 t0 : Nat}
    (h : LmLine (.forallE nm bi ty (p.exprs.size - 1)) LG room dc x t n j p q g ty s)
    (hQ : ∀ (s' : MachineData) (p' : PState) (q' : PImg V (withTab W)), s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 →
      LmMade (.forallE nm bi ty (p.exprs.size - 1)) LG room dc x t n j p q g p' q' s' →
      wpS rest Q E s' (Satisfies (LoopMem dc x R ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec))) :
    wpS (c_lmP ++ (c_add3 ++ rest)) Q E s (Satisfies (LoopMem dc x R ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) := by
  obtain ⟨hroom, hid, hcn⟩ := h.rooms
  have hco := h.core
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := hco
  have hio := hok.1
  have hcap := hio.cap
  obtain ⟨hpos, h11⟩ := h.r11
  have hb : p.exprs.size - 1 < p.exprs.size := by omega
  have hty := h.ty_lt
  have et : (exAt q.ids ty).toNat = p.exprs[ty] := hio.ex.cell ty hty
  have eb : (exAt q.ids (p.exprs.size - 1)).toNat = p.exprs[p.exprs.size - 1] := hio.ex.cell _ hb
  have hfd := hio.exDec _ (Array.getElem_mem hty)
  have had := hio.exDec _ (Array.getElem_mem hb)
  have hdi : s.regs.rdi.toBitVec.toNat = p.exprs[ty] := by
    rw [h.rdi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (exAt q.ids ty).isLt; omega)]; exact et
  have hr11 : s.regs.r11.toBitVec.toNat = p.exprs[p.exprs.size - 1] := by
    rw [h11, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (exAt q.ids (p.exprs.size - 1)).isLt; omega)]; exact eb
  have htop := h.top
  rw [hr11] at htop
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
  rw [loopMem_store, ← h14, ← h15]
  generalize hFr : LoopFr dc x R ra t (qSt q c0 t0).vi (qSt q c0 t0).ids (qSt q c0 t0).wi g s.regs.rsp.toBitVec = Fr
  refine lmP_wpS (st := p.st) (img := q.img) (f := p.exprs[ty]) (a := p.exprs[p.exprs.size - 1]) (t0 := t0) (Fr := Fr) hio.st hfd had hdi hr11 htop hroom hsa ?_
  intro st' w' s2 hmk hok' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hfd
  obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 had
  obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkForallE2_spec hio.st.wf hef hea hmk
  have hcv : Covers q.ids.tab (lpM p q) (NamesOf st' q.img.top) := mcov_pi hio.st.wf hfd had hmk (by rw [← et]; exact h.cov.1) (by rw [← eb]; exact h.cov.2)
  have hentry : p.exprs.size < q.ids.cap → exprEntryF2 p p.exprs.size (.forallE nm bi ty (p.exprs.size - 1)) =
      .ok { p with st := st', exprs := p.exprs.push q.img.top } := fun hc => ConLecheX86.F2.Prove.F1.PaPi.exprEntry_forallE (n := nm) (bi := bi) rfl (by omega) hty hb hmk
  have hgr : Grow2 q.img (newImgBin2 .pi q.img p.exprs[ty] p.exprs[p.exprs.size - 1] w') := Grow2.newBin _ _ _ _ _
  have hM : MadeOK room x t.regs.r14.toBitVec j p q (.forallE nm bi ty (p.exprs.size - 1)) q.img.top { p with st := st', exprs := p.exprs.push q.img.top }
      ⟨newImgBin2 .pi q.img p.exprs[ty] p.exprs[p.exprs.size - 1] w', q.vi, q.ids, q.wi⟩ :=
    { lt := h.len.1, step := h.step, entry := hentry, exprs := rfl, names := rfl, levels := rfl, img := hok'
      vok := hV.pi hmk hio.st hok' hgr hok.2.1, vacc := hacc.2.1, dec := by rw [hdec]; rfl, ids := rfl, wi := rfl, grow := hgr }
  have hs : lineStep room p (x.ls[j]'h.len.1) = .ok { p with st := st', exprs := p.exprs.push q.img.top } := (h.step h.len.1).trans (hentry hid)
  have hC : LoopCore (fun _ => LG { p with st := st', exprs := p.exprs.push q.img.top }) room dc x t j p q g s := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h.core
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst.mono fun t v n k ht => hLG (POK.inv h10) hs (.refl _) t v n k ht, h20.lim, h20.bare⟩⟩
  have hkp : Kept s s2 := by
    have h : Kept s { s2 with zmms := s.zmms } := ⟨rfl, rfl, rfl, rfl⟩
    rw [← e13] at h; exact h
  have e3r : (s2.regs.r11.toBitVec + 3#64).toNat = q.img.top := by
    rw [e7, BitVec.toNat_add, hr11, BitVec.toNat_ofNat]
    have := hio.st.limit; have := hio.st.wf2.cap_le
    omega
  unfold c_add3
  simp only [List.cons_append, List.nil_append]
  xstep 1
  refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x R ra t
    (qSt (⟨newImgBin2 .pi q.img p.exprs[ty] p.exprs[p.exprs.size - 1] w', q.vi, q.ids, q.wi⟩ : PImg V (withTab W)) c0 t0) g s.regs.rsp.toBitVec)) ?_
    (hQ _ { p with st := st', exprs := p.exprs.push q.img.top } ⟨newImgBin2 .pi q.img p.exprs[ty] p.exprs[p.exprs.size - 1] w', q.vi, q.ids, q.wi⟩ (by show s2.regs.rsp = _; exact e2) (by show s2.regs.r14 = _; exact e10) ?_)
  · intro m hm
    rw [loopMem_store, ← h14, ← h15]
    subst hFr
    exact hm
  have g1 : s2.regs.rbx.toBitVec = lpAt x (j + 1) 0 := by rw [e1]; exact h.rbx
  have g2 : s2.regs.r8.toBitVec = q.ids.ex.base := by rw [e4]; exact h.r8
  have g3 : s2.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size := by rw [e5]; exact h.r9
  have g4 : s2.regs.r10.toBitVec = g.off.signExtend 64 := by rw [e6]; exact h.r10
  have g5 : LiveN n p.exprs.size s2.regs.r13.toBitVec g := by rw [e9]; exact h.due
  exact ⟨hC.same e2 e10 e11 e12 hkp e3, hM, hcv, hid, g1, g2, g3, g4, e3r, rfl, g5, h.low, hcn, rfl, rfl⟩

/-- **The tail**: the next line, which begins with `kw`. -/
theorem lmTail {e : ExprRec} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {R : SepProp} {ra : Int64} {c0 t0 : Nat} {w : BitVec 32} {v : BitVec 64}
    {p' : PState} {q' : PImg V (withTab W)} {kw : List UInt8} (h : LmMade e LG room dc x t n j p q g p' q' s) (h4 : 4 ≤ n)
    (hnx : j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kw) (hW : RdOK (s.regs.r14.toBitVec + 2425096#64) 8)
    (hQ : ∀ (s' : MachineData) (q2 : PImg V (withTab W)), s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 →
      (s'.regs.r13.toBitVec.ult 4179340454199820288#64 = true → LpStW kw LG room dc x t n (j + 1) p' q2 g s') →
      (s'.regs.r13.toBitVec.ult 4179340454199820288#64 = false → LpWrapW kw LG room dc x t n (j + 1) p' q2 g s') →
      wpS rest Q E s' (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q2 c0 t0) g s.regs.rsp.toBitVec))) :
    wpS (c_ltail ++ rest) Q E s (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec)) := by
  obtain ⟨-, -, h14, -, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := id h.core
  have hio := hok.1
  have hcn : CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (lpCnt g p.exprs.size - 2#64) := by
    have hl := h.cnt
    rw [h.top] at hl
    rw [h.lim, h.tapp]; exact hl
  refine ltail_wpS (nd := n) (N := p.exprs.size) (q := q) (q' := q') (c0 := c0) (t0 := t0) h14 h.r8 h.r9 h.made.ids hio.ex.size.symm h.id hio.cap hio.ex.len
    (acc_ex hacc) hW fun s' hT => ?_
  exact hQ s' _ hT.rsp hT.r14
    (fun hu => lp_on h.core h.made h.cov h.id hnx.1 hnx.2 h.rbx h.r11 h.top h.r10 h.due h4 h.low.1 h.low.2 hcn hT hu)
    (fun hu => lp_wrap h.core h.made h.cov h.id hnx.1 hnx.2 h.rbx h.r11 h.top h.r10 h.due h4 h.low.1 h.low.2 hcn hT hu)

/-- What stands behind the node of line `j` before line `j + 1` of any kind, when the ids do not go on in a loop. -/
theorem LmMade.cntq {e : ExprRec} {p' : PState} {q' : PImg V (withTab W)} (h : LmMade e LG room dc x t n j p q g p' q' s) :
    CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) g.cnt := by
  have hl := h.cnt
  rw [h.top] at hl
  rw [h.lim, h.tapp]
  have e := lpCnt_toInt (N := p.exprs.size) h.low.1 h.low.2
  have h1 := h.low.1
  have h2 := h.low.2
  have e2 : (lpCnt g p.exprs.size - 2#64).toInt = (lpCnt g p.exprs.size).toInt - 2 := by
    have := toInt_sub (c := lpCnt g p.exprs.size) (n := 2) (by omega) (by omega)
    exact this
  exact CntOK.less hl h1 (by rw [e2, e]; omega)

/-- The five instructions behind the node when a line of another kind follows: the handle in the map, count's and top's word written. -/
def c_lstep : Program := ⸨prog|
  movl %r11d, (%r8,%r9,4)
  addq $1, %r9
  movq %r9, 1064(%r14)
  leaq 3(%r11), %rax
  movq %rax, 72(%r14)⸩

set_option maxHeartbeats 4000000 in
/-- **The way out by `ps_lines__step`.** -/
theorem lmStep {e : ExprRec} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {R : SepProp} {ra : Int64} {c0 t0 : Nat}
    {p' : PState} {q' : PImg V (withTab W)} (h : LmMade e LG room dc x t n j p q g p' q' s) (h3 : 3 ≤ n) (h9 : n ≤ 9)
    (hQ : ∀ (s' : MachineData) (q2 : PImg V (withTab W)), s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 →
      StepRegs LG room dc x t (j + 1) p' q2 g s' → LoopCnt x (j + 1) q2 g →
      wpS rest Q E s' (Satisfies (LoopMem dc x R ra t q2 g s.regs.rsp.toBitVec))) :
    wpS (c_lstep ++ rest) Q E s (Satisfies (LoopMem dc x R ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec)) := by
  have hC := h.core
  have hM := h.made
  obtain ⟨-, -, h14, h15, -, -, hbp, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := id hC
  have hio := hok.1
  have hsz := hio.ex.size
  have hlen := hio.ex.len
  have hcap := hio.cap
  have hid := h.id
  have hC' : LoopCore (fun _ T t v n k => p.exprs.size < q.ids.cap → LG p' T t v n k) room dc x t j p q g s := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := hC
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst.mono fun _ _ _ _ hg _ => hg, h20.lim, h20.bare⟩⟩
  have h32 := (ConLecheX86.Prove.Store.kid_facts2 hM.img hM.dec).2.2
  have h11 := h.r11
  have hv : (BitVec.setWidth 32 s.regs.r11.toBitVec).toNat = q.img.top := by
    rw [BitVec.toNat_setWidth, h11, Nat.mod_eq_of_lt h32]
  have hsz' : p'.exprs.size = p.exprs.size + 1 := by rw [hM.exprs, Array.size_push]
  have hN9 : s.regs.r9.toBitVec.toNat = p.exprs.size := by rw [h.r9, BitVec.toNat_ofNat]; omega
  have hix : (s.regs.r8.toBitVec + s.regs.r9.toBitVec * 4#64 - s.regs.r8.toBitVec).toNat = 4 * p.exprs.size := by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, hN9, BitVec.toNat_ofNat]; omega
  have hEx := acc_ex hacc
  have h8 := h.r8
  rw [← h8] at hEx
  have k1 : WrOK (s.regs.r8.toBitVec + s.regs.r9.toBitVec * 4#64) 4 := hEx.within (by rw [hix]; omega)
  have hS := hacc.1.state
  rw [← h14] at hS
  have i4 : (s.regs.r9.toBitVec * 4#64).toNat / 4 = p.exprs.size := by
    rw [BitVec.toNat_mul, hN9, BitVec.toNat_ofNat]; omega
  have i1 : s.regs.r9.toBitVec + 1#64 = BitVec.ofNat 64 (p.exprs.size + 1) := by rw [h.r9, BitVec.ofNat_add]
  have etop : s.regs.r11.toBitVec + 3#64 = BitVec.ofNat 64 q'.img.top := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h11, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← h.top]
  have hids := hM.ids
  have hget : exAt (exPush q' (BitVec.setWidth 32 s.regs.r11.toBitVec) (lpM p q)).ids (p'.exprs.size - 1) = BitVec.setWidth 32 s.regs.r11.toBitVec := by
    show (q'.ids.ex.cells.set q'.ids.ne _).getD _ 0#32 = _
    rw [hM.ids, hsz', Nat.add_sub_cancel, ← hsz, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  have hr11 : s.regs.r11.toBitVec = (exAt (exPush q' (BitVec.setWidth 32 s.regs.r11.toBitVec) (lpM p q)).ids (p'.exprs.size - 1)).setWidth 64 := by
    rw [hget]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hv, h11]; omega
  have hcnt := h.cntq
  clear hEx
  unfold c_lstep
  simp only [List.cons_append, List.nil_append]
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2, hids]
  rw [← h14, ← h15, ← h8]
  xstep 5
  refine X86WP.wpS_conseq ?_ (hQ _ (exPush q' (BitVec.setWidth 32 s.regs.r11.toBitVec) (lpM p q)) ?_ ?_ ?_ ?_)
  · intro m hm
    rw [i4, i1, etop] at hm
    have hne : q'.ids.ne = p.exprs.size := by rw [hids]; exact hsz
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, hids]
    rw [← h14, ← h15, ← h8, hsz, ConLecheX86.F2.Prove.F1.Masks.set_getD_self]
    xsep hm
  · rfl
  · rfl
  · refine ⟨MadeOK.core hC' hM (by omega) hv h.cov g.fn g.ie g.off g.cnt g.macc rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hbp, h.rbx, ⟨by omega, hr11⟩, ?_⟩
    rw [hsz', Nat.add_sub_cancel]
    obtain ⟨d1, d2, a1, a2, a3, a4, a5, a6, a7⟩ := h.due
    exact .live n d1 d2 h3 h9 a1 a2 a3 a6 a7
  · show CntOK _ _ q'.img.top q'.img.limit _ (q'.ids.ne + 1) (min q'.ids.cap q'.ids.xl) _
    rw [hM.ids]; exact hcnt

end

end ConLecheX86.F2.Prove.F1.PsLines2
