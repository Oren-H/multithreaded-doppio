import ConLecheX86.F2.Prove.F1.PsLines3Line
import ConLecheX86.F2.Prove.F1.PsLines3Any
import ConLecheX86.F2.Prove.F1.PsLines3Ie
import ConLecheX86.F2.Prove.F1.PsLines3MoreCode
import ConLecheX86.F2.Prove.F1.PsLines3Exit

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

open ConLecheX86.Prove.F1.PsLines (off_succ off_lt in_bytes win_cmp win_head win_join lineInv_in win_prefix win_ovl_ie win_lend win_app'
  bytesU_take_length nlf_bytesU nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1
open ConLecheX86.F2.Prove.Store.MkApp (hdr3_fold hdrApp5_ok hdrApp5_fvr hdrApp5)

variable {V : Tables2} {W : RestView} [XHost]

def c_mkR : Program := ⸨prog|
  movl %r11d, 16(%r15,%r11,4)
  movl %esi, 20(%r15,%r11,4)
  movl 0(%r15,%r11,4), %edi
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
  movl %eax, 12(%r15,%r11,4)⸩

set_option maxHeartbeats 4000000 in
theorem mkR_wpS {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {st : Store} {img : StoreImg2} {f a t0 : Nat} {Fr : SepProp}
    (hok : StoreImgOK2 st img) (hfd : (st.decodeE f).isSome) (had : (st.decodeE a).isSome) (hdi : s.regs.r11.toBitVec.toNat = f)
    (hsi : s.regs.rsi.toBitVec.toNat = a) (h11 : s.regs.r11.toBitVec.toNat + 3 = img.top) (htop : max f a + 3 = img.top)
    (hroom : img.top + 3 ≤ img.limit)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img)
    (hQ : ∀ (st' : Store) (w : BitVec 32) (s' : MachineData), st.mkApp2 f a = some (img.top, st') → StoreImgOK2 st' (newImg2 img f a w) →
      s'.regs.rbx = s.regs.rbx → s'.regs.rsp = s.regs.rsp → s'.regs.rbp = s.regs.rbp → s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 →
      s'.regs.r10 = s.regs.r10 → s'.regs.r11 = s.regs.r11 → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 →
      s'.regs.r15 = s.regs.r15 → s'.df = s.df → s'.zmms = s.zmms →
      wpS rest Q E s' (Satisfies (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec { newImg2 img f a w with top := t0 } ∗ Fr))) :
    wpS (c_mkR ++ rest) Q E s (Satisfies (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec { img with top := t0 } ∗ Fr)) := by
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hws : img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hlimw : img.limit = img.us.length := hok.limit.trans hok.arena.len.symm
  have hpow : img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hl := hok.tapp.limit_lt
  have htop3 : img.top + 3 ≤ img.us.length := by lia
  have hTa : ∀ o, 12 ≤ o → o + 4 ≤ 24 → WrOK (s.regs.r15.toBitVec + s.regs.r11.toBitVec * 4#64 + BitVec.ofNat 64 o) 4 := fun o h1 h2 => by
    rw [unit_adr (g := s.regs.r11.toBitVec.toNat) rfl]; exact hwP.2.at (by have := hok.floor; lia) (by lia) hws
  have hT12 := hTa 12 (by decide) (by decide)
  have hT16 := hTa 16 (by decide) (by decide)
  have hT20 := hTa 20 (by decide) (by decide)
  clear hTa
  have hroom' : st.top + 3 ≤ st.cap := by rw [← hok.top, ← hok.arena.len]; exact htop3
  obtain ⟨st', hmk, hok'⟩ := hok.new_app hfd had htop hroom' (hdrApp5_ok hok.arena hfd had) (hdrApp5_fvr _ _ _)
  unfold c_mkR
  simp only [List.cons_append, List.nil_append]
  simp only [StoreCells2, HotCellsApp2]
  obtain ⟨T, hT⟩ : ∃ T, s.regs.r11.toBitVec.toNat = T := ⟨_, rfl⟩
  have hT3 : img.top = T + 3 := by lia
  have hg : ∀ (y : Nat) (u v : BitVec 32), y < img.top → ((img.us.set (T + 4) u).set (T + 5) v).getD y 0#32 = img.us.getD y 0#32 := by
    intro y u v hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia), List.getElem?_set_ne (by lia), ← List.getD_eq_getElem?_getD]
  obtain rfl : T = f := hT.symm.trans hdi
  xstep 5
  rw [hT, hsi]
  simp only [hg _ _ _ (show T < img.top by lia), hg _ _ _ (show a < img.top by lia)]
  have hfw32 : BitVec.setWidth 32 s.regs.r11.toBitVec = BitVec.ofNat 32 T := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hdi, BitVec.toNat_ofNat]
  have haw32 : BitVec.setWidth 32 s.regs.rsi.toBitVec = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hsi, BitVec.toNat_ofNat]
  rw [hfw32, haw32]
  xstep 13
  refine X86WP.wpS_conseq ?_ (hQ st' (hdrApp5 (img.us.getD T 0) (img.us.getD a 0)) _ (by rw [hmk, hok.top]) hok' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  intro m hm
  rw [hT] at hm
  rw [hdr3_fold] at hm
  have hus : ((img.us.set (T + 4) (BitVec.ofNat 32 T)).set (T + 5) (BitVec.ofNat 32 a)).set (T + 3) (hdrApp5 (img.us.getD T 0#32) (img.us.getD a 0#32)) =
      ((img.us.set img.top (hdrApp5 (img.us.getD T 0#32) (img.us.getD a 0#32))).set (img.top + 1) (BitVec.ofNat 32 T)).set (img.top + 2) (BitVec.ofNat 32 a) := by
    rw [hT3, List.set_comm _ _ (by lia : T + 5 ≠ T + 3), List.set_comm _ _ (by lia : T + 4 ≠ T + 3)]
  rw [hus] at hm
  simp only [StoreCells2, HotCellsApp2, newImg2]
  xsep hm

set_option maxHeartbeats 4000000 in
theorem lnodeR_wpS {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {LG : LGT}
    (hLG : LGKeep LG) (hV : TablesKeep2 V) {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t s : MachineData}
    {nd j c0 t0 : Nat} {p : PState} {q : PImg V (withTab W)} {kw : List UInt8} {g : Rd} {a f : Nat} {w : BitVec 32} {v : BitVec 64}
    (hF : LnF LG room dc x t nd j p q kw g a f { s with regs := { s.regs with rdi := s.regs.r11 } }) (h4 : 4 ≤ nd) (h8 : s.regs.r8.toBitVec = q.ids.ex.base)
    (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size) (h11 : s.regs.r11.toBitVec.toNat + 3 = q.img.top)
    (htop : max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 = q.img.top) (hW : X86WP.RdOK (s.regs.r14.toBitVec + 2425096#64) 8)
    (hQ : ∀ (s' : MachineData) (p' : PState) (q' : PImg V (withTab W)), s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 →
      (s'.regs.r13.toBitVec.ult 4179340454199820288#64 = true → LpStW kw LG room dc x t nd (j + 1) p' q' g s') →
      (s'.regs.r13.toBitVec.ult 4179340454199820288#64 = false → LpWrapW kw LG room dc x t nd (j + 1) p' q' g s') →
      wpS rest Q E s' (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec))) :
    wpS (c_mkR ++ (c_lnext ++ rest)) Q E s (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)) := by
  have h14 : s.regs.r14 = t.regs.r14 := hF.r14
  have h15 : s.regs.r15 = t.regs.r15 := hF.r15
  have hio := hF.img
  have hacc := hF.core.2.2.2.2.2.2.2.2.2.2.1
  rw [loopMem_store, ← h14, ← h15]
  generalize hFr : LoopFr dc x (LpWords s.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0).vi (qSt q c0 t0).ids (qSt q c0 t0).wi g s.regs.rsp.toBitVec = Fr
  refine mkR_wpS (st := p.st) (img := q.img) (f := (exAt q.ids f).toNat) (a := (exAt q.ids a).toNat) (t0 := t0) (Fr := Fr) hio.st hF.fd hF.ad hF.di hF.si h11 htop hF.arena hF.acc ?_
  intro st' w' s1 hmk hok' e2 e3 e4 e12 e13 e5 e1 e6 e7 e8 e9 e10 e11
  obtain ⟨hC, hM, hcv⟩ := hF.stands hLG hV hmk hok' (Grow2.new _ _ _ _)
  have hkp : Kept s s1 := by
    have h : Kept s { s1 with zmms := s.zmms } := ⟨rfl, rfl, rfl, rfl⟩
    rw [← e11] at h; exact h
  have hC1 := hC.same e3 e8 e9 e10 hkp e4
  have hsz := hio.ex.size
  have hr0 : s1.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [e3]
  have hcn : CntOK x.ls (j + 1) (q.img.top + 3) q.img.limit (q.img.tapp.limit - q.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (lpCnt g p.exprs.size - 2#64) :=
    CntOK.mono hF.cnt (Nat.le_refl _) (Nat.sub_le _ _)
  have hlt : q.img.top < 2 ^ 64 := by
    have h1 := hio.st.limit
    have h2 := hio.st.wf2.cap_le
    have h3 := hF.arena
    lia
  unfold c_lnext
  simp only [List.cons_append]
  xstep 1
  have hn : (s1.regs.r11.toBitVec + 3#64).toNat = q.img.top := by
    rw [e1, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t
    (qSt (⟨newImg2 q.img (exAt q.ids f).toNat (exAt q.ids a).toNat w', q.vi, q.ids, q.wi⟩ : PImg V (withTab W)) c0 t0) g s1.regs.rsp.toBitVec)) ?_
    (ltail_wpS (nd := nd) (N := p.exprs.size) (q := q) (q' := ⟨newImg2 q.img (exAt q.ids f).toNat (exAt q.ids a).toNat w', q.vi, q.ids, q.wi⟩) (c0 := c0) (t0 := t0)
      (e8.trans h14) (by show s1.regs.r8.toBitVec = _; rw [e12]; exact h8) (by show s1.regs.r9.toBitVec = _; rw [e13]; exact h9) rfl hsz.symm hF.id hio.cap hio.ex.len
      (acc_ex hacc) (by show X86WP.RdOK (s1.regs.r14.toBitVec + 2425096#64) 8; rw [e8]; exact hW) ?_)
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
    (exPush ⟨newImg2 q.img (exAt q.ids f).toNat (exAt q.ids a).toNat w', q.vi, q.ids, q.wi⟩ (BitVec.setWidth 32 (s1.regs.r11.toBitVec + 3#64)) (lpM p q)) (hT.rsp.trans e3) (hT.r14.trans e8)
    (fun hu => ?_) (fun hu => ?_)
  · exact lp_on hC2 hM hcv hF.id hF.next hF.win (by show s1.regs.rbx.toBitVec = _; rw [e2]; exact hF.rbx) hn rfl (by show s1.regs.r10.toBitVec = _; rw [e5]; exact hF.r10)
      (by show LiveN nd _ s1.regs.r13.toBitVec g; rw [e7]; exact hF.due) h4 hF.low.1 hF.low.2 hcn hT' hu
  · exact lp_wrap hC2 hM hcv hF.id hF.next hF.win (by show s1.regs.rbx.toBitVec = _; rw [e2]; exact hF.rbx) hn rfl (by show s1.regs.r10.toBitVec = _; rw [e5]; exact hF.r10)
      (by show LiveN nd _ s1.regs.r13.toBitVec g; rw [e7]; exact hF.due) h4 hF.low.1 hF.low.2 hcn hT' hu

set_option maxHeartbeats 4000000 in
theorem x_prev [LinesMore] (LG : LGT) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
    (P : List UInt8) (a : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.prev j p q g c0 t0 P a) := by
  obtain ⟨k, hk⟩ := LinesMore.here
  xenter hk
  obtain ⟨h0, ⟨hFn, hwP, hav, hsi, hdx⟩, hrc⟩ := hpre
  obtain ⟨f, hf⟩ : ∃ f, f = p.exprs.size - 1 := ⟨_, rfl⟩
  have hfv : f < p.exprs.size := by rw [hf]; exact Nat.sub_lt h0.r11.1 (by decide)
  have hdi : s.regs.r11.toBitVec = (exAt q.ids f).setWidth 64 := by rw [hf]; exact h0.r11.2
  rw [← hf] at hFn
  have hone : (a = p.exprs.size - 1 ∧ LpRcx p q f s) ∨ (f = p.exprs.size - 1 ∧ LpRcx p q a s) := Or.inr ⟨hf, hrc⟩
  have hXm := acc_xm h0.core.2.2.2.2.2.2.2.2.2.2.1
  have w0 := lp_exmok hXm h0.r8 h0.xlen h0.r9 h0.bigx
  have m0 := lp_exmp (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    h0.r8 h0.xlen h0.r9 h0.r11.1 (Nat.le_of_lt h0.bigx)
  have r0 := RdOK.of_wr (lp_exmokp hXm h0.r8 h0.xlen h0.r9 h0.r11.1 (Nat.le_of_lt h0.bigx))
  have m1 := lp_exm_wr (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    h0.r8 h0.xlen h0.r9 h0.bigx (BitVec.setWidth 32 s.regs.rcx.toBitVec ||| q.ids.exm.getD (p.exprs.size - 1) 0#32)
  xstep 3
  clear m0 r0 hXm
  have h1 := h0.cov_at (a := p.exprs.size - 1) (Nat.sub_lt h0.r11.1 (by decide))
  obtain ⟨hcv, hone⟩ : (LpCov p q (BitVec.setWidth 32 s.regs.rcx.toBitVec ||| q.ids.exm.getD (p.exprs.size - 1) 0#32) a ∧
      LpCov p q (BitVec.setWidth 32 s.regs.rcx.toBitVec ||| q.ids.exm.getD (p.exprs.size - 1) 0#32) f) ∧ (a = p.exprs.size - 1 ∨ f = p.exprs.size - 1) := by
    rcases hone with ⟨e, k0, h2, h3⟩ | ⟨e, k0, h2, h3⟩ <;> rw [h2, BitVec.setWidth_setWidth_of_le k0 (by decide)]
    · exact ⟨⟨by rw [e]; exact h1.right _, h3.left _⟩, Or.inl e⟩
    · exact ⟨⟨h3.left _, by rw [e]; exact h1.right _⟩, Or.inr e⟩
  generalize BitVec.setWidth 32 s.regs.rcx.toBitVec ||| q.ids.exm.getD (p.exprs.size - 1) 0#32 = m at hcv m1 ⊢
  clear w0 m1
  replace hcv : LpCov p (q.ahead p.exprs.size m) (lpM p (q.ahead p.exprs.size m)) a ∧ LpCov p (q.ahead p.exprs.size m) (lpM p (q.ahead p.exprs.size m)) f := by
    rw [lpM_ahead h0.xlen h0.bigx]; exact hcv
  replace h0 := h0.ahead m
  replace hsi : s.regs.rsi.toBitVec = (exAt (q.ahead p.exprs.size m).ids a).setWidth 64 := hsi
  replace hdi : s.regs.r11.toBitVec = (exAt (q.ahead p.exprs.size m).ids f).setWidth 64 := hdi
  obtain ⟨q1, hq1⟩ : ∃ q1, q1 = q.ahead p.exprs.size m := ⟨_, rfl⟩
  rw [show (qSt q c0 t0).ahead p.exprs.size m = qSt q1 c0 t0 by rw [hq1]; rfl]
  rw [← hq1] at h0 hcv hsi hdi
  clear hq1
  have hr32 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec) = (exAt q1.ids f).setWidth 64 := by
    rw [hdi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia
  obtain ⟨hsp, -, h14, h15, -, -, hbp, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, -⟩ := h0.core
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hln := hio.ex.len
  have hcap := hio.cap
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have hEx := acc_ex hacc
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have h10 := h0.r10n (by lia) (by lia)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hFn.nlf hwP) (show 64 ≤ 64 by lia)
  have rd := fun (a : Nat) (wd : Width) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + wd.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qSt q1 c0 t0) g s.regs.rsp.toBitVec) (off x.ls j + (P.length + a)) wd
      (by simp only [LoopMem]; xent) (by lia) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j (P.length + a)) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + (P.length + a)) (by lia) hLA.2.2.2 ha
  have hw := lp_reads (dc := dc) (x := x) (R := R) (ra := ra) (q := qSt q1 c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (n := n) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have hA0 := ie_adr0 hdx h10
  have hA1 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 21#64 = lpAt x j (P.length + (n - 1)) :=
    (ie_adr (c := 21) hdx h10 (by lia) (by lia)).trans (lpAt_eq (by lia))
  have hA2 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 29#64 = lpAt x j (P.length + (7 + n)) :=
    (ie_adr (c := 29) hdx h10 (by lia) (by lia)).trans (lpAt_eq (by lia))
  have hA3 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 37#64 = lpAt x j (P.length + (7 + n + 8)) :=
    (ie_adr (c := 37) hdx h10 (by lia) (by lia)).trans (lpAt_eq (by lia))
  have hA4 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x j (P.length + n + 9) :=
    (ie_adr (c := 31) hdx h10 (by lia) (by lia)).trans (lpAt_eq (by lia))
  have r0 := rd 0 .W64 _ hA0 (by simp only [Width.bytes]; lia)
  have k0 := rk 0 8 _ hA0 (by lia)
  rw [Nat.add_zero] at r0
  xstep 1
  clear r0 k0
  xstep 1
  ·
    xrun hk
    xcut (.out j p q1 g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hr32, hdx⟩, hcv⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc1
  have r1 := rd (n - 1) .W64 _ hA1 (by simp only [Width.bytes]; lia)
  have k1 := rk (n - 1) 8 _ hA1 (by lia)
  xstep 1
  clear r1 k1
  xstep 1
  ·
    xrun hk
    xcut (.out j p q1 g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hr32, hdx⟩, hcv⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc2
  have hie : g.ie = s.regs.rbp.toBitVec := hbp.symm
  obtain ⟨hw7, hN⟩ := h0.due_hit (o := off x.ls j + P.length) (by lia) (by lia) (by lia) (hc1.trans hbp) (by
    rw [show off x.ls j + P.length + (n - 1) = off x.ls j + (P.length + (n - 1)) by lia]; exact hc2)
  clear hc1 hc2
  have hDl : n ≤ (x.L.drop (off x.ls j + P.length + 7)).length := by rw [List.length_drop]; lia
  have r2 := rd (7 + n) .W64 _ hA2 (by simp only [Width.bytes]; lia)
  have k2 := rk (7 + n) 8 _ hA2 (by lia)
  xstep 1
  clear r2 k2
  have m1 := hw.app
  have w1 := lp_rd hLP 2425168 8 (by decide) (by decide)
  xstep 1
  clear m1 w1
  have hEnd : Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN n p.exprs.size) := by
    rw [← hN.bytes]; exact win_app' hw7 (win_lend hDl) rfl
  xstep 1
  ·
    xrun hk
    xcut (.fin j p q1 g c0 t0 P a f)
    · refine ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hr32, hdx⟩, hcv, hEnd, ?_⟩
      show ConLecheX86.F2.Prove.F1.PsLines2.win x.L (off x.ls j + (P.length + (7 + n))) = _
      rw [show off x.ls j + (P.length + (7 + n)) = off x.ls j + P.length + 7 + n by lia]
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc3
  have r3 := rd (7 + n + 8) .W64 _ hA3 (by simp only [Width.bytes]; lia)
  have k3 := rk (7 + n + 8) 8 _ hA3 (by lia)
  xstep 1
  clear r3 k3
  have m2 := hw.arg
  have w2 := lp_rd hLP 2425176 8 (by decide) (by decide)
  xstep 1
  clear m2 w2
  xstep 1
  · xrun hk
    xcut (.finold j p q1 g c0 t0 P a f)
    · exact ⟨h0.same, ⟨hFn, hwP, hav, hfv, hsi, hr32, hdx⟩, hcv, hEnd⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i hc4
  obtain ⟨hstep, hlen, hnext, hoff⟩ := h0.line (by lia) hFn hwP hav hfv (by lia) hw7 hN (by
    rw [show off x.ls j + P.length + 7 + n = off x.ls j + (P.length + (7 + n)) by lia]; exact hc3) (by
    rw [show off x.ls j + P.length + 7 + n + 8 = off x.ls j + (P.length + (7 + n + 8)) by lia]; exact hc4)
  have hbx : lpAt x j (P.length + n + 9) = lpAt x (j + 1) 0 := by
    show x.base + BitVec.ofNat 64 _ = x.base + BitVec.ofNat 64 _
    rw [hoff]; congr 2 <;> lia
  have h14' : t.regs.r14 = s.regs.r14 := h14.symm
  have w1 := lp_rdok (o := 2425096) (RdOK.of_wr hLP) rfl (by decide) (by decide)
  have w2 := lp_rdok (o := 2425104) (RdOK.of_wr hLP) rfl (by decide) (by decide)
  xstep 1
  have hL : LpLine kApp0 LG room dc x t n j p q1 g a f { s with regs := { s.regs with rax := ⟨win x.L (off x.ls j + (P.length + (7 + n + 8)))⟩, rbx := ⟨s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64⟩, rdi := s.regs.r11 } } :=
    ⟨h0.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hstep, hlen, hnext, hav, hfv, hcv, hsi, hdi, hA4.trans hbx, h0.r8, h0.r9, h0.r10, h0.r11, h0.top, h0.due, h0.low, h0.cnt⟩
  have hmax : max (exAt q1.ids f).toNat (exAt q1.ids a).toNat = s.regs.r11.toBitVec.toNat :=
    last_max hio.st (l := (exAt q1.ids (p.exprs.size - 1)).toNat) (id_dec hio hfv) (id_dec hio hav) (by
      show _ = s.regs.r11.toBitVec.toNat
      rw [h0.r11.2, BitVec.toNat_setWidth_of_le (by lia)]) h0.top (hone.imp (fun h => by rw [h]) (fun h => by rw [h]))
  change wpS (c_mkR ++ (c_lnext ++ (_ :: _ :: _ :: _ :: []))) _ _ _ _
  refine lnodeR_wpS (nd := n) hLG hV hL.lnF.same (by lia) h0.r8 h0.r9 h0.top (by rw [hmax]; exact h0.top) w1 ?_
  clear w1
  intro s' p' q' hrsp hr14 hon hwr
  replace hr14 : s'.regs.r14 = s.regs.r14 := hr14
  rw [← hr14] at w2
  have hrd : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec))
      (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
    rw [hr14, h14]
    exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
  have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec) m →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qSt q' c0 t0) g r) m := by
    intro r m e hm; subst e; exact hm
  have hjn := hnext.1
  xrun hk stops ["ps_lines__x_on", "ps_lines__x_wrap"]
  · rename_i hu
    have hon := hon hu
    xcut (.on (j + 1) p' q' g c0 t0)
    · exact hon.same
    · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
    · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 22 < (2 ^ 33 + 40) * (x.ls.length - j) + 16
      lia
  · rename_i hu
    obtain ⟨⟨a1, a2⟩, b1⟩ := hwr hu
    xcut (.wrap (j + 1) p' q' g c0 t0)
    · exact ⟨⟨a1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, a2⟩, b1⟩
    · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
    · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 24 < (2 ^ 33 + 40) * (x.ls.length - j) + 16
      lia

end ConLecheX86.F2.Prove.F1.PsLines2
