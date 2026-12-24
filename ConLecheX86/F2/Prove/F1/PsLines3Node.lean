import ConLecheX86.F2.Prove.F1.PsLines2AppOld
import ConLecheX86.F2.Prove.F1.PsLines2AppIe
import ConLecheX86.F2.Prove.F1.PsLines3Cuts
import ConLecheX86.F2.Prove.F1.PsLines3Code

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
open ConLecheX86.F2.Prove.F1.Masks (Covers NamesOf)
open ConLecheX86.F2.Prove.Store.MkApp (NotApp NotBehind Before u64At_key_iff notApp_of_ne64 zext_toNat slot_ne_of_beq hit_facts hdr3_fold hdrApp5 hdrApp5_ok hdrApp5_fvr room_sub1 sw32_ofNat n_mk put_base put_lg put_count put_limit put_slots)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

section
variable (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
  (ra : Int64) (t : MachineData) (nd j : Nat) (p : PState) (q : PImg V (withTab W)) (T : MachineState → Prop)

/-- Line `j` is whole and its node still to be made, with room for it. -/
structure LnF (kw : List UInt8) (g : Rd) (a f : Nat) (s : MachineData) : Prop where
  core : LoopCore LG room dc x t j p q g s
  due : LiveN nd p.exprs.size s.regs.r13.toBitVec g
  r10 : s.regs.r10.toBitVec = g.off.signExtend 64
  lt : j < x.ls.length
  step : ∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.app f a)
  next : j + 1 < x.ls.length
  win : Win (bytesU x.L) (off x.ls (j + 1)) kw
  a_lt : a < p.exprs.size
  f_lt : f < p.exprs.size
  rsi : s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64
  rdi : s.regs.rdi.toBitVec = (exAt q.ids f).setWidth 64
  rbx : s.regs.rbx.toBitVec = lpAt x (j + 1) 0
  arena : q.img.top + 3 ≤ q.img.limit
  slot : q.img.tapp.count < q.img.tapp.limit
  id : p.exprs.size < q.ids.cap
  low : 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 20 < 2 ^ 63
  cnt : CntOK x.ls (j + 1) (q.img.top + 3) q.img.limit (q.img.tapp.limit - q.img.tapp.count - 1) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (lpCnt g p.exprs.size - 2#64)
  /-- the word at the next number's place covers both children -/
  cov : LpCov p q (lpM p q) a ∧ LpCov p q (lpM p q) f

/-- A run from the label `l` where the node of line `j` stands as the arena's last, its handle in `r11`; the top's word is stale. -/
def NMadeH (l : String) : Prop := ∀ (g : Rd) (t0 : Nat) (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W)) (s : MachineData),
  LoopCore (fun _ => LG p') room dc x t j p q g s → MadeOK room x t.regs.r14.toBitVec j p q e h p' q' → Covers q.ids.tab (lpM p q) (NamesOf p'.st h) →
  p.exprs.size < q.ids.cap →
  j + 1 < x.ls.length → Win (bytesU x.L) (off x.ls (j + 1)) kApp0 → s.regs.rbx.toBitVec = lpAt x (j + 1) 0 → s.regs.r11.toBitVec.toNat = h → h + 3 = q'.img.top →
  s.regs.r10.toBitVec = g.off.signExtend 64 → LiveN nd p.exprs.size s.regs.r13.toBitVec g → 0 ≤ g.cnt.toInt → g.cnt.toInt + 20 < 2 ^ 63 →
  CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (lpCnt g p.exprs.size - 2#64) →
  Satisfies (LoopMem dc x R ra t (qSt q' q.ids.ne t0) g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! l) s T

end

/-- From a whole line to what the making of its node needs. -/
theorem LpLine.lnF {kw : List UInt8} {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {nd j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {a f : Nat} {s : MachineData}
    (h : LpLine kw LG room dc x t nd j p q g a f s) : LnF LG room dc x t nd j p q kw g a f s := by
  obtain ⟨hj, h12, h64⟩ := h.len
  have hLA : LinesAt x.ls x.L := h.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL : (ConLecheX86.Prove.F1.Lines.enc x.ls).length < 2 ^ 64 := by have := hLA.2.2.1; have := hLA.2.2.2; omega
  have hsz := h.core.2.2.2.2.2.2.2.2.2.1.1.ex.size
  have e := lpCnt_toInt (N := p.exprs.size) h.low.1 h.low.2
  have hc : 2 ≤ (lpCnt g p.exprs.size).toInt := by rw [e]; have := h.low.1; omega
  have c2 := h.cnt.arena (by omega)
  have c3 := h.cnt.slots (by omega)
  have c4 := h.cnt.ids (by omega)
  exact { core := h.core, due := h.due, r10 := h.r10, lt := hj, step := h.step, next := h.next.1, win := h.next.2, a_lt := h.a_lt, f_lt := h.f_lt
          rsi := h.rsi, rdi := h.rdi, rbx := h.rbx, arena := by omega, slot := by omega, id := by omega, low := h.low
          cnt := CntOK.sub 2 h.cnt hL hj (by omega) (fun _ => ⟨by omega, rfl, by omega, by omega, by omega⟩), cov := h.cov }

section
variable {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp}
  {ra : Int64} {t : MachineData} {nd j : Nat} {p : PState} {q : PImg V (withTab W)} {kw : List UInt8} {g : Rd} {a f : Nat} {s : MachineData}

theorem LnF.same (h : LnF LG room dc x t nd j p q kw g a f s) {s' : MachineData} (hrsp : s'.regs.rsp = s.regs.rsp := by rfl)
    (h14 : s'.regs.r14 = s.regs.r14 := by rfl) (h15 : s'.regs.r15 = s.regs.r15 := by rfl) (hdf : s'.df = s.df := by rfl)
    (hk : Kept s s' := by exact ⟨rfl, rfl, rfl, rfl⟩) (hbp : s'.regs.rbp = s.regs.rbp := by rfl) (hbx : s'.regs.rbx = s.regs.rbx := by rfl)
    (h13 : s'.regs.r13 = s.regs.r13 := by rfl) (h10 : s'.regs.r10 = s.regs.r10 := by rfl) (hsi : s'.regs.rsi = s.regs.rsi := by rfl)
    (hdi : s'.regs.rdi = s.regs.rdi := by rfl) : LnF LG room dc x t nd j p q kw g a f s' :=
  ⟨h.core.same hrsp h14 h15 hdf hk hbp, by rw [h13]; exact h.due, by rw [h10]; exact h.r10, h.lt, h.step, h.next, h.win, h.a_lt, h.f_lt,
    by rw [hsi]; exact h.rsi, by rw [hdi]; exact h.rdi, by rw [hbx]; exact h.rbx, h.arena, h.slot, h.id, h.low, h.cnt, h.cov⟩

theorem LnF.img (h : LnF LG room dc x t nd j p q kw g a f s) : ImgOK p q.img q.ids := h.core.2.2.2.2.2.2.2.2.2.1.1
theorem LnF.r14 (h : LnF LG room dc x t nd j p q kw g a f s) : s.regs.r14 = t.regs.r14 := h.core.2.2.1
theorem LnF.r15 (h : LnF LG room dc x t nd j p q kw g a f s) : s.regs.r15 = t.regs.r15 := h.core.2.2.2.1

theorem LnF.acc (h : LnF LG room dc x t nd j p q kw g a f s) : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by
  rw [h.r14, h.r15]; exact h.core.2.2.2.2.2.2.2.2.2.2.1.1

theorem LnF.fd (h : LnF LG room dc x t nd j p q kw g a f s) : (p.st.decodeE (exAt q.ids f).toNat).isSome := by
  rw [show (exAt q.ids f).toNat = p.exprs[f]'h.f_lt from h.img.ex.cell f h.f_lt]
  exact h.img.exDec _ (Array.getElem_mem h.f_lt)

theorem LnF.ad (h : LnF LG room dc x t nd j p q kw g a f s) : (p.st.decodeE (exAt q.ids a).toNat).isSome := by
  rw [show (exAt q.ids a).toNat = p.exprs[a]'h.a_lt from h.img.ex.cell a h.a_lt]
  exact h.img.exDec _ (Array.getElem_mem h.a_lt)

theorem LnF.di (h : LnF LG room dc x t nd j p q kw g a f s) : s.regs.rdi.toBitVec.toNat = (exAt q.ids f).toNat := by
  rw [h.rdi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (exAt q.ids f).isLt; omega)]

theorem LnF.si (h : LnF LG room dc x t nd j p q kw g a f s) : s.regs.rsi.toBitVec.toNat = (exAt q.ids a).toNat := by
  rw [h.rsi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (exAt q.ids a).isLt; omega)]

/-- **The node stands as the arena's last**: from the place where it was made to `ps_lines__x_nmade` (or `z_`). -/
theorem LnF.made {T : MachineState → Prop} (hV : TablesKeep2 V) (hLG : LGKeep LG) {lb : String} (hrun : NMadeH LG room dc x R ra t nd j p q T lb)
    (h : LnF LG room dc x t nd j p q kApp0 g a f s) {n : Handle} {st' : Store} {img' : StoreImg2}
    (hmk : p.st.mkApp2 (exAt q.ids f).toNat (exAt q.ids a).toNat = some (n, st')) (hok' : StoreImgOK2 st' img') (hgr : Grow2 q.img img')
    (htop : img'.top ≤ q.img.top + 3) (hnt : n + 3 = img'.top) (hlim : img'.limit = q.img.limit)
    (hroom : q.img.tapp.limit - q.img.tapp.count - 1 ≤ img'.tapp.limit - img'.tapp.count)
    {s' : MachineData} (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df)
    (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp) (hbx : s'.regs.rbx = s.regs.rbx) (h13 : s'.regs.r13 = s.regs.r13)
    (h10 : s'.regs.r10 = s.regs.r10) (h11 : s'.regs.r11.toBitVec.toNat = n) {t0 : Nat}
    (hm : Satisfies (LoopMem dc x R ra t (qSt (⟨img', q.vi, q.ids, q.wi⟩ : PImg V (withTab W)) q.ids.ne t0) g s'.regs.rsp.toBitVec) s'.dmem) :
    Runs (Kraken.Labels.label! lb) s' T := by
  have hio := h.img
  have hf := h.f_lt
  have ha := h.a_lt
  have hcap := hio.cap
  have hid := h.id
  have hco := h.core
  obtain ⟨-, -, -, -, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := hco
  have hcv : Covers q.ids.tab (lpM p q) (NamesOf st' n) := mcov_app (m := q.ids) hio.st.wf h.fd h.ad hmk h.cov.2 h.cov.1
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
      ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst.mono fun t v n k ht => hLG (POK.inv h10) hs (.refl _) t v n k ht, h20.lim, h20.bare⟩⟩
  refine hrun g t0 _ n _ ⟨img', q.vi, q.ids, q.wi⟩ s' (hcore.same hrsp h14 h15 hdf hk hbp) hM hcv hid h.next h.win (by rw [hbx]; exact h.rbx) h11 hnt
    (by rw [h10]; exact h.r10) (by rw [h13]; exact h.due) h.low.1 h.low.2 ?_ hm
  show CntOK x.ls (j + 1) img'.top img'.limit (img'.tapp.limit - img'.tapp.count) _ _ _
  rw [hlim]
  exact h.cnt.mono htop hroom

end

/-- What the making of the node gives, in the line's terms. -/
theorem LnF.stands {LG : LGT} (hLG : LGKeep LG) (hV : TablesKeep2 V) {room : Room} {dc : Nat}
    {x : LsArgs V (withTab W)} {t : MachineData} {nd j : Nat} {p : PState} {q : PImg V (withTab W)} {kw : List UInt8} {g : Rd} {a f : Nat} {s : MachineData}
    (h : LnF LG room dc x t nd j p q kw g a f s) {n : Handle} {st' : Store} {img' : StoreImg2}
    (hmk : p.st.mkApp2 (exAt q.ids f).toNat (exAt q.ids a).toNat = some (n, st')) (hok' : StoreImgOK2 st' img') (hgr : Grow2 q.img img') :
    LoopCore (fun _ => LG { p with st := st', exprs := p.exprs.push n }) room dc x t j p q g s ∧
      MadeOK room x t.regs.r14.toBitVec j p q (.app f a) n { p with st := st', exprs := p.exprs.push n } ⟨img', q.vi, q.ids, q.wi⟩ ∧
      Covers q.ids.tab (lpM p q) (NamesOf st' n) := by
  have hio := h.img
  have hf := h.f_lt
  have ha := h.a_lt
  have hcap := hio.cap
  have hid := h.id
  have hco := h.core
  obtain ⟨-, -, -, -, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := hco
  have hcv : Covers q.ids.tab (lpM p q) (NamesOf st' n) := mcov_app (m := q.ids) hio.st.wf h.fd h.ad hmk h.cov.2 h.cov.1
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
      ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst.mono fun t v n k ht => hLG (POK.inv h10) hs (.refl _) t v n k ht, h20.lim, h20.bare⟩⟩
  exact ⟨hcore, hM, hcv⟩

end ConLecheX86.F2.Prove.F1.PsLines2
