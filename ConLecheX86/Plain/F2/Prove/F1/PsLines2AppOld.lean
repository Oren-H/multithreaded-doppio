import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppH
import ConLecheX86.F2.Prove.F1.ApplySteps
import ConLecheX86.Plain.F2.Prove.F1.PsLines2Cnt
import ConLecheX86.F2.Prove.Store.MkApp2Tags
import ConLecheX86.F2.Prove.Store.MkApp2Behind

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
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
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
/-- The counter's fact holds for a lower top and more room. -/
theorem CntOK.mono {ls : List (List UInt8)} {k top limit room ne cap top' room' : Nat} {c : BitVec 64} (h : CntOK ls k top limit room ne cap c)
    (h1 : top' ≤ top) (h2 : room ≤ room') : CntOK ls k top' limit room' ne cap c :=
  ⟨h.low, h.bytes, fun h0 => by have := h.arena h0; omega, fun h0 => by have := h.slots h0; omega, h.ids⟩

/-- The maker's ghost for the application of the ids `f` and `a`: their handles as the map holds them. -/
abbrev runX (p : PState) (q : PImg V (withTab W)) (a f : Nat) : ConLecheX86.F2.Prove.Store.MkApp.Args := ⟨p.st, q.img, (exAt q.ids f).toNat, (exAt q.ids a).toNat⟩

section
variable {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp}
  {ra : Int64} {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {a f : Nat} {s : MachineData}

theorem RunF.same (h : RunF LG room dc x t j p q g a f s) {s' : MachineData} (hrsp : s'.regs.rsp = s.regs.rsp := by rfl)
    (h14 : s'.regs.r14 = s.regs.r14 := by rfl) (h15 : s'.regs.r15 = s.regs.r15 := by rfl) (hdf : s'.df = s.df := by rfl)
    (hk : Kept s s' := by exact ⟨rfl, rfl, rfl, rfl⟩) (hbp : s'.regs.rbp = s.regs.rbp := by rfl) (hbx : s'.regs.rbx = s.regs.rbx := by rfl)
    (h13 : s'.regs.r13 = s.regs.r13 := by rfl) (h10 : s'.regs.r10 = s.regs.r10 := by rfl) (hsi : s'.regs.rsi = s.regs.rsi := by rfl)
    (hdi : s'.regs.rdi = s.regs.rdi := by rfl) : RunF LG room dc x t j p q g a f s' :=
  ⟨h.core.same hrsp h14 h15 hdf hk hbp, by rw [h13]; exact h.mid, by rw [h13]; exact h.live, by rw [h10]; exact h.r10, h.lt, h.step, h.next, h.win, h.a_lt, h.f_lt,
    by rw [hsi]; exact h.rsi, by rw [hdi]; exact h.rdi, by rw [hbx]; exact h.rbx, h.arena, h.slot, h.id, h.cnt⟩

theorem RunF.img (h : RunF LG room dc x t j p q g a f s) : ImgOK p q.img q.ids := h.core.2.2.2.2.2.2.2.2.2.1.1
theorem RunF.r14 (h : RunF LG room dc x t j p q g a f s) : s.regs.r14 = t.regs.r14 := h.core.2.2.1
theorem RunF.r15 (h : RunF LG room dc x t j p q g a f s) : s.regs.r15 = t.regs.r15 := h.core.2.2.2.1

theorem RunF.acc (h : RunF LG room dc x t j p q g a f s) : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by
  rw [h.r14, h.r15]; exact h.core.2.2.2.2.2.2.2.2.2.2.1.1

theorem RunF.fd (h : RunF LG room dc x t j p q g a f s) : (p.st.decodeE (exAt q.ids f).toNat).isSome := by
  rw [show (exAt q.ids f).toNat = p.exprs[f]'h.f_lt from h.img.ex.cell f h.f_lt]
  exact h.img.exDec _ (Array.getElem_mem h.f_lt)

theorem RunF.ad (h : RunF LG room dc x t j p q g a f s) : (p.st.decodeE (exAt q.ids a).toNat).isSome := by
  rw [show (exAt q.ids a).toNat = p.exprs[a]'h.a_lt from h.img.ex.cell a h.a_lt]
  exact h.img.exDec _ (Array.getElem_mem h.a_lt)

theorem RunF.di (h : RunF LG room dc x t j p q g a f s) : s.regs.rdi.toBitVec.toNat = (exAt q.ids f).toNat := by
  rw [h.rdi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (exAt q.ids f).isLt; omega)]

theorem RunF.si (h : RunF LG room dc x t j p q g a f s) : s.regs.rsi.toBitVec.toNat = (exAt q.ids a).toNat := by
  rw [h.rsi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (exAt q.ids a).isLt; omega)]

/-- **The node stands**: from the look-up's result to `ps_plain__run_made`. -/
theorem RunF.made {T : MachineState → Prop} (hV : TablesKeep2 V) (hLG : LGKeep LG) (hrun : RunMadeH LG room dc x R ra t j p q T)
    (h : RunF LG room dc x t j p q g a f s) {n : Handle} {st' : Store} {img' : StoreImg2}
    (hmk : p.st.mkApp2 (exAt q.ids f).toNat (exAt q.ids a).toNat = some (n, st')) (hok' : StoreImgOK2 st' img') (hgr : Grow2 q.img img')
    (htop : img'.top ≤ q.img.top + 3) (hlim : img'.limit = q.img.limit)
    (hroom : q.img.tapp.limit - q.img.tapp.count - 1 ≤ img'.tapp.limit - img'.tapp.count)
    {s' : MachineData} (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df)
    (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp) (hbx : s'.regs.rbx = s.regs.rbx) (h13 : s'.regs.r13 = s.regs.r13)
    (h10 : s'.regs.r10 = s.regs.r10) (hax : s'.regs.rax.toBitVec.toNat = n)
    (hm : Satisfies (LoopMem dc x R ra t (⟨img', q.vi, q.ids, q.wi⟩ : PImg V (withTab W)) g s'.regs.rsp.toBitVec) s'.dmem) :
    Runs (Kraken.Labels.label! "ps_plain__run_made") s' T := by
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
  refine hrun g _ n _ ⟨img', q.vi, q.ids, q.wi⟩ s' (hcore.same hrsp h14 h15 hdf hk hbp) hM hid h.next h.win (by rw [hbx]; exact h.rbx) hax
    (by rw [h10]; exact h.r10) (by rw [h13]; exact h.mid) (by rw [h13]; exact h.live) ?_ hm
  show CntOK x.ls (j + 1) img'.top img'.limit (img'.tapp.limit - img'.tapp.count) _ _ _
  rw [hlim]
  exact h.cnt.mono htop hroom

end

inductive ORCut where
  | old | beh | tab
  | same (d : Nat) | far (d : Nat) | look (d : Nat) | miss (d : Nat)

omit [XHost] in
/-- A 32-bit register's value read back. -/
theorem low32_zext (v : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 v) = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := v.isLt
  omega

/-- What the probe's cuts keep: the key in `r9`, T_APP's base in `r8`, the slot in `rdx`, the `d`-th place of the key's path; the slots before it hold other nodes, and the
application does not stand behind the younger child. The walker's two registers are beside it (`Walk`). -/
def ProbeF (p : PState) (q : PImg V (withTab W)) (a f d : Nat) (s : MachineData) : Prop :=
  s.regs.r9.toBitVec = (runX p q a f).k ∧ s.regs.r8.toBitVec = q.img.tapp.base ∧ s.regs.rdx.toBitVec.toNat = (runX p q a f).slotAt d ∧ d < seqLen4 q.img.tapp ∧
    Before (runX p q a f) d ∧ NotBehind (runX p q a f)

/-- The cut table of the look-up. -/
def orcuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (a f : Nat) : Cuts ORCut where
  lab
    | .old => "ps_plain__run_old"
    | .beh => "ps_plain__run_beh"
    | .tab => "ps_plain__run_tab"
    | .same _ => "ps_plain__run_same"
    | .far _ => "ps_plain__run_far"
    | .look _ => "ps_plain__run_look"
    | .miss _ => "ps_plain__run_miss"
  pre
    | .old => fun s => RunF LG room dc x t j p q g a f s ∧ s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ∧
        max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ≠ q.img.top
    | .beh => fun s => RunF LG room dc x t j p q g a f s ∧ s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ∧
        max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ≠ q.img.top ∧ s.regs.r9.toBitVec = (runX p q a f).k ∧
        (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 + 1) 0#32 = BitVec.ofNat 32 (exAt q.ids f).toNat ∧
          q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 + 2) 0#32 = BitVec.ofNat 32 (exAt q.ids a).toNat)
    | .tab => fun s => RunF LG room dc x t j p q g a f s ∧ s.regs.r9.toBitVec = (runX p q a f).k ∧ NotBehind (runX p q a f)
    | .same d => fun s => RunF LG room dc x t j p q g a f s ∧ ProbeF p q a f d s ∧ Walk (runX p q a f) d s ∧
        s.regs.rax.toBitVec.toNat = q.img.tapp.slot ((runX p q a f).slotAt d) ∧ q.img.tapp.slot ((runX p q a f).slotAt d) ≠ 0
    | .far d => fun s => RunF LG room dc x t j p q g a f s ∧ ProbeF p q a f d s ∧ d + 1 < seqLen4 q.img.tapp ∧ Before (runX p q a f) (d + 1) ∧
        BitVec.setWidth 8 (left4 (d + 1)) &&& 3#8 = 0#8 ∧ s.regs.r11.toBitVec = runKey4 (runX p q a f).k d ∧ BitVec.setWidth 32 s.regs.rcx.toBitVec = left4 (d + 1)
    | .look d => fun s => RunF LG room dc x t j p q g a f s ∧ ProbeF p q a f d s ∧ Walk (runX p q a f) d s
    | .miss d => fun s => RunF LG room dc x t j p q g a f s ∧ ProbeF p q a f d s ∧ q.img.tapp.slot ((runX p q a f).slotAt d) = 0
  mem _ := fun s => Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)
  meas
    | .old => fun _ => 2 ^ 64 + 3
    | .beh => fun _ => 2 ^ 64 + 2
    | .tab => fun _ => 2 ^ 64 + 1
    | .same d => fun _ => 3 * (seqLen4 q.img.tapp - d) + 1
    | .far d => fun _ => 3 * (seqLen4 q.img.tapp - d)
    | .look d => fun _ => 3 * (seqLen4 q.img.tapp - d) + 2
    | .miss _ => fun _ => 0

section
variable {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG) (room : Room) (dc : Nat)
  (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W))
  (g : Rd) (a f : Nat) {T : MachineState → Prop} (hrun : RunMadeH LG room dc x R ra t j p q T)
include hk

set_option maxHeartbeats 4000000 in
theorem or_old : (orcuts LG room dc x R ra t j p q g a f).Region (fun st => Runs st.pc st.data T) .old := by
  xenter hk
  obtain ⟨hF, hax, hne⟩ := hpre
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hf32 := (exAt q.ids f).isLt
  have ha32 := (exAt q.ids a).isLt
  have hkey := key_regs hF.di hF.si hf32 ha32
  have hws : q.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hrd := Behind.behind_read hok hF.fd hF.ad hne
  have hb64 : s.regs.rax.toBitVec.toNat + 1 + 1 < q.img.us.length := by rw [hax]; omega
  have hb0 : s.regs.rax.toBitVec.toNat < q.img.us.length := by omega
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15]
  xstep 4
  generalize s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec = K at hkey ⊢
  xrun hk
  ·
    rename_i hz
    rw [hkey] at hz
    obtain ⟨h1, h2⟩ := (u64At_key_iff (a := (exAt q.ids a).toNat) hf32).1 hz
    rw [hax] at h1 h2
    xcut .beh
    · exact ⟨hF.same, hax, hne, hkey, h1, h2⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
  ·
    rename_i hz
    have hna := notApp_of_ne64 hkey hf32 hz
    rw [hax] at hna
    xcut .tab
    · exact ⟨hF.same, hkey, Behind.behind_miss hok hF.fd hF.ad (fun h => hna h.2.2)⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm

set_option maxHeartbeats 4000000 in
include hLG hV hrun in
theorem or_beh : (orcuts LG room dc x R ra t j p q g a f).Region (fun st => Runs st.pc st.data T) .beh := by
  xenter hk
  obtain ⟨hF, hax, hne, hr9, h1, h2⟩ := hpre
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hf32 := (exAt q.ids f).isLt
  have ha32 := (exAt q.ids a).isLt
  have hws : q.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hrd := Behind.behind_read hok hF.fd hF.ad hne
  have hiM : (s.regs.rax.toBitVec * 4#64 - 12#64).toNat / 4 = max (exAt q.ids f).toNat (exAt q.ids a).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, hax]; omega
  have hb0 : s.regs.rax.toBitVec.toNat < q.img.us.length := by omega
  have hb3 : 3 ≤ s.regs.rax.toBitVec.toNat := by omega
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15]
  xrun hk stops ["ps_plain__run_made"]
  ·
    rename_i hr
    rw [Behind.tag_range, hiM] at hr
    have hno : ¬ (5 ≤ (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat) 0#32).toNat % 256 ∧
        (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat) 0#32).toNat % 256 ≤ 7) := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hr
    xcut .tab
    · exact ⟨hF.same, hr9, Behind.behind_miss hok hF.fd hF.ad (fun h => hno h.1)⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
  ·
    rename_i hr
    rw [hax] at hr
    have hno : ¬ (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3) 0).toNat % 256 = 5 := fun h => by
      rw [beq_eq_false_iff_ne] at hr
      exact hr (Behind.tag_five.mpr h)
    xcut .tab
    · exact ⟨hF.same, hr9, Behind.behind_miss hok hF.fd hF.ad (fun h => hno h.2.1)⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
  ·
    rename_i hr hr5
    rw [Behind.tag_range, hiM] at hr
    rw [hax] at hr5
    have hr7 : 5 ≤ (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat) 0#32).toNat % 256 ∧
        (q.img.us.getD (max (exAt q.ids f).toNat (exAt q.ids a).toNat) 0#32).toNat % 256 ≤ 7 := by
      simpa only [Bool.not_eq_false', decide_eq_true_eq] using hr
    have hmk := Behind.behind_hit hok hF.fd hF.ad hne hr7 (Behind.tag_five.mp hr5) h1 h2
    refine exit_end fun m hm => hF.made hV hLG hrun hmk hok (Grow2.refl _) (Nat.le_add_right _ _) rfl (Nat.sub_le _ _) rfl rfl rfl rfl
      ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl hax ?_
    show Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) m
    simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm

set_option maxHeartbeats 4000000 in
theorem or_tab : (orcuts LG room dc x R ra t j p q g a f).Region (fun st => Runs st.pc st.data T) .tab := by
  xenter hk
  obtain ⟨hF, hr9, hnb⟩ := hpre
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hpow : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15]
  xstep 5
  have hdx : (BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * s.regs.r9.toBitVec) * (BitVec.ofNat 64 q.img.tapp.limit).unsigned) >>> 64)).toNat =
      (runX p q a f).slotAt 0 := by rw [hr9]; exact hok.tapp.first_step _
  obtain ⟨r, hr⟩ : ∃ r, BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * s.regs.r9.toBitVec) * (BitVec.ofNat 64 q.img.tapp.limit).unsigned) >>> 64) = r := ⟨_, rfl⟩
  rw [hr] at hdx ⊢
  clear hr
  have hwl : (runX p q a f).slotAt 0 < q.img.tapp.n := slotSeq_lt _ _ _
  have hlen : q.img.tapp.slots.length = q.img.tapp.n := hok.tapp.len
  have hidx : (r * 4#64).toNat / 4 = (runX p q a f).slotAt 0 := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  generalize hv : q.img.tapp.slots.getD ((r * 4#64).toNat / 4) 0#32 = v
  have hslot : q.img.tapp.slot ((runX p q a f).slotAt 0) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hidx]; rfl
  xstep 1
  rw [hv]
  xrun hk
  ·
    rename_i hz
    xcut (.miss 0)
    · exact ⟨hF.same, ⟨hr9, rfl, hdx, by unfold seqLen4; omega, fun e he => absurd he (Nat.not_lt_zero e), hnb⟩, by rw [hslot, hz]; rfl⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
  ·
    rename_i hnz
    xcut (.same 0)
    · exact ⟨hF.same, ⟨hr9, rfl, hdx, by unfold seqLen4; omega, fun e he => absurd he (Nat.not_lt_zero e), hnb⟩,
        ⟨hr9, left4_zero.symm⟩, hslot.symm,
        by rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
    · show 3 * (seqLen4 q.img.tapp - 0) + 1 < 2 ^ 64 + 1
      have := hok.tapp.seqLen_lt
      omega

set_option maxHeartbeats 4000000 in
include hLG hV hrun in
theorem or_same (d : Nat) : (orcuts LG room dc x R ra t j p q g a f).Region (fun st => Runs st.pc st.data T) (.same d) := by
  xenter hk
  obtain ⟨hF, ⟨hr9, hr8, hdx0, hd, hb, hnb⟩, ⟨h11, hcx⟩, hax, hnz⟩ := hpre
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hf32 := (exAt q.ids f).isLt
  have ha32 := (exAt q.ids a).isLt
  have hpow : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hws : q.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hrdf := MkApp.kid_facts2 hok hF.fd
  have hsl := MkApp.slot_facts2 hok (by omega)
  have hwT : WrOK s.regs.r8.toBitVec (4 * q.img.tapp.n) := by rw [hr8]; exact hwA
  have h3 : s.regs.rax.toBitVec.toNat + 3 ≤ q.img.us.length := by rw [hax]; exact hsl _ (slotSeq_lt _ _ _)
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15, ← hr8]
  xstep 3
  ·
    rename_i hu
    rw [hr9] at hu
    obtain ⟨h1, h2⟩ := (u64At_key_iff (a := (exAt q.ids a).toNat) hf32).1 hu
    rw [hax] at h1 h2
    have hmk := hit_facts (x := runX p q a f) hok (slotSeq_lt _ _ _) hrdf.1 hf32 ha32 h1 h2
    refine exit_end fun m hm => hF.made hV hLG hrun hmk hok (Grow2.refl _) (Nat.le_add_right _ _) rfl (Nat.sub_le _ _) rfl rfl rfl rfl
      ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl hax ?_
    show Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) m
    rw [hr8] at hm
    simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
  ·
    rename_i hne
    have hb1 : Before (runX p q a f) (d + 1) := by
      intro e he
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · exact hb e he
      · refine ⟨hnz, ?_⟩
        rw [← hax]
        exact notApp_of_ne64 hr9 hf32 hne
    have hd1 : d + 1 < seqLen4 q.img.tapp := hok.tapp.next_lt (fun e he => (hb1 e he).1)
    have h32 := hok.tapp.seqLen_lt
    have hc : BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32 = left4 (d + 1) := by rw [hcx]; exact left4_succ d
    xstep 1
    rw [hc]
    have F := fun (_ : Unit) => h11
    clear hc hcx h11
    xrun hk
    ·
      have h4 : BitVec.setWidth 8 (left4 (d + 1)) &&& 3#8 = 0#8 := by with_reducible assumption
      xcut (.far d)
      · exact ⟨hF.same, ⟨hr9, hr8, hdx0, hd, hb, hnb⟩, hd1, hb1, h4, F (), rfl⟩
      · rw [hr8] at hm
        simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
      · show 3 * (seqLen4 q.img.tapp - d) < 3 * (seqLen4 q.img.tapp - d) + 1
        omega
    ·
      have h4 : (BitVec.setWidth 8 (left4 (d + 1)) &&& 3#8 == 0#8) = false := by with_reducible assumption
      obtain ⟨hX, hY⟩ := step_on hok.tapp (k := (runX p q a f).k) hdx0 h4
      xcut (.look (d + 1))
      · exact ⟨hF.same, ⟨hr9, hr8, hX, hd1, hb1, hnb⟩, (F ()).trans hY, low32_zext _⟩
      · rw [hr8] at hm
        simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
      · show 3 * (seqLen4 q.img.tapp - (d + 1)) + 2 < 3 * (seqLen4 q.img.tapp - d) + 1
        omega

set_option maxHeartbeats 4000000 in
/-- Where a place ends: the key's next place, one of the places 1 to 3 or a further one, or behind the last one the ring. -/
theorem or_far (d : Nat) : (orcuts LG room dc x R ra t j p q g a f).Region (fun st => Runs st.pc st.data T) (.far d) := by
  xenter hk
  obtain ⟨hF, ⟨hr9, hr8, hdx0, hd, hb, hnb⟩, hd1, hb1, h4, h11, hcx⟩ := hpre
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have h32 := hok.tapp.seqLen_lt
  have h1n : d + 1 < 2 ^ 32 := by omega
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15]
  xstep 2
  rw [hcx]
  have F := fun (_ : Unit) => (⟨h11, hr9, hr8, hcx⟩ : _ ∧ _ ∧ _ ∧ _)
  clear hcx h11 hr9 hr8
  xstep 1
  ·
    have ha : (256#32).ult (left4 (d + 1)) = true := by with_reducible assumption
    xrun hk
    obtain ⟨h11, hr9, hr8, hcx⟩ := F ()
    obtain ⟨hX, hY⟩ := step_ring hok.tapp (k := (runX p q a f).k) hdx0 h1n h4 ha
    xcut (.look (d + 1))
    · exact ⟨hF.same, ⟨hr9, hr8, hX, hd1, hb1, hnb⟩, h11.trans hY, hcx⟩
    · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
    · show 3 * (seqLen4 q.img.tapp - (d + 1)) + 2 < 3 * (seqLen4 q.img.tapp - d)
      omega
  ·
    have ha : (256#32).ult (left4 (d + 1)) = false := by with_reducible assumption
    have hr := step_key (F ()).1 h1n h4 ha
    xstep 2
    obtain ⟨K, hK⟩ : ∃ K, s.regs.r11.toBitVec * 11400714819323198485#64 = K := ⟨_, rfl⟩
    rw [hK] at hr ⊢
    clear hK
    xstep 3
    ·
      have hb' : (left4 (d + 1)).ult 248#32 = true := by rw [← (F ()).2.2.2]; with_reducible assumption
      have hdx := step_far hok.tapp hr h1n h4 ha hb'
      have G := fun (_ : Unit) => hr
      clear hr
      xrun hk
      obtain ⟨-, hr9, hr8, hcx⟩ := F ()
      xcut (.look (d + 1))
      · exact ⟨hF.same, ⟨hr9, hr8, hdx, hd1, hb1, hnb⟩, G (), hcx⟩
      · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
      · show 3 * (seqLen4 q.img.tapp - (d + 1)) + 2 < 3 * (seqLen4 q.img.tapp - d)
        omega
    ·
      have hb' : (left4 (d + 1)).ult 248#32 = false := by rw [← (F ()).2.2.2]; with_reducible assumption
      have hdx := step_near hok.tapp hr h1n h4 ha hb'
      have G := fun (_ : Unit) => hr
      clear hr
      xrun hk
      obtain ⟨-, hr9, hr8, hcx⟩ := F ()
      xcut (.look (d + 1))
      · exact ⟨hF.same, ⟨hr9, hr8, hdx, hd1, hb1, hnb⟩, G (), hcx⟩
      · simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
      · show 3 * (seqLen4 q.img.tapp - (d + 1)) + 2 < 3 * (seqLen4 q.img.tapp - d)
        omega

set_option maxHeartbeats 4000000 in
/-- The look at the `d`-th place: a node there, or none. -/
theorem or_look (d : Nat) : (orcuts LG room dc x R ra t j p q g a f).Region (fun st => Runs st.pc st.data T) (.look d) := by
  xenter hk
  obtain ⟨hF, ⟨hr9, hr8, hdx, hd, hb, hnb⟩, hwk⟩ := hpre
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hpow : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hwT : WrOK s.regs.r8.toBitVec (4 * q.img.tapp.n) := by rw [hr8]; exact hwA
  have hwl : (runX p q a f).slotAt d < q.img.tapp.n := slotSeq_lt _ _ _
  have hlen : q.img.tapp.slots.length = q.img.tapp.n := hok.tapp.len
  have hidx : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = (runX p q a f).slotAt d := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15, ← hr8]
  obtain ⟨v, hv⟩ : ∃ v, q.img.tapp.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32 = v := ⟨_, rfl⟩
  have hslot : q.img.tapp.slot ((runX p q a f).slotAt d) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hidx]; rfl
  xstep 2
  rw [hv]
  xrun hk
  · rename_i hnz1
    xcut (.same d)
    · exact ⟨hF.same, ⟨hr9, hr8, hdx, hd, hb, hnb⟩, hwk, hslot.symm, by rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz1⟩
    · rw [hr8] at hm
      simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
    · show 3 * (seqLen4 q.img.tapp - d) + 1 < 3 * (seqLen4 q.img.tapp - d) + 2
      omega
  ·
    rename_i hz
    xcut (.miss d)
    · exact ⟨hF.same, ⟨hr9, hr8, hdx, hd, hb, hnb⟩, by rw [hslot, hz]; rfl⟩
    · rw [hr8] at hm
      simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]; rw [← h14, ← h15]; xsep hm
    · show 0 < 3 * (seqLen4 q.img.tapp - d) + 2
      omega

set_option maxHeartbeats 4000000 in
include hLG hV hrun in
theorem or_miss (d : Nat) : (orcuts LG room dc x R ra t j p q g a f).Region (fun st => Runs st.pc st.data T) (.miss d) := by
  xenter hk
  obtain ⟨hF, ⟨hr9, hr8, hdx, hd, hprev, hnb⟩, hz⟩ := hpre
  have h14 := hF.r14
  have h15 := hF.r15
  have hok := hF.img.st
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hF.acc
  have hlim := hF.slot
  have harena := hF.arena
  obtain ⟨hf2, hfw, hf32⟩ := MkApp.kid_facts2 hok hF.fd
  obtain ⟨ha2, haw, ha32⟩ := MkApp.kid_facts2 hok hF.ad
  have hdi := hF.di
  have hsi := hF.si
  have hwT : WrOK s.regs.r8.toBitVec (4 * q.img.tapp.n) := by rw [hr8]; exact hwA
  have hwl : (runX p q a f).slotAt d < q.img.tapp.n := slotSeq_lt _ _ _
  have hlen : q.img.tapp.slots.length = q.img.tapp.n := hok.tapp.len
  have hws : q.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hpow : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hidx : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = (runX p q a f).slotAt d := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  have hl := hok.tapp.limit_lt
  have hlimw : q.img.limit = q.img.us.length := hok.limit.trans hok.arena.len.symm
  have htop3 : q.img.top + 3 ≤ q.img.us.length := by omega
  have htop2 : 2 ≤ q.img.top := by have h2 := hok.wf2.top_two; have ht := hok.top; omega
  have htopN : (BitVec.ofNat 64 q.img.top).toNat = q.img.top := by
    rw [BitVec.toNat_ofNat]; omega
  have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 q.img.top * 4#64) (4 * (q.img.us.length - q.img.top)) := hwP.2.unit htopN hok.floor (by omega) hws
  have hTW4 : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 q.img.top * 4#64 + 4#64) 8 := WrOK.sub hTW 4 8 (by omega)
  have hTW0 : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 q.img.top * 4#64) 4 := wr_less hTW (by omega)
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2]
  rw [← h14, ← h15, ← hr8]
  xrun hk stops ["ps_plain__run_made"]
  have hmiss := ConLecheX86.Prove.Store.HotOKs.miss_app2 hok.wf hok.arena hok.tapp hf32 ha32 hnb hz (fun e he => (hprev e he).2)
  have hroom' : p.st.top + 3 ≤ p.st.cap := by
    rw [← hok.top, ← hok.arena.len]; exact htop3
  obtain ⟨st', hmk, hok'⟩ := hok.miss_app hF.fd hF.ad hmiss hroom' hz (fun e he => (hprev e he).1) hlim
    (hdrApp5_ok hok.arena hF.fd hF.ad) (hdrApp5_fvr _ _ _)
  refine exit_end fun m hm => hF.made hV hLG hrun hmk hok' (Grow2.miss _ _ _ _ _) (Nat.le_refl _) rfl
    (by show _ ≤ q.img.tapp.limit - (q.img.tapp.count + 1); omega) rfl rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl (by show (BitVec.ofNat 64 q.img.top).toNat = _; rw [htopN, hok.top]) ?_
  show Satisfies (LoopMem dc x R ra t (⟨_, q.vi, q.ids, q.wi⟩ : PImg V (withTab W)) g s.regs.rsp.toBitVec) m
  rw [hr9, pack_loU, pack_hiU hf32, hdi, hsi, htopN, hdr3_fold, hidx, sw32_ofNat (by omega),
    ofNat_add_ofNat, hr8, room_sub1 hlim (by omega)] at hm
  simp only [LoopMem, PCells, toW, StoreCells2, HotCellsApp2, missImg2, HotImg.put_n, put_base, put_count,
    put_limit, put_near, put_slots]
  rw [← h14, ← h15]
  xsep hm

omit g a f in
include hLG hV hrun in
theorem old_runs : OldH LG room dc x R ra t j p q T := by
  intro g a f s hF hax hne hm
  have hR : ∀ i, (orcuts LG room dc x R ra t j p q g a f).Region (fun st => Runs st.pc st.data T) i := fun
    | .old => or_old hk LG room dc x R ra t j p q g a f
    | .beh => or_beh hk LG hLG room dc hV x R ra t j p q g a f hrun
    | .tab => or_tab hk LG room dc x R ra t j p q g a f
    | .same d => or_same hk LG hLG room dc hV x R ra t j p q g a f hrun d
    | .far d => or_far hk LG room dc x R ra t j p q g a f d
    | .look d => or_look hk LG room dc x R ra t j p q g a f d
    | .miss d => or_miss hk LG hLG room dc hV x R ra t j p q g a f hrun d
  exact runs_trans ((orcuts LG room dc x R ra t j p q g a f).runs_label hR .old rfl ⟨hF, hax, fun h => hne (hax.trans h)⟩ hm) fun _ h => h

end

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
