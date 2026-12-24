import ConLecheX86.F2.Prove.Walk.WmLvC
import ConLecheX86.Hand.Prove.F5c.ILPXTop2Npok
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (StackCells StackFit WalkCells u32Of)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK)
open ConLecheX86.Hand.Lx
open ConLecheX86.Hand.Lx.IlpXOwn (ilpXOwn ilpXQ)

namespace ConLecheX86.F2.Prove.Walk.WmLv

def Args.off {V : Tables2} (x : Args V) : Nat := ConLecheX86.Prove.Store.fld (x.e.ews.getD (x.o + 1) 0#64) 32 32

/-- What `inst_lparams_x` is given. -/
def Args.toX {V : Tables2} (x : Args V) : LXArgs V :=
  ⟨⟨x.st, x.img, x.vi, ⟨x.e.eb, x.e.ews, .ext (2 * x.off + 1), .arena (x.usn + 4), x.c.cv.lps, x.us⟩, x.c.cv.lps.length, x.ws, x.wbase, x.gen, x.lim, x.lo⟩,
    x.lxb, x.lxws, BitVec.ofNat 64 x.e.n, x.usn, x.nmOf⟩

/-- A 32-bit number loaded into a register. -/
theorem zx_ofNat {n : Nat} (hn : n < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- The words of a name node lie in the arena. -/
theorem name_len {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {n : Nat} {w : NodeN} (h : st.node? n = some (.n w)) :
    n + 5 < img.us.length := by
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some h
  have hsp := (hok.wf2.span n ent hent).2
  have h6 : 6 ≤ ent.node.units := by rw [hnode]; cases w <;> simp [Node.units, Node.small, Node.words]
  have h1 := hok.wf2.top_le
  have h2 := hok.arena.len
  simp only [Handle] at hsp ⊢
  lia

/-- The name's link, as the text loads it. -/
theorem link_word {us : List (BitVec 32)} {n o : Nat} (h : ConLecheX86.F2.Prove.Env.nw us n = o) : us.getD (n + 4) 0#32 = BitVec.ofNat 32 o := by
  have h0 := ConLecheX86.Prove.Store.WordsU.u64At_lo us (n + 4)
  rw [← h0, ← h]
  apply BitVec.eq_of_toNat_eq
  simp only [ConLecheX86.F2.Prove.Env.nw, ConLecheX86.Prove.Store.fld, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.pow_zero,
    Nat.div_one, Nat.mod_mod]

variable [XHost]

theorem exitS_tail {α : Type} {c : Contract α} {d : Nat} {e : Int64} (hc : c.Meets d e) {x : α} {R : SepProp} {ra : Int64} {s : MachineData}
    {P : SepProp} {T : MachineState → Prop} (hd : d ≤ 2 ^ 64)
    (hmem : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre x s.noMem ∗ R))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hargs : c.args x s.noMem) (hacc : c.acc x s.noMem) (hstk : StackOK d s)
    (hout : ∀ m st, P.Satisfies m → c.Outcome d x R ra { s with dmem := m } st → T st) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) e s P.Satisfies := by
  intro m hm
  have hcall : Kraken.X64.SysV.Call d (SepProp.Satisfies (c.pre x s.noMem ∗ R)) ra { s with dmem := m } := by
    refine ⟨hal, hdf, ?_⟩
    have h1 := SepProp.Satisfies.mono hmem hm
    have h2 := sat_split_retCell h1
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region hd h) h2
  exact Contract.Meets.use hc hcall hargs hacc hstk fun st hst => Eventually.done _ (hout m st hm hst)

omit [XHost] in
theorem post_open {α : Type} {O F Q : SepProp} {P : α → SepProp} (h : ∀ a, (O ∗ P a) ∗ F ⊢ Q) : (O ∗ (∃∗ a, P a)) ∗ F ⊢ Q := by
  rw [sepConj_sepExists, sepExists_sepConj]; exact sepExists_elim h

omit [XHost] in
theorem post_pure {φ : Prop} {O C F Q : SepProp} (h : φ → ((O ∗ C) ∗ F ⊢ Q)) : (O ∗ (⌜φ⌝ ∗ C)) ∗ F ⊢ Q := by
  rw [sepConj_left_comm O, sepConj_assoc]; exact pure_elim h

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : _root_.Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- The one cut: the entry. -/
def cuts {V : Tables2} (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "wm_lv"
  pre _ s := s = t
  mem _ _ := Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (Mem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws x.lxws ∗ R))
  meas _ _ := 0

def body : Program := ⸨prog|
  movl 8(%r15,%rsi,4), %r11d
  movl 16(%r15,%r11,4), %eax
  movq 1248(%r14), %r8
  leaq (%r8,%rax,8), %r9
  movl 12(%r9), %eax
  movl %edi, %ecx
  movl 12(%r15,%rsi,4), %edx
  leaq 16(%r15,%rdx,4), %rsi
  leaq 4(%r8,%rax,8), %rdi
  movl (%r8,%rax,8), %edx
  jmp inst_lparams_x⸩

set_option maxHeartbeats 4000000 in
theorem run_body {V : Tables2} (hx : (ilpXKC V).Meets 0 (Kraken.Labels.label! "inst_lparams_x"))
    (x : Args V) (R : SepProp) (ra : Int64) (s : MachineData) (hargs : (wmLvC V).args x s.noMem) (hacc : (wmLvC V).acc x s.noMem)
    (hdf : s.df = false) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) {T : MachineState → Prop} (hT : ∀ st, (wmLvC V).Outcome 0 x R ra s st → T st) {Q : MachineData → Prop} :
    X86WP.wpS body Q (fun a s' => X86WP.Runs a s' T) s (Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (Mem x s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rsp.toBitVec x.img x.vi x.gen x.ws x.lxws ∗ R))) := by
  unfold body
  obtain ⟨hP, hrsi, hrdi, ⟨E, hE⟩, hlim, hfit⟩ := id hargs
  obtain ⟨hsa, hva, hea, hwa, harea, hlxa⟩ := id hacc
  simp only [MachineData.noMem] at hrsi hrdi hE hfit hsa hva harea hlxa
  obtain ⟨hcn, hus, hL7, ⟨w, hw⟩, hcn32, hus32, husd, hL32⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hP.ok hP.view
  obtain ⟨usL, hv, -, hn32, htop, -, hcell, hall⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.ls_facts hP.ok husd
  rw [hP.lvls] at hv
  obtain rfl := Option.some.inj hv
  obtain ⟨hcnt, hfitl, hoffl, hnames, ho6⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.crec_lps hP.rec_ hP.et
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hEw : WrOK x.e.eb (8 * x.e.ews.length) := hea.1
  simp only [Mem, StoreCells2, EnvCells]
  have hcnl := name_len hP.ok hw
  have ho32 : x.o < 2 ^ 32 := by rw [← hP.link]; exact Nat.mod_lt _ (by decide)
  have hof32 : x.off < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have eL2 : BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 x.cn := by
    rw [hrsi, hcn]; exact zx_ofNat hcn32
  have eL3 : BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 x.usn := by
    rw [hrsi, hus]; exact zx_ofNat hus32
  have tcn : (BitVec.ofNat 64 x.cn).toNat = x.cn := by rw [BitVec.toNat_ofNat]; lia
  have to : (BitVec.ofNat 64 x.o).toNat = x.o := by rw [BitVec.toNat_ofNat]; lia
  have tof : (BitVec.ofNat 64 x.off).toNat = x.off := by rw [BitVec.toNat_ofNat]; lia
  have ecn : BitVec.setWidth 64 (x.img.us.getD ((BitVec.ofNat 64 x.cn).toNat + 4) 0#32) = BitVec.ofNat 64 x.o := by
    rw [tcn, link_word hP.link]; exact zx_ofNat ho32
  xstep 1
  rw [eL2]
  have hx1 : (BitVec.ofNat 64 x.cn).toNat + 4 < x.img.us.length := by rw [tcn]; lia
  xstep 3
  rw [ecn]
  have hx2 : (BitVec.ofNat 64 x.o).toNat + 1 < x.e.ews.length := by rw [to]; lia
  xstep 5
  have hofz : BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.ews.getD ((BitVec.ofNat 64 x.o).toNat + 1) 0#64 >>> 32)) = BitVec.ofNat 64 x.off := by
    rw [to]
    apply BitVec.eq_of_toNat_eq
    simp only [Args.off, ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [hofz, eL3]
  have hx3 : (BitVec.ofNat 64 x.off).toNat < x.e.ews.length := by rw [tof]; exact hoffl
  xstep 2
  have hcnt' : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.ews.getD ((BitVec.ofNat 64 x.off * 8#64).toNat / 8) 0#64))).toNat =
      x.c.cv.lps.length := by
    have h8 : (BitVec.ofNat 64 x.off * 8#64).toNat / 8 = x.off := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    have h0 : ConLecheX86.Prove.Env.u32At x.e.ews x.off 0 = x.c.cv.lps.length := hcnt
    have h1 : ConLecheX86.Prove.Env.u32At x.e.ews x.off 0 = (x.e.ews.getD x.off 0#64).toNat % 2 ^ 32 := by
      simp only [ConLecheX86.Prove.Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]
      rfl
    rw [h8, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ← h1, h0]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hP.len (Nat.lt_of_lt_of_le hn32 (by decide)))
  have hcx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat :=
    ConLecheX86.F2.Prove.F5c.ILPTop.zext32 hrdi
  have hEr : RdOK x.e.eb (8 * x.e.ews.length) := RdOK.within_wr hEw (by rw [BitVec.sub_self]; simp)
  have hstk0 := harea.guard (slack := 0) (by lia)
  refine exitS_tail (ilpXKOwn_meets hx) (x := x.toX) (ra := ra) (R := ((s.regs.r14.toBitVec + 1248#64) ↦₆₄ x.e.eb) ∗
      (((s.regs.r14.toBitVec + 1256#64) ↦₆₄ (x.e.eb + BitVec.ofNat 64 (8 * x.e.et))) ∗
      (((s.regs.r14.toBitVec + 1264#64) ↦₆₄ (x.e.eb + BitVec.ofNat 64 (8 * x.e.ews.length))) ∗
      (((s.regs.r14.toBitVec + 544#64) ↦₆₄ (x.e.rb + BitVec.ofNat 64 (8 * x.e.rt))) ∗ (((s.regs.r14.toBitVec + 1392#64) ↦₆₄ x.e.rb) ∗
      (((s.regs.r14.toBitVec + 1400#64) ↦₆₄ x.e.ob) ∗ (((s.regs.r14.toBitVec + 1448#64) ↦₆₄ x.e.mb) ∗
      ((x.e.ob ↦₆₄* x.e.ows) ∗ ((x.e.mb ↦₆₄* x.e.mws) ∗ ((x.e.rb ↦₆₄* x.e.rws) ∗ R)))))))))) (by decide) ?_ hal hdf ?_ ?_ hstk0 ?_
  · show _ ⊢ _ ∗ (_ ∗ ((ilpXOwn _ _ ∗ ilpXQ _ _) ∗ _))
    simp only [ilpXOwn, ilpXQ, ConLecheX86.F2.Prove.F5c.CtAt.Facts.ilpOwn, ConLecheX86.F2.Prove.F5c.CtAt.Facts.ilpQ, Args.toX,
      ConLecheX86.Hand.Prove.F5c.ILPXTop2.own_ext, ConLecheX86.Hand.Prove.F5c.ILPXTop2.own_arena, sepConj_emp, BitVec.sub_zero, memRegion_zero, emp_sepConj,
      StoreCells2, oOvlN]
    xent
  · refine ⟨⟨hP.ok, hP.vok, ⟨(Nat.min_eq_left hP.len).symm, ⟨hfitl, hnames⟩, ⟨Nat.le_trans (Nat.add_le_add_left hP.len _) htop,
        fun i hi => hcell i (Nat.lt_of_lt_of_le hi hP.len)⟩, fun v hv => hall v (List.mem_of_mem_take hv), hP.eb⟩, hP.wlen, hP.wbase, hP.stamps⟩,
      ⟨?_, ?_, hcnt'⟩, ?_, ⟨E, ?_⟩, ⟨hlim, hfit⟩, hP.lx, hP.lxb, fun hov => ?_, hP.na⟩
    · show x.e.eb + BitVec.ofNat 64 x.off * 8#64 + 4#64 = x.e.eb + BitVec.ofNat 64 (4 * (2 * x.off + 1))
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    · show s.regs.r15.toBitVec + BitVec.ofNat 64 x.usn * 4#64 + 16#64 = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.usn + 4))
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq hcx) hrdi
    · exact (congrArg (fun n => x.st.decodeE n = some E) hcx).mpr hE
    · rcases Nat.eq_zero_or_pos x.c.cv.lps.length with h0 | h0
      · exact Or.inr h0
      · refine Or.inl ⟨⟨rfl, hP.lvls, ?_, hus32, h0, Nat.lt_of_le_of_lt hP.len hn32⟩, ?_, x.c.cv.lps, ?_, Nat.le_refl _, rfl⟩
        · have := (handle_bounds hP.ok.wf (node?_of_viewLs hP.lvls)).1
          show x.usn ≠ 0
          intro h1; rw [h1] at this; exact absurd this (by decide)
        · show BitVec.ofNat 64 x.cn ≠ 0#64
          intro h1
          have h2 := congrArg BitVec.toNat h1
          rw [tcn] at h2
          have := (handle_bounds hP.ok.wf hw).1
          rw [h2] at this; exact absurd this (by decide)
        · show x.nmOf (BitVec.ofNat 64 x.cn).toNat = some x.c.cv.lps
          rw [tcn]
          refine hP.name ?_
          have h2 : (BitVec.ofNat 64 x.e.n).toNat = 0 := congrArg BitVec.toNat hov
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP.en] at h2
          exact h2
  · exact ⟨⟨hsa, hva, ⟨hEr, trivial, trivial⟩, hwa, harea⟩, hlxa,
      RdOK.within_wr hS (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  · intro m1 st _ ho
    refine hT st ?_
    rcases ho with ⟨hpc, ⟨h1, h2, h3, hm⟩, -, -⟩ | ⟨⟨hg, h14, h15, hdf', -⟩, hm⟩
    · refine Or.inl ⟨hpc, ⟨h1, h2, h3, ?_⟩, Kept.intro, trivial⟩
      refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono ?_ h) h) hm
      show (ilpXOwn _ _ ∗ ilpXKQ' _ _ _) ∗ _ ⊢ _
      unfold ilpXKQ'
      refine post_open fun st' => post_open fun img' => post_open fun vi' => post_open fun gen' => post_open fun ws' => post_open fun lxws' =>
        post_pure fun ⟨q1, q2⟩ => ?_
      refine Entails.trans ?_ (sepConj_mono_left (Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
        (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right lxws'
          (SepProp.pure_intro ⟨(congrArg (fun n => instLPWTF2 memoAlways x.st x.c.cv.lps x.us n = some (st.data.regs.rax.toBitVec.toNat, st')) hcx).mp q1, q2⟩))))))))
      simp only [ilpXOwn, ConLecheX86.F2.Prove.F5c.CtAt.Facts.ilpOwn, Args.toX, ConLecheX86.Hand.Prove.F5c.ILPXTop2.own_ext,
        ConLecheX86.Hand.Prove.F5c.ILPXTop2.own_arena, sepConj_emp, StoreCells2, oOvlN, Mem, EnvCells]
      xent
    · refine Or.inr ⟨⟨hg, h14, h15, hdf', Kept.intro⟩, ?_⟩
      exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm)))))))))

theorem r_all {V : Tables2} {k : Nat} (hk : XInfixAt code k) (hx : (ilpXKC V).Meets 0 (Kraken.Labels.label! "inst_lparams_x"))
    (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (wmLvC V).args x t.noMem) (hacc : (wmLvC V).acc x t.noMem)
    (hdf : t.df = false) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (i : Unit) :
    (cuts x R ra t).Region ((wmLvC V).Outcome 0 x R ra t) i := by
  xenter hk
  subst hpre
  xstep 1
  exact run_body hx x R ra _ hargs hacc hdf hal fun _ h => Or.inl h

theorem body_meets {V : Tables2} {k : Nat} (hk : XInfixAt body k) (hx : (ilpXKC V).Meets 0 (Kraken.Labels.label! "inst_lparams_x")) :
    (wmLvC V).Meets 0 (Host.addrOf k) := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact X86WP.runs_of_wpS_cont hk hmem (run_body hx x R ra t hargs hacc hdf hal fun _ h => h)

/-- **`wm_lv` meets its contract** on every host that holds its text at `k`, when `inst_lparams_x` meets its own. -/
theorem wm_lv_meets_code {V : Tables2} {k : Nat} (hk : XInfixAt code k) (hx : (ilpXKC V).Meets 0 (Kraken.Labels.label! "inst_lparams_x")) :
    (wmLvC V).Meets 0 (Kraken.Labels.label! "wm_lv") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  refine (cuts x R ra t).runs_label (fun i => r_all hk hx x R ra t hargs hacc hdf hal i) () rfl rfl ?_
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact hmem

end ConLecheX86.F2.Prove.Walk.WmLv
