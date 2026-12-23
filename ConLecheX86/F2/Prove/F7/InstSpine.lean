import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.F7.IotaBModel
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.IotaB.ISpine
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.IotaB

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
inst_spine:
    leaq 1(%rcx), %rax
    cmpq %rax, %rdx
    jne inst_spine__chain0
    leaq (%rsi,%rdx,4), %rsi
    xorl %ecx, %ecx
    jmp inst_rev_range_m⸩

def b1 : Program := ⸨prog|
inst_spine__chain0:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rsi, %rbx
    movq %rdx, %rbp
    xorl %r12d, %r12d
    movq %rcx, %r13
    movl %edi, %eax⸩

def b2 : Program := ⸨prog|
inst_spine__chain:
    cmpq %rbp, %r12
    je inst_spine__out
    movl %eax, %edi
    movl (%rbx,%r12,4), %esi
    movq %r13, %rdx
    callq inst1_m
    movl %eax, %eax
    addq $1, %r12
    testq %r13, %r13
    je inst_spine__chain
    subq $1, %r13
    jmp inst_spine__chain⸩

def b3 : Program := ⸨prog|
inst_spine__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.inst_spine := by rfl

/-! ## The bulk path: the whole buffer as the callee's range -/

/-- The range argument of the tail jump: the whole buffer (`top = buf + 4n`, `k = n`, `d = 0`). -/
def bulkArg (x : EB) : RangeA := ⟨x.e, x.buf + BitVec.ofNat 64 (4 * x.vs.length), x.vs, 0⟩

/-- Its first cell is the buffer's base. -/
theorem bulkArg_base (x : EB) :
    (bulkArg x).top - BitVec.ofNat 64 (4 * (bulkArg x).cs.length) = x.buf := by
  show x.buf + BitVec.ofNat 64 (4 * x.vs.length) - BitVec.ofNat 64 (4 * x.vs.length) = x.buf
  bv_omega

/-- Its cells are the buffer's. -/
theorem bulk_xcells (x : EB) : RangeA.xcells (bulkArg x) = BufCells x.buf x.vs := by
  show ConLecheX86.Prove.Store.pointsToWords32 ((bulkArg x).top -
    BitVec.ofNat 64 (4 * (bulkArg x).cs.length)) (bulkArg x).cs = _
  rw [bulkArg_base]
  rfl

/-- `leaq (%rsi,%rdx,4), %rsi`: the range's top. -/
theorem bulk_top {si dx buf : BitVec 64} {n : Nat} (hsi : si = buf) (hdx : dx.toNat = n) (_hn : n < 2 ^ 32) :
    si + dx * 4#64 = buf + BitVec.ofNat 64 (4 * n) := by
  rw [hsi]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hdx]
  omega

theorem live_facts_u {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨h2, h3, h32⟩ := ConLecheX86.Prove.Store.kid_facts2 hok (Mdl.decodeE_isSome_of_live hok.wf2 hl)
  have hc := hok.wf2.cap_le
  have hlen := hok.arena.len
  refine ⟨by omega, h3, by omega, by omega, h32⟩

/-- **The register facts of the tail jump**. -/
theorem bulk_regs {σ : RState} {x : EB} {t : MachineData} (hwf : σ.store.WF2) (hlive : LiveE σ.store x.e)
    (hb : BufOK LiveE σ.store x.buf x.vs) (hdi : t.regs.rdi.toBitVec.toNat = x.e)
    (hsi : t.regs.rsi.toBitVec = x.buf + BitVec.ofNat 64 (4 * x.vs.length))
    (hdx : t.regs.rdx.toBitVec.toNat = x.vs.length) (hcx : t.regs.rcx.toBitVec.toNat = 0) :
    RangeA.regs σ (bulkArg x) t := by
  obtain ⟨-, hno, -, hlv⟩ := hb
  refine ⟨hdi, hsi, hdx, hcx, ?_, Mdl.decodeE_isSome_of_live hwf hlive, ?_⟩
  · show 4 * x.vs.length ≤ (x.buf + BitVec.ofNat 64 (4 * x.vs.length)).toNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro v hv
    exact Mdl.decodeE_isSome_of_live hwf (hlv v hv)

/-- The callee's access fact is the buffer's. -/
theorem bulk_acc [XHost] {x : EB} (ha : BufAcc x.buf x.vs) : (bulkArg x).xacc := by
  show RdOK ((bulkArg x).top - BitVec.ofNat 64 (4 * (bulkArg x).cs.length)) (4 * (bulkArg x).cs.length)
  rw [bulkArg_base]
  exact ha

theorem out_jmp {V : KView} [XHost] {nd ndr : Nat} {y : KArgs V EB} {F : SepProp} {ra : Int64}
    {t s : MachineData} {st : MachineState}
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t s) (hk : Kept t s)
    (hmdl : ∀ v σ', Red.instRevRangeF2 y.a.e (hs y.a.vs).toArray 0 y.a.vs.length 0 y.σ = .ok (v, σ') →
      instSpineM y.a y.fe y.e y.σ = .ok (v, σ'))
    (h : (instRevRangeK V ndr).Outcome 0 { y with a := bulkArg y.a } F ra s st) :
    (instSpineK V nd).Outcome 0 y F ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  have hent : ∀ mm : DataMem,
      Satisfies ((instRevRangeK V ndr).post { y with a := bulkArg y.a } s.noMem st.data.noMem ∗ F) mm →
      Satisfies ((instSpineK V nd).post y t.noMem st.data.noMem ∗ F) mm := by
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [instRevRangeK, rmC, sepExists_sepConj_left] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    simp only [sepConj_assoc] at hh1
    rw [pure_sepConj] at hh1
    obtain ⟨⟨hrun, hres', hrep, hgeo, hext, hle, hext_pk⟩, hh1⟩ := hh1
    refine ⟨hh, ?_, hh2⟩
    rw [bulk_xcells, hsp] at hh1
    have hassoc : (KCells V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ BufCells y.a.buf y.a.vs ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F) ⊢
        ((KCells V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ BufCells y.a.buf y.a.vs ∗
          memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ F) := by xent
    exact (sepConj_mono_left (Entails.sepExists_right v (Entails.sepExists_right σ'
      (Entails.sepExists_right x' (Entails.sepExists_right φ'
        (SepProp.pure_intro ⟨hmdl _ _ hrun, hres', hrep, hgeo, hext, hle, hext_pk⟩)))))) hh (hassoc hh hh1)
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hbx', hbp', h12', h13', h14', h15'⟩, hm⟩, hk', hres⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ⟨hbx'.trans hbx, hbp'.trans hbp, h12'.trans h12, h13'.trans h13,
      h14'.trans h14, h15'.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', trivial⟩
    · rw [hrsp, hsp]
    · rw [hsp] at hm
      exact Std.ExtHashMap.sep_mono (fun _ hh => hh)
        (fun _ hh => Std.ExtHashMap.sep_mono (fun _ hh' => hh') hent hh) hm
  · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 hk, hm⟩

/-! ## The chain path: the loop's facts -/

theorem hs_getElem {vs : List (BitVec 32)} {i : Nat} (hi : i < (hs vs).length) :
    (hs vs)[i] = (vs.getD i 0#32).toNat := by
  have hi' : i < vs.length := by simpa [hs] using hi
  simp only [hs, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
    Option.getD_some]

theorem hs_mem {vs : List (BitVec 32)} {i : Nat} (hi : i < vs.length) : vs.getD i 0#32 ∈ vs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

/-- Every handle of the buffer is live. -/
theorem buf_live_e {st : Store} {buf : BitVec 64} {vs : List (BitVec 32)} (hb : BufOK LiveE st buf vs) :
    ∀ h ∈ hs vs, LiveE st h := by
  intro h hh
  simp only [hs, List.mem_map] at hh
  obtain ⟨v, hv, rfl⟩ := hh
  exact hb.2.2.2 v hv

theorem bv_ne {a b : BitVec 64} (h : (a == b) = false) : a.toNat ≠ b.toNat := by
  intro he
  have : a = b := BitVec.eq_of_toNat_eq he
  subst this
  simp at h

/-- `addq $1, %r12`. -/
theorem succ_idx {r12 : BitVec 64} {i : Nat} (h12 : r12.toNat = i) (hi : i < 2 ^ 32) :
    (r12 + 1#64).toNat = i + 1 := by
  rw [BitVec.toNat_add, h12]; simp only [BitVec.toNat_ofNat]; omega

/-- `subq $1, %r13` at `t > 0`. -/
theorem pred_t {r13 : BitVec 64} {ti : Nat} (h13 : r13.toNat = ti) (hpos : ti ≠ 0) :
    (r13 - 1#64).toNat = ti - 1 := by
  rw [BitVec.toNat_sub, h13]
  simp only [BitVec.toNat_ofNat]
  have := r13.isLt
  omega

theorem exitS_tail {α : Type} [XHost] {c : Contract α} {d : Nat} {e : Int64} (hc : c.Meets d e) {x : α}
    {R : SepProp} {ra : Int64} {s : MachineData} {P : SepProp} {T : MachineState → Prop} (hd : d ≤ 2 ^ 64)
    (hmem : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre x s.noMem ∗ R))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hargs : c.args x s.noMem)
    (hacc : c.acc x s.noMem) (hstk : StackOK d s)
    (hout : ∀ m st, P.Satisfies m → c.Outcome d x R ra { s with dmem := m } st → T st) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) e s P.Satisfies := by
  intro m hm
  have hcall : Kraken.X64.SysV.Call d (SepProp.Satisfies (c.pre x s.noMem ∗ R)) ra { s with dmem := m } := by
    refine ⟨hal, hdf, ?_⟩
    have h1 := SepProp.Satisfies.mono hmem hm
    have h2 := sat_split_retCell h1
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region hd h) h2
  exact Contract.Meets.use hc hcall hargs hacc hstk fun st hst => Eventually.done _ (hout m st hm hst)

variable (V : KView) [XHost]

/-! ## The cut table -/

inductive Cut (V : KView) where
  /-- the entry -/
  | entry
  | loop (σc : RState) (xc : KImg V) (φc i ti cur : Nat)

/-- What holds at the loop head besides the memory. -/
def LoopPre (nd : Nat) (y : KArgs V EB) (t : MachineData) (σc : RState) (xc : KImg V) (φc i ti cur : Nat)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec = y.a.buf ∧ s.regs.rbp.toBitVec.toNat = y.a.vs.length ∧
  s.regs.r12.toBitVec.toNat = i ∧ s.regs.r13.toBitVec.toNat = ti ∧ s.regs.rax.toBitVec.toNat = cur ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧ i ≤ y.a.vs.length ∧
  instSpineM y.a y.fe y.e y.σ = Mdl.chainRem ((hs y.a.vs).drop i) ti cur σc ∧
  KRep V y.fe xc σc ∧ KGeom V y.x xc ∧ y.σ.store.Ext σc.store ∧ φc ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σc.store y.x.img xc.img ∧
  LiveE σc.store cur ∧ KAcc V y.S y.B xc ∧ BufOK LiveE y.σ.store y.a.buf y.a.vs ∧ BufAcc y.a.buf y.a.vs

def cuts (nd : Nat) (y : KArgs V EB) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab | .entry => "inst_spine" | .loop .. => "inst_spine__chain"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (instSpineK V nd).args y s ∧
        (instSpineK V nd).acc y s ∧ StackAt 0 s.regs.rsp.toBitVec
    | .loop σc xc φc i ti cur => LoopPre V nd y t σc xc φc i ti cur
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((instSpineK V nd).pre y t.noMem ∗ R))
    | .loop _ xc φc _ _ _ => fun _ => SepProp.Satisfies (Whnf.FrameCells ra t ∗
        ((KCells V y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗ BufCells y.a.buf y.a.vs ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ _ _ i _ _ => fun _ => y.a.vs.length - i

/-! ## The entry region: the test `n = t + 1`, the tail jump, the prologue -/

set_option maxHeartbeats 2000000 in
theorem r_entry (hpol : Mdl.InstRevPolicyF2) {k : Nat} (hk : XInfixAt code k) {nd ndr nd1 : Nat} (hnr : ndr ≤ nd)
    (h48 : nd1 + 48 ≤ nd)
    (hir : (instRevRangeK V ndr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (y : KArgs V EB) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V nd y R ra t).Region ((instSpineK V nd).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨⟨hdi, hsi, hdx, hlive, hbuf⟩, hcx, ht63⟩, hrep, hn, htop,
    hlo, hneed⟩, ⟨hacc, hxacc, harea⟩, hstk⟩ := hpre
  have hok := hrep.1
  obtain ⟨hi0, hi3, hlen, hi, hi32⟩ := live_facts_u hok hlive
  have hwf := hok.wf2
  have hneed' : y.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := by
    have : (instSpineSig nd).need = nd := rfl
    omega
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have hlo' : y.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ : StackAt 40 s.regs.rsp.toBitVec := harea.guard hlo'
  have hn32 : y.a.vs.length < 2 ^ 32 := hbuf.2.2.1
  have hno : y.a.buf.toNat + 4 * y.a.vs.length < 2 ^ 64 := hbuf.2.1
  have hlenh : (hs y.a.vs).length = y.a.vs.length := Mdl.hs_length _
  refine Whnf.wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 40) 40 ∗
    ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ BufCells y.a.buf y.a.vs ∗
      memRegion y.lo ((s.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · simp only [instSpineK, rmC, instSpineSig]
    rw [hrt, Whnf.area_split40 (r := s.regs.rsp.toBitVec) hlo']
    xent
  xrun hk
  ·
    have heq : s.regs.rdx.toBitVec = s.regs.rcx.toBitVec + 1#64 := by assumption
    have hlene : y.a.vs.length = y.a.t + 1 := by
      have := congrArg BitVec.toNat heq
      rw [hdx, BitVec.toNat_add, hcx] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    refine exitS_tail hir (x := ({ y with a := bulkArg y.a } : KArgs V RangeA)) (R := R) (ra := ra)
      (by omega) ?_ hal hdf ?_ ?_ hstk ?_
    ·
      simp only [instRevRangeK, rmC]
      rw [bulk_xcells, memRegion_zero, emp_sepConj, Whnf.area_split40 (r := s.regs.rsp.toBitVec) hlo']
      xent
    ·
      refine ⟨h14, h15, ?_, hrep, htop, htop, hlo, ?_⟩
      · exact bulk_regs hwf hlive hbuf hdi (by show s.regs.rsi.toBitVec + s.regs.rdx.toBitVec * 4#64 = _
                                               exact bulk_top hsi hdx hn32) hdx rfl
      · show y.lo.toNat + ndr ≤ s.regs.rsp.toBitVec.toNat
        omega
    · exact ⟨hacc, bulk_acc hxacc, harea⟩
    ·
      intro mm st hmm hout
      refine Or.inl (out_jmp (ndr := ndr) (by rw [hrt]) hsaved hkept ?_ hout)
      intro v σ' hrun
      show Red.instSpineHF2 (hs y.a.vs) y.a.t y.a.e y.σ = .ok (v, σ')
      rw [Mdl.instSpineH_bulk hpol (by rw [hlenh]; exact hlene) hwf (buf_live_e hbuf), hlenh]
      exact hrun
  ·
    have hne : (s.regs.rdx.toBitVec == s.regs.rcx.toBitVec + 1#64) = false := by assumption
    have hni : y.a.vs.length ≠ y.a.t + 1 := by
      have := bv_ne hne
      rw [hdx, BitVec.toNat_add, hcx] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    xcut (.loop y.σ y.x y.φ 0 y.a.t y.a.e)
    · refine ⟨by rw [hrt], hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hsi, hdx, rfl, hcx,
        Whnf.zext32 hdi hi32, ?_, ?_, by rw [hrt]; exact hal, by rw [hrt]; exact hneed',
        by rw [hrt]; exact harea, hlo, htop, Nat.zero_le _, ?_, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _,
        Nat.le_refl _, fun _ _ _ => rfl, hlive, hacc, hbuf, hxacc⟩
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
      · show instSpineM y.a y.fe y.e y.σ = Mdl.chainRem ((hs y.a.vs).drop 0) y.a.t y.a.e y.σ
        rw [List.drop_zero]
        exact congrFun (Mdl.instSpineH_chain (by rw [hlenh]; exact hni)) y.σ
    · simp only [Whnf.FrameCells]
      rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
      xsep hm
    · show y.a.vs.length - 0 < 2 ^ 64
      omega

/-! ## The chain region: the loop `inst_spine__chain` -/

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) {nd nd1 : Nat} (h48 : nd1 + 48 ≤ nd)
    (hi1 : (inst1K V nd1).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (y : KArgs V EB) (R : SepProp) (ra : Int64) (t : MachineData) (σc : RState) (xc : KImg V)
    (φc i ti cur : Nat) :
    (cuts V nd y R ra t).Region ((instSpineK V nd).Outcome 0 y R ra t) (.loop σc xc φc i ti cur) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h12, h13, hax, hS14, hB15, hal, hneed, harea, hlo, htop,
    hin, hmod, hrep, hgeo, hext, hφ, hext_pk, hcur, hacc, hbuf, hbacc⟩ := hpre
  have hb := Whnf.t_of_s hsp
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; exact Whnf.sub40_toNat ht40
  have hok := hrep.1
  obtain ⟨hc0, hc3, hlen, hcl, hc32⟩ := live_facts_u hok hcur
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hno : y.a.buf.toNat + 4 * y.a.vs.length < 2 ^ 64 := hbuf.2.1
  have hn32 : y.a.vs.length < 2 ^ 32 := hbuf.2.2.1
  have hlenh : (hs y.a.vs).length = y.a.vs.length := Mdl.hs_length _
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; bv_omega] at this
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [hb] at hsr hsw
  have hi32 : i < 2 ^ 32 := by omega
  have hcelladdr : s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64 = y.a.buf + BitVec.ofNat 64 (4 * i) :=
    bulk_top hbx h12 hi32
  have hrdtail : RdOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64) (4 * (y.a.vs.length - i)) := by
    rw [hcelladdr]
    exact RdOK.sub hbacc (4 * i) (4 * (y.a.vs.length - i)) (by omega)
  refine Whnf.wpS_ent (P' := Whnf.FrameS ra t s.regs.rsp.toBitVec ∗
    ((KCells V y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
      ConLecheX86.Prove.Store.pointsToWords32 y.a.buf y.a.vs ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · rw [Whnf.frame_rel hb, ← hsp]
    simp only [BufCells]
    xent
  simp only [Whnf.FrameS]
  xrun hk
  ·
    have hne : (s.regs.r12.toBitVec == s.regs.rbp.toBitVec) = false := by assumption
    have hni : i ≠ y.a.vs.length := by
      have := bv_ne hne
      rw [h12, hbp] at this
      exact this
    have hil : i < y.a.vs.length := by omega
    have hilh : i < (hs y.a.vs).length := by omega
    have hcell : (y.a.vs.getD i 0#32).toNat = (hs y.a.vs)[i] := (hs_getElem hilh).symm
    have hlv : LiveE σc.store (y.a.vs.getD i 0#32).toNat :=
      (hbuf.2.2.2 _ (hs_mem hil)).ext hext
    have hrdcell : RdOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64) 4 := by
      rw [hcelladdr]
      exact RdOK.sub hbacc (4 * i) 4 (by omega)
    have h4i : 4 * i < 2 ^ 64 := by omega
    have hsub4 : y.a.buf + BitVec.ofNat 64 (4 * i) - y.a.buf = BitVec.ofNat 64 (4 * i) := by bv_omega
    have hmrd : X86WP.MemRd (SepProp.Satisfies (Whnf.FrameS ra t s.regs.rsp.toBitVec ∗
        ((KCells V y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
          ConLecheX86.Prove.Store.pointsToWords32 y.a.buf y.a.vs ∗
          memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)))
        (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64) .W32 (y.a.vs.getD i 0#32) := by
      rw [show y.a.vs.getD i 0#32 = y.a.vs.getD (4 * i / 4) 0#32 by congr 1; omega]
      exact ConLecheX86.Prove.Store.MemRd.of_words32_in (a := y.a.buf) (off := 4 * i) (by xent)
        (by rw [hcelladdr, hsub4, BitVec.toNat_ofNat]; omega) (by omega) (by omega)
    have hmrd0 : X86WP.MemRd (SepProp.Satisfies (Whnf.FrameS ra t s.regs.rsp.toBitVec ∗
        ((KCells V y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
          ConLecheX86.Prove.Store.pointsToWords32 y.a.buf y.a.vs ∗
          memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)))
        (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64 + 0#64) .W32 (y.a.vs.getD i 0#32) := by
      rw [show s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64 + 0#64 =
        s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64 by bv_omega]
      exact hmrd
    xrun hk
    wcallK2 hi1 with (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim,
      ⟨cur, (y.a.vs.getD i 0#32).toNat, ti⟩⟩ : KArgs V HHN) (frame := F1)
    case hmem =>
      simp only [KAt]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      refine ⟨Whnf.zext32 hax hc32, ?_, h13, hcur, hlv⟩
      show (BitVec.setWidth 64 (y.a.vs.getD i 0#32)).toNat = (y.a.vs.getD i 0#32).toNat
      have hlt := (y.a.vs.getD i 0#32).isLt
      simp only [BitVec.toNat_setWidth]
      omega
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; omega
    case htop => show φc ≤ fuelTop; omega
    case hlo => exact hlo
    case hneed => show y.lo.toNat + nd1 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc
    case hxacc => exact trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt]
      obtain ⟨hr1, hl1⟩ := hres1
      obtain ⟨-, -, -, -, hv32⟩ := live_facts_u hrep1.1 hl1
      have hφ1' : φ1 ≤ φc := hφ1
      have hstep : Mdl.chainRem ((hs y.a.vs).drop i) ti cur σc =
          Mdl.chainRem ((hs y.a.vs).drop (i + 1)) (ti - 1) v1 σ1 := by
        rw [List.drop_eq_getElem_cons hilh]
        exact Mdl.chainRem_cons (by rw [← hcell]; exact hm1)
      xrun hk
      ·
        have hz : s.regs.r13.toBitVec = 0#64 := by assumption
        have hti : ti = 0 := by rw [← h13, hz]; rfl
        xcut (.loop σ1 x1 φ1 (i + 1) (ti - 1) v1)
        · refine ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hbp, ?_, ?_,
            Whnf.zext32 hr1 hv32, hS14, hB15, hal, hneed, harea, hlo, htop, by omega, ?_, hrep1,
            hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hl1, hacc.of_geom hgeo1, hbuf, hbacc⟩
          · exact succ_idx h12 hi32
          · show s.regs.r13.toBitVec.toNat = ti - 1
            rw [h13, hti]
          · rw [hmod, hstep]
        · rw [Whnf.frame_rel hb, ← hsp]
          simp only [Whnf.FrameS, BufCells]
          xsep hm
        · show y.a.vs.length - (i + 1) < y.a.vs.length - i
          omega
      ·
        have hnz : (s.regs.r13.toBitVec == 0#64) = false := by assumption
        have hti : ti ≠ 0 := by
          intro h0
          have : s.regs.r13.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h13, h0]; rfl)
          rw [this] at hnz
          simp at hnz
        xcut (.loop σ1 x1 φ1 (i + 1) (ti - 1) v1)
        · refine ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hbp, ?_, ?_,
            Whnf.zext32 hr1 hv32, hS14, hB15, hal, hneed, harea, hlo, htop, by omega, ?_, hrep1,
            hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hl1, hacc.of_geom hgeo1, hbuf, hbacc⟩
          · exact succ_idx h12 hi32
          · exact pred_t h13 hti
          · rw [hmod, hstep]
        · rw [Whnf.frame_rel hb, ← hsp]
          simp only [Whnf.FrameS, BufCells]
          xsep hm
        · show y.a.vs.length - (i + 1) < y.a.vs.length - i
          omega
  ·
    have heq : s.regs.r12.toBitVec = s.regs.rbp.toBitVec := by assumption
    have hin' : i = y.a.vs.length := by
      have := congrArg BitVec.toNat heq
      rw [h12, hbp] at this
      exact this
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret V cur σc xc φc ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨?_, ⟨hax, hcur⟩, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [hb]; bv_omega
    · rw [hmod, List.drop_eq_nil_of_le (by omega)]
      exact Mdl.chainRem_nil _ _ _
    · rw [hb]
      refine Whnf.ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
        (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
        (A := KCells V y.S y.B xc) (B := KnotWords y.S y.lim φc y.e)
        (C := (instSpineSig nd).xcells y.a) (by rw [← hb]; omega) (by omega)
        (SepProp.Satisfies.mono ?_ hm)
      simp only [instSpineSig, BufCells]
      xent

/-! ## The contract -/

/-- **`inst_spine` meets its contract** (code form): wherever `code` is placed, from `inst_rev_range_m`'s knot
form with need `ndr ≤ nd` and `inst1_m`'s with need `nd1`, `nd1 + 48 ≤ nd` (the chain loop's frame of 40 bytes and the callee's
return cell), `inst_spine` meets `instSpineK V nd`. -/
theorem inst_spine_meets_code (hpol : Mdl.InstRevPolicyF2) {k : Nat} (hk : XInfixAt code k) {ndr nd1 nd : Nat}
    (hr : ndr ≤ nd)
    (h1 : nd1 + 48 ≤ nd)
    (hir : (instRevRangeK V ndr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hi1 : (inst1K V nd1).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (instSpineK V nd).Meets 0 (Kraken.Labels.label! "inst_spine") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V nd y R ra t).runs_label
    (fun
      | .entry => r_entry V hpol hk hr h1 hir y R ra t
      | .loop σc xc φc i ti cur => r_loop V hk h1 hi1 y R ra t σc xc φc i ti cur)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩
    hmem

theorem inst_spine_meets (hpol : Mdl.InstRevPolicyF2) {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.inst_spine k)
    {ndr nd1 nd : Nat}
    (hr : ndr ≤ nd) (h1 : nd1 + 48 ≤ nd)
    (hir : (instRevRangeK V ndr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hi1 : (inst1K V nd1).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (instSpineK V nd).Meets 0 (Kraken.Labels.label! "inst_spine") :=
  inst_spine_meets_code V hpol (code_eq_text ▸ hk) hr h1 hir hi1

end ConLecheX86.F2.Prove.F7.IotaB.ISpine
