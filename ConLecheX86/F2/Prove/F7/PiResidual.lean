import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.IotaBModel
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F7.PiResidual
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Prove.F7.IotaB.PiRes

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB
open ConLecheX86.Prove.F7.Whnf (wpS_ent area_split40 FrameCells frame_rel FrameS ret_mem_b t_of_s sub40_toNat
  end_any zext32)
open ConLecheX86.Prove.F7.IotaB.PiRes (buf_split3 rangeArg rangeArg_len rangeArg_base buf_split_at buf_live
  range_facts range_acc forall_kids tag_eq7 tag_ne7 tag_eq1 tag_ne1 bv_ne top_eq len_eq)

/-! ## The code -/

/-- `pi_residual:` (10 instructions). -/
def b0 : Program := ⸨prog|
pi_residual:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rsi, %rbx
  movq %rdx, %rbp
  xorl %r12d, %r12d
  xorl %r13d, %r13d
  movl %edi, %eax⸩

/-- `pi_residual__loop:` (8 instructions). -/
def b1 : Program := ⸨prog|
pi_residual__loop:
  cmpq %rbp, %r12
  je pi_residual__end
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $7, %ecx
  jne pi_residual__notpi
  movl 8(%r15,%rax,4), %eax
  addq $1, %r12
  jmp pi_residual__loop⸩

/-- `pi_residual__notpi:` (13 instructions). -/
def b2 : Program := ⸨prog|
pi_residual__notpi:
  cmpl $1, %ecx
  jne pi_residual__none
  cmpq %r13, %r12
  je pi_residual__none
  movl %eax, %edi
  leaq (%rbx,%r12,4), %rsi
  movq %r12, %rdx
  subq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movq %r12, %r13
  movl %eax, %eax
  jmp pi_residual__loop⸩

/-- `pi_residual__end:` (8 instructions). -/
def b3 : Program := ⸨prog|
pi_residual__end:
  movl %eax, %edi
  leaq (%rbx,%r12,4), %rsi
  movq %r12, %rdx
  subq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movl %eax, %eax
  jmp pi_residual__out⸩

/-- `pi_residual__none:` (1 instructions). -/
def b4 : Program := ⸨prog|
pi_residual__none:
  xorl %eax, %eax⸩

/-- `pi_residual__out:` (6 instructions). -/
def b5 : Program := ⸨prog|
pi_residual__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.pi_residual := by rfl

/-! ## The model run of the callee (models' copies) -/

/-- The model's run of the callee is the bulk walk on the accumulator. -/
theorem range_model (hpol : Mdl.InstRevPolicyF2) {σ σ' : RState} {buf : BitVec 64} {vs : List (BitVec 32)}
    {cur j i v : Nat} (hji : j ≤ i) (hi : i ≤ vs.length) (hwf : σ.store.WF2)
    (hl : ∀ h ∈ hs vs, LiveE σ.store h)
    (h : Red.instRevRangeF2 (rangeArg cur buf vs j i).e (rangeArg cur buf vs j i).args 0
      (rangeArg cur buf vs j i).cs.length (rangeArg cur buf vs j i).d σ = .ok (v, σ')) :
    Red.runW (fun st => instListAccWF2 memoAlways st cur (Mdl.accOf (hs vs) j i)) σ = .ok (v, σ') := by
  refine Mdl.instListAcc_of_range hpol hwf (fun h hh => hl h (Mdl.accOf_mem hh)) ?_
  rw [Mdl.accOf_length hji (by rw [Mdl.hs_length]; exact hi)]
  rw [rangeArg_len hji hi] at h
  have e : (rangeArg cur buf vs j i).args = (Mdl.accOf (hs vs) j i).reverse.toArray := by
    rw [← Mdl.hs_range vs j i]; rfl
  rw [e] at h
  exact h

/-- A live expression handle: at least 2, its node's three units inside the arena, below `2^32`. -/
theorem live_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    2 ≤ h ∧ h + 3 ≤ img.us.length ∧ h < 2 ^ 32 :=
  kid_facts2 hok (Mdl.decodeE_isSome_of_live hok.wf2 hl)

/-- The zero-extended low byte of a live expression node's header unit is its tag. -/
theorem tag_val {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) :=
  tagXu (live_facts2 hok hv).1 (by cases e <;> simp [tagOf])

/-- Unit `h + 2` of a live `forallE` node holds its body. -/
theorem forall_unit {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h ty b : Nat}
    (hv : st.viewE? h = some (.forallE ty b)) : img.us.getD (h + 2) 0 = BitVec.ofNat 32 b := by
  have h2 := (live_facts2 hok hv).2.1
  simp only [FieldsOK2] at h2
  exact h2.2

variable (V : KView) [XHost]

/-- The knot form's cells without the arena units (`KCells` is the arena and these; isa's pattern). -/
def KRest (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    ConLecheX86.Prove.Store.HotCellsLam2 S x.img.tlam ∗
    ConLecheX86.Prove.Store.HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

omit [XHost] in
/-- **`KCells` splits off its arena.** -/
theorem kcells_split (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = X86WP.Heap.pointsToWords32 B x.img.us ∗ KRest V S B x := by
  simp only [KCells, StoreCells2, KRest, sepConj_assoc]

/-! ## The cut table -/

inductive Cut (V : KView) where
  | entry
  /-- the loop head: the model state, the image, `S_FUEL`, the cursor `i`, the start `j`, the current term -/
  | loop (σc : RState) (xc : KImg V) (φc i j cur : Nat)

/-- What holds at the loop head besides the memory. -/
def LoopPre (ndr : Nat) (y : KArgs V EB) (t : MachineData) (σc : RState) (xc : KImg V) (φc i j cur : Nat)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec = y.a.buf ∧ s.regs.rbp.toBitVec.toNat = y.a.vs.length ∧
  s.regs.r12.toBitVec.toNat = i ∧ s.regs.r13.toBitVec.toNat = j ∧ s.regs.rax.toBitVec.toNat = cur ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + ndr + 48 ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧ j ≤ i ∧ i ≤ y.a.vs.length ∧
  piResidualM y.a y.fe y.e y.σ = Mdl.piRem (Mdl.accOf (hs y.a.vs) j i) cur ((hs y.a.vs).drop i) σc ∧
  KRep V y.fe xc σc ∧ KGeom V y.x xc ∧ y.σ.store.Ext σc.store ∧ φc ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σc.store y.x.img xc.img ∧
  LiveE σc.store cur ∧ KAcc V y.S y.B xc ∧ BufOK LiveE y.σ.store y.a.buf y.a.vs ∧ BufAcc y.a.buf y.a.vs

def cuts (ndr : Nat) (y : KArgs V EB) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab | .entry => "pi_residual" | .loop .. => "pi_residual__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (piResidualK V (ndr + 48)).args y s ∧
        (piResidualK V (ndr + 48)).acc y s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop σc xc φc i j cur => LoopPre V ndr y t σc xc φc i j cur
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((piResidualK V (ndr + 48)).pre y t.noMem ∗ R))
    | .loop _ xc φc _ _ _ => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells V y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗ BufCells y.a.buf y.a.vs ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ _ _ i j _ => fun _ => 2 * (y.a.vs.length - i) + (i - j)

theorem r_entry {k : Nat} (hk : XInfixAt code k) (ndr : Nat) (y : KArgs V EB) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V ndr y R ra t).Region ((piResidualK V (ndr + 48)).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hlive, hbuf⟩, hrep, hn, htop, hlo, hneed⟩,
    ⟨hacc, hxacc, harea⟩, hrs⟩ := hpre
  have hok := hrep.1
  obtain ⟨hi0, hi3, hi32⟩ := live_facts hok hlive
  have hneed' : y.lo.toNat + ndr + 48 ≤ s.regs.rsp.toBitVec.toNat := by
    have : (piResidualSig (ndr + 48)).need = ndr + 48 := rfl
    omega
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have hlo' : y.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ : StackAt 40 s.regs.rsp.toBitVec := harea.guard hlo'
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 40) 40 ∗
    ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ BufCells y.a.buf y.a.vs ∗
      memRegion y.lo ((s.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · simp only [piResidualK, rmC, piResidualSig]
    rw [hrt, area_split40 (r := s.regs.rsp.toBitVec) hlo']
    xent
  xrun hk
  xcut (.loop y.σ y.x y.φ 0 0 y.a.e)
  · refine ⟨by rw [hrt], hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hsi, hdx, rfl, rfl, zext32 hdi hi32,
      ?_, ?_, by rw [hrt]; exact hal, by rw [hrt]; exact hneed', by rw [hrt]; exact harea, hlo, htop,
      Nat.le_refl _, Nat.zero_le _, rfl, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hlive, hacc, hbuf,
      hxacc⟩
    · rw [← hsaved.2.2.2.2.1]; exact h14
    · rw [← hsaved.2.2.2.2.2]; exact h15
  · simp only [FrameCells]
    rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
    xsep hm
  · show 2 * (y.a.vs.length - 0) + (0 - 0) < 2 ^ 64
    have := hbuf.2.2.1
    omega

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) {ndr : Nat} (hpol : Mdl.InstRevPolicyF2)
    (hir : (instRevRangeK V ndr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (y : KArgs V EB) (R : SepProp) (ra : Int64) (t : MachineData) (σc : RState) (xc : KImg V)
    (φc i j cur : Nat) :
    (cuts V ndr y R ra t).Region ((piResidualK V (ndr + 48)).Outcome 0 y R ra t) (.loop σc xc φc i j cur) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h12, h13, hax, hS14, hB15, hal, hneed, harea, hlo, htop,
    hji, hin, hmod, hrep, hgeo, hext, hφ, hext_pk, hcur, hacc, hbuf, hbacc⟩ := hpre
  have hb := t_of_s hsp
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; exact sub40_toNat ht40
  have hok := hrep.1
  obtain ⟨hc0, hc3, hc32⟩ := live_facts hok hcur
  obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.1 hcur
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hrB : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := RdOK.of_wr (hB ▸ hacc.1.2.1)
  have hj0 : s.regs.rax.toBitVec.toNat < xc.img.us.length := by omega
  have hj2 : s.regs.rax.toBitVec.toNat + 2 < xc.img.us.length := by omega
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [hb] at hsr hsw
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗
    ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec xc.img.us) ∗ ((KRest V y.S y.B xc ∗
      KnotWords y.S y.lim φc y.e ∗ BufCells y.a.buf y.a.vs ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))) ?_ ?_
  · rw [frame_rel hb, ← hsp, kcells_split, hB]
    xent
  simp only [FrameS]
  have hno : y.a.buf.toNat + 4 * y.a.vs.length < 2 ^ 64 := hbuf.2.1
  have hn32 : y.a.vs.length < 2 ^ 32 := hbuf.2.2.1
  have hlen' : (hs y.a.vs).length = y.a.vs.length := Mdl.hs_length _
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; bv_omega] at this
  have hwf := hok.wf
  have hlb := buf_live hbuf hext
  xrun hk
  ·
    have hne : (s.regs.r12.toBitVec == s.regs.rbp.toBitVec) = false := by assumption
    have h7 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rax.toBitVec.toNat 0#32)) = 7#32 := by
      assumption
    rw [hax, tag_val hok hv] at h7
    obtain ⟨ty, b, rfl⟩ := tag_eq7 h7
    obtain ⟨hty, hbh, hlive'⟩ := forall_kids hwf hv
    have hV : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = b := by
      rw [hax]; exact unit_val (forall_unit hok hv) (by omega)
    have hni : i ≠ y.a.vs.length := by have := bv_ne hne; rw [h12, hbp] at this; exact this
    have hil : i < (hs y.a.vs).length := by omega
    xcut (.loop σc xc φc (i + 1) j b)
    · refine ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, ?_, h13, hV, hS14, hB15, hal, hneed, harea, hlo, htop,
        by omega, by omega, ?_, hrep, hgeo, hext, hφ, hext_pk, hlive', hacc, hbuf, hbacc⟩
      · show (s.regs.r12.toBitVec + 1#64).toNat = i + 1
        rw [BitVec.toNat_add, h12]; simp only [BitVec.toNat_ofNat]; omega
      · rw [hmod, List.drop_eq_getElem_cons hil, Mdl.piRem_pi hv, Mdl.accOf_succ hji hil]
    · rw [frame_rel hb, ← hsp, kcells_split]
      rw [← hB] at hm
      simp only [FrameS]
      xsep hm
    · show 2 * (y.a.vs.length - (i + 1)) + (i + 1 - j) < 2 * (y.a.vs.length - i) + (i - j)
      omega
  ·
    have heq : s.regs.r12.toBitVec = s.regs.rbp.toBitVec := by assumption
    have hin' : i = y.a.vs.length := by have := congrArg BitVec.toNat heq; rw [h12, hbp] at this; exact this
    have hi32 : i < 2 ^ 32 := by omega
    wcallK2 hir with (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim, rangeArg cur y.a.buf y.a.vs j i⟩ :
      KArgs V RangeA) (frame := F1)
    case hmem =>
      simp only [KAt, kcells_split]
      rw [← hB, buf_split_at (cur := cur) hji hin hno]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      exact range_facts hwf hbuf hext hcur hji hin (zext32 hax hc32) (top_eq hbx h12 hi32)
        (len_eq h12 h13 hji) rfl
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; omega
    case htop => show φc ≤ fuelTop; omega
    case hlo => exact hlo
    case hneed => show y.lo.toNat + ndr + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc
    case hxacc => exact range_acc hji hin hno hbacc
    case harea => exact harea8
    case hal => exact hal0
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt]
      obtain ⟨hr1, hl1⟩ := hres1
      obtain ⟨-, -, hv32⟩ := live_facts hrep1.1 hl1
      have hφ1' : φ1 ≤ φc := hφ1
      xrun hk
      xend
      refine rmC.out_ret V (some v1) σ1 x1 φ1 ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
        ⟨?_, ⟨zext32 hr1 hv32, hl1⟩, hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩ ?_
      · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
        rw [hb]; bv_omega
      · rw [hmod, List.drop_eq_nil_of_le (by omega)]
        exact Mdl.piRem_end (range_model hpol hji hin hok.wf2 hlb hm1)
      · rw [hb]
        refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
          (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
          (A := KCells V y.S y.B x1) (B := KnotWords y.S y.lim φ1 y.e)
          (C := (piResidualSig (ndr + 48)).xcells y.a) (by rw [← hb]; omega) (by omega)
          (SepProp.Satisfies.mono ?_ hm)
        simp only [piResidualSig]
        rw [buf_split_at (cur := cur) hji hin hno]
        xent
  ·
    have hne : (s.regs.r12.toBitVec == s.regs.rbp.toBitVec) = false := by assumption
    have h1 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rax.toBitVec.toNat 0#32)) = 1#32 := by
      assumption
    have hnj : (s.regs.r12.toBitVec == s.regs.r13.toBitVec) = false := by assumption
    rw [hax, tag_val hok hv] at h1
    obtain ⟨jj, rfl⟩ := tag_eq1 h1
    have hni : i ≠ y.a.vs.length := by have := bv_ne hne; rw [h12, hbp] at this; exact this
    have hij : i ≠ j := by have := bv_ne hnj; rw [h12, h13] at this; exact this
    have hil : i < (hs y.a.vs).length := by omega
    have hi32 : i < 2 ^ 32 := by omega
    wcallK2 hir with (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim, rangeArg cur y.a.buf y.a.vs j i⟩ :
      KArgs V RangeA) (frame := F1)
    case hmem =>
      simp only [KAt, kcells_split]
      rw [← hB, buf_split_at (cur := cur) hji hin hno]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      exact range_facts hwf hbuf hext hcur hji hin (zext32 hax hc32) (top_eq hbx h12 hi32)
        (len_eq h12 h13 hji) rfl
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; omega
    case htop => show φc ≤ fuelTop; omega
    case hlo => exact hlo
    case hneed => show y.lo.toNat + ndr + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc
    case hxacc => exact range_acc hji hin hno hbacc
    case harea => exact harea8
    case hal => exact hal0
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt]
      obtain ⟨hr1, hl1⟩ := hres1
      obtain ⟨-, -, hv32⟩ := live_facts hrep1.1 hl1
      have hφ1' : φ1 ≤ φc := hφ1
      xrun hk
      xcut (.loop σ1 x1 φ1 i i v1)
      · refine ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hbp, h12, h12, zext32 hr1 hv32, hS14, hB15,
          hal, hneed, harea, hlo, htop, Nat.le_refl _, hin, ?_, hrep1, hgeo.trans hgeo1, hext.trans hext1,
          Nat.le_trans hφ1' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hl1, hacc.of_geom hgeo1, hbuf, hbacc⟩
        rw [hmod, List.drop_eq_getElem_cons hil, Mdl.accOf_self,
          Mdl.piRem_bvar_cons hv (Mdl.accOf_ne_nil (by omega) (by omega))
            (range_model hpol hji hin hok.wf2 hlb hm1)]
      · rw [frame_rel hb, ← hsp, buf_split_at (cur := cur) hji hin hno]
        simp only [FrameS]
        xsep hm
      · show 2 * (y.a.vs.length - i) + (i - i) < 2 * (y.a.vs.length - i) + (i - j)
        omega
  ·
    have hne : (s.regs.r12.toBitVec == s.regs.rbp.toBitVec) = false := by assumption
    have h7 : (BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rax.toBitVec.toNat 0#32)) == 7#32) =
      false := by assumption
    have h1 : (BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rax.toBitVec.toNat 0#32)) == 1#32) =
      false := by assumption
    rw [hax, tag_val hok hv] at h7 h1
    have hni : i ≠ y.a.vs.length := by have := bv_ne hne; rw [h12, hbp] at this; exact this
    have hil : i < (hs y.a.vs).length := by omega
    xend
    refine rmC.out_ret V none σc xc φc ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨?_, rfl, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [hb]; bv_omega
    · rw [hmod, List.drop_eq_getElem_cons hil]
      exact Mdl.piRem_other hv (tag_ne7 h7) (tag_ne1 h1)
    · rw [hb]
      refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
        (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
        (A := KCells V y.S y.B xc) (B := KnotWords y.S y.lim φc y.e)
        (C := (piResidualSig (ndr + 48)).xcells y.a) (by rw [← hb]; omega) (by omega)
        (SepProp.Satisfies.mono ?_ hm)
      simp only [piResidualSig, kcells_split]
      rw [← hB]
      xent
  ·
    have hne : (s.regs.r12.toBitVec == s.regs.rbp.toBitVec) = false := by assumption
    have h1 : BitVec.setWidth 32 (BitVec.setWidth 8 (xc.img.us.getD s.regs.rax.toBitVec.toNat 0#32)) = 1#32 := by
      assumption
    have hij : s.regs.r12.toBitVec = s.regs.r13.toBitVec := by assumption
    rw [hax, tag_val hok hv] at h1
    obtain ⟨jj, rfl⟩ := tag_eq1 h1
    have hni : i ≠ y.a.vs.length := by have := bv_ne hne; rw [h12, hbp] at this; exact this
    have hij' : i = j := by have := congrArg BitVec.toNat hij; rw [h12, h13] at this; exact this
    have hil : i < (hs y.a.vs).length := by omega
    xend
    refine rmC.out_ret V none σc xc φc ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨?_, rfl, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [hb]; bv_omega
    · rw [hmod, List.drop_eq_getElem_cons hil, ← hij', Mdl.accOf_self]
      exact Mdl.piRem_bvar_nil hv
    · rw [hb]
      refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
        (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
        (A := KCells V y.S y.B xc) (B := KnotWords y.S y.lim φc y.e)
        (C := (piResidualSig (ndr + 48)).xcells y.a) (by rw [← hb]; omega) (by omega)
        (SepProp.Satisfies.mono ?_ hm)
      simp only [piResidualSig, kcells_split]
      rw [← hB]
      xent

/-- **`pi_residual` meets its contract** (code form): wherever `code` is placed, from `inst_rev_range_m`'s knot form
with need `ndr` and the memo policy of the bulk walk (`hpol`), `pi_residual` meets
`piResidualK V (ndr + 48)`. -/
theorem pi_residual_meets_code {k : Nat} (hk : XInfixAt code k) {ndr : Nat} (hpol : Mdl.InstRevPolicyF2)
    (hir : (instRevRangeK V ndr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m")) :
    (piResidualK V (ndr + 48)).Meets 0 (Kraken.Labels.label! "pi_residual") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V ndr y R ra t).runs_label
    (fun
      | .entry => r_entry V hk ndr y R ra t
      | .loop σc xc φc i j cur => r_loop V hk hpol hir y R ra t σc xc φc i j cur)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
      hstk.ret (by omega)⟩ hmem

theorem pi_residual_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pi_residual k) {ndr : Nat}
    (hpol : Mdl.InstRevPolicyF2)
    (hir : (instRevRangeK V ndr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m")) :
    (piResidualK V (ndr + 48)).Meets 0 (Kraken.Labels.label! "pi_residual") :=
  pi_residual_meets_code V (code_eq_text ▸ hk) hpol hir

end ConLecheX86.F2.Prove.F7.IotaB.PiRes
