import ConLecheX86.F2.Prove.F7.ReduceNat
import ConLecheX86.F2.Prove.F7.ReduceNatALit55
import ConLecheX86.F2.Prove.F7.ReduceNatBLit
import ConLecheX86.F2.Prove.F7.ReduceNatTop
import ConLecheX86.F2.Prove.F7.LoopC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open Kraken.X64.Parser
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ReduceNat
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.ReduceNat

open ConLecheX86.Prove.F7.RecEtaTele (any_drop zext32 to_any2)
open ConLecheX86.F2.Prove.F7.Loop (NatTwo natTwoC)
open ConLecheX86.Link.Head (natTwoHF2)

/-! ## The code from `reduce_nat__two` on -/

/-- `reduce_nat__two:` (22 instructions). -/
def b0t : Program := ⸨prog|
reduce_nat__two:
  movl 12(%r15,%rcx,4), %edx
  cmpq $0, 8(%r15,%rdx,4)
  jne reduce_nat__none
  movl 8(%r15,%rcx,4), %edx
  movzbl 20(%r15,%rdx,4), %eax
  andl $31, %eax
  subl $8, %eax
  jbe reduce_nat__none
  cmpl $14, %eax
  ja reduce_nat__byte
  subl $1, %eax
  movl %ebx, %edi
  movl %eax, %ebx
  movq %r12, %rsi
  callq whnf
  cmpb $9, (%r15,%rax,4)
  je reduce_nat__a_lit
  cmpl 8472(%r14), %eax
  jne reduce_nat__none
  xorl %edi, %edi
  callq st_mk_natlit⸩

/-- The blocks from `reduce_nat__two` on. -/
def codeTwo : Program := b0t ++ b1 ++ ConLecheX86.Prove.F7.ReduceNat.b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

theorem codeTwo_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt codeTwo k' := by
  have e : ∃ pre, code = pre ++ codeTwo := ⟨b0 ++ b0f.take 16, by rfl⟩
  obtain ⟨pre, e⟩ := e
  rw [e] at hk
  exact ⟨_, hk.append_right⟩

/-! ## The model -/

section Model
variable {k : KnotH} {fe : EnvV}

theorem tw_lv {d c a b n us : Nat} {σ : RState} (hv : σ.store.viewE? c = some (.const n us)) (hl : σ.store.viewLs? us ≠ some []) :
    natTwoHF2 k fe d c a b σ = .ok (none, σ) := by
  unfold natTwoHF2
  refine view_bind hv ?_
  rm_simp [levelsNilQH, hl]

theorem tw_go {d c a b n us : Nat} {op : NatBinOp} {σ : RState} (hv : σ.store.viewE? c = some (.const n us)) (hl : σ.store.viewLs? us = some [])
    (ho : natBinOpOfH? fe n = some op) : natTwoHF2 k fe d c a b σ = bTail k fe d a b op σ := by
  unfold natTwoHF2
  rw [view_bind_eq hv]; dsimp only
  unfold bTail
  simp only [← bin_eq fe]
  rm_simp [levelsNilQH, hl, ho]
  rfl

end Model

/-! ## The cuts -/

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (nr : Nat)

/-- The model's run of the whole function, at a cut. -/
abbrev twM (f : Nat) (x : KArgs V NatTwo) : RM (Option Handle) := natTwoHF2 (K x.fe f x.e) x.fe x.a.d x.a.c x.a.a x.a.b

inductive Cut2 (V : KView) where
  | entry
  | two
  | aLit (σc : RState) (xc : KImg V) (φc : Nat) (op : NatBinOp) (b h1 n1 : Nat)
  | bLit (σc : RState) (xc : KImg V) (φc : Nat) (op : NatBinOp) (h1 n1 h2 n2 : Nat)

/-- What holds at every cut but the entry, besides the memory. -/
def CPre2 (f : Nat) (x : KArgs V NatTwo) (t : MachineData) (σc : RState) (xc : KImg V) (φc : Nat)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.r12.toBitVec.toNat = x.a.d ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ f ∧ x.φ ≤ fuelTop ∧
  KRep V x.fe xc σc ∧ KGeom V x.x xc ∧ x.σ.store.Ext σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧ KAcc V x.S x.B xc

def cuts2 (f : Nat) (x : KArgs V NatTwo) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut2 V) where
  lab
    | .entry => "reduce_nat2" | .two => "reduce_nat__two" | .aLit .. => "reduce_nat__a_lit" | .bLit .. => "reduce_nat__b_lit"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (natTwoC V K nr f).args x s ∧ (natTwoC V K nr f).acc x s
    | .two => fun s => CPre2 V f x t x.σ x.x x.φ s ∧ s.regs.rcx.toBitVec.toNat = x.a.c ∧ s.regs.rbx.toBitVec.toNat = x.a.a ∧
        s.regs.rbp.toBitVec.toNat = x.a.b ∧ LiveE x.σ.store x.a.a ∧ LiveE x.σ.store x.a.b ∧
        ∃ nm us, x.σ.store.viewE? x.a.c = some (.const nm us) ∧ (natBinOpOfH? x.fe nm).isSome
    | .aLit σc xc φc op b h1 n1 => fun s => CPre2 V f x t σc xc φc s ∧
        s.regs.rax.toBitVec.toNat = h1 ∧ σc.store.viewE? h1 = some (.natLit n1) ∧
        s.regs.rbx.toBitVec.toNat = op.ctorIdx ∧ s.regs.rbp.toBitVec.toNat = b ∧ LiveE σc.store b ∧
        twM V K f x x.σ = aRest (K x.fe f x.e) x.fe x.a.d b op n1 σc
    | .bLit σc xc φc op h1 n1 h2 n2 => fun s => CPre2 V f x t σc xc φc s ∧
        s.regs.rax.toBitVec.toNat = h2 ∧ σc.store.viewE? h2 = some (.natLit n2) ∧
        s.regs.rbx.toBitVec.toNat = op.ctorIdx + h1 * 2 ^ 32 ∧ σc.store.viewE? h1 = some (.natLit n1) ∧
        twM V K f x x.σ = bRest x.fe op n1 n2 σc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells V x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .two => fun _ => SepProp.Satisfies (FrameC ra t ∗
        ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗ R))
    | .aLit _ xc φc .. | .bLit _ xc φc .. => fun _ => SepProp.Satisfies (FrameC ra t ∗
        ((KCells V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 4
    | .two => fun _ => 3
    | .aLit .. => fun _ => 2
    | .bLit .. => fun _ => 1

/-- A callee's give-up is `reduce_nat2`'s. -/
theorem two_end_of {f : Nat} {x : KArgs V NatTwo} {R : SepProp} {ra : Int64} {t t' st : MachineData} {pc : Int64}
    (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t')
    (hm : st.dmem ⊨ anyHeap ∗ R) : (natTwoC V K nr f).Outcome 0 x R ra t ⟨st, pc⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 hk, hm⟩

/-- A return: the saved words and the return cell back into the stack area. -/
theorem ret_out2 {f : Nat} {x : KArgs V NatTwo} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Option Handle) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hsp : s.regs.rsp = t.regs.rsp) (h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : twM V K f x x.σ = .ok (v, σ') ∧
      resOH v σ' st.noMem ∧ KRep V x.fe x' σ' ∧ KGeom V x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ memRegion s.regs.rsp.toBitVec 8 ∗ ((KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗
      (memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
        (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat))))) ∗ R)) :
    (natTwoC V K nr f).Outcome 0 x R ra t ⟨st, ra⟩ := by
  have h : (rmC V { regs := NatTwo.regs, res := ConLecheX86.Prove.F7.resOH, need := nr }
      (fun x fe e => natTwoHF2 (K fe f e) fe x.d x.c x.a x.b) f).Outcome 0 x R ra t ⟨st, ra⟩ := by
    refine rmC.out_ret V v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept hres ?_
    rw [← hsp, frame3 h24]
    exact Satisfies.mono hP hm
  exact h

/-! ## The regions -/

set_option maxHeartbeats 8000000 in
theorem r2_aLit {kk : Nat} (hk : XInfixAt codeTwo kk) (hV : RnView V) (nd : Nat) (hnd : nd ≤ 65536)
    (hMk : (mkNatLitK V nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (f : Nat) (hKB : KnotBelow V K (f + 1)) (x : KArgs V NatTwo) (R : SepProp) (ra : Int64) (t : MachineData)
    (σc : RState) (xc : KImg V) (φc : Nat) (op : NatBinOp) (b h1 n1 : Nat) :
    (cuts2 V K nr f x R ra t).Region ((natTwoC V K nr f).Outcome 0 x R ra t) (.aLit σc xc φc op b h1 n1) := by
  xenter hk
  obtain ⟨⟨hsp24, hdf, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep, hG, hX, hΦ, hX_pk,
    hacc⟩, hax, hvh1, hbx, hbp, hbl, hM⟩ := hpre
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := t_rsp hsp24
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hl1 : (σc.store.viewE? h1).isSome = true := by rw [hvh1]; rfl
  have hh1 : h1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 (show LiveE σc.store h1 from hl1)
  have hb32 : b < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 (show LiveE σc.store b from hbl)
  have hop : op.ctorIdx < 2 ^ 32 := by have := ctorIdx_le op; omega
  have h32 : 32 ≤ t.regs.rsp.toBitVec.toNat := by have : cStackSlack = 1048576 := rfl; omega
  have h24t : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by have : cStackSlack = 1048576 := rfl; omega
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp24, sub24_8 _ h32]; exact harea.below (by have : cStackSlack = 1048576 := rfl; omega)
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp24]; exact sub24_al _ (by omega) hal
  have hneedC : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hsp24, sub24_nat _ (by omega)]; have : cStackSlack = 1048576 := rfl; omega
  have hfr : StackAt 24 t.regs.rsp.toBitVec := harea.guard h24t
  obtain ⟨hfrR0, hfrW0⟩ := hfr
  have hfrR : RdOK s.regs.rsp.toBitVec (24 + 8) := by rw [hsp24]; exact hfrR0
  have hfrW : WrOK s.regs.rsp.toBitVec (24 + 8) := by rw [hsp24]; exact hfrW0
  have hbx1 : (s.regs.rbx.toBitVec ||| s.regs.rax.toBitVec <<< 32).toNat = op.ctorIdx + h1 * 2 ^ 32 :=
    or_shl32 hbx hax hop hh1
  simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← hsp24, ht, ← h14', ← h15']
  xrun hk
  rw [h14', h15']
  xcallK2 (hKB f (Nat.lt_succ_self f)).whnf with (re V x xc σc φc (⟨b, x.a.d⟩ : HD)) (frame := F1)
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs => exact ⟨zext32 hbp hb32, hr12, hbl⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hΦ hφn
  case htop => exact Nat.le_trans hΦ hφt
  case hlo => exact hlo
  case hneed =>
    show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
    have := hneedC; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact hareaC
  case hal => exact halC
  case hdf => exact hdf
  case hend =>
    intro ra' a' s'' hg hm'
    refine Runs.done (Or.inl (two_end_of V K nr hg ?_ ?_ ?_
      (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
    · simp only [callEntry, X86WP.set64_rsp]; exact h14
    · simp only [callEntry, X86WP.set64_rsp]; exact h15
    · simp only [Kept, callEntry]; exact hkept
  case hret =>
    intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeom2 hext2 hφ2 hext2_pk
    simp only [re] at hm2 hrep2 hgeom2 hext2 hφ2 hext2_pk
    have hax2 : s2.regs.rax.toBitVec.toNat = w := hres2.1
    obtain ⟨vw, hvw⟩ := Option.isSome_iff_exists.mp hres2.2
    have hok2 := hrep2.1
    have hw32 : w < 2 ^ 32 := (live_facts2 hok2 hvw).2.2.2.2
    have hw3 : w + 3 ≤ x2.img.us.length := viewE_span hok2 hvw
    have hG2 : KGeom V x.x x2 := hG.trans hgeom2
    have hacc2 : KAcc V x.S x.B x2 := hacc.of_geom hgeom2
    have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
      rw [h15']; exact RdOK.of_wr hacc2.1.2.1
    have hH2 : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x2.hs.length) := by
      rw [h14']; exact hacc2.2.2.2.1
    have hax2' : s2.regs.rax.toBitVec.toNat < x2.img.us.length := by
      simp only [Handle] at hw3 hax2 ⊢; omega
    have hF2 := hV x.fe x2 σ2 hrep2
    obtain ⟨us0', hz70', hl0'⟩ := hF2.2.1
    have h70' : 70 < x2.hs.length := slot70 hok2.wf hz70'
    have hR70 : RdOK (s.regs.r14.toBitVec + 8472#64) 4 := RdOK.within hH2 (by rw [hs_off70]; omega)
    have hX2 : x.σ.store.Ext σ2.store := hX.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk)
    have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ
    have hvh1' : σ2.store.viewE? h1 = some (.natLit n1) := hext2.viewE? hvh1
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
    rw [← h14', ← h15']
    xrun hk
    ·
      have h9 : BitVec.setWidth 8 (x2.img.us.getD s2.regs.rax.toBitVec.toNat 0#32) = 9#8 := by assumption
      rw [hax2] at h9
      obtain ⟨n, rfl⟩ := (tag_natLit_iff vw).mp (tag8_eq hok2.arena hvw h9)
      have hMb : twM V K f x x.σ = bRest x.fe op n1 n σ2 := by rw [hM]; exact a_mid hm2 (raw_lit hvw)
      xcut (.bLit σ2 x2 φ2 op h1 n1 w n)
      · exact ⟨⟨hsp24, rfl, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep2, hG2, hX2,
          hΦ2, hX2_pk, hacc2⟩, hax2, hvw, hbx1, hvh1', hMb⟩
      · simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← hsp24, ht, off24_16, off24_8, ← h14', ← h15']
        xsep hm
    ·
      have h70e : BitVec.setWidth 32 s2.regs.rax.toBitVec = x2.hs.getD 70 0#32 := by assumption
      have hwz : w = (x2.hs.getD 70 0#32).toNat := eq_of_sw32 hax2 hw32 h70e
      rw [h14', h15']
      xcallK2 hMk with (re V x x2 σ2 φ2 (⟨0⟩ : N1)) (frame := F3)
      case hmem =>
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
        xent
      case h14 => exact h14'
      case h15 => exact h15'
      case hregs => first | rfl | simp [N1.regs]
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hΦ2 hφt
      case htop => exact Nat.le_trans hΦ2 hφt
      case hlo => exact hlo
      case hneed => exact hneedC
      case hacc => exact hacc2
      case hxacc => trivial
      case harea => exact hareaC
      case hal => exact halC
      case hdf => rfl
      case hend =>
        intro ra' a' s'' hg hm'
        refine Runs.done (Or.inl (two_end_of V K nr hg ?_ ?_ ?_
          (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
        · simp only [callEntry, X86WP.set64_rsp]; exact h14
        · simp only [callEntry, X86WP.set64_rsp]; exact h15
        · simp only [Kept, callEntry]; exact hkept
      case hret =>
        intro s3 z σ3 x3 φ3 hm3 hres3 hrep3 hgeom3 hext3 hφ3 hext3_pk
        simp only [re] at hm3 hrep3 hgeom3 hext3 hφ3 hext3_pk
        have hr0 : rawNatLitH?F2 x.fe w σ2 = .ok (some 0, σ3) := raw_zero_of_eq hF2 hwz hm3
        have hMb : twM V K f x x.σ = bRest x.fe op n1 0 σ3 := by rw [hM]; exact a_mid hm2 hr0
        have hvz : σ3.store.viewE? z = some (.natLit 0) := mkNatLit_view hok2.wf hm3
        have hax3 : s3.regs.rax.toBitVec.toNat = z := hres3.1
        have hG3 : KGeom V x.x x3 := hG2.trans hgeom3
        have hacc3 : KAcc V x.S x.B x3 := hacc.of_geom (hgeom2.trans hgeom3)
        have hvh1'' : σ3.store.viewE? h1 = some (.natLit n1) := hext3.viewE? hvh1'
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
        rw [← h14', ← h15']
        xrun hk
        xcut (.bLit σ3 x3 φ3 op h1 n1 z 0)
        · exact ⟨⟨hsp24, rfl, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep3, hG3,
            hX2.trans hext3, Nat.le_trans hφ3 hΦ2, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk), hacc3⟩, hax3, hvz, hbx1, hvh1'', hMb⟩
        · simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          rw [← hsp24, ht, off24_16, off24_8, ← h14', ← h15']
          xsep hm
    ·
      have h9n : (BitVec.setWidth 8 (x2.img.us.getD s2.regs.rax.toBitVec.toNat 0#32) == 9#8) = false := by
        assumption
      have h70n : (BitVec.setWidth 32 s2.regs.rax.toBitVec == x2.hs.getD 70 0#32) = false := by assumption
      rw [hax2] at h9n
      have hnl : ∀ n, vw ≠ .natLit n := by
        intro n he
        exact absurd ((tag_natLit_iff vw).mpr ⟨n, he⟩) (tag8_ne hok2.arena hvw h9n)
      have hne : w ≠ (x2.hs.getD 70 0#32).toNat := ne_of_sw32 hax2 hw32 h70n
      have hrn : rawNatLitH?F2 x.fe w σ2 = .ok (none, σ2) := raw_none_of_ne hF2 hok2.wf hvw hnl hne
      xend
      refine ret_out2 V K nr none σ2 x2 φ2 (s := t) rfl h24t ?_ rfl ?_ hkept
        ⟨by rw [hM]; exact a_none hm2 hrn, rfl, hrep2, hG2, hX2, hΦ2, hX2_pk⟩ hm ?_
      · exact rsp_ret hsp24
      · exact ⟨rfl, rfl, rfl, h13, h14, h15⟩
      · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← hsp24, ht, off24_16, off24_8, ← h14', ← h15']
        xent

set_option maxHeartbeats 8000000 in
theorem r2_bLit {kk : Nat} (hk : XInfixAt codeTwo kk) (nd : Nat) (hnd : nd ≤ 65536)
    (hBin : (binopK V nd).Meets 0 (Kraken.Labels.label! "nat_binop"))
    (f : Nat) (x : KArgs V NatTwo) (R : SepProp) (ra : Int64) (t : MachineData)
    (σc : RState) (xc : KImg V) (φc : Nat) (op : NatBinOp) (h1 n1 h2 n2 : Nat) :
    (cuts2 V K nr f x R ra t).Region ((natTwoC V K nr f).Outcome 0 x R ra t) (.bLit σc xc φc op h1 n1 h2 n2) := by
  xenter hk
  obtain ⟨⟨hsp24, hdf, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep, hG, hX, hΦ, hX_pk,
    hacc⟩, hax, hvh2, hbx, hvh1, hM⟩ := hpre
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := t_rsp hsp24
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hl2 : (σc.store.viewE? h2).isSome = true := by rw [hvh2]; rfl
  have hh2 : h2 < 2 ^ 32 := (show LiveE σc.store h2 from hl2).lt32 hok.wf
  have hn1 : σc.store.node? h1 = some (.e (.natLit n1)) := ConLecheX86.Prove.F5.Spine.node_of_viewE hvh1
  have hn2 : σc.store.node? h2 = some (.e (.natLit n2)) := ConLecheX86.Prove.F5.Spine.node_of_viewE hvh2
  have hop : op.ctorIdx < 2 ^ 32 := by have := ctorIdx_le op; omega
  have h32 : 32 ≤ t.regs.rsp.toBitVec.toNat := by have : cStackSlack = 1048576 := rfl; omega
  have h24t : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by have : cStackSlack = 1048576 := rfl; omega
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp24, sub24_8 _ h32]; exact harea.below (by have : cStackSlack = 1048576 := rfl; omega)
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp24]; exact sub24_al _ (by omega) hal
  have hneedC : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hsp24, sub24_nat _ (by omega)]; have : cStackSlack = 1048576 := rfl; omega
  have hfr : StackAt 24 t.regs.rsp.toBitVec := harea.guard h24t
  obtain ⟨hfrR0, hfrW0⟩ := hfr
  have hfrR : RdOK s.regs.rsp.toBitVec (24 + 8) := by rw [hsp24]; exact hfrR0
  have hfrW : WrOK s.regs.rsp.toBitVec (24 + 8) := by rw [hsp24]; exact hfrW0
  simp only [FrameC, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← hsp24, ht, ← h14', ← h15']
  xrun hk
  rw [h14', h15']
  xcallK2 hBin with (re V x xc σc φc (⟨op, h1, n1, h2, n2⟩ : BinA)) (frame := F0)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, re]
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs => exact ⟨lo32 hbx hop, shr32_hi hbx hop, zext32 hax hh2, hn1, hn2⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hΦ hφt
  case htop => exact Nat.le_trans hΦ hφt
  case hlo => exact hlo
  case hneed => exact hneedC
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact hareaC
  case hal => exact halC
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s'' hg hm'
    exact Runs.done (Or.inl (two_end_of V K nr hg h14 h15 hkept (any_drop hm' (by xent))))
  case hret =>
    intro s2 r σ2 x2 φ2 hm2 hres2 hrep2 hgeom2 hext2 hφ2 hext2_pk
    simp only [re] at hm2 hrep2 hgeom2 hext2 hφ2 hext2_pk
    have hMr : twM V K f x x.σ = .ok (some r, σ2) := hM.trans (b_rest_ok hm2)
    have hax2 : s2.regs.rax.toBitVec.toNat = r := hres2.1
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, re]
    rw [← h14', ← h15']
    xrun hk
    xend
    refine ret_out2 V K nr (some r) σ2 x2 φ2 (s := t) rfl h24t ?_ rfl ?_ hkept
      ⟨hMr, ⟨hax2, hres2.2⟩, hrep2, hG.trans hgeom2, hX.trans hext2, Nat.le_trans hφ2 hΦ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk)⟩ hm ?_
    · exact rsp_ret hsp24
    · exact ⟨rfl, rfl, rfl, h13, h14, h15⟩
    · simp only [KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← hsp24, ht, off24_16, off24_8, ← h14', ← h15']
      xent

set_option maxHeartbeats 8000000 in
/-- The binary arm from the constant's level list on. -/
theorem r2_two {kk : Nat} (hk : XInfixAt codeTwo kk) (hV : RnView V) (nd : Nat) (hnd : nd ≤ 65536)
    (hMk : (mkNatLitK V nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (f : Nat) (hKB : KnotBelow V K (f + 1)) (x : KArgs V NatTwo) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 V K nr f x R ra t).Region ((natTwoC V K nr f).Outcome 0 x R ra t) .two := by
  xenter hk
  obtain ⟨hC, hrcx, hrbx, hrbp, haal, hbl, cn, usv, hv2, hopS⟩ := hpre
  obtain ⟨op0, hop0⟩ := Option.isSome_iff_exists.mp hopS
  obtain ⟨hsp24, hdf, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep, -, -, -, -,
    hacc⟩ := hC
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := t_of_s hsp24
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hwf := hok.wf
  obtain ⟨htag2, hfl2, hf21, hf22, hf232⟩ := live_facts2 hok hv2
  have hu2 := Node.units_pos (Node.e (NodeE.const cn usv))
  have hrcx' : s.regs.rcx.toBitVec.toNat < x.x.img.us.length := by omega
  have haa32 : x.a.a < 2 ^ 32 := (show LiveE x.σ.store x.a.a from haal).lt32 hwf
  have hsl : cStackSlack = 1048576 := rfl
  have h32 : 32 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have h24t : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp24, sub24_8 _ h32]; exact harea.below (by omega)
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp24]; exact sub24_al _ (by omega) hal
  have hneedC : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hsp24, sub24_nat _ (by omega)]; omega
  obtain ⟨hfrR0, hfrW0⟩ : StackAt 24 t.regs.rsp.toBitVec := harea.guard h24t
  have hfrR : RdOK s.regs.rsp.toBitVec (24 + 8) := by rw [hsp24]; exact hfrR0
  have hfrW : WrOK s.regs.rsp.toBitVec (24 + 8) := by rw [hsp24]; exact hfrW0
  have hB0 : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [h15']; exact RdOK.of_wr hacc.1.2.1
  have hH0 : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x.x.hs.length) := by
    rw [h14']; exact hacc.2.2.2.1
  simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← hsp24, ht, ← h14', ← h15']
  have hpk2 : u64At x.x.img.us (x.a.c + 2) = pack cn usv := hfl2
  obtain ⟨⟨nv, hcn⟩, ⟨ls, hus⟩⟩ := const_kids hwf hv2
  obtain ⟨-, hcn6, hcn32⟩ := name_facts hok hcn
  obtain ⟨-, hus4, hus32, -, -⟩ := ls_facts hok hus
  obtain ⟨hu2c, hu3c⟩ := u64At_pack hpk2 hcn32 hus32
  have h8u : (Node.e (NodeE.const cn usv)).units = 8 := by
    first | rfl | simp [Node.units, Node.small, Node.words]
  rw [h8u] at hf22
  have hrcx8 : s.regs.rcx.toBitVec.toNat + 8 ≤ x.x.img.us.length := by omega
  xrun hk
  have hrdx : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 3) 0#32)).toNat = usv := by
    rw [hrcx]; exact unit_val hu3c hus32
  generalize BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 3) 0#32) = rU at hrdx ⊢
  have hrU4 : rU.toNat + 4 ≤ x.x.img.us.length := by omega
  xstep
  ·
    rename_i hz0
    have hlsne : ls ≠ [] := ls_ne_nil_of_nz hok hus hrdx hz0
    clear hz0
    have hnn : x.σ.store.viewLs? usv ≠ some [] := by
      rw [hus]; exact fun he => hlsne (Option.some.inj he)
    xrun hk
    xend
    refine ret_out2 V K nr none x.σ x.x x.φ (s := t) rfl h24t ?_ hdf ?_ hkept
      ⟨tw_lv hv2 hnn, rfl, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
    · exact be_rsp_ret hsp24
    · exact ⟨rfl, rfl, rfl, h13, h14, h15⟩
    · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← hsp24, ht, be_off24_16, be_off24_8, ← h14', ← h15']
      xent
  ·
    rename_i hz0
    have hnil : ls = [] := ls_nil_of_zero hok hus hrdx hz0
    clear hz0
    subst hnil
    have hF := hV x.fe x.x x.σ hrep
    have hrC : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = cn := by
      rw [hrcx]; exact unit_val hu2c hcn32
    generalize BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32) = rC at hrC ⊢
    have hrC6 : rC.toNat + 6 ≤ x.x.img.us.length := by omega
    have hz64 := be_flag_eq (us := x.x.img.us) hrC
    have hF32r : (u64At x.x.img.us (rC.toNat + 4) >>> 32).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
    xrun hk
    ·
      rename_i hjbe hja
      simp only [flag_val] at hjbe hja
      have h9r := fl_ge9 hF32r hjbe
      have h22r := fl_le22 hF32r h9r hja
      have h9 : 9 ≤ (u64At x.x.img.us (cn + 4) >>> 32).toNat % 32 := by rw [← hz64]; exact h9r
      have h22 : (u64At x.x.img.us (cn + 4) >>> 32).toNat % 32 ≤ 22 := by rw [← hz64]; exact h22r
      obtain ⟨op, hop, hopi⟩ := op_of_flag hF hcn
        (j := (u64At x.x.img.us (cn + 4) >>> 32).toNat % 32 - 9) (by omega) (by omega)
      have hcode9 : (BitVec.setWidth 64 (BitVec.ofNat 32
          ((u64At x.x.img.us (rC.toNat + 4) >>> 32).toNat % 32) - 9#32)).toNat = op.ctorIdx := by
        rw [flag_code9 hF32r h9r, hopi, hz64]
      have hgo : twM V K f x x.σ = bTail (K x.fe f x.e) x.fe x.a.d x.a.a x.a.b op x.σ :=
        tw_go hv2 hus hop
      simp only [flag_val]
      rw [h14', h15']
      xcallK2 (hKB f (Nat.lt_succ_self f)).whnf with (re V x x.x x.σ x.φ (⟨x.a.a, x.a.d⟩ : HD)) (frame := F1)
      case hmem =>
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
        xent
      case h14 => exact h14'
      case h15 => exact h15'
      case hregs => exact ⟨ConLecheX86.Prove.F7.RecEtaTele.zext32 hrbx haa32, hr12, haal⟩
      case hrep => exact hrep
      case hn => exact hφn
      case htop => exact hφt
      case hlo => exact hlo
      case hneed =>
        show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
        have := hneedC; omega
      case hacc => exact hacc
      case hxacc => trivial
      case harea => exact hareaC
      case hal => exact halC
      case hdf => exact hdf
      case hend =>
        intro ra' a' s'' hg hm'
        refine Runs.done (Or.inl (two_end_of V K nr hg ?_ ?_ ?_
          (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
        · simp only [callEntry, X86WP.set64_rsp]; exact h14
        · simp only [callEntry, X86WP.set64_rsp]; exact h15
        · simp only [Kept, callEntry]; exact hkept
      case hret =>
        intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeom2 hext2 hφ2 hext2_pk
        simp only [re] at hm2 hrep2 hgeom2 hext2 hφ2 hext2_pk
        have hax2 : s2.regs.rax.toBitVec.toNat = w := hres2.1
        obtain ⟨vw, hvw⟩ := Option.isSome_iff_exists.mp hres2.2
        have hok2 := hrep2.1
        obtain ⟨-, -, -, hw2, hw32⟩ := live_facts2 hok2 hvw
        have hupw := Node.units_pos (Node.e vw)
        have hacc2 : KAcc V x.S x.B x2 := hacc.of_geom hgeom2
        have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
          rw [h15']; exact RdOK.of_wr hacc2.1.2.1
        have hH2 : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x2.hs.length) := by
          rw [h14']; exact hacc2.2.2.2.1
        have hax2' : s2.regs.rax.toBitVec.toNat < x2.img.us.length := by omega
        have hF2 := hV x.fe x2 σ2 hrep2
        obtain ⟨us0', hz70', hl0'⟩ := hF2.2.1
        have h70' : 70 < x2.hs.length := slot70 hok2.wf hz70'
        have hR70 : RdOK (s.regs.r14.toBitVec + 8472#64) 4 := RdOK.within hH2 (by rw [hs_off70]; omega)
        obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hbl
        have hbl2 : (σ2.store.viewE? x.a.b).isSome = true := by rw [hext2.viewE? hvb]; rfl
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
        rw [← h14', ← h15']
        xrun hk
        ·
          rename_i h9t
          rw [hax2] at h9t
          obtain ⟨n1, rfl⟩ := (tag_natLit_iff vw).mp (tag8_eq hok2.arena hvw h9t)
          have hMa : twM V K f x x.σ = aRest (K x.fe f x.e) x.fe x.a.d x.a.b op n1 σ2 := by
            rw [hgo]; exact b_mid hm2 (raw_lit hvw)
          xcut (.aLit σ2 x2 φ2 op x.a.b w n1)
          · exact ⟨⟨hsp24, rfl, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep2,
              hgeom2, hext2, hφ2, hext2_pk, hacc2⟩, hax2, hvw, hcode9, hrbp, hbl2, hMa⟩
          · simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
            rw [← hsp24, ht, be_off24_16, be_off24_8, ← h14', ← h15']
            xsep hm
        ·
          have h70e : BitVec.setWidth 32 s2.regs.rax.toBitVec = x2.hs.getD 70 0#32 := by assumption
          have hwz : w = (x2.hs.getD 70 0#32).toNat := slot_eq hax2 hw32 h70e
          rw [h14', h15']
          xcallK2 hMk with (re V x x2 σ2 φ2 (⟨0⟩ : N1)) (frame := F3)
          case hmem =>
            simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
            xent
          case h14 => exact h14'
          case h15 => exact h15'
          case hregs => first | rfl | simp [N1.regs]
          case hrep => exact hrep2
          case hn => exact Nat.le_trans hφ2 hφt
          case htop => exact Nat.le_trans hφ2 hφt
          case hlo => exact hlo
          case hneed => exact hneedC
          case hacc => exact hacc2
          case hxacc => trivial
          case harea => exact hareaC
          case hal => exact halC
          case hdf => rfl
          case hend =>
            intro ra' a' s'' hg hm'
            refine Runs.done (Or.inl (two_end_of V K nr hg ?_ ?_ ?_
              (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
            · simp only [callEntry, X86WP.set64_rsp]; exact h14
            · simp only [callEntry, X86WP.set64_rsp]; exact h15
            · simp only [Kept, callEntry]; exact hkept
          case hret =>
            intro s3 z σ3 x3 φ3 hm3 hres3 hrep3 hgeom3 hext3 hφ3 hext3_pk
            simp only [re] at hm3 hres3 hrep3 hgeom3 hext3 hφ3 hext3_pk
            have hr0 := raw_zero_of_eq hF2 hwz hm3
            have hMa : twM V K f x x.σ = aRest (K x.fe f x.e) x.fe x.a.d x.a.b op 0 σ3 := by
              rw [hgo]; exact b_mid hm2 hr0
            have hvz : σ3.store.viewE? z = some (.natLit 0) := mkNatLit_view hok2.wf hm3
            have hax3 : s3.regs.rax.toBitVec.toNat = z := hres3.1
            have hacc3 : KAcc V x.S x.B x3 := hacc2.of_geom hgeom3
            have hbl3 : (σ3.store.viewE? x.a.b).isSome = true := by
              rw [hext3.viewE? (hext2.viewE? hvb)]; rfl
            simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
            rw [← h14', ← h15']
            xrun hk
            xcut (.aLit σ3 x3 φ3 op x.a.b z 0)
            · exact ⟨⟨hsp24, rfl, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep3,
                hgeom2.trans hgeom3, hext2.trans hext3, Nat.le_trans hφ3 hφ2, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk), hacc3⟩, hax3, hvz, hcode9, hrbp,
                hbl3, hMa⟩
            · simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
              rw [← hsp24, ht, be_off24_16, be_off24_8, ← h14', ← h15']
              xsep hm
        ·
          have h9n : (BitVec.setWidth 8 (x2.img.us.getD s2.regs.rax.toBitVec.toNat 0#32) == 9#8) = false := by
            assumption
          have h70n : (BitVec.setWidth 32 s2.regs.rax.toBitVec == x2.hs.getD 70 0#32) = false := by
            assumption
          rw [hax2] at h9n
          have hnl : ∀ n, vw ≠ .natLit n := by
            intro n he
            exact absurd ((tag_natLit_iff vw).mpr ⟨n, he⟩) (tag8_ne hok2.arena hvw h9n)
          have hne : w ≠ (x2.hs.getD 70 0).toNat := slot_ne hax2 hw32 h70n
          have hrn := raw_none_of_ne hF2 hok2.wf hvw hnl hne
          xend
          refine ret_out2 V K nr none σ2 x2 φ2 (s := t) rfl h24t ?_ rfl ?_ hkept
            ⟨by rw [hgo]; exact b_none1 hm2 hrn, rfl, hrep2, hgeom2, hext2, hφ2, hext2_pk⟩ hm ?_
          · exact be_rsp_ret hsp24
          · exact ⟨rfl, rfl, rfl, h13, h14, h15⟩
          · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
            rw [← hsp24, ht, be_off24_16, be_off24_8, ← h14', ← h15']
            xent
    ·
      exfalso
      rename_i _ hjbe _
      simp only [flag_val] at hjbe
      have h8 := fl_le8 hF32r hjbe
      rw [hz64] at h8
      have := (hF.2.2.1 cn nv hcn op0).1 hop0
      omega
    ·
      exfalso
      rename_i _ hjbe hja
      simp only [flag_val] at hjbe hja
      have h22 := fl_gt22 hF32r (fl_ge9 hF32r hjbe) hja
      rw [hz64] at h22
      have := (hF.2.2.1 cn nv hcn op0).1 hop0
      have := ctorIdx_le op0
      omega

set_option maxHeartbeats 8000000 in
/-- The prologue. -/
theorem r2_entry {kk : Nat} (hk : XInfixAt codeTwo kk) (f : Nat) (x : KArgs V NatTwo) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 V K nr f x R ra t).Region ((natTwoC V K nr f).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hregs, hrep, hφn, hφt, hlo, hneed⟩, hop⟩, ⟨hacc, -, harea⟩⟩ := hpre
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hS := hsA.state
  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14, ← h15, ← hsp]
  rw [← h14] at hS
  xrun hk
  ·
    xend
    exact two_end_of V K nr (t' := t) ⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩ rfl rfl
      ⟨rfl, rfl, rfl, rfl⟩ (to_any2 hm)
  · rename_i hguard
    have hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
    have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by
      have : cStackSlack = 1048576 := rfl; omega
    obtain ⟨hfrR, hfrW⟩ : StackAt 24 s.regs.rsp.toBitVec := harea.guard h24
    obtain ⟨hdi, hsi, hdx, hcx, hlc, hla, hlb⟩ := (hregs : NatTwo.regs x.σ x.a s)
    have hwf := hrep.1.wf
    rw [frame3 h24]
    xrun hk
    xcut .two
    · refine ⟨⟨?_, hdf, hkept, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hcx, ?_, ?_, ?_, ?_, ?_, hlo, hφn, hφt, hrep, KGeom.refl _, Store.Ext.refl _,
        Nat.le_refl _, fun _ _ _ => rfl, ⟨hsA, htA, heA, hhA, hkA⟩⟩, zext32 hdi (hlc.lt32 hwf), zext32 hsi (hla.lt32 hwf), zext32 hdx (hlb.lt32 hwf), hla, hlb, hop⟩
      · rw [← hsp]; try rfl
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
      · rw [← hsp]; exact hal
      · rw [← hsp]; exact hlim
      · rw [← hsp]; exact harea
    · simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← h14, ← h15]
      xsep hm

/-- **`reduce_nat2` meets its contract**: at every placement of the file's code, at every rank below which the knot's entries meet theirs. -/
theorem reduce_nat2_meets {k : Nat} (hk : XInfixAt code k) (hV : RnView V) (nd : Nat) (hnd : nd ≤ 65536)
    (hBin : (binopK V nd).Meets 0 (Kraken.Labels.label! "nat_binop"))
    (hMk : (mkNatLitK V nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (f : Nat) (hKB : KnotBelow V K (f + 1)) : (natTwoC V K nr f).Meets 0 (Kraken.Labels.label! "reduce_nat2") := by
  obtain ⟨k', hk⟩ := codeTwo_at hk
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts2 V K nr f x R ra t).runs_label
    (fun
      | .entry => r2_entry V K nr hk f x R ra t
      | .two => r2_two V K nr hk hV nd hnd hMk f hKB x R ra t
      | .aLit σc xc φc op b h1 n1 => r2_aLit V K nr hk hV nd hnd hMk f hKB x R ra t σc xc φc op b h1 n1
      | .bLit σc xc φc op h1 n1 h2 n2 => r2_bLit V K nr hk nd hnd hBin f x R ra t σc xc φc op h1 n1 h2 n2) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`reduce_nat2` at the text.** -/
theorem reduce_nat2_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.reduce_nat k) (hV : RnView V) (nd : Nat) (hnd : nd ≤ 65536)
    (hBin : (binopK V nd).Meets 0 (Kraken.Labels.label! "nat_binop"))
    (hMk : (mkNatLitK V nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (f : Nat) (hKB : KnotBelow V K (f + 1)) : (natTwoC V K nr f).Meets 0 (Kraken.Labels.label! "reduce_nat2") :=
  reduce_nat2_meets V K nr (code_eq_text ▸ hk) hV nd hnd hBin hMk f hKB

end
end ConLecheX86.F2.Prove.F7.ReduceNat
