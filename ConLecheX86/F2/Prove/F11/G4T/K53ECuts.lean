import ConLecheX86.F2.Prove.F11.G4T.K53ESpec
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

section MachineE

variable [XHost] (T : TierI)

/-- The cuts of `cuts` (the same labels, memories, measures), each but the entry with the image's environment as
at the entry as its last conjunct. -/
def cutsE (nd : Nat) (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_target_k53"
    | .d .. => "ib_target_k53__d"
    | .app .. => "ib_target_k53__app"
    | .names .. => "ib_target_k53__names"
    | .fls .. => "ib_target_k53__false"
    | .ret .. => "ib_target_k53__ret"
  pre
    | .entry => fun s => s = t ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (k53C T nd).args x s ∧ (k53C T nd).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .d σ2 x2 φ2 lh I' us' la ma tA w => fun s => CRegs T x t s ∧ Fix T nd x t ∧
        DOK T x σ2 x2 φ2 lh I' us' la ma tA w ∧ s.regs.rax.toBitVec.toNat = min x.a.Mc.nPc la.length ∧
        x2.env = x.x.env
    | .app lh us' la tA tj i hc σi xi φi w => fun s => CRegs T x t s ∧ Fix T nd x t ∧
        AppOK T x lh us' la tA tj i hc σi xi φi w ∧ s.regs.r12.toBitVec.toNat = i ∧
        s.regs.rax.toBitVec.toNat = hc ∧ xi.env = x.x.env
    | .names lh us' la tA tj app σi xi φi i ns w => fun s => CRegs T x t s ∧ Fix T nd x t ∧
        NamesOK T x lh us' la tA tj app σi xi φi i ns w ∧ s.regs.rcx.toBitVec.toNat = i ∧
        s.regs.rdi.toBitVec.toNat = x.a.p.k ∧ s.regs.rax.toBitVec = tj ∧
        s.regs.rsi.toBitVec = shMembers x.a.hdr + BitVec.ofNat 64 (40 * i) ∧ xi.env = x.x.env
    | .fls σ' x' φ' tp _ => fun s => CRegs T x t s ∧ Fix T nd x t ∧ EndOK T x false σ' x' φ' tp ∧
        x'.env = x.x.env
    | .ret v σ' x' φ' tp _ => fun s => CRegs T x t s ∧ Fix T nd x t ∧ EndOK T x v σ' x' φ' tp ∧
        s.regs.rax.toBitVec.toNat = v.toNat ∧ x'.env = x.x.env
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((k53C T nd).pre x t.noMem ∗ R))
    | .d _ x2 φ2 _ _ _ la ma tA w => fun s =>
        SepProp.Satisfies (DMem T x t ra R s.regs.rsp.toBitVec x2 φ2 la ma tA w)
    | .app _ _ la tA tj _ _ _ xi φi w => fun s =>
        SepProp.Satisfies (MemC T x t ra R s.regs.rsp.toBitVec xi φi tj (JApp T x la tA tj) w)
    | .names _ _ la tA tj _ _ xi φi _ ns w => fun s =>
        SepProp.Satisfies (MemC T x t ra R s.regs.rsp.toBitVec xi φi (nx tj x.a.p.k)
          (JApp T x la tA tj ∗ Lst tj ns) w)
    | .fls _ x' φ' tp w => fun s => SepProp.Satisfies (EMem T x t ra R s.regs.rsp.toBitVec x' φ' tp w)
    | .ret _ _ x' φ' tp w => fun s => SepProp.Satisfies (EMem T x t ra R s.regs.rsp.toBitVec x' φ' tp w)
  meas
    | .entry => fun _ => 2 ^ 64
    | .d .. => fun _ => 2 ^ 63
    | .app _ _ la _ _ i .. => fun _ => 2 ^ 62 + ((la.take x.a.Mc.nPc).length - i)
    | .names _ _ _ _ _ _ _ _ _ i .. => fun _ => 2 ^ 61 + (x.a.p.k - i)
    | .fls .. => fun _ => 1
    | .ret .. => fun _ => 0

end MachineE

section RegionsE

variable (T : TierI) [XHost]

set_option maxHeartbeats 8000000 in
theorem r_retE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd : Nat} (hnd : 160 ≤ nd) (x : IArgs T Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : Bool) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (tp : BitVec 64)
    (w : FrW) :
    (cutsE T nd x R ra t).Region ((k53EC T nd).Outcome 0 x R ra t) (.ret v σ' x' φ' tp w) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩, hfix, hend, hrax, henv⟩ := hpre
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
  have hneed := hfix.need
  have hrl := t.regs.rsp.toBitVec.isLt
  have h152 : (t.regs.rsp.toBitVec - 152#64).toNat = t.regs.rsp.toBitVec.toNat - 152 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 152) (by lia)
  have ht : t.regs.rsp.toBitVec - BitVec.ofNat 64 152 = s.regs.rsp.toBitVec := by rw [hsp]
  rw [ht] at hsr hsw
  have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := h14' ▸ hfix.racc.2.1
  simp only [EMem, MemC, Fr, IbRoom]
  rw [← h14']
  xrun hk
  xend
  have ht' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 152#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hs152 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 152 := by rw [hsp]; exact h152
  have hm' : m ⊨ ((s.regs.r14.toBitVec + 944#64) ↦₆₄ x.rt) ∗ ((KCells T.V s.regs.r14.toBitVec x.B x' ∗
      KnotWords s.regs.r14.toBitVec x.lim φ' false ∗ (((s.regs.r14.toBitVec + 936#64) ↦₆₄ x.rb) ∗
      ((s.regs.r14.toBitVec + 952#64) ↦₆₄ x.rl) ∗ memRegion tp (x.rl.toNat - tp.toNat)) ∗
      memRegion x.rt (tp.toNat - x.rt.toNat) ∗ CellsU x.a ∗ Fr T x t ra s.regs.rsp.toBitVec w) ∗ R) := hm
  have hal := hfix.al
  have hlo1 : x.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hr1 : s.regs.rsp.toBitVec.toNat + 160 ≤ 2 ^ 64 := by lia
  have hm2 := SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (fr_close T x t ra s.regs.rsp.toBitVec w hlo1 hr1)))))))) hm'
  obtain ⟨hok1, hok2, hok3, hok4⟩ := hend.top.1
  have hrt := hend.top.2
  have hrl := x.rl.isLt
  have hsplit : memRegion x.rt (x.rl.toNat - x.rt.toNat) =
      memRegion x.rt (tp.toNat - x.rt.toNat) ∗ memRegion tp (x.rl.toNat - tp.toNat) := by
    refine IbTargetMajorOf.region_cut _ _ _ _ _ ?_ (by lia) (by lia)
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by lia)]; lia
  refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T v σ' x' φ' x.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hend.model, hrax, hend.img.rep, hend.img.geo, hend.img.acc, hend.img.ext, hend.img.φle, hend.img.ext_pk, Nat.le_refl _,
      hfix.room⟩ henv ?_
  · show s.regs.rsp.toBitVec + 160#64 = t.regs.rsp.toBitVec + 8#64
    rw [ht']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · simp only [sig, IbRoom]
    rw [cells_open, pure_sepConj_of_true hfix.cok, pure_sepConj_of_true trivial, hsplit, ← h14', ht']
    xsep hm2

set_option maxHeartbeats 2000000 in
theorem r_flsE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd : Nat} (x : IArgs T Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (tp : BitVec 64) (w : FrW) :
    (cutsE T nd x R ra t).Region ((k53EC T nd).Outcome 0 x R ra t) (.fls σ' x' φ' tp w) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩, hfix, hend, henv⟩ := hpre
  xrun hk
  xcut (.ret false σ' x' φ' tp w)
  · exact ⟨⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩, hfix, hend, by simp, henv⟩
  · exact hm

end RegionsE

/-! ## The region Props and the assembly for `k53EC` -/

section RegionsE2

variable (T : TierI) [XHost]

def RegEntryE (nd : Nat) : Prop :=
  ∀ (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData),
    (cutsE T nd x R ra t).Region ((k53EC T nd).Outcome 0 x R ra t) .entry

def RegDE (nd : Nat) : Prop :=
  ∀ (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (σ2 : RState) (x2 : KImg T.V) (φ2 : Nat)
    (lh I' us' : Handle) (la ma : List Handle) (tA : BitVec 64) (w : FrW),
    (cutsE T nd x R ra t).Region ((k53EC T nd).Outcome 0 x R ra t) (.d σ2 x2 φ2 lh I' us' la ma tA w)

def RegAppE (nd : Nat) : Prop :=
  ∀ (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (lh us' : Handle) (la : List Handle)
    (tA tj : BitVec 64) (i : Nat) (hc : Handle) (σi : RState) (xi : KImg T.V) (φi : Nat) (w : FrW),
    (cutsE T nd x R ra t).Region ((k53EC T nd).Outcome 0 x R ra t) (.app lh us' la tA tj i hc σi xi φi w)

def RegNamesE (nd : Nat) : Prop :=
  ∀ (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (lh us' : Handle) (la : List Handle)
    (tA tj : BitVec 64) (app : Handle) (σi : RState) (xi : KImg T.V) (φi : Nat) (i : Nat)
    (ns : List (BitVec 32)) (w : FrW),
    (cutsE T nd x R ra t).Region ((k53EC T nd).Outcome 0 x R ra t) (.names lh us' la tA tj app σi xi φi i ns w)

theorem k53_of_regionsE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd : Nat} (hnd : 160 ≤ nd)
    (he : RegEntryE T nd) (hd : RegDE T nd) (ha : RegAppE T nd) (hn : RegNamesE T nd) :
    (k53EC T nd).Meets 0 (Kraken.Labels.label! "ib_target_k53") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsE T nd x R ra t).runs_label
    (fun
      | .entry => he x R ra t
      | .d σ2 x2 φ2 lh I' us' la ma tA w => hd x R ra t σ2 x2 φ2 lh I' us' la ma tA w
      | .app lh us' la tA tj i hc σi xi φi w => ha x R ra t lh us' la tA tj i hc σi xi φi w
      | .names lh us' la tA tj app σi xi φi i ns w => hn x R ra t lh us' la tA tj app σi xi φi i ns w
      | .fls σ' x' φ' tp w => r_flsE T hk x R ra t σ' x' φ' tp w
      | .ret v σ' x' φ' tp w => r_retE T hk hnd x R ra t v σ' x' φ' tp w)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc, hstk⟩ hmem

end RegionsE2

end ConLecheX86.F2.Prove.F11.G4T.K53
