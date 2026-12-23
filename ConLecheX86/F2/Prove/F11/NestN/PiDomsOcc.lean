import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.PdKC
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestN.UniformCode
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.Store.StoreLemmas
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F11.NestN.PiDomsOcc
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.NestN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestN

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.NestN.UniCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace PD

open ConLecheX86.Prove.F11.NestN.PD (Done Done.zero Done.step Done.yes Done.last Done.other pi_of_tag
  tag_of_pi split8 frame7 frame7s ext_trans)

/-! ## Small facts -/

theorem live_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : 1 ≤ h ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 := by
  have hsp := ConLecheX86.F2.Prove.F11.viewE_span hok.wf2 hok.arena hv
  have h3 := ConLecheX86.Prove.F11.words_e_ge v
  have hu := Node.words_le_units (Node.e v)
  have hcap := hok.wf.cap_le
  have hlen := hok.arena.len
  have hsp2 := hsp.2
  simp only [Handle] at *
  exact ⟨hsp.1, by omega, by omega⟩

/-! ## The cuts -/

variable [XHost] (T : TierI)

structure G where
  j : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  e : Handle

inductive Cut (T : TierI) | entry | loop (g : G T)

def LoopRegs (a : IArgs T PdA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧
    s.regs.rbx.toBitVec = a.a.nA ∧ s.regs.rbp.toBitVec.toNat = a.a.hs.length ∧
    s.regs.r12.toBitVec.toNat = a.a.lo ∧ s.regs.r13.toBitVec.toNat = a.a.hi ∧ g.j ≤ a.a.m ∧ a.a.m < 2 ^ 64 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (pdC T).args a s0 ∧ (pdC T).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ a.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧
    Done T.I a.a.hs a.a.lo a.a.hi a.a.m a.a.e a.σ g.j g.e g.σ ∧ LiveE g.σ.store g.e ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    g.x.env = a.x.env

def LoopMem (a : IArgs T PdA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 g.e) ∗
    (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (a.a.m - g.j)) ∗
    HsRO a.a.nA a.a.hs ∗ KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts (a : IArgs T PdA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_pi_doms_occ" | .loop _ => "ib_pi_doms_occ__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (pdC T).args a s ∧ (pdC T).acc a s
    | .loop g => fun s => LoopRegs T a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((pdC T).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (LoopMem T a R ra t s g)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.m - g.j

/-- **A return** of `ib_pi_doms_occ` from the loop's frame (`rsp` back to the entry's plus 8), at the model's
answer `v`, end state `σ'`, image `x` and fuel `φ`. -/
theorem ret_out {a : IArgs T PdA} {R : SepProp} {ra : Int64} {t s st : MachineData} {x : KImg T.V}
    {σ' : RState} {φ : Nat} {v : Bool}
    (htsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64)
    (hs0 : ∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (pdC T).args a s0 ∧ (pdC T).acc a s0)
    (hslack : a.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat)
    (hrun : @piDomsOcc RState T.I a.a.hs a.a.lo a.a.hi a.a.m a.a.e a.σ = .ok (v, σ'))
    (hrep : KRep T.V a.fe x σ') (hgeo : IGeom T a.x x) (hka : KAcc T.V a.S a.B x)
    (hext : a.σ.store.Ext σ'.store) (hφ : φ ≤ a.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x.img) (henv : x.env = a.x.env)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 64#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec ∗
        (s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec ∗
          (s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec ∗
            (s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec ∗
              (s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec ∗
                memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
                  memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗
                    memRegion s.regs.rsp.toBitVec 8 ∗
                      HsRO a.a.nA a.a.hs ∗ KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗
                        IbRoom a.S a.rb a.rt a.rl ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R) :
    (pdKC T).Outcome 0 a R ra t ⟨st, ra⟩ := by
  obtain ⟨s0, hs0, hargs, -⟩ := hs0
  obtain ⟨-, -, -, -, -, -, -, hroom⟩ := id hargs
  refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T v σ' x φ a.rt ?_ hdf hsaved hkept
    ⟨hrun, hax, hrep, hgeo, hka, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩ henv ?_
  · rw [hrsp, htsp]; bv_omega
  have hle : a.lo.toNat + 56 ≤ (s.regs.rsp.toBitVec + 56#64).toNat := by
    rw [← htsp]; unfold cStackSlack at hslack; omega
  simp only [ConLecheX86.F2.Prove.F11.NestN.pdSig]
  rw [X86WP.Heap.pure_sepConj_of_true trivial, htsp, frame7s (lo := a.lo) (p := s.regs.rsp.toBitVec) hle]
  xsep hm

/-- The registers at the first loop head (no binder done). -/
theorem regs0 {a : IArgs T PdA} {t s s' : MachineData}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s'.df = false)
    (hkept : Kept t s') (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hargs : (pdC T).args a s)
    (hacc : (pdC T).acc a s) (hslack : a.lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat)
    (h1 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64) (h2 : s'.regs.rbx.toBitVec = s.regs.rdi.toBitVec)
    (h3 : s'.regs.rbp.toBitVec = s.regs.rsi.toBitVec) (h4 : s'.regs.r12.toBitVec = s.regs.rdx.toBitVec)
    (h5 : s'.regs.r13.toBitVec = s.regs.rcx.toBitVec) (h6 : s'.regs.r14 = s.regs.r14)
    (h7 : s'.regs.r15 = s.regs.r15) :
    LoopRegs T a t s' ⟨0, a.σ, a.x, a.φ, a.a.e⟩ := by
  obtain ⟨-, -, -, -, h14, h15⟩ := hsaved
  obtain ⟨hS, hB, ⟨hdi, hsi, hdx, hcx, hr8, hr9, hlive, -⟩, hrep, -, -, -, -⟩ := id hargs
  obtain ⟨hka, -, -, -⟩ := id hacc
  refine ⟨?_, by rw [h2]; exact hdi, by rw [h3]; exact hsi, by rw [h4]; exact hdx, by rw [h5]; exact hcx,
    Nat.zero_le _, by rw [← hr8]; exact BitVec.isLt _, h6.trans h14, h7.trans h15, hdf, hkept, ?_, ?_,
    ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, by rw [← hsp]; exact hslack, Done.zero _ _ _ _ _ _, hlive,
    hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
  · rw [← hsp, h1]; exact (BitVec.sub_add_cancel _ _).symm
  · rw [← h14]; exact hS
  · rw [← h15]; exact hB

/-- The memory at the first loop head (no binder done), from the entry's frame. -/
theorem mem0 {a : IArgs T PdA} {R : SepProp} {ra : Int64} {t s s' : MachineData} {m : DataMem}
    (h1 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64)
    (hsaved : Kraken.X64.SysV.SavedRegs t s) (h14 : s.regs.r14.toBitVec = a.S)
    (hr8 : s.regs.r8.toBitVec.toNat = a.a.m) (hr9 : s.regs.r9.toBitVec.toNat = a.a.e)
    (hm : m ⊨ (s.regs.rsp.toBitVec - 48#64) ↦₆₄ s.regs.r9.toBitVec ∗
        (s.regs.rsp.toBitVec - 56#64) ↦₆₄ s.regs.r8.toBitVec ∗
          (s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec ∗
            (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
              (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
                (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
                  s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
                    (KCells T.V a.S a.B a.x ∗
                        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ a.lim ∗ FuelCell a.S a.φ ∗ TowerCell a.S false) ∗
                          IbRoom a.S a.rb a.rt a.rl ∗
                            HsRO a.a.nA a.a.hs ∗
                              memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
                                memRegion a.lo ((s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat)) ∗
                      R) :
    m ⊨ LoopMem T a R ra t s' ⟨0, a.σ, a.x, a.φ, a.a.e⟩ := by
  obtain ⟨hbx, hbp, h12, h13, -, -⟩ := hsaved
  have e8 : s.regs.r8.toBitVec = BitVec.ofNat 64 a.a.m := by rw [← hr8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e9 : s.regs.r9.toBitVec = BitVec.ofNat 64 a.a.e := by rw [← hr9, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e8, e9, hbx, hbp, h12, h13, show s.regs.r14.toBitVec + 56#64 = a.S + 56#64 by rw [h14]] at hm
  simp only [LoopMem, KnotWords, LimitCell, Nat.sub_zero]
  rw [h1]
  have e1 : s.regs.rsp.toBitVec - 56#64 + 56#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
  have e2 : s.regs.rsp.toBitVec - 56#64 + 48#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
  have e3 : s.regs.rsp.toBitVec - 56#64 + 40#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
  have e4 : s.regs.rsp.toBitVec - 56#64 + 32#64 = s.regs.rsp.toBitVec - 24#64 := by bv_omega
  have e5 : s.regs.rsp.toBitVec - 56#64 + 24#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
  have e6 : s.regs.rsp.toBitVec - 56#64 + 16#64 = s.regs.rsp.toBitVec - 40#64 := by bv_omega
  have e7 : s.regs.rsp.toBitVec - 56#64 + 8#64 = s.regs.rsp.toBitVec - 48#64 := by bv_omega
  rw [e1, e2, e3, e4, e5, e6, e7]
  xsep hm

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (a : IArgs T PdA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T a R ra t).Region ((pdKC T).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hr8, hr9, hlive⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hka.1.1
  simp only [pdKC, pdC, ConLecheX86.F2.Prove.F11.NestN.pdSig]
  delta ibEC ibC MachineData.noMem
  dsimp only
  simp only [KnotWords, LimitCell]
  rw [show a.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [h14], ← hsp]
  xstep 3
  ·
    xend
    refine Or.inr ⟨⟨GiveUp.exhausted, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, ?_⟩
    simp only [← sepConj_assoc] at hm
    exact any_frame hm
  rename_i hg
  have hg' : a.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by simpa [BitVec.ult] using hg
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  rw [frame7 h56]
  xrun hk
  xcut (.loop ⟨0, a.σ, a.x, a.φ, a.a.e⟩)
  · exact regs0 T hsp hsaved hdf hkept hal hargs hacc (by omega) rfl rfl rfl rfl rfl rfl rfl
  · exact mem0 T rfl hsaved h14 hr8 hr9 hm
  · show a.a.m - 0 < 2 ^ 64
    have := hr8 ▸ s.regs.r8.toBitVec.isLt
    omega

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : nd + 128 ≤ cStackSlack)
    (hocc : (nestOccKR T nd).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (a : IArgs T PdA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T a R ra t).Region ((pdKC T).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨htsp, hrbx, hrbp, hr12, hr13, hjm, hm64, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
    hslack, hdone, hlive, hrep, hgeo, hka, hext, hφ, hext_pk, henv⟩ := hpre
  obtain ⟨-, -, -, -, hφt, hlim, -, hroom⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at harea
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    unfold cStackSlack at hslack
    omega
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by unfold cStackSlack at hslack; omega)
  rw [hts] at hsr hsw
  have hok := hrep.1
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨he1, he3, hlen⟩ := live_span hok hv
  have hB15 : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have hB8 : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := hB15 ▸ RdOK.of_wr hka.1.2.1
  have hev : (BitVec.ofNat 64 g.e).toNat = g.e := by rw [BitVec.toNat_ofNat]; omega
  have hmj : (BitVec.ofNat 64 (a.a.m - g.j)).toNat = a.a.m - g.j := by rw [BitVec.toNat_ofNat]; omega
  simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [show (X86WP.Heap.pointsToWords32 a.B g.x.img.us) = (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g.x.img.us) by
    rw [hB15]]
  xrun hk
  ·
    rename_i _ hnz h7
    have hjm' : g.j < a.a.m := by
      have h1 := beq_eq_false_iff_ne.1 hnz
      have h2 : a.a.m - g.j ≠ 0 := fun h => h1 (by rw [h])
      omega
    have ht : (g.x.img.us.getD g.e 0#32).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e w) :=
      ConLecheX86.F2.Prove.F11.viewE_tag hok.arena hv
    rw [hev] at h7
    have ht7 : ConLecheX86.Prove.Store.tagOf (.e w) = 7 := by
      rw [← ht]
      have := congrArg BitVec.toNat h7
      simp only [BitVec.toNat_setWidth] at this
      have hlt := (g.x.img.us.getD g.e 0#32).isLt
      simp only [BitVec.toNat_ofNat] at this
      omega
    obtain ⟨d, b, rfl⟩ := pi_of_tag ht7
    have hfl : FieldsOK2 g.x.img.us g.e (.e (.forallE d b)) := ConLecheX86.F2.Prove.F11.viewE_fields hok.arena hv
    have hw1 : g.x.img.us.getD (g.e + 1) 0#32 = BitVec.ofNat 32 d := hfl.1
    have hw2 : g.x.img.us.getD (g.e + 2) 0#32 = BitVec.ofNat 32 b := hfl.2
    obtain ⟨hdl, hbl, hd3, hb3⟩ := echild2 hok.wf hv (Or.inr (Or.inr rfl))
    simp only [Handle] at hd3 hb3
    have hbody : BitVec.setWidth 64 (g.x.img.us.getD ((BitVec.ofNat 64 g.e).toNat + 2) 0#32) = BitVec.ofNat 64 b := by
      rw [hev, hw2]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have hdom : (BitVec.setWidth 64 (g.x.img.us.getD ((BitVec.ofNat 64 g.e).toNat + 1) 0#32)).toNat = d := by
      rw [hev, hw1]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [hbody, show (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g.x.img.us) =
      (X86WP.Heap.pointsToWords32 a.B g.x.img.us) by rw [hB15]]
    have hv' : (T.I.store g.σ).viewE? g.e = some (.forallE d b) := by rw [T.store_eq]; exact hv
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 64) (by unfold cStackSlack at hslack; omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    xcallK hocc with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨a.a.nA, a.a.hs, a.a.lo, a.a.hi, d⟩⟩ :
        KArgs T.V NOA) (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      obtain ⟨-, -, ⟨-, -, -, -, -, -, -, hlen⟩, -⟩ := id hargs
      exact ⟨hrbx, hrbp, hr12, hr13, hdom, hdl, hlen⟩
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · pdrop hm'
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      have hr1 : s1.regs.rax.toBitVec.toNat = v.toNat := hres1
      have hM1 : @nestOcc RState T.I a.a.hs a.a.lo a.a.hi d g.σ = .ok (v, σ1) := hm1
      have hX1 : g.σ.store.Ext σ1.store := hext1
      have hX1_pk := hext1_pk
      have hG1 : KGeom T.V g.x x1 := hgeo1
      have hΦ1 : φ1 ≤ g.φ := hφ1
      have hR1 : KRep T.V a.fe x1 σ1 := hrep1
      xrun hk
      ·
        rename_i _ hz0
        have hv0 := resB_false hr1 hz0
        subst hv0
        xcut (.loop ⟨g.j + 1, σ1, x1, φ1, b⟩)
        · refine ⟨htsp, hrbx, hrbp, hr12, hr13, (show g.j + 1 ≤ a.a.m by omega), hm64, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
            ⟨s0, hs0, hargs, hacc⟩, hal, hslack, Done.step hjm' hdone hv' hM1, LiveE.ext hX1 hbl, hR1,
            ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hG1), hka.of_geom hG1, ext_trans hext hX1, Nat.le_trans hΦ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hX1 hext_pk hX1_pk),
            hG1.2.2.1.trans henv⟩
        · have hsub : BitVec.ofNat 64 (a.a.m - g.j) - 1#64 = BitVec.ofNat 64 (a.a.m - (g.j + 1)) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub, hmj]
            simp only [BitVec.toNat_ofNat]
            omega
          rw [hsub] at hm
          simp only [LoopMem]
          xsep hm
        · show a.a.m - (g.j + 1) < a.a.m - g.j
          omega
      ·
        rename_i _ hnz0
        have hv1 := resB_true hr1 hnz0
        subst hv1
        xend
        refine ret_out T htsp ⟨s0, hs0, hargs, hacc⟩ hslack (Done.yes hjm' hdone hv' hM1) hR1
          (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hG1)) (hka.of_geom hG1) (ext_trans hext hX1) (Nat.le_trans hΦ1 hφ) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hX1 hext_pk hX1_pk)
          (hG1.2.2.1.trans henv) rfl (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept rfl ?_
        xsep hm
  ·
    rename_i _ hz _
    have hjm' : a.a.m ≤ g.j := by
      have := congrArg BitVec.toNat hz
      rw [hmj] at this
      simp at this
      omega
    xend
    rw [hB15] at hm
    refine ret_out T htsp ⟨s0, hs0, hargs, hacc⟩ hslack (Done.last hjm' hdone) hrep hgeo hka hext hφ hext_pk henv
      rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept rfl ?_
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    xsep hm
  ·
    rename_i _ hnz hn7 _
    have hjm' : g.j < a.a.m := by
      have h1 := beq_eq_false_iff_ne.1 hnz
      have h2 : a.a.m - g.j ≠ 0 := fun h => h1 (by rw [h])
      omega
    have hna : ∀ d b, w ≠ .forallE d b := by
      rintro d b rfl
      have ht : (g.x.img.us.getD g.e 0#32).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e (.forallE d b)) :=
        ConLecheX86.F2.Prove.F11.viewE_tag hok.arena hv
      have h7 : BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD (BitVec.ofNat 64 g.e).toNat 0#32)) = 7#32 := by
        rw [hev]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [tag_of_pi] at ht
        have hlt := (g.x.img.us.getD g.e 0#32).isLt
        omega
      rw [h7] at hn7
      exact absurd hn7 (by decide)
    have hv' : (T.I.store g.σ).viewE? g.e = some w := by rw [T.store_eq]; exact hv
    xend
    rw [hB15] at hm
    refine ret_out T htsp ⟨s0, hs0, hargs, hacc⟩ hslack (Done.other hjm' hdone hv' hna) hrep hgeo hka hext hφ hext_pk henv
      rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept rfl ?_
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    xsep hm

end PD

section Result

variable [XHost] (T : TierI)

/-- **`ib_pi_doms_occ` meets its contract** on every host that holds the file's code, at every placement `k`,
whenever the code at `ib_nest_occ` meets `nestOccKR T nd` and `nd + 128 ≤ C_STACK_SLACK`. -/
theorem pdK_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.NestN.UniCode.code k) (nd : Nat) (hnd : nd + 128 ≤ cStackSlack)
    (hocc : (nestOccKR T nd).Meets 0 (Kraken.Labels.label! "ib_nest_occ")) :
    (pdKC T).Meets 0 (Kraken.Labels.label! "ib_pi_doms_occ") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (PD.cuts T x R ra t).runs_label
    (fun | .entry => PD.r_entry T hk x R ra t | .loop g => PD.r_loop T hk nd hnd hocc x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

/-- **`ib_pi_doms_occ` meets `pdKC T`** (the text form of `pdK_meets_code`): `pd_meets` whose post also gives
`x'.env = a.x.env`. -/
theorem pdK_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_uniform k) (nd : Nat)
    (hnd : nd + 128 ≤ cStackSlack) (hocc : (nestOccKR T nd).Meets 0 (Kraken.Labels.label! "ib_nest_occ")) :
    (pdKC T).Meets 0 (Kraken.Labels.label! "ib_pi_doms_occ") :=
  pdK_meets_code T (ConLecheX86.F2.Prove.F11.NestN.UniCode.code_eq_text ▸ hk) nd hnd hocc

end Result

end ConLecheX86.F2.Prove.F11.NestN
