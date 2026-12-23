import ConLecheX86.F2.Prove.UwL.Given
import ConLecheX86.F2.Prove.F7.FindStable

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.UwL

/-- The limit's word is its number. -/
theorem limW_nat (lim : Option Nat) : (limW lim).toNat = limWord lim := by
  cases lim with
  | none => rfl
  | some r =>
    show (if r < 2 ^ 64 then BitVec.ofNat 64 r else BitVec.allOnes 64).toNat = min r (2 ^ 64 - 1)
    by_cases h : r < 2 ^ 64
    · rw [ite_eq_left h, BitVec.toNat_ofNat]; omega
    · rw [ite_eq_right h, BitVec.toNat_allOnes]; omega

variable [XHost] {W : KView} {E : Env} {x : KArgs (KView.withEnv W) HDL} {R : SepProp} {ra : Int64} {t : MachineData}

/-- **A stage behind a call.** -/
theorem Way.call {g g' : St (KView.withEnv W)} {run run' : RM (Option (Handle × Nat))} {s s' : MachineData} (h : Way E x t g run s)
    (hrun : run g.σ = run' g'.σ) (hrep : KRep (KView.withEnv W) x.fe g'.x g'.σ) (hgeo : KGeom (KView.withEnv W) g.x g'.x)
    (hext : g.σ.store.Ext g'.σ.store) (hφ : g'.φ ≤ g.φ) (hpads : KPadsKept g.σ.store g'.σ.store g.x.img g'.x.img)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) : Way E x t g' run' s' :=
  ⟨h.step.trans hrun, hrep, KGeom.trans h.geo hgeo, h.ext.trans hext, Nat.le_trans hφ h.fuel, KPadsKept.trans h.ext hext h.pads hpads,
    h14.trans h.r14, h15.trans h.r15, hdf⟩

/-- A step of the model that changes nothing. -/
theorem Way.next {g : St (KView.withEnv W)} {run run' : RM (Option (Handle × Nat))} {s s' : MachineData} (h : Way E x t g run s)
    (hrun : run g.σ = run' g.σ) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) : Way E x t g run' s' :=
  ⟨h.step.trans hrun, h.rep, h.geo, h.ext, h.fuel, h.pads, h14.trans h.r14, h15.trans h.r15, hdf⟩

/-- The lookup by the link agrees at two states of one environment. -/
theorem findH_stable {fe : EnvV} {y y' : KImg (KView.withEnv W)} {σ σ' : RState} (h : KRep (KView.withEnv W) fe y σ) (h' : KRep (KView.withEnv W) fe y' σ')
    (n : Handle) : fe.base.findH σ'.store n = fe.base.findH σ.store n :=
  by unfold EnvT.findH; rw [ConLecheX86.F2.Prove.Env.declOf_stable h.2.2.1.rep h'.2.2.1.rep n]

theorem findV_same {fe : EnvV} {y y' : KImg (KView.withEnv W)} {σ σ' : RState} (h : KRep (KView.withEnv W) fe y σ) (h' : KRep (KView.withEnv W) fe y' σ')
    (n : Handle) : fe.findV σ'.store n = fe.findV σ.store n :=
  ConLecheX86.F2.Prove.Env.findV_stable h.2.2.1.rep h'.2.2.1.rep n

/-- The range of a live node carries over. -/
theorem lbr_live {st st' : Store} (hwf : st.WF) (hx : st.Ext st') {h : Handle} (hl : LiveE st h) : st'.lbr h = st.lbr h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  exact ConLecheX86.Link.Head.lbr_ext hx hT

/-- **The body's facts behind a call.** -/
theorem Body.call {g g' : St (KView.withEnv W)} {run run' : RM (Option (Handle × Nat))} {v : Handle} {args : List Handle} {raw : Option Handle} {s s' : MachineData}
    (h : Body E x t g run v args raw s) (hw : Way E x t g' run' s') (hext : g.σ.store.Ext g'.σ.store) (hi : InB E x t v args.length s') (he : LiveE g.σ.store x.a.i) :
    Body E x t g' run' v args raw s' where
  way := hw
  inb := hi
  live := ConLecheX86.Prove.F7.LiveE.ext hext h.live
  args := ConLecheX86.Prove.F7.WhnfCore.R5Aux.appArgsAccS_ext hext _ _ _ h.args
  raw_ c hc := by
    obtain ⟨h1, h2, h3, nm, us, cv, hint, h4, h5, h6, h7⟩ := h.raw_ c hc
    have hwf := h.way.rep.1.wf
    exact ⟨(lbr_live hwf hext he).trans h1, (lbr_live hwf hext h.live).trans h2, ConLecheX86.Prove.F7.WhnfCore.R5Aux.appFnS_ext hext _ _ h3, nm, us, cv, hint,
      ConLecheX86.Prove.F7.WhnfCore.R5Aux.viewE_ext hext h4, (findH_stable h.way.rep hw.rep nm).trans h5, (findV_same h.way.rep hw.rep nm).trans h6,
      ConLecheX86.Prove.F7.WhnfCore.R5Aux.lsLen_ext hext h7⟩

/-- A step of the model that changes nothing. -/
theorem Body.next {g : St (KView.withEnv W)} {run run' : RM (Option (Handle × Nat))} {v : Handle} {args : List Handle} {raw : Option Handle} {s : MachineData}
    (h : Body E x t g run v args raw s) (hrun : run g.σ = run' g.σ) : Body E x t g run' v args raw s :=
  ⟨h.way.next hrun rfl rfl h.way.df, h.inb, h.live, h.args, h.raw_⟩

theorem At.call {g g' : St (KView.withEnv W)} {v b : Handle} {i k : Nat} (h : At g v b i k) (hwf : g.σ.store.WF) (hext : g.σ.store.Ext g'.σ.store)
    (hv : LiveE g.σ.store v) : At g' v b i k where
  i1 := h.i1
  ik := h.ik
  live := ConLecheX86.Prove.F7.LiveE.ext hext h.live
  bnd h0 := by
    obtain ⟨T, hT, hG⟩ := h.bnd ((lbr_live hwf hext hv).symm.trans h0)
    exact ⟨T, ConLecheX86.Link.decodeE_ext hext hT, hG⟩

/-- `e` is live at every stage. -/
theorem Way.live {g : St (KView.withEnv W)} {run : RM (Option (Handle × Nat))} {s : MachineData} (h : Way E x t g run s) (G : Ent E x t) : LiveE g.σ.store x.a.i :=
  ConLecheX86.Prove.F7.LiveE.ext h.ext G.args.1.2.2.1.2.2.2

/-! ## The stack in mode L -/

theorem bufSz16 (k : Nat) : bufSz k % 16 = 0 := bufSz_mod k

/-- **The stack at a call from mode L**: aligned, `n` bytes free, the area below writable. -/
theorem InL.stk {k : Nat} {s : MachineData} (h : InL E x t k s) (G : Ent E x t) {n : Nat} (hn : n + 8 ≤ 2952) :
    s.regs.rsp.toBitVec.toNat % 16 = 0 ∧ x.lo.toNat + n + 8 ≤ s.regs.rsp.toBitVec.toNat ∧ StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
  have h1 := h.low; have h2 := h.room; have h3 := G.al; have h4 := bufSz16 k; have h5 := G.nu
  have harea : StackArea x.lo t.regs.rsp.toBitVec := G.acc.2.2
  refine ⟨by omega, by omega, ?_⟩
  have := harea.below (n := 128 + bufSz k) (by omega)
  have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 (128 + bufSz k) = s.regs.rsp.toBitVec - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rwa [e] at this

/-- The bytes of the frame and the buffer may be read and written. -/
theorem InL.frame {k : Nat} {s : MachineData} (h : InL E x t k s) (G : Ent E x t) :
    RdOK s.regs.rsp.toBitVec (80 + bufSz k + 48) ∧ WrOK s.regs.rsp.toBitVec (80 + bufSz k + 48) := by
  have h1 := h.low; have h2 := h.room
  have harea : StackArea x.lo t.regs.rsp.toBitVec := G.acc.2.2
  obtain ⟨hr, hw⟩ := harea.guard (slack := 120 + bufSz k) (by omega)
  have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 (120 + bufSz k) = s.regs.rsp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e] at hr hw
  rw [show 80 + bufSz k + 48 = 120 + bufSz k + 8 by omega]
  exact ⟨hr, hw⟩

/-- Mode L reads three registers. -/
theorem InL.same {k : Nat} {s s' : MachineData} (h : InL E x t k s) (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.regs.r13 = s.regs.r13)
    (h3 : s'.regs.r12 = s.regs.r12) : InL E x t k s' :=
  ⟨by rw [h1, h2]; exact h.top, by rw [h2]; exact h.r13, by rw [h3]; exact h.r12, h.k1, h.k32, by rw [h1]; exact h.room, by rw [h1]; exact h.low⟩

theorem InB.same {v : Handle} {k : Nat} {s s' : MachineData} (h : InB E x t v k s) (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.regs.r13 = s.regs.r13)
    (h3 : s'.regs.r12 = s.regs.r12) (h4 : s'.regs.rbx = s.regs.rbx) (h5 : s'.regs.rbp = s.regs.rbp) (h6 : s'.regs.r9 = s.regs.r9) : InB E x t v k s' :=
  ⟨h.1.same h1 h2 h3, by rw [h4]; exact h.2.1, by rw [h5]; exact h.2.2.1, by rw [h6, h1, h2]; exact h.2.2.2⟩

/-- The way reads three fields of the state. -/
theorem Way.same {g : St (KView.withEnv W)} {run : RM (Option (Handle × Nat))} {s s' : MachineData} (h : Way E x t g run s)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) : Way E x t g run s' :=
  h.next rfl h14 h15 hdf

/-- The body's facts read eight fields of the state. -/
theorem Body.same {g : St (KView.withEnv W)} {run : RM (Option (Handle × Nat))} {v : Handle} {args : List Handle} {raw : Option Handle} {s s' : MachineData}
    (h : Body E x t g run v args raw s) (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.regs.r13 = s.regs.r13)
    (h3 : s'.regs.r12 = s.regs.r12) (h4 : s'.regs.rbx = s.regs.rbx) (h5 : s'.regs.rbp = s.regs.rbp) (h6 : s'.regs.r9 = s.regs.r9)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) : Body E x t g run v args raw s' :=
  ⟨h.way.same h14 h15 hdf, h.inb.same h1 h2 h3 h4 h5 h6, h.live, h.args, h.raw_⟩

/-! ## The ends -/

/-- A give-up of a callee. -/
theorem ct_end {t' st : MachineData} {pc : Int64} (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15)
    (hm : st.dmem ⊨ anyHeap ∗ R) : (Ct W E).Outcome 0 x R ra t ⟨st, pc⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 Kept.intro, hm⟩

theorem absorb {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

end ConLecheX86.F2.Prove.UwL
