import ConLecheX86.F2.Prove.UwL.Given
import ConLecheX86.F2.Prove.F7.InstSpine
import ConLecheX86.F2.Models.Head.Safe
import ConLecheX86.Prove.F7.WcR4Aux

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

namespace RB end RB
open RB

variable [XHost] {W : KView} {E : Env} {x : KArgs (KView.withEnv W) HDL} {R : SepProp} {ra : Int64} {t : MachineData}

/-- The contract's facts at the entry, by name. -/
structure RB.EntF (E : Env) (x : KArgs (KView.withEnv W) HDL) (t : MachineData) : Prop where
  S : t.regs.r14.toBitVec = x.S
  B : t.regs.r15.toBitVec = x.B
  rdi : t.regs.rdi.toBitVec.toNat = x.a.i
  rdx : t.regs.rdx.toBitVec.toNat = x.a.d
  r10 : t.regs.r10.toBitVec = limW x.a.lim
  live : LiveE x.σ.store x.a.i
  rep : KRep (KView.withEnv W) x.fe x.x x.σ
  n : x.φ ≤ E.n
  top : x.φ ≤ fuelTop
  lo : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  need : x.lo.toNat + E.nu ≤ t.regs.rsp.toBitVec.toNat
  acc : KAcc (KView.withEnv W) x.S x.B x.x
  area : StackArea x.lo t.regs.rsp.toBitVec

theorem Ent.factsB (h : Ent E x t) : EntF E x t := by
  obtain ⟨⟨⟨h1, h2, ⟨h3, h4, h5, h6⟩, h7, h8, h9, h10, h11⟩, -⟩, ⟨h12, -, h13⟩, -, -, -, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- The way holds at every state with the three registers. -/
theorem Way.atB {g : St (KView.withEnv W)} {run : RM (Option (Handle × Nat))} {s s' : MachineData} (h : Way E x t g run s)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) : Way E x t g run s' :=
  ⟨h.step, h.rep, h.geo, h.ext, h.fuel, h.pads, h14.trans h.r14, h15.trans h.r15, hdf.trans h.df⟩

/-- The model goes on without a change of the state. -/
theorem Way.toB {g : St (KView.withEnv W)} {run run' : RM (Option (Handle × Nat))} {s : MachineData} (h : Way E x t g run s)
    (he : run g.σ = run' g.σ) : Way E x t g run' s :=
  ⟨h.step.trans he, h.rep, h.geo, h.ext, h.fuel, h.pads, h.r14, h.r15, h.df⟩

/-- `S_FUEL` falls. -/
theorem Way.payB {g : St (KView.withEnv W)} {run : RM (Option (Handle × Nat))} {s : MachineData} (h : Way E x t g run s) {φ : Nat} (hφ : φ ≤ g.φ) :
    Way E x t ⟨g.σ, g.x, φ⟩ run s :=
  ⟨h.step, h.rep, h.geo, h.ext, Nat.le_trans hφ h.fuel, h.pads, h.r14, h.r15, h.df⟩

/-- A call has made the next stage. -/
theorem Way.nextB {g : St (KView.withEnv W)} {run run' : RM (Option (Handle × Nat))} {s : MachineData} (h : Way E x t g run s)
    {σ' : RState} {x' : KImg (KView.withEnv W)} {φ' : Nat} (he : run g.σ = run' σ') (hr : KRep (KView.withEnv W) x.fe x' σ')
    (hg : KGeom (KView.withEnv W) g.x x') (hx : g.σ.store.Ext σ'.store) (hφ : φ' ≤ g.φ) (hp : KPadsKept g.σ.store σ'.store g.x.img x'.img) :
    Way E x t ⟨σ', x', φ'⟩ run' s :=
  ⟨h.step.trans he, hr, KGeom.trans h.geo hg, h.ext.trans hx, Nat.le_trans hφ h.fuel, KPadsKept.trans h.ext hx h.pads hp, h.r14, h.r15, h.df⟩

theorem Way.accB {g : St (KView.withEnv W)} {run : RM (Option (Handle × Nat))} {s : MachineData} (h : Way E x t g run s) (hE : EntF E x t) :
    KAcc (KView.withEnv W) x.S x.B g.x := KAcc.of_geom hE.acc h.geo

theorem Way.liveB {g : St (KView.withEnv W)} {run : RM (Option (Handle × Nat))} {s : MachineData} (h : Way E x t g run s) (hE : EntF E x t) :
    LiveE g.σ.store x.a.i := ConLecheX86.Prove.F7.LiveE.ext h.ext hE.live

/-- **A give-up is an outcome of the routine.** -/
theorem RB.out_exh {pc : Int64} {s : MachineData} (hp : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hm : s.dmem ⊨ anyHeap ∗ R) : (Ct W E).Outcome 0 x R ra t ⟨s, pc⟩ :=
  Or.inr ⟨⟨hp, h14, h15, hdf, Kept.intro⟩, hm⟩

/-- A callee's give-up is the routine's. -/
theorem RB.out_exh_of {pc : Int64} {s t' : MachineData} (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc s) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hm : s.dmem ⊨ anyHeap ∗ R) : (Ct W E).Outcome 0 x R ra t ⟨s, pc⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 Kept.intro, hm⟩

/-! ## The arguments of a side -/

omit [XHost] in
/-- What a walk has collected stands at the end of the arguments. -/
theorem RB.args_suffix {st : Store} : ∀ (h : Handle) (acc args : List Handle) (n : Nat), Red.appArgsAccS st h acc = some args →
    ∃ l, args = l ++ acc ∧ Red.numArgsS st h n = some (n + l.length) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc args n ha
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, hv] at ha; cases ha
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hf : f < h
        · rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_app hv hf] at ha
          obtain ⟨l, h1, h2⟩ := ih f hf (a :: acc) args (n + 1) ha
          refine ⟨l ++ [a], by rw [h1]; simp, ?_⟩
          rw [ConLecheX86.Prove.F5.Spine.numArgsS_app hv hf, h2]
          simp only [List.length_append, List.length_singleton]
          congr 1; omega
        · rw [Red.appArgsAccS, hv] at ha; simp [hf] at ha
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv hna] at ha
        cases ha
        exact ⟨[], rfl, by rw [ConLecheX86.Prove.F5.Spine.numArgsS_other hv hna]; rfl⟩

omit [XHost] in
theorem RB.args_drop {st : Store} {h : Handle} {acc args : List Handle} {j : Nat} (ha : Red.appArgsAccS st h acc = some args)
    (hn : Red.numArgsS st h 0 = some j) : args.drop j = acc := by
  obtain ⟨l, h1, h2⟩ := args_suffix h acc args 0 ha
  rw [h2] at hn
  have hj : j = l.length := by injection hn with hn; omega
  rw [h1, hj, List.drop_left]

omit [XHost] in
theorem RB.args_num {st : Store} {h : Handle} {args : List Handle} (ha : Red.appArgsAccS st h [] = some args) : Red.numArgsS st h 0 = some args.length := by
  obtain ⟨l, h1, h2⟩ := args_suffix h [] args 0 ha
  rw [h2, h1]; simp

omit [XHost] in
theorem RB.args_live {st : Store} (hwf : st.WF) {h : Handle} {args : List Handle} (ha : Red.appArgsAccS st h [] = some args) : ∀ a ∈ args, LiveE st a :=
  (ConLecheX86.Prove.F7.WhnfCore.R3Aux.appArgs_facts hwf h [] args 0 args.length ha (args_num ha)).2 (by simp)

omit [XHost] in
/-- As many arguments as the side's handle at most. -/
theorem RB.args_le {st : Store} {h : Handle} {args : List Handle} (ha : Red.appArgsAccS st h [] = some args) : args.length ≤ h := by
  have := numArgsS_le2 (h + 1) (Nat.lt_succ_self h) (args_num ha)
  simp only [Handle] at *; omega

omit [XHost] in
/-- The tag byte of a node, as the text tests it. -/
theorem RB.tag_byte {us : List (BitVec 32)} {j : Nat} {w : NodeE} (h : ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 = tagOf (Node.e w)) :
    (BitVec.setWidth 8 (us.getD j 0#32)).toNat = tagOf (Node.e w) := by
  rw [← h]; exact (tag32u us j)

omit [XHost] in
theorem RB.tag_lam {us : List (BitVec 32)} {j : Nat} {w : NodeE} (h : ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 = tagOf (Node.e w)) :
    BitVec.setWidth 8 (us.getD j 0#32) = 6#8 ↔ ∃ ty b, w = .lam ty b := by
  have e := tag_byte h
  constructor
  · intro h6; rw [h6] at e; exact ConLecheX86.Prove.F7.WhnfCore.lam_of_tag e.symm
  · rintro ⟨ty, b, rfl⟩; exact BitVec.eq_of_toNat_eq e

omit [XHost] in
/-- The room test in numbers: no borrow, and not above. -/
theorem RB.room_of {r lim : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h1 : r.ult lim = false) (h2 : (r - lim).ult (BitVec.ofNat 64 n) = false) :
    lim.toNat ≤ r.toNat ∧ n ≤ r.toNat - lim.toNat := by
  have hr := r.isLt
  have hl := lim.isLt
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at h1 h2
  omega

/-- The frame's place in numbers. -/
theorem RB.EntF.sub40 (F : EntF E x t) (hnu : 4096 ≤ E.nu) {r : BitVec 64} (h : r = t.regs.rsp.toBitVec - 40#64) :
    r.toNat + 40 = t.regs.rsp.toBitVec.toNat ∧ x.lo.toNat + (E.nu - 40) ≤ r.toNat := by
  have h1 := F.need
  have h2 := t.regs.rsp.toBitVec.isLt
  rw [h]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-! ## Mode L at another state -/

theorem InL.atB {k : Nat} {s s' : MachineData} (h : InL E x t k s) (hsp : s'.regs.rsp = s.regs.rsp) (h13 : s'.regs.r13 = s.regs.r13)
    (h12 : s'.regs.r12 = s.regs.r12) : InL E x t k s' :=
  ⟨by rw [hsp, h13]; exact h.top, by rw [h13]; exact h.r13, by rw [h12]; exact h.r12, h.k1, h.k32, by rw [hsp]; exact h.room, by rw [hsp]; exact h.low⟩

theorem Body.atB {g : St (KView.withEnv W)} {run run' : RM (Option (Handle × Nat))} {v : Handle} {args : List Handle} {raw : Option Handle}
    {s s' : MachineData} (h : Body E x t g run v args raw s) (he : run g.σ = run' g.σ) (hsp : s'.regs.rsp = s.regs.rsp) (h13 : s'.regs.r13 = s.regs.r13)
    (h12 : s'.regs.r12 = s.regs.r12) (hbx : s'.regs.rbx = s.regs.rbx) (hbp : s'.regs.rbp = s.regs.rbp) (h9 : s'.regs.r9 = s.regs.r9)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) : Body E x t g run' v args raw s' := by
  obtain ⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7, h8⟩ := h
  exact ⟨(h1.toB he).atB h14 h15 hdf, ⟨h2.atB hsp h13 h12, by rw [hbx]; exact h3, by rw [hbp]; exact h4, by rw [h9, hsp, h13]; exact h5⟩, h6, h7, h8⟩

end ConLecheX86.F2.Prove.UwL
