import ConLecheX86.F2.Prove.UwL.Given
import ConLecheX86.F2.Prove.Env.FindLemmas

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

noncomputable section

/-! ## The spine's readers -/

theorem argsS_len {st : Store} : ∀ {h : Handle} {acc r : List Handle}, Red.appArgsAccS st h acc = some r → acc.length ≤ r.length := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc r hr
    rw [Red.appArgsAccS] at hr
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      cases v with
      | app f a =>
        dsimp only at hr
        split at hr
        · rename_i hf
          have := ih f hf hr
          simp only [List.length_cons] at this; lia
        · cases hr
      | _ => injection hr with hr; subst hr; exact Nat.le_refl _

/-- From the count to the arguments. -/
theorem args_of_num {st : Store} :
    ∀ {h : Handle} {m n : Nat} {acc : List Handle}, Red.numArgsS st h n = some m → ∃ L, Red.appArgsAccS st h acc = some L ∧ L.length + n = m + acc.length := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro m n acc hr
    rw [Red.numArgsS] at hr
    rw [Red.appArgsAccS]
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      cases v with
      | app f a =>
        dsimp only at hr ⊢
        split at hr
        · rename_i hf
          obtain ⟨L, hL, hlen⟩ := ih f hf (acc := a :: acc) hr
          rw [ite_eq_left hf]
          refine ⟨L, hL, ?_⟩
          simp only [List.length_cons] at hlen; lia
        · cases hr
      | _ => injection hr with hr; subst hr; exact ⟨acc, rfl, by lia⟩

theorem args_ext {st st' : Store} (hx : st.Ext st') : ∀ (h : Nat) (acc : List Handle) {r : List Handle},
    Red.appArgsAccS st h acc = some r → Red.appArgsAccS st' h acc = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc r hk
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, hv] at hk; cases hk
    | some v =>
      have hv' := hx.viewE? hv
      rw [Red.appArgsAccS, hv] at hk
      rw [Red.appArgsAccS, hv']
      cases v <;> try exact hk
      rename_i f a
      simp only at hk ⊢
      split at hk
      · rename_i hf; simp only [hf, ite_true]; exact ih f hf (a :: acc) hk
      · cases hk

/-- The count of a live node: there is one, and it holds what was counted before. -/
theorem num_live {st : Store} (hwf : st.WF) : ∀ {h : Handle} {n : Nat}, LiveE st h → ∃ m, Red.numArgsS st h n = some m ∧ n ≤ m := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n hl
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
    by_cases happ : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := happ
      obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hwf hv
      obtain ⟨m, hm, hle⟩ := ih f hf (n := n + 1) hlf
      exact ⟨m, (ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf n).trans hm, by lia⟩
    · exact ⟨n, ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hv (fun f a h => happ ⟨f, a, h⟩) n, Nat.le_refl _⟩

/-- A node with an argument is an application. -/
theorem app_of_args {st : Store} {h : Handle} (hl : LiveE st h) (hn : Red.appArgsAccS st h [] ≠ some []) : ∃ f a, st.viewE? h = some (.app f a) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  by_cases happ : ∃ f a, v = .app f a
  · obtain ⟨f, a, rfl⟩ := happ; exact ⟨f, a, hv⟩
  · exact absurd (ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hv (fun f a h => happ ⟨f, a, h⟩) []) hn

theorem rawBody_len {fe : EnvV} {n e : Handle} {args : List Handle} {σ : RState} (h : args.length = 0 ∨ 255 < args.length) :
    rawBodyH fe n e args σ = .ok (none, σ) := by
  unfold rawBodyH
  rw [ite_eq_left h]; rfl

theorem rawBody_link {fe : EnvV} {n e : Handle} {args : List Handle} {σ : RState} (h : fe.base.findH σ.store n = none) :
    rawBodyH fe n e args σ = .ok (none, σ) := by
  unfold rawBodyH
  by_cases hl : args.length = 0 ∨ 255 < args.length
  · rw [ite_eq_left hl]; rfl
  · rw [ite_eq_right hl, runB (v := fe.base.findH σ.store n) (σ' := σ) rfl, h]; rfl

variable [XHost] {W : KView} {E : Env} {x : KArgs (KView.withEnv W) HDL} {t : MachineData}

theorem noRaw_of (h : ∀ args hd nm us, Red.appArgsAccS x.σ.store x.a.i [] = some args → Red.appFnS x.σ.store x.a.i = some hd →
    x.σ.store.viewE? hd = some (.const nm us) → probeConstVal hd x.σ = .ok (none, x.σ) → rawBodyH x.fe nm x.a.i args x.σ = .ok (none, x.σ)) :
    NoRaw E x :=
  fun args hd nm us ha hf hv hp => const_copy hp (h args hd nm us ha hf hv hp)

variable (E x t) in
/-- The contract's facts at the entry, by name. -/
structure EntF : Prop where
  r14 : t.regs.r14.toBitVec = x.S
  r15 : t.regs.r15.toBitVec = x.B
  rdi : t.regs.rdi.toBitVec.toNat = x.a.i
  r10 : t.regs.r10.toBitVec = limW x.a.lim
  live : LiveE x.σ.store x.a.i
  rep : KRep (KView.withEnv W) x.fe x.x x.σ
  φt : x.φ ≤ fuelTop
  slack : x.lo.toNat + 331776 ≤ x.lim.toNat
  need : x.lo.toNat + E.nu ≤ t.regs.rsp.toBitVec.toNat
  nu : 4096 ≤ E.nu
  acc : KAcc (KView.withEnv W) x.S x.B x.x
  area : StackArea x.lo t.regs.rsp.toBitVec
  e32 : @LT.lt Nat _ x.a.i (2 ^ 32)

theorem Ent.facts (h : Ent E x t) : EntF E x t := by
  obtain ⟨⟨⟨h14, h15, ⟨hdi, -, h10, hlive⟩, hrep, -, hφt, hlo, hneed⟩, -⟩, ⟨hacc, -, harea⟩, -, -, hnu, -⟩ := h
  exact ⟨h14, h15, hdi, h10, hlive, hrep, hφt, hlo, hneed, hnu, hacc, harea, LiveE.lt32 hrep.1.wf2 hlive⟩

theorem EntF.rdB (h : EntF E x t) : RdOK x.B (4 * x.x.img.us.length) := h.acc.1.2.1

theorem EntF.wrS (h : EntF E x t) : WrOK x.S 4096 := h.acc.1.1

theorem way0 {s : MachineData} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hrep : KRep (KView.withEnv W) x.fe x.x x.σ) :
    Way E x t (g0 x x.φ) (start E x) s :=
  ⟨rfl, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, KPadsKept.of_eq _ _ _, h14, h15, hdf⟩

theorem Way.regs {g : St (KView.withEnv W)} {run : RM (Option (Handle × Nat))} {s s' : MachineData} (h : Way E x t g run s)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) : Way E x t g run s' :=
  ⟨h.step, h.rep, h.geo, h.ext, h.fuel, h.pads, h14.trans h.r14, h15.trans h.r15, hdf⟩

theorem Way.to {g : St (KView.withEnv W)} {run run' : RM (Option (Handle × Nat))} {s : MachineData} (h : Way E x t g run s) (φ : Nat) (hφ : φ ≤ g.φ)
    (e : run g.σ = run' g.σ) : Way E x t ⟨g.σ, g.x, φ⟩ run' s :=
  ⟨h.step.trans e, h.rep, h.geo, h.ext, Nat.le_trans hφ h.fuel, h.pads, h.r14, h.r15, h.df⟩

/-- What a call in mode A needs of the stack. -/
theorem callA (hE : Ent E x t) {s : MachineData} (h : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64) :
    StackArea x.lo (s.regs.rsp.toBitVec - 8#64) ∧ x.lo.toNat + 80 + 8 ≤ s.regs.rsp.toBitVec.toNat ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 := by
  have hF := hE.facts
  have hnu := hF.nu
  have hneed := hF.need
  have hal := hE.al
  rw [h]
  refine ⟨?_, by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
  rw [ConLecheX86.Prove.F7.UnfoldDef.sub40_8 _ (by lia)]
  exact hF.area.below (by lia)

/-- A give-up of the routine. -/
theorem out_exh {R : SepProp} {ra : Int64} {s : MachineData} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false)
    (hm : s.dmem ⊨ anyHeap ∗ R) : (Ct W E).Outcome 0 x R ra t ⟨s, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, Kept.intro⟩, hm⟩

/-- A callee's give-up is the routine's. -/
theorem out_of {R : SepProp} {ra : Int64} {t' s : MachineData} {pc : Int64} (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc s.noMem)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) (hm : s.dmem ⊨ anyHeap ∗ R) : (Ct W E).Outcome 0 x R ra t ⟨s, pc⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 Kept.intro, hm⟩

/-! ## The storing walk's memory given back, and shrunk to the buffer -/

omit [XHost] in
/-- The stack area and the bytes above it are one area. -/
theorem area_join {lo b : BitVec 64} {n : Nat} (h1 : lo.toNat ≤ b.toNat) (h2 : b.toNat + n ≤ 2 ^ 64) :
    memRegion lo (b.toNat - lo.toNat) ∗ memRegion b n = memRegion lo (b.toNat + n - lo.toNat) := by
  have hs := memRegion_split lo (b.toNat - lo.toNat) n (by lia)
  rw [show b.toNat - lo.toNat + n = b.toNat + n - lo.toNat by lia] at hs
  have e : lo + BitVec.ofNat 64 (b.toNat - lo.toNat) = b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := b.isLt
    lia
  rw [e] at hs
  exact hs.symm

omit [XHost] in
theorem area_move {lo b : BitVec 64} {c p : Nat} (h1 : lo.toNat ≤ b.toNat) (h2 : b.toNat + (c + p) < 2 ^ 64) :
    memRegion lo (b.toNat - lo.toNat) ∗ memRegion b (c + p) =
      memRegion lo ((b + BitVec.ofNat 64 c).toNat - lo.toNat) ∗ memRegion (b + BitVec.ofNat 64 c) p := by
  have e : (b + BitVec.ofNat 64 c).toNat = b.toNat + c := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [area_join h1 (by lia), area_join (by rw [e]; lia) (by rw [e]; lia), e, show b.toNat + c + p = b.toNat + (c + p) by lia]

/-- The arguments stored are the walk's bytes again. -/
theorem memW_free {R : SepProp} {ra : Int64} {g : St (KView.withEnv W)} {A : List Handle} {b : BitVec 64} (hA : A.length ≤ 255) :
    MemW x R ra t g A b ⊢ MemW x R ra t g [] b := by
  simp only [MemW, List.length_nil, List.map_nil, ConLecheX86.Prove.Store.pointsToWords32_nil, emp_sepConj, Nat.mul_zero, Nat.sub_zero]
  refine sepConj_mono_right (sepConj_mono_right ?_)
  have hs := memRegion_split b (1024 - 4 * A.length) (4 * A.length) (by lia)
  rw [show 1024 - 4 * A.length + 4 * A.length = 1024 by lia] at hs
  rw [hs, sepConj_assoc]
  have hw := words32_region (b + BitVec.ofNat 64 (1024 - 4 * A.length)) (A.map (BitVec.ofNat 32)) (by rw [List.length_map]; lia)
  rw [List.length_map] at hw
  exact sepConj_mono_right (sepConj_mono_left hw)

/-- **The walk's frame shrunk to the buffer**: the arguments stay where they were stored, the bytes below the buffer go to the stack area. -/
theorem memW_lbody {R : SepProp} {ra : Int64} {g : St (KView.withEnv W)} {A : List Handle} {b : BitVec 64} (hA : A.length ≤ 255)
    (h1 : x.lo.toNat ≤ b.toNat) (h2 : b.toNat + 1104 < 2 ^ 64) :
    MemW x R ra t g A b ⊢
      MemL x R ra t g A.length (Args A (b + 1104#64)) none (b + 1104#64) (b + BitVec.ofNat 64 (1024 - bufSz A.length)) := by
  have hB4 := bufSz_ge A.length
  have hB24 : bufSz A.length ≤ 1024 := by unfold bufSz; lia
  have e1 := area_move (lo := x.lo) (b := b) (c := 1024 - bufSz A.length) (p := bufSz A.length - 4 * A.length) h1 (by lia)
  rw [show 1024 - bufSz A.length + (bufSz A.length - 4 * A.length) = 1024 - 4 * A.length by lia] at e1
  have e2 : b + 1104#64 - 80#64 - BitVec.ofNat 64 (4 * A.length) = b + BitVec.ofNat 64 (1024 - 4 * A.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e3 := memRegion_split (b + 1024#64) 24 56 (by decide)
  have e4 := memRegion_split (b + 1024#64 + BitVec.ofNat 64 24) 8 48 (by decide)
  rw [show (24 : Nat) + 56 = 80 from rfl] at e3
  rw [show (8 : Nat) + 48 = 56 from rfl] at e4
  rw [e4] at e3
  simp only [MemW, MemL, Knot, Args, LCell]
  rw [e2, e3, show b + 1104#64 - 80#64 = b + 1024#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show b + 1104#64 - 56#64 = b + 1024#64 + BitVec.ofNat 64 24 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 1104#64 - 48#64 = b + 1024#64 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have key : ∀ {P1 P2 Q1 Q2 T1 K1 K2 C1 M1 M2 M3 : SepProp}, P1 ∗ P2 = Q1 ∗ Q2 →
      T1 ∗ ((K1 ∗ (K2 ∗ P1)) ∗ (P2 ∗ (C1 ∗ ((M1 ∗ (M2 ∗ M3)) ∗ R)))) ⊢ T1 ∗ ((K1 ∗ (K2 ∗ Q1)) ∗ (Q2 ∗ (C1 ∗ ((M1 ∗ (M2 ∗ M3)) ∗ R)))) := by
    intro P1 P2 Q1 Q2 T1 K1 K2 C1 M1 M2 M3 h
    refine SepProp.entails_trans (Q := (P1 ∗ P2) ∗ (T1 ∗ K1 ∗ K2 ∗ C1 ∗ M1 ∗ M2 ∗ M3 ∗ R)) (Entails.of_eq (by ac_rfl)) ?_
    rw [h]
    exact Entails.of_eq (by ac_rfl)
  exact key e1

omit [XHost] in
/-- A unit read into a register. -/
theorem unit64 (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]; have := v.isLt; lia

omit [XHost] in
/-- A live node with a lambda's tag is a lambda. -/
theorem lam_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h)
    (h6 : BitVec.setWidth 8 (img.us.getD h 0#32) = 6#8) : ∃ ty b, st.viewE? h = some (.lam ty b) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  have htag := (ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv).1
  rw [← ConLecheX86.F2.Prove.F5.Spine.tag_byte, h6] at htag
  cases v <;> simp [tagOf] at htag
  exact ⟨_, _, hv⟩

/-! ## The head's node and its name's link word -/

/-- What the head's units say: its name, the link word in the name's node, the place of the kept value's word. -/
structure HeadAt (x : KArgs (KView.withEnv W) HDL) (hd nm : Nat) : Prop where
  view : ∃ us, x.σ.store.viewE? hd = some (.const nm us)
  fn : Red.appFnS x.σ.store x.a.i = some hd
  h32 : hd < 2 ^ 32
  h8 : hd + 8 ≤ x.x.img.us.length
  nm32 : nm < 2 ^ 32
  name : x.x.img.us.getD (hd + 2) 0#32 = BitVec.ofNat 32 nm
  nm5 : nm + 5 < x.x.img.us.length
  link : x.σ.store.declOf nm = 0 ↔ x.x.img.us.getD (nm + 4) 0#32 = 0#32

/-- The head of the side is a constant: the contract's fact. -/
theorem head_at (h : EntF E x t) (hu : unfoldableHeadH x.fe x.a.i x.σ = .ok (true, x.σ)) {hd : Handle} (hf : Red.appFnS x.σ.store x.a.i = some hd) :
    ∃ nm, HeadAt x hd nm := by
  obtain ⟨hd', nm, us, cv, v, hint, hf', hv, hfv, hl⟩ := ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_facts hu
  obtain rfl : hd = hd' := by rw [hf] at hf'; exact Option.some.inj hf'
  have hok := h.rep.1
  obtain ⟨-, -, -, hend, hw32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  obtain ⟨⟨w, hw⟩, -, hn32, -, hpk⟩ := viewE_const2 hok hv
  have hu8 : (Node.e (NodeE.const nm us)).units = 8 := by simp [Node.units, Node.small, Node.words]
  rw [hu8] at hend
  refine ⟨nm, ⟨us, hv⟩, hf, hw32, hend, hn32, ?_, ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hw, ?_⟩
  · have h1 := ConLecheX86.Prove.Store.u64At_low x.x.img.us (hd + 2)
    rw [hpk] at h1
    apply BitVec.eq_of_toNat_eq
    rw [show (0#32 : BitVec 32) = 0 from rfl, ← h1, BitVec.toNat_ofNat]
    simp only [pack, BitVec.toNat_ofNat]
    lia
  · have hr : ConLecheX86.F2.Prove.Env.EnvRep x.σ.store x.fe x.x.img x.x.env := h.rep.2.2.1.rep
    have h1 := (hr.word nm w hw).1
    rw [ConLecheX86.F2.Prove.Env.nw_toNat] at h1
    rw [h1]
    exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩

theorem noRaw_link {hd nm : Handle} (h : HeadAt x hd nm) (h0 : x.σ.store.declOf nm = 0) : NoRaw E x := by
  refine noRaw_of fun args hd' nm' us ha hf hv hp => rawBody_link ?_
  obtain rfl : hd = hd' := by have := h.fn; rw [hf] at this; exact (Option.some.inj this).symm
  obtain ⟨us', hv'⟩ := h.view
  rw [hv'] at hv
  injection hv with hv; injection hv with h1 h2
  subst h1
  unfold EnvT.findH; rw [h0]

/-- The kept value's word is what the model finds at the head. -/
theorem kept_word (hL : Laws W E) (h : EntF E x t) {hd nm : Handle} (hh : HeadAt x hd nm) :
    (x.x.img.us.getD (hd + 7) 0#32 = 0#32 → probeConstVal hd x.σ = .ok (none, x.σ)) ∧
      (x.x.img.us.getD (hd + 7) 0#32 ≠ 0#32 → probeConstVal hd x.σ = .ok (some (x.x.img.us.getD (hd + 7) 0#32).toNat, x.σ) ∧
        LiveE x.σ.store (x.x.img.us.getD (hd + 7) 0#32).toNat) := by
  obtain ⟨us, hv⟩ := hh.view
  have hC : ConLecheX86.Prove.View.IsConstN x.σ.store hd := ⟨nm, us, ConLecheX86.Link.node?_of_viewE hv⟩
  obtain ⟨hget, hlive⟩ := hL.cv h.rep.2.2.2.2 hd hC
  have e : ConLecheX86.F2.Prove.Kept.cvalRead x.x.img.us hd = (x.x.img.us.getD (hd + 7) 0#32).toNat := rfl
  rw [e, ConLecheX86.Prove.Kept.dec32_def] at hget
  have hp : probeConstVal hd x.σ = .ok (x.σ.constVal.get? hd, x.σ) := rfl
  constructor
  · intro h0
    rw [hp, hget, h0]; rfl
  · intro h0
    have h1 : (x.x.img.us.getD (hd + 7) 0#32).toNat ≠ 0 := fun hc => h0 (BitVec.eq_of_toNat_eq hc)
    rw [ite_eq_right h1] at hget
    exact ⟨by rw [hp, hget], hlive _ hget⟩

/-- A value is kept: nothing is owed. -/
theorem noRaw_kept {hd nm v : Handle} (h : HeadAt x hd nm) (hp : probeConstVal hd x.σ = .ok (some v, x.σ)) : NoRaw E x := by
  intro args hd' nm' us ha hf hv hp'
  obtain rfl : hd = hd' := by have := h.fn; rw [hf] at this; exact (Option.some.inj this).symm
  rw [hp] at hp'
  injection hp' with hp'; injection hp' with h1 h2; cases h1

/-- From the start to the constant, at a list of arguments. -/
theorem start_const {hd nm : Handle} (hu : unfoldableHeadH x.fe x.a.i x.σ = .ok (true, x.σ)) (h : HeadAt x hd nm) {args : List Handle}
    (ha : Red.appArgsAccS x.σ.store x.a.i [] = some args) : start E x x.σ = constX E x args hd nm x.σ := by
  obtain ⟨hd', nm', us, cv, v, hint, hf', hv, hfv, hl⟩ := ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_facts hu
  obtain rfl : hd = hd' := by have := h.fn; rw [hf'] at this; exact (Option.some.inj this).symm
  obtain ⟨us', hv'⟩ := h.view
  have hv2 := hv
  rw [hv'] at hv2
  injection hv2 with hv2; injection hv2 with h1 h2
  subst h1
  exact lim_start hf' hv hfv hl ha

end

end ConLecheX86.F2.Prove.UwL
