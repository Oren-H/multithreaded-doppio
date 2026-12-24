import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.WhnfBase2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M1.LinkBase
import ConLecheX86.Prove.F7.WcR3Aux

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

/-- A level-list node's count word (units `us + 2`, `us + 3`) and place. -/
theorem ls_word {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Handle} {L : List Handle}
    (hl : st.viewLs? us = some L) :
    u64At img.us (us + 2) = BitVec.ofNat 64 L.length ∧ us + 4 ≤ img.us.length ∧ us < 2 ^ 32 := by
  have hn := ConLecheX86.Link.node?_of_viewLs hl
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨-, hF⟩ := hok.arena.node us ent hent
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at hF h1
  have hu : 4 ≤ (Node.ls L).units := by
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false]
    omega
  refine ⟨hF.1, ?_, ?_⟩ <;> simp only [Handle] at h1 ⊢ <;> omega

theorem node_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle} {nd : Node}
    (hn : st.node? c = some nd) : c + 2 ≤ img.us.length ∧ c < 2 ^ 32 := by
  obtain ⟨ent, hent, -⟩ := node?_eq_some hn
  have h1 := hok.wf2.span c ent hent
  have h2 : 3 ≤ ent.node.units := by
    unfold Node.units
    split
    · omega
    · have := two_le_words ent.node; omega
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  constructor <;> simp only [Handle] at h1 ⊢ <;> omega

theorem ls_len_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Handle} {L : List Handle}
    (hl : st.viewLs? us = some L) : L.length < 2 ^ 34 := by
  have hn := ConLecheX86.Link.node?_of_viewLs hl
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  rw [hev] at h1
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at h1
  simp only [Handle] at h1 ⊢
  omega

/-- **The constant `env_find` found is the one of that name**. -/
theorem findV_name {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e) {n : Handle}
    {c : CInfoH} (hf : fe.findV st n = some c) : c.cv.name = n := by
  unfold EnvV.findV at hf
  split at hf
  · rename_i c' hc'
    cases hf
    have := List.find?_some hc'
    simpa using this
  · unfold EnvT.findH at hf
    split at hf
    · rename_i i hi
      have hd : st.declOf n ≠ 0 := by rw [hi]; omega
      obtain ⟨v, hv⟩ := hr.decl_name n hd
      exact hr.name n v i c hv hi hf
    · cases hf

section Model

variable {L : WcL} {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat} {P : List Handle}
  {cur : Handle}

theorem app_done {σ σ' : RState} {f a h : Handle} {hv : NodeE}
    (hv1 : σ.store.viewE? cur = some (.app f a)) (ha : Red.appFnS σ.store cur = some h)
    (hv2 : σ.store.viewE? h = some hv) (hs : Red.isStuckHeadN hv = true)
    (hst : whnfStuckHF2 fe e k d h cur σ = .ok (.done cur, σ')) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (m + 1) L.r P cur σ = finH L fe e c P cur σ' := by
  rw [loop_stuck hv1 ha hv2 hs]
  simp only [bind, StateT.bind, hst, Except.bind]

theorem app_cont {σ σ' : RState} {f a h r : Handle} {hv : NodeE}
    (hv1 : σ.store.viewE? cur = some (.app f a)) (ha : Red.appFnS σ.store cur = some h)
    (hv2 : σ.store.viewE? h = some hv) (hs : Red.isStuckHeadN hv = true)
    (hst : whnfStuckHF2 fe e k d h cur σ = .ok (.cont r, σ')) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (m + 1) L.r P cur σ = whnfCoreLoopWF2 L.lim L.C fe e k d c m L.r P r σ' := by
  rw [loop_stuck hv1 ha hv2 hs]
  simp only [bind, StateT.bind, hst, Except.bind]

theorem stuck_iota_none {h cn us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH}
    {na : Nat} {args : List Handle} {σ σ' : RState} (hv1 : σ.store.viewE? h = some (.const cn us))
    (hf : fe.findV σ.store cn = some (.recInfo cv mI rP isK rules)) (hus : σ.store.lsLen? us = some cv.lps.length)
    (hna : Red.numArgsS σ.store cur 0 = some na) (hle : mI + 1 ≤ na)
    (hargs : Red.appArgsAccS σ.store cur [] = some args)
    (hi : iotaRecHF2 fe e k d cn us cv mI rP isK rules args.toArray σ = .ok (none, σ')) :
    whnfStuckHF2 fe e k d h cur σ = .ok (.done cur, σ') := by
  rw [stuck_iota hv1 hf hus hna hle hargs]
  simp only [bind, StateT.bind, hi, Except.bind, Pure.pure, StateT.pure, Except.pure]

theorem stuck_iota_some {h cn us e'' r : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} {na : Nat} {args : List Handle} {σ σ2 σ3 : RState}
    (hv1 : σ.store.viewE? h = some (.const cn us))
    (hf : fe.findV σ.store cn = some (.recInfo cv mI rP isK rules)) (hus : σ.store.lsLen? us = some cv.lps.length)
    (hna : Red.numArgsS σ.store cur 0 = some na) (hle : mI + 1 ≤ na)
    (hargs : Red.appArgsAccS σ.store cur [] = some args)
    (hi : iotaRecHF2 fe e k d cn us cv mI rP isK rules args.toArray σ = .ok (some e'', σ2))
    (hm : Red.mkAppRangeF2 e'' args.toArray (mI + 1) args.toArray.size σ2 = .ok (r, σ3)) :
    whnfStuckHF2 fe e k d h cur σ = .ok (.cont r, σ3) := by
  rw [stuck_iota hv1 hf hus hna hle hargs]
  simp only [bind, StateT.bind, hi, hm, Except.bind, Pure.pure, StateT.pure, Except.pure]

end Model

/-! ## The CREC a lookup found -/

theorem crec_split3 [XHost] {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (S : BitVec 64) (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e) (ha : EnvAcc e)
    (h : CRecAt e c rax rdx) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (ob : BitVec 64) (Rest : SepProp),
      rax = base + ob * 8#64 ∧ ob.toNat = o ∧ rdx = base ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK base (8 * ws.length) ∧ EnvCells S e = (base ↦₆₄* ws) ∗ Rest := by
  have hob : ∀ o : Nat, o < 2 ^ 61 → (BitVec.ofNat 64 o).toNat = o ∧
      BitVec.ofNat 64 (8 * o) = BitVec.ofNat 64 o * 8#64 := by
    intro o ho
    refine ⟨by simp only [BitVec.toNat_ofNat]; omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
    omega
  obtain ⟨o, ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩⟩ := h
  · have hl := hc.1
    have := hr.et_le
    have := hr.ews_cap
    have := hr.eb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by omega)
    refine ⟨e.eb, e.ews, e.et, o, BitVec.ofNat 64 o,
      ConLecheX86.Prove.F7.WhnfCore.R3Aux.EnvW3 S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws),
      by rw [h1, ho2], ho1, h2, hc, hr.et_le, hr.eb_geom.2, RdOK.of_wr ha.1, ?_⟩
    simp only [EnvCells, ConLecheX86.Prove.F7.WhnfCore.R3Aux.EnvW3, sepConj_assoc]
    ac_rfl
  · have hl := hc.1
    have := hr.rt_le
    have := hr.rb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by
      have h64 := hr.rb_geom.2
      omega)
    refine ⟨e.rb, e.rws, e.rt, o, BitVec.ofNat 64 o,
      ConLecheX86.Prove.F7.WhnfCore.R3Aux.EnvW3 S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws),
      by rw [h1, ho2], ho1, h2, hc, hr.rt_le, (Nat.le_of_lt hr.rb_geom.2), RdOK.of_wr ha.2.2.2, ?_⟩
    simp only [EnvCells, ConLecheX86.Prove.F7.WhnfCore.R3Aux.EnvW3, sepConj_assoc]
    ac_rfl

theorem live_facts3 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    fld (hdrAt img.us h) 0 8 = tagOf (.e v) ∧ FieldsOK2 img.us h (.e v) ∧ 1 ≤ h ∧
      h + (Node.e v).units ≤ img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := live_facts2 hok hv
  exact ⟨a1, a2, by omega, a4, a5⟩

theorem wpS_callSpineFillR [XHost] (V : KView) {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β : Type}
    (htgt : ∀ mm pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 f)
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp)
    (e : Handle) (buf : BitVec 64) (k : Nat)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec (memRegion buf (4 * k) ∗ F))
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = e) (hrsi : s.regs.rsi.toBitVec = buf) (hrdx : s.regs.rdx.toBitVec.toNat = k)
    (he : (σ.store.viewE? e).isSome) (hk : Red.numArgsS σ.store e 0 = some k)
    (hbuf : buf.toNat + 4 * k ≤ 2 ^ 64) (hwr : WrOK buf (4 * k))
    (hrep : KRep V y.fe x σ)
    (hacc : KAcc V y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS σ.store e [] = some args →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec
        (ConLecheX86.Prove.Store.pointsToWords32 buf (args.map (BitVec.ofNat 32)) ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_words32 (a := buf) (k := k)
    (Y := KCells V y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ xc ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F) hbuf
    (SepProp.entails_trans hmem (by simp only [KAt]; xent)) ?_
  intro old hold
  exact ConLecheX86.F2.Prove.F7.wpS_callSpineFill V (fun mm _ pr => htgt mm pr) hc y x σ φ xc e buf k old
    (by simp only [KAt]; xent) h14 h15 hrdi hrsi hrdx he hk hold hbuf hwr hrep hacc harea hlo8 hal hdf hret

/-- After the callees: buffer A (a callee's read-only cells) given back, the knot form's memory re-split. -/
theorem r3_kat_free [XHost] (V : KView) {β : Type} (y : KArgs V β) (x : KImg V) (φ : Nat) {r : BitVec 64}
    {B k : Nat} (cs : List (BitVec 32)) (hcs : cs.length = k) (hn : y.lo.toNat + B ≤ r.toNat) (hB : 4 * k ≤ B)
    (X R : SepProp) :
    KAt V y x φ (ConLecheX86.Prove.Store.pointsToWords32 (r - BitVec.ofNat 64 B) cs) (r - BitVec.ofNat 64 B)
        (X ∗ memRegion (r - BitVec.ofNat 64 B + BitVec.ofNat 64 (4 * k)) (B - 4 * k) ∗ R) ⊢
      KCells V y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ memRegion y.lo (r.toNat - y.lo.toNat) ∗ X ∗ R := by
  subst hcs
  unfold KAt
  refine SepProp.entails_trans (Q := (ConLecheX86.Prove.Store.pointsToWords32 (r - BitVec.ofNat 64 B) cs ∗
      memRegion (r - BitVec.ofNat 64 B + BitVec.ofNat 64 (4 * cs.length)) (B - 4 * cs.length) ∗
      memRegion y.lo ((r - BitVec.ofNat 64 B).toNat - y.lo.toNat)) ∗
      (KCells V y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ X ∗ R)) (by xent) ?_
  refine SepProp.entails_trans (sepConj_mono_left (ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_free hn hB)) ?_
  xent

theorem r3_tag_eqU {us : List (BitVec 32)} {j : Nat} {v : Node} {N : Nat} (ht : fld (hdrAt us j) 0 8 = tagOf v)
    (hN : N < 256) (h : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) = BitVec.ofNat 32 N) :
    tagOf v = N := by
  have h1 := tag32u us j
  rw [h, ht, BitVec.toNat_ofNat] at h1
  omega

theorem r3_tag_neU {us : List (BitVec 32)} {j : Nat} {v : Node} {N : Nat} (ht : fld (hdrAt us j) 0 8 = tagOf v)
    (hN : N < 256) (h : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) == BitVec.ofNat 32 N) = false) :
    tagOf v ≠ N := by
  intro he
  have : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) = BitVec.ofNat 32 N := by
    apply BitVec.eq_of_toNat_eq
    rw [tag32u, ht, he, BitVec.toNat_ofNat]
    omega
  rw [this] at h
  simp at h

/-! ## The common facts at a cut, re-established at an exit -/

section ComRe

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH}

theorem com_re {n f : Nat} {y : KArgs (KView.withEnv W) HFD} {t : MachineData} {σ : RState}
    {x : KImg (KView.withEnv W)} {φ : Nat} {P : List Handle} {sp : BitVec 64} {rest : RM Handle}
    {s : MachineData} (hc : Com W K n f y t σ x φ P sp rest s) {s' : MachineData}
    (hsp : s'.regs.rsp.toBitVec = sp) (hbp : s'.regs.rbp.toBitVec = fb t) (h12 : s'.regs.r12 = s.regs.r12)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hk : Kept t s')
    {σ' : RState} {x' : KImg (KView.withEnv W)} {φ' : Nat} {rest' : RM Handle}
    (hφ : φ' ≤ φ) (hm : (K y.fe n y.e).whnfCore y.a.f y.a.d y.a.i y.σ = rest' σ')
    (hrep : KRep (KView.withEnv W) y.fe x' σ') (hgeo : KGeom (KView.withEnv W) x x')
    (hext : σ.store.Ext σ'.store) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ'.store x.img x'.img)
    (hpl : ∀ p ∈ P, ConLecheX86.F2.Prove.F7.KeyE σ'.store p) :
    Com W K n f y t σ' x' φ' P sp rest' s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -, b3, b4, b5, -, -, b8, b9, b10, b11, c1, c2, c3, cpk, -, -, c6, c7, c8, -,
    c10⟩ := hc
  exact ⟨a1, a2, a3, a4, a5, a6, a7, hsp, hbp, by rw [h12]; exact b3, by rw [h14]; exact b4, by rw [h15]; exact b5,
    hdf, hk, b8, b9, b10, b11, c1, c2, by omega,
    ConLecheX86.F2.Prove.F7.KPadsKept.trans c7 hext cpk hext_pk, hm, hrep, c6.trans hgeo, c7.trans hext, c8.of_geom hgeo, hpl, c10⟩

end ComRe

end ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux
