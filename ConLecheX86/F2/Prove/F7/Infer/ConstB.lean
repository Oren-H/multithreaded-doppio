import ConLecheX86.F2.Prove.F7.Infer.Simple
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.BodyRet
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Infer.ConstB
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.ConstB
open_if_ns ConLecheX86.Prove.F7.Infer.Body.ConstB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body
open ConLecheX86.F2.Prove.F7.Infer.Body.Simple

section Find

variable (W : KView) [XHost]

set_option maxRecDepth 100000 in
/-- **`env_find` called from a function in the knot form**. -/
theorem cb_callEnvFind {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 f)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) β) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ : RState) (φ : Nat) (xc : SepProp)
    (nm : Handle)
    (hmem : P ⊢ KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y x φ xc s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = nm) (hnm : ∃ v, σ.store.node? nm = some (.n v))
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x σ) (hφ : φ < 2 ^ 64)
    (hacc : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (φ' : Nat), φ' ≤ φ → ConLecheX86.Prove.F7.Infer.Body.ConstB.CbAns y.fe σ.store x.env nm (afterCall s s') →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y x φ' xc s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub := ConLecheX86.Prove.F7.Infer.Body.ConstB.cb_sub8 s.regs.rsp.toBitVec (by omega)
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  let fa : ConLecheX86.F2.Prove.Env.FindArgs := { st := σ.store, V := y.fe, img := x.img, e := x.env, n := nm, f := φ }
  have e14 : (callEntry s 0).noMem.regs.r14.toBitVec = y.S := by rw [callEntry_r14]; exact h14
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [callEntry_r15]; exact h15
  have e14' : (callEntry s 0).regs.r14.toBitVec = y.S := e14
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  refine wpS_callR' htgt hc (x := fa)
    (F := (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells y.S x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗
      (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells y.S y.B x.kept ∗ LimitCell y.S y.lim ∗
      TowerCell y.S y.e ∗ xc ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (ConLecheX86.F2.Prove.Env.envFindC.pre fa (callEntry s 0).noMem ∗ _)
    simp only [ConLecheX86.F2.Prove.Env.envFindC, e14', e15', fa, KAt, KCells, KnotWords, F7.FuelCell, Env.FuelCell]
    rw [hsplit, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl]
    xent
  ·
    refine ⟨⟨hrep.1, hrep.2.2.1.1, hnm, ?_⟩, hφ⟩
    show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = nm
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    exact hrdi
  ·
    intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [ConLecheX86.F2.Prove.Env.envFindC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨hφ', hh1⟩ := hh1
    obtain ⟨hans, -⟩ := hres
    refine hret s' φ' hφ' hans mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [fa, e14', e15', KAt, KCells, KnotWords, F7.FuelCell, Env.FuelCell, Reg64s.get64]
    rw [hsplit, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
      (any_absorb hm')))))))
  ·
    refine ⟨?_, ?_⟩
    · rw [e14, e15]; exact hacc.1
    · exact hacc.2.2.1
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end Find

/-! ## Store facts of a const node -/

/-- The children of a const node of a store whose image is good: the name is a NAME node, the level list a list
node whose word 1 is its length, both below the node. -/
theorem cb_kids {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {i c us : Nat}
    (hv : st.viewE? i = some (.const c us)) :
    c < i ∧ us < i ∧ (∃ w, st.node? c = some (.n w)) ∧ ∃ usL, st.viewLs? us = some usL ∧
      us + 4 ≤ img.us.length ∧ u64At img.us (us + 2) = BitVec.ofNat 64 usL.length ∧ usL.length < 2 ^ 33 := by
  obtain ⟨G, hG⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv)
  have hd : st.decodeE i = ConLecheX86.Model.opt2 ConLeche.Expr.const (st.decodeN c) (st.decodeLs us) :=
    ConLecheX86.Link.decodeE_of_view hok.wf hv
  rw [hG] at hd
  obtain ⟨C, Us, hC, hUs, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hd.symm
  obtain ⟨c', us', h1, h2, h3, -, -⟩ := ConLecheX86.Link.decodeE_const_inv hG
  rw [hv] at h1
  cases h1
  have hnc : ∃ w, st.node? c = some (.n w) := by
    have := ConLecheX86.Link.decodeN_inv hC
    cases C with
    | anonymous => exact ⟨_, ConLecheX86.Link.node?_of_viewN this⟩
    | str p x =>
      obtain ⟨ph, xh, hv', -⟩ := this
      exact ⟨_, ConLecheX86.Link.node?_of_viewN hv'⟩
    | num p k =>
      obtain ⟨ph, hv', -⟩ := this
      exact ⟨_, ConLecheX86.Link.node?_of_viewN hv'⟩
  obtain ⟨usL, hls, -, -⟩ := ConLecheX86.Link.decodeLs_inv hUs
  obtain ⟨ent, he, hnode⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewLs hls)
  have hs := hok.wf2.span us ent he
  have hs2 : (us : Nat) + ent.node.units ≤ st.top := hs.2
  have hw : ent.node.units = 2 * (2 + (usL.length + 1) / 2) := by rw [hnode]; rfl
  have := hok.wf2.top_le
  have := hok.wf2.cap_le
  have hf : FieldsOK2 img.us us (.ls usL) := by
    have h := (hok.arena.node us ent he).2
    rw [hnode] at h
    exact h
  have hlen := hok.arena.len
  refine ⟨h2, h3, hnc, usL, hls, by omega, hf.1, by omega⟩

theorem cb_found [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    (henv : EnvRep st V img e) (hacc : EnvAcc e) (h : CRecAt e c rax rdx) (S : BitVec 64) :
    ∃ (o : Nat) (b : BitVec 64) (ws : List (BitVec 64)) (lim : Nat) (Q : SepProp),
      rax = b + BitVec.ofNat 64 (8 * o) ∧ rdx = b ∧ CRecOK ws lim o c ∧
        (0 < b.toNat ∧ b.toNat + 8 * ws.length ≤ 2 ^ 64) ∧ lim ≤ ws.length ∧ WrOK b (8 * ws.length) ∧
        EnvCells S e = ((b ↦₆₄* ws) ∗ Q) := by
  obtain ⟨o, ⟨hra, hrd, hok⟩ | ⟨hra, hrd, hok⟩⟩ := h
  · refine ⟨o, e.eb, e.ews, e.et, ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗ ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗
      ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗ ((S + 1392#64) ↦₆₄ e.rb) ∗
      ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗
      (e.rb ↦₆₄* e.rws), hra, hrd, hok, henv.eb_geom, henv.et_le, hacc.1, ConLecheX86.Prove.F7.Infer.Body.ConstB.cb_eq_of ?_ ?_⟩
    · simp only [EnvCells]; xent
    · simp only [EnvCells]; xent
  · refine ⟨o, e.rb, e.rws, e.rt, ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗ ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗
      ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗ ((S + 1392#64) ↦₆₄ e.rb) ∗
      ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗
      (e.mb ↦₆₄* e.mws), hra, hrd, hok, ⟨henv.rb_geom.1, Nat.le_of_lt henv.rb_geom.2⟩, henv.rt_le, hacc.2.2.2,
      ConLecheX86.Prove.F7.Infer.Body.ConstB.cb_eq_of ?_ ?_⟩
    · simp only [EnvCells]; xent
    · simp only [EnvCells]; xent

/-! ## u32 loads -/

/-! ## The model's clause -/

theorem cb_constTyCompute_eq {fe : EnvV} {k n us : Handle} {σ : RState} {ci : CInfoH}
    (hv : σ.store.viewE? k = some (.const n us)) (hf : fe.findV σ.store n = some ci) :
    constTyComputeF2 fe k σ = constTyOfHF2 fe n us σ := by
  simp [constTyComputeF2, constTyOfHF2, Red.view, Red.readS, Red.findC, findC, instLevelParamsHF2, Red.instLPHF2,
    hv, hf, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.bind,
    Except.pure]

theorem cb_constTyAtFH_compute_eq {fe : EnvV} {k n us : Handle} {σ : RState} {ci : CInfoH}
    (hv : σ.store.viewE? k = some (.const n us)) (hf : fe.findV σ.store n = some ci) :
    constTyAtFH fe (constTyComputeF2 fe) k σ = constTyAtFH fe (fun _ => constTyOfHF2 fe n us) k σ := by
  simp only [constTyAtFH, probeConstTyAt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.bind, Except.pure]
  rcases (σ.constTy.get? k).filter _ with _ | i
  · show StateT.bind _ _ σ = StateT.bind _ _ σ
    unfold StateT.bind
    rw [cb_constTyCompute_eq hv hf]
  · rfl

/-- The `const` clause of M3b's `inferBodyH`, on a found constant whose level-parameter count is the node's
level-list length, and the tail's run (`constTyAtFH` with M3b's compute). -/
theorem ib_const (k : KnotH) {fe : EnvV} {d i : Nat} {σ σ2 : RState} {c us r : Nat} {ci : CInfoH}
    (hv : σ.store.viewE? i = some (.const c us)) (hf : fe.findV σ.store c = some ci)
    (hl : σ.store.lsLen? us = some ci.cv.lps.length)
    (htail : constTyAtFH fe (fun _ => constTyOfHF2 fe c us) i σ = .ok (r, σ2)) :
    inferBodyHF2 k fe d i σ = .ok (r, σ2) := by
  show (viewE i >>= _) σ = _
  rw [RM.bind_ok (sim_viewE hv)]
  show (findC fe c >>= _) σ = _
  rw [RM.bind_ok (show findC fe c σ = .ok (fe.findV σ.store c, σ) from rfl), hf]
  show (lsLen us >>= _) σ = _
  rw [RM.bind_ok (ConLecheX86.Link.lsLen_ok.2 ⟨hl, rfl⟩)]
  rw [ite_cond_eq_true _ _ (eq_true rfl)]
  exact htail

theorem ib_constS {pk : Handle → RM (Option Handle)} (k : KnotH) {fe : EnvV} {d i : Nat} {σ σ2 : RState} {c us r : Nat} {ci : CInfoH}
    (hv : σ.store.viewE? i = some (.const c us)) (hf : fe.findV σ.store c = some ci)
    (hl : σ.store.lsLen? us = some ci.cv.lps.length)
    (htail : constTyAtFH fe (fun _ => constTyOfHF2 fe c us) i σ = .ok (r, σ2)) :
    inferBodySHF2 pk k fe d i σ = .ok (r, σ2) := by
  show (viewE i >>= _) σ = _
  rw [RM.bind_ok (sim_viewE hv)]
  show (findC fe c >>= _) σ = _
  rw [RM.bind_ok (show findC fe c σ = .ok (fe.findV σ.store c, σ) from rfl), hf]
  show (lsLen us >>= _) σ = _
  rw [RM.bind_ok (ConLecheX86.Link.lsLen_ok.2 ⟨hl, rfl⟩)]
  rw [ite_cond_eq_true _ _ (eq_true rfl)]
  exact htail

/-! ## The arm -/

section Arm

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem const_region {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k)
    (hL : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → 83 ≤ x.hs.length)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hct : (F2.Prove.F5c.constTyAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_ty_at"))
    (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (c us : Nat) :
    (acuts W "infer_body__const" n y R ra t (.const c us)).Region ((bodyC L W K n).Outcome 0 y R ra t) .arm := by
  xenter hk
  obtain ⟨hb, ht88, hsn, hlo', hal0, harea8, hS, hB⟩ := arm_facts W hpre
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hax, hentry, hview, hrep, hacc⟩ := hpre
  obtain ⟨hS14, hB15, hal, hlim, harea, hlo, hφn, hφt, hd64, hi32⟩ := id hentry
  have hfo : u64At y.x.img.us (y.a.i + 2) = pack c us := sim_fields hrep.1.arena hview
  obtain ⟨hi3, hi32'⟩ := sim_span hrep.1 hview rfl
  obtain ⟨hci, husi, hnc, usL, hls, hus2, hw1, hul⟩ := cb_kids hrep.1 hview
  have hc32 : c < 2 ^ 32 := by omega
  have hus32 : us < 2 ^ 32 := by omega
  have hBw : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := hB ▸ hacc.1.2.1
  have hl83 : 83 ≤ y.x.hs.length := hL _ _ _ hrep
  refine bret_wpS_ent (amem_of W hb hsp hS hB) ?_
  simp only [AMem, KCells, StoreCells2]
  xrun hk
  refine cb_callEnvFind W (F := bret_FrameS ra t s.regs.rsp.toBitVec ∗ R) (by xtgt) hef y y.x y.σ y.φ emp c ?_
    hS.symm hB.symm ?_ hnc hrep (by unfold fuelTop at hφt; omega) hacc harea8
    (show y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat by unfold cStackSlack at hlo'; omega) hal0 hdf ?_ ?_
  · simp only [KAt, KCells, StoreCells2]
    rw [hS, hB]
    xent
  · show (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = c
    rw [hbx]
    exact sim_unit_val (sim_u64_pack hfo hc32 hus32).1 hc32
  · intro s1 φ1 hφ1 hans
    simp only [KAt, KCells, StoreCells2]
    rw [hS, hB]
    have hH24 : 24 < y.x.hs.length := by omega
    have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * y.x.hs.length) := hS ▸ hacc.2.2.2.1
    cases hf : y.fe.findV y.σ.store c with
    | none =>
      have hr0 : s1.regs.rax.toBitVec = 0#64 := by unfold ConLecheX86.Prove.F7.Infer.Body.ConstB.CbAns at hans; rw [hf] at hans; exact hans.1
      clear hans hf hview hfo hw1 hls hnc hrep hacc hmem hentry hef hct hL
      xstep 2
      · xrun hk
        all_goals
          xend
          first
          | exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.decline h14 h15 rfl hkept (sim_end_any hm (by xent))
          | exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (sim_end_any hm (by xent))
      · rename_i h0
        rw [hr0] at h0
        exact absurd h0 (by decide)
    | some ci =>
      have hans' : CRecAt y.x.env ci s1.regs.rax.toBitVec s1.regs.rdx.toBitVec := by
        unfold ConLecheX86.Prove.F7.Infer.Body.ConstB.CbAns at hans; rw [hf] at hans; exact hans
      have henv : EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.1
      have hnz : s1.regs.rax.toBitVec ≠ 0#64 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero henv hans'
      have hEacc : EnvAcc y.x.env := hacc.2.2.1
      have hK : Keep (KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe y.x y.σ ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∧
          y.σ.store.viewE? y.a.i = some (.const c us) ∧ y.fe.findV y.σ.store c = some ci ∧
          y.σ.store.viewLs? us = some usL ∧ EntryOK W n y t) := ⟨⟨hrep, hacc, hview, hf, hls, hentry⟩⟩
      obtain ⟨o, b, ws, lim, Q, hra, hrd, hok, hg, hetl, hEw, hEq⟩ :=
        cb_found henv hEacc hans' s.regs.r14.toBitVec
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec y.x.env =
        EnvCells s.regs.r14.toBitVec y.x.env from rfl, hEq]
      have ho6 := hok.1
      have hraN : s1.regs.rax.toBitVec.toNat = b.toNat + 8 * o := by
        rw [hra, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      clear hans hf hview hls hnc hrep hacc hmem hentry hef hL henv hEacc hans'
      xstep 2
      · exact absurd ‹_› hnz
      · xstep 1
        have hidx : (s1.regs.rax.toBitVec + 12#64 - b).toNat = 8 * (o + 1) + 4 := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, hraN, BitVec.toNat_ofNat]; omega
        rw [hidx, show (8 * (o + 1) + 4) / 8 = o + 1 by omega, show (8 * (o + 1) + 4) % 8 = 4 by omega]
        generalize hv1 : BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> (8 * 4))) = v1
        have hv1N : v1.toNat = fld (ws.getD (o + 1) 0) 32 32 := by rw [← hv1]; exact ConLecheX86.Prove.F7.Infer.Body.ConstB.cb_sw_hi _
        clear hv1
        have hla := hok.2.2.1
        have hpl : fld (ws.getD (o + 1) 0) 32 32 + 1 ≤ lim := by
          have := hla.1; unfold listWords at this; omega
        have hrdN : s1.regs.rdx.toBitVec.toNat = b.toNat := by rw [hrd]
        xstep 1
        have hidx2 : (s1.regs.rdx.toBitVec + v1 * 8#64 - b).toNat =
            8 * fld (ws.getD (o + 1) 0) 32 32 := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, hrdN, hv1N, BitVec.toNat_ofNat]; omega
        rw [hidx2, show 8 * fld (ws.getD (o + 1) 0) 32 32 / 8 = fld (ws.getD (o + 1) 0) 32 32 by
          omega]
        generalize hv2 : BitVec.setWidth 64 (BitVec.setWidth 32
          (ws.getD (fld (ws.getD (o + 1) 0) 32 32) 0#64)) = v2
        have hv2N : v2.toNat = ci.cv.lps.length := by
          rw [← hv2, ConLecheX86.Prove.F7.Infer.Body.ConstB.cb_sw_low]
          exact hla.2.1
        clear hv2 hidx hidx2
        xnormt
        refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := y.x.img.us) (by xent) hBw (fun hUb => ?_)
        obtain ⟨rc3, ac3⟩ := hUb.unit s.regs.rbx.toBitVec 12 3 rfl (by rw [hbx]; omega)
        xstep 1
        clear rc3 ac3
        generalize hv3 : BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32) = v3
        have hv3N : v3.toNat = us := by rw [← hv3, hbx]; exact sim_unit_val (sim_u64_pack hfo hc32 hus32).2 hus32
        clear hv3
        obtain ⟨rl2, al2⟩ := hUb.pair v3 8 2 rfl (by rw [hv3N]; omega)
        xstep 2
        ·
          xend
          exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (sim_end_any hm (by xent))
        · rename_i heq
          rw [hv3N, hw1] at heq
          have hlen : ci.cv.lps.length = usL.length := by
            have h2 := congrArg BitVec.toNat heq
            rw [hv2N, BitVec.toNat_ofNat] at h2
            omega
          obtain ⟨hrep, hacc, hview, hf, hls, hentry⟩ := hK.out
          have hll : y.σ.store.lsLen? us = some ci.cv.lps.length := by
            show (y.σ.store.viewLs? us).map List.length = _
            rw [hls, hlen]; rfl
          xrun hk
          xcallK2 hct with (⟨y.S, y.B, y.fe, y.x, y.σ, φ1, y.e, y.lo, y.lim, ⟨y.a.i⟩⟩ :
              KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.F5c.CK)
            (frame := F2)
          case hmem =>
            simp only [KAt, KCells, StoreCells2]
            rw [hS, hB, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec y.x.env =
              EnvCells s.regs.r14.toBitVec y.x.env from rfl, hEq]
            xent
          case h14 => exact hS.symm
          case h15 => exact hB.symm
          case hregs => exact ⟨zx32 hbx hi32, c, us, hview⟩
          case hrep => exact hrep
          case hn => show φ1 ≤ fuelTop; omega
          case htop => show φ1 ≤ fuelTop; omega
          case hlo => exact hlo
          case hneed => show y.lo.toNat + 80 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo'; omega
          case hacc => exact hacc
          case hxacc => trivial
          case harea => exact harea8
          case hal => exact hal0
          case hdf => rfl
          case hend =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (sim_end_any hm' (by xent))))
          case hret =>
            intro s2 v2' σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
            simp only [KAt]
            have hm2' : constTyAtFH y.fe (constTyComputeF2 y.fe) y.a.i y.σ = .ok (v2', σ2) := hm2
            have hφ2' : φ2 ≤ φ1 := hφ2
            obtain ⟨hr2, hl2⟩ := hres2
            have htail : constTyAtFH y.fe (fun _ => constTyOfHF2 y.fe c us) y.a.i y.σ = .ok (v2', σ2) :=
              (cb_constTyAtFH_compute_eq hview hf).symm.trans hm2'
            have hmod : bodyM L K n y.a y.fe y.e y.σ = .ok (v2', σ2) :=
              bm_simple L K hview (by simp [tagOf]) (fun _ => io_const hview) (fun _ k => ib_constS k hview hf hll htail)
                (fun k => ib_const k hview hf hll htail)
            clear hm2 hm2'
            xrun hk stops ["infer_body__ret"]
            refine to_ret L W K hk (fun _ h => Or.inl h) v2' σ2 x2 φ2
              ⟨hsp, rfl, hkept, h14, h15, hr2, hentry, hmod, hl2, hrep2, hgeo2, hext2, by omega, hext2_pk⟩ ?_
            intro m hm
            simp only [RetMem]
            rw [bret_frame_rel hb, ← hsp]
            xsep hm
  · intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (sim_end_any hm' (by xent))))

end Arm

/-- **`infer_body__const` meets its interface** (`ArmGoal`; `infer_body__unknown` is its not-found tail). -/
theorem const_arm [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)
    (n : Nat) (hL : ∀ fe x σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → 83 ≤ x.hs.length)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hct : (F2.Prove.F5c.constTyAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_ty_at")) :
    ∀ (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (c us : Nat),
      ArmGoal L W K "infer_body__const" n y R ra t (.const c us) := by
  intro y R ra t c us s hpre m hm
  exact (acuts W "infer_body__const" n y R ra t (.const c us)).runs_label
    (fun | .arm => const_region L W K hk hL hef hct n y R ra t c us) .arm rfl (s := { s with dmem := m }) hpre hm

end ConLecheX86.F2.Prove.F7.Infer.Body.ConstB
