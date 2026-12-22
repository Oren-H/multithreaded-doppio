import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.UnfoldWhnfIface2
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Prove.F7.UnfoldWhnfM2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.F7.WcR5Aux
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Prove.F7.UnfoldWhnfMeets2
import X86WP.Loop.Tactic
import ConLecheX86.Hand.Prove.F7.CvSiteRbp
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.Hand.Prove.Env.FindInline
import ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC
import ConLecheX86.Hand.Prove.F7.UwWalk

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg KCells KRep KGeom KAcc rmC whnfCoreC Geom)
open ConLecheX86.Prove.F7 (HD HFD LiveE KnotWords resH fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.F7.UnfoldWhnf

theorem none_mem {b lo ra v1 v2 v3 v4 v5 : BitVec 64} {A B R : SepProp}
    (h40 : lo.toNat + 40 ≤ (b + 40#64).toNat) :
    (((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗ ((b + 16#64) ↦₆₄ v3) ∗
      ((b + 8#64) ↦₆₄ v4) ∗ (b ↦₆₄ v5)) ∗ ((A ∗ B ∗ memRegion lo (b.toNat - lo.toNat)) ∗ R) ⊢
    memRegion (b + 40#64) 8 ∗ ((A ∗ B ∗ emp ∗ memRegion lo ((b + 40#64).toNat - lo.toNat)) ∗ R) := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by bv_omega
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by bv_omega
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by bv_omega
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by bv_omega
  have e5 : b + 40#64 - 40#64 = b := by bv_omega
  rw [ConLecheX86.Prove.F7.Whnf.frame5 h40, e1, e2, e3, e4, e5]
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (pointsTo64_memRegion _ _))))))) ?_
  xent

section None

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- What holds at `unfold_whnf_c__none`: `MidPre` and the model's answer none at the image's state. -/
def NonePre (n nu : Nat) (x : KArgs V HD) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
    (s : MachineData) : Prop :=
  MidPre V K n nu x t σ1 x1 φ1 s ∧ M3c.unfoldWhnfCHF2 (K x.fe n x.e) x.fe x.a.d x.a.i x.σ = .ok (none, σ1)

inductive NCut | none

/-- The one cut: the block's head. -/
def cutsN (n nu : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState)
    (x1 : KImg V) (φ1 : Nat) : Cuts NCut where
  lab | .none => "unfold_whnf_c__none"
  pre | .none => fun s => NonePre V K n nu x t σ1 x1 φ1 s
  mem | .none => fun s => SepProp.Satisfies (TailMem V x R ra t x1 φ1 s.regs.rsp.toBitVec)
  meas | .none => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_none {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w8 k) {n nu : Nat} (hnu : 40 ≤ nu)
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) :
    (cutsN V K n nu x R ra t σ1 x1 φ1).Region ((uwcC2 V K n nu).Outcome 0 x R ra t) .none := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hal, hargs, ⟨hacc, -, harea⟩, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩, hmdl⟩ := hpre
  simp only [TailMem, TailFr]
  have harea' : StackArea x.lo t.regs.rsp.toBitVec := harea
  have hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := ConLecheX86.Prove.F7.Whnf.t_of_s hsp
  have hneed : x.lo.toNat + nu ≤ t.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.2
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea'.guard (by omega)
  rw [hb] at hsr hsw
  have hlo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := harea'.1
  xrun hk
  xend
  refine rmC.out_ret V (none : Option Handle) σ1 x1 φ1 ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hmdl, rfl, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ ?_
  · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
    rw [hb]; bv_omega
  · show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells V x.S x.B x1 ∗ KnotWords x.S x.lim φ1 x.e ∗ emp ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
    rw [hb]
    exact Satisfies.mono (none_mem (by rw [← hb]; omega)) hm

/-- **The none exit at its block**: every run from `unfold_whnf_c__none` that `NonePre` and `TailMem`
admit reaches `uwcC2`'s outcome for the call entered at `t` (the return, `rax = 0`). -/
theorem none_runs_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w8 k) {n nu : Nat}
    (hnu : 40 ≤ nu) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState) (x1 : KImg V)
    (φ1 : Nat) {s : MachineData} (hpre : NonePre V K n nu x t σ1 x1 φ1 s)
    (hmem : SepProp.Satisfies (TailMem V x R ra t x1 φ1 s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "unfold_whnf_c__none") s ((uwcC2 V K n nu).Outcome 0 x R ra t) :=
  (cutsN V K n nu x R ra t σ1 x1 φ1).runs_label
    (fun i => match i with | .none => r_none V K hk hnu x R ra t σ1 x1 φ1) .none rfl hpre hmem

end None

section Infix

variable [XHost]

theorem w8_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) :
    ∃ k', XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w8 k' := by
  rw [ConLecheX86.F2.Prove.F7.UnfoldCode.code_eq_text] at hk
  have h1 := hk.append_right
  simp only [ConLecheX86.F2.Prove.F7.UnfoldCode.codeUWC] at h1
  exact ⟨_, h1.append_right⟩

end Infix

section None2

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

end None2

theorem viewE_const2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h n us : Handle}
    (hv : st.viewE? h = some (.const n us)) :
    (∃ v, st.node? n = some (.n v)) ∧ (∃ l, st.viewLs? us = some l) ∧ n < 2 ^ 32 ∧ us < 2 ^ 32 ∧
      u64At img.us (h + 2) = pack n us := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hd
  simp only at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨nm, ls, hn, hls, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  have hnn : ∃ v, st.viewN? n = some v := by
    rw [Store.decodeN] at hn
    cases hvn : st.viewN? n with
    | none => rw [hvn] at hn; cases hn
    | some v => exact ⟨v, rfl⟩
  have hll : ∃ l, st.viewLs? us = some l := by
    rw [Store.decodeLs] at hls
    cases hvl : st.viewLs? us with
    | none => rw [hvl] at hls; cases hls
    | some l => exact ⟨l, rfl⟩
  obtain ⟨vn, hvn⟩ := hnn
  obtain ⟨l, hvl⟩ := hll
  have hnd : st.node? n = some (.n vn) := ConLecheX86.Link.node?_of_viewN hvn
  have hld : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hvl
  have hn32 : n < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hnd).2
  have hus32 : us < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hld).2
  refine ⟨⟨vn, hnd⟩, ⟨l, hvl⟩, hn32, hus32, ?_⟩
  obtain ⟨ent, he, hnd⟩ := ConLecheX86.Prove.F7.viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hnd] at hf
  exact hf

section NoneF2

open ConLecheX86.Prove.F7.UnfoldDef (appFn_ok)

variable {fe : EnvV} {k : KnotH} {d : Nat}

end NoneF2

section Second

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

def TailPreH (n nu : Nat) (x : KArgs V HD) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (a : Handle)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rax.toBitVec.toNat = a ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  (uwcC2 V K n nu).args x t.noMem ∧ (uwcC2 V K n nu).acc x t.noMem ∧
  KRep V x.fe x1 σ1 ∧ KGeom V x.x x1 ∧ x.σ.store.Ext σ1.store ∧ φ1 ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x1.img ∧ LiveE σ1.store a ∧
  HeadM V x a σ1 ∧ Red.numArgsS σ1.store x.a.i 0 = some 0

/-- `AtTail` as the head reaches it: the `k = 0` end of the head (`TailPreH` for some image, fuel and value). -/
def AtTailH (n nu : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) :
    Prop :=
  st.pc = Kraken.Labels.label! "unfold_whnf_c__tail_v" ∧
  ∃ (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (a : Handle), TailPreH V K n nu x t σ1 x1 φ1 a st.data ∧
    SepProp.Satisfies (TailMem V x R ra t x1 φ1 st.data.regs.rsp.toBitVec) st.data.dmem

/-- **`AtTailH` is Iface2's `AtTail`**: the model fact `TailPre` asks follows from `HeadM` and the count 0 by
the second-form `uwc_k0n`. -/
theorem atTailH_atTail {n nu : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t : MachineData}
    {st : MachineState} (h : AtTailH V K n nu x R ra t st) : AtTail V K n nu x R ra t st := by
  obtain ⟨hpc, σ1, x1, φ1, a, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h13p, h14, hhm, hn⟩, hm⟩ := h
  obtain ⟨hd, nm, us, cv, xv, b, ha, hv, hf, hl, hc⟩ := hhm
  exact ⟨hpc, σ1, x1, φ1, a, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h13p, h14,
    fun r σ' hr => uwc_k0n ha hv hf hl hc hn hr⟩, hm⟩

end Second

/-! ## The entry (the cut table of the head; its region proof is in progress, see the notes) -/

/-- The frame as the pushes leave it, at the entry's stack pointer `r`. -/
def FrS (r ra v1 v2 v3 v4 v5 : BitVec 64) : SepProp :=
  ((r - 40#64) ↦₆₄ v5) ∗ ((r - 32#64) ↦₆₄ v4) ∗ ((r - 24#64) ↦₆₄ v3) ∗ ((r - 16#64) ↦₆₄ v2) ∗
    ((r - 8#64) ↦₆₄ v1) ∗ (r ↦₆₄ ra)

/-- The stack area below the frame's top `r0` as the 80 bytes under `r0`, the walk's 1024 bytes under them
and the area below the 1104 bytes. -/
theorem walk_split1104 {lo r0 : BitVec 64} (h : lo.toNat + 1104 ≤ r0.toNat) :
    memRegion lo (r0.toNat - lo.toNat) =
      memRegion (r0 - 80#64) 80 ∗ (memRegion (r0 - 1104#64) 1024 ∗
        memRegion lo ((r0 - 1104#64).toNat - lo.toNat)) := by
  have hr := r0.isLt
  rw [memRegion_split_below (n := 80) (by omega)]
  have e1 : r0.toNat - 80 = (r0 - 80#64).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, memRegion_split_below (r := r0 - 80#64) (n := 1024) (by rw [← e1]; omega)]
  have e2 : r0 - 80#64 - BitVec.ofNat 64 1024 = r0 - 1104#64 := by bv_omega
  have e3 : (r0 - 80#64).toNat - 1024 = (r0 - 1104#64).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e2, e3]

/-- The walk's frame bottom, `r - 40 - 1104 = r - 1144` (the form the tactics' simp leaves). -/
theorem sub40_1104 (r : BitVec 64) : r - 40#64 - 1104#64 = r - 1144#64 := by bv_omega

section HeadCut

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The cuts; `s0` is the state at the entry (its frame values are the pushed words). -/
inductive HCut | entry | loop (s0 : MachineData) (cur n : Nat) | one (s0 : MachineData) (n hd : Nat)
  | done (s0 : MachineData) (kk hd : Nat) | ef0 (s0 : MachineData) (kk hd nm lsu : Nat)
  | efk (s0 : MachineData) (kk hd nm lsu : Nat) (φc : Nat)
  | walk (s0 : MachineData) | wdone (s0 : MachineData) (hd : Nat) (args : List Handle) | wback (s0 : MachineData)

def EntryPreH (n nu : Nat) (x : KArgs (KView.withEnv W) HD) (t s : MachineData) : Prop :=
  s.regs = t.regs ∧ s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
    Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (uwcC2 (KView.withEnv W) K n nu).args x s ∧
    (uwcC2 (KView.withEnv W) K n nu).acc x s

/-- The registers of the walk after the frame of `s0` is pushed: `rbx = e`, `r14`, `r15` the store's bases. -/
def BodyRegsH (x : KArgs (KView.withEnv W) HD) (t s0 s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = s0.regs.rsp.toBitVec - 40#64 ∧ s.regs.rbx.toBitVec.toNat = x.a.i ∧
    s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ s.df = false ∧ Kept t s

/-- The memory of the walk: the frame of `s0` pushed, the store as at the entry. -/
def WalkMemH (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (s0 : MachineData) : SepProp :=
  ConLecheX86.F2.Prove.F7.KAt (KView.withEnv W) x x.x x.φ emp (s0.regs.rsp.toBitVec - 40#64)
    (FrS s0.regs.rsp.toBitVec ra.toBitVec s0.regs.rbx.toBitVec s0.regs.rbp.toBitVec s0.regs.r12.toBitVec
      s0.regs.r13.toBitVec s0.regs.rdx.toBitVec ∗ R)

/-- The registers of the one walk: the frame of `s0` pushed and the 1104 bytes below it taken
(`rsp = s0.rsp - 40 - 1104`), `rbx = e` an application node, `r14`, `r15` the store's bases, the room test passed at
the frame's top `r0 = s0.rsp - 40` (`lim + 1104 ≤ r0`). -/
def WalkRegsH (x : KArgs (KView.withEnv W) HD) (t s0 s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = s0.regs.rsp.toBitVec - 40#64 - 1104#64 ∧ s.regs.rbx.toBitVec.toNat = x.a.i ∧
    s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ s.df = false ∧ Kept t s ∧
    x.lim.toNat + 1104 ≤ (s0.regs.rsp.toBitVec - 40#64).toNat ∧
    (∃ f a, x.σ.store.viewE? x.a.i = some (.app f a))

/-- The rest of the walk's memory beside the arena and the walk's 1024 bytes: the knot's other cells, the knot
words, the stack area below the 1104 bytes, the 80 bytes above the walk's 1024, the frame of `s0`, the caller's `R`. -/
def WalkFrH (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (s0 : MachineData) : SepProp :=
  KRest (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ emp ∗
    memRegion x.lo ((s0.regs.rsp.toBitVec - 40#64 - 1104#64).toNat - x.lo.toNat) ∗
    memRegion (s0.regs.rsp.toBitVec - 40#64 - 80#64) 80 ∗
    (FrS s0.regs.rsp.toBitVec ra.toBitVec s0.regs.rbx.toBitVec s0.regs.rbp.toBitVec s0.regs.r12.toBitVec
      s0.regs.r13.toBitVec s0.regs.rdx.toBitVec ∗ R)

def cutsH (n nu : Nat) (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts HCut where
  lab
    | .entry => "unfold_whnf_c"
    | .walk _ => "unfold_whnf_c__w2"
    | .wdone .. => "unfold_whnf_c__w_done"
    | .wback _ => "unfold_whnf_c__w_back"
    | .loop _ _ _ => "unfold_whnf_c__sl_loop"
    | .one _ _ _ => "unfold_whnf_c__sl_one"
    | .done _ _ _ => "unfold_whnf_c__sl_done"
    | .ef0 .. => "unfold_whnf_c__ef0"
    | .efk .. => "unfold_whnf_c__ef_k"
  pre
    | .entry => fun s => EntryPreH W K n nu x t s
    | .loop s0 cur m => fun s => EntryPreH W K n nu x t s0 ∧ BodyRegsH W x t s0 s ∧
        s.regs.rdx.toBitVec.toNat = cur ∧ s.regs.r12.toBitVec.toNat = m ∧
        Red.numArgsS x.σ.store x.a.i 0 = Red.numArgsS x.σ.store cur m ∧
        Red.appFnS x.σ.store x.a.i = Red.appFnS x.σ.store cur ∧
        (∃ f a, x.σ.store.viewE? cur = some (.app f a)) ∧ m + cur ≤ x.a.i
    | .one s0 m hd => fun s => EntryPreH W K n nu x t s0 ∧ BodyRegsH W x t s0 s ∧
        s.regs.rdx.toBitVec.toNat = hd ∧ s.regs.r12.toBitVec.toNat = m ∧
        Red.numArgsS x.σ.store x.a.i 0 = some (m + 1) ∧ Red.appFnS x.σ.store x.a.i = some hd ∧
        (x.σ.store.viewE? hd).isSome ∧ m + 1 ≤ x.a.i
    | .done s0 kk hd => fun s => EntryPreH W K n nu x t s0 ∧ BodyRegsH W x t s0 s ∧
        s.regs.rdx.toBitVec.toNat = hd ∧ s.regs.r12.toBitVec.toNat = kk ∧
        Red.numArgsS x.σ.store x.a.i 0 = some kk ∧ Red.appFnS x.σ.store x.a.i = some hd ∧
        (x.σ.store.viewE? hd).isSome
    | .ef0 s0 kk hd nm lsu => fun s => EntryPreH W K n nu x t s0 ∧ BodyRegsH W x t s0 s ∧
        s.regs.rbp.toBitVec.toNat = hd ∧ s.regs.r12.toBitVec.toNat = kk ∧ s.regs.rdi.toBitVec.toNat = nm ∧
        Red.numArgsS x.σ.store x.a.i 0 = some kk ∧ Red.appFnS x.σ.store x.a.i = some hd ∧
        x.σ.store.viewE? hd = some (.const nm lsu)
    | .efk s0 kk hd nm lsu φc => fun s => EntryPreH W K n nu x t s0 ∧ BodyRegsH W x t s0 s ∧
        s.regs.rbp.toBitVec.toNat = hd ∧ s.regs.r12.toBitVec.toNat = kk ∧
        Red.numArgsS x.σ.store x.a.i 0 = some kk ∧ Red.appFnS x.σ.store x.a.i = some hd ∧
        x.σ.store.viewE? hd = some (.const nm lsu) ∧ φc ≤ x.φ
    | .walk s0 => fun s => EntryPreH W K n nu x t s0 ∧ WalkRegsH W x t s0 s ∧
        s.regs.rdx.toBitVec.toNat = x.a.i ∧ s.regs.r9.toBitVec = s.regs.rsp.toBitVec + 1024#64
    | .wdone s0 hd args => fun s => EntryPreH W K n nu x t s0 ∧ WalkRegsH W x t s0 s ∧
        s.regs.rdx.toBitVec.toNat = hd ∧
        s.regs.r9.toBitVec = s0.regs.rsp.toBitVec - 40#64 - 1104#64 + BitVec.ofNat 64 (1024 - 4 * args.length) ∧
        Red.appArgsAccS x.σ.store x.a.i [] = some args ∧ 1 ≤ args.length ∧ args.length ≤ 255 ∧
        Red.numArgsS x.σ.store x.a.i 0 = some args.length ∧ Red.appFnS x.σ.store x.a.i = some hd
    | .wback s0 => fun s => EntryPreH W K n nu x t s0 ∧ WalkRegsH W x t s0 s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells (KView.withEnv W) x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗
            memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .loop s0 _ _ => fun _ => SepProp.Satisfies (WalkMemH W x R ra s0)
    | .one s0 _ _ => fun _ => SepProp.Satisfies (WalkMemH W x R ra s0)
    | .done s0 _ _ => fun _ => SepProp.Satisfies (WalkMemH W x R ra s0)
    | .ef0 s0 _ _ _ _ => fun _ => SepProp.Satisfies (WalkMemH W x R ra s0)
    | .efk s0 _ _ _ _ φc => fun _ => SepProp.Satisfies (ConLecheX86.F2.Prove.F7.KAt (KView.withEnv W) x x.x φc emp
        (s0.regs.rsp.toBitVec - 40#64)
        (FrS s0.regs.rsp.toBitVec ra.toBitVec s0.regs.rbx.toBitVec s0.regs.rbp.toBitVec s0.regs.r12.toBitVec
          s0.regs.r13.toBitVec s0.regs.rdx.toBitVec ∗ R))
    | .walk s0 => fun _ => SepProp.Satisfies (X86WP.Heap.pointsToWords32 x.B x.x.img.us ∗
        (memRegion (s0.regs.rsp.toBitVec - 40#64 - 1104#64) 1024 ∗ WalkFrH W x R ra s0))
    | .wdone s0 _ args => fun _ => SepProp.Satisfies (X86WP.Heap.pointsToWords32 x.B x.x.img.us ∗
        (memRegion (s0.regs.rsp.toBitVec - 40#64 - 1104#64) (1024 - 4 * args.length) ∗
          (ConLecheX86.Prove.Store.pointsToWords32
            (s0.regs.rsp.toBitVec - 40#64 - 1104#64 + BitVec.ofNat 64 (1024 - 4 * args.length))
            (args.map (BitVec.ofNat 32)) ∗ WalkFrH W x R ra s0)))
    | .wback s0 => fun _ => SepProp.Satisfies (X86WP.Heap.pointsToWords32 x.B x.x.img.us ∗
        (memRegion (s0.regs.rsp.toBitVec - 40#64 - 1104#64) 1024 ∗ WalkFrH W x R ra s0))
  meas
    | .entry => fun _ => x.a.i + 9
    | .walk _ => fun _ => x.a.i + 8
    | .wdone .. => fun _ => x.a.i + 7
    | .wback _ => fun _ => x.a.i + 6
    | .loop _ cur _ => fun _ => cur + 4
    | .one _ _ _ => fun _ => 3
    | .done _ _ _ => fun _ => 2
    | .ef0 .. => fun _ => 1
    | .efk .. => fun _ => 0

/-- The inline walk's memory `WalkMemH` as the one walk's memory (the 1104 bytes split off the stack area). -/
theorem walkMem_to (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (s0 : MachineData)
    (h : x.lo.toNat + 1104 ≤ (s0.regs.rsp.toBitVec - 40#64).toNat) :
    WalkMemH W x R ra s0 ⊢ X86WP.Heap.pointsToWords32 x.B x.x.img.us ∗
      (memRegion (s0.regs.rsp.toBitVec - 1144#64) 1024 ∗ WalkFrH W x R ra s0) := by
  simp only [WalkMemH, ConLecheX86.F2.Prove.F7.KAt, kcells_split, WalkFrH]
  rw [walk_split1104 h]
  simp only [sub40_1104]
  xent

/-- The one walk's memory back as the inline walk's memory `WalkMemH` (the 1104 bytes joined again). -/
theorem walkMem_from (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (s0 : MachineData)
    (h : x.lo.toNat + 1104 ≤ (s0.regs.rsp.toBitVec - 40#64).toNat) :
    X86WP.Heap.pointsToWords32 x.B x.x.img.us ∗
      (memRegion (s0.regs.rsp.toBitVec - 1144#64) 1024 ∗ WalkFrH W x R ra s0) ⊢ WalkMemH W x R ra s0 := by
  simp only [WalkMemH, ConLecheX86.F2.Prove.F7.KAt, kcells_split, WalkFrH]
  rw [walk_split1104 h]
  simp only [sub40_1104]
  xent

end HeadCut

section Head

open ConLecheX86.F2.Prove.F7 (KAt)

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
theorem end_any_h {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

set_option maxHeartbeats 4000000 in
/-- The entry: the frame, the stored `rdx`, the first tag test of the walk. -/
theorem r_entryH {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w0 k) (n nu : Nat) (hnu : 128 ≤ nu)
    (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) (post : MachineState → Prop) :
    (cutsH W K n nu x R ra t).Region post .entry := by
  xenter hk
  have hpre0 := hpre
  obtain ⟨hregs, hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hdx, hlive⟩, hrep, hφn, hφt, hlo, hneed⟩ := hargs
  obtain ⟨hacc, -, harea⟩ := hacc
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hneed' : x.lo.toNat + nu ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hok := hrep.1
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [h15]; exact RdOK.of_wr hsA.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htag, -, -, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hdx' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.i := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; omega
  simp only [KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
    ConLecheX86.Prove.F7.TowerCell, StoreCells2]
  rw [← h14, ← h15, ← hsp]
  rw [ConLecheX86.Prove.F7.UnfoldDef.frame_split40 h40]
  obtain ⟨hfrR, hfrW⟩ := harea.guard h40
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsA.1
  xrun hk
  ·
    have hb : (BitVec.setWidth 8
        (x.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32) == 5#8) =
        false := by assumption
    rw [hdx'] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htag hb
    xcut (.done s 0 x.a.i)
    · exact ⟨hpre0, ⟨by first | rfl | bv_omega, hdx', h14, h15, hdf, Kept.intro⟩, hdx', by simp,
        ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hv hna 0,
        ConLecheX86.F2.Prove.F5.Spine.appFnS_other hv hna, hlive⟩
    · simp only [WalkMemH, KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
        ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
      rw [← h14, ← h15]
      xsep hm
    all_goals (first | omega | (show 2 < x.a.i + 9; omega))
  ·
    have hb : BitVec.setWidth 8
        (x.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32) = 5#8 := by
      assumption
    rw [hdx'] at hb
    obtain ⟨f, a, rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htag hb
    xcut (.loop s x.a.i 0)
    · exact ⟨hpre0, ⟨by first | rfl | bv_omega, hdx', h14, h15, hdf, Kept.intro⟩, hdx', by simp, rfl, rfl, ⟨f, a, hv⟩,
        by omega⟩
    · simp only [WalkMemH, KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
        ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
      rw [← h14, ← h15]
      xsep hm
    all_goals (first | omega | (show x.a.i + 4 < x.a.i + 9; omega))
  ·
    have hb : BitVec.setWidth 8
        (x.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32) = 5#8 := by
      assumption
    rw [hdx'] at hb
    obtain ⟨f, a, rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htag hb
    xcut (.loop s x.a.i 0)
    · exact ⟨hpre0, ⟨by first | rfl | bv_omega, hdx', h14, h15, hdf, Kept.intro⟩, hdx', by simp, rfl, rfl, ⟨f, a, hv⟩,
        by omega⟩
    · simp only [WalkMemH, KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
        ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
      rw [← h14, ← h15]
      xsep hm
    all_goals (first | omega | (show x.a.i + 4 < x.a.i + 9; omega))
  ·
    rename_i hlimc hroom
    have hb : BitVec.setWidth 8
        (x.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32) = 5#8 := by
      assumption
    rw [hdx'] at hb
    obtain ⟨f, a, rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htag hb
    have hrl := s.regs.rsp.toBitVec.isLt
    have hlimN := x.lim.isLt
    have hroomN : x.lim.toNat + 1104 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by
      have h1 := hlimc
      have h2 := hroom
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at h1 h2 ⊢
      omega
    have hslack : x.lo.toNat + 1048576 ≤ x.lim.toNat := hlo
    have hlo1104 : x.lo.toNat + 1104 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by omega
    xcut (.walk s)
    · exact ⟨hpre0, ⟨by first | rfl | bv_omega, hdx', h14, h15, hdf, Kept.intro, hroomN, ⟨f, a, hv⟩⟩, hdx',
        by first | rfl | bv_omega⟩
    · try simp only [sub40_1104]
      refine SepProp.Satisfies.mono (walkMem_to W x R ra s hlo1104) ?_
      simp only [WalkMemH, KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
        ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
      rw [← h14, ← h15]
      xsep hm
    all_goals (first | omega | (show x.a.i + 8 < x.a.i + 9; omega))

/-- The one walk's code (the walk lemma's four blocks) inside the head block. -/
theorem walk_infix {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w0 k) :
    ∃ k', XInfixAt ConLecheX86.Hand.Prove.F7.UwWalk.codeWalk k' := by
  have e : ConLecheX86.F2.Prove.F7.UnfoldCode.w0 = ConLecheX86.F2.Prove.F7.UnfoldCode.w0e ++
      (ConLecheX86.Hand.Prove.F7.UwWalk.codeWalk ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w0l ++
        ConLecheX86.F2.Prove.F7.UnfoldCode.w0d ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w0k ++
        ConLecheX86.F2.Prove.F7.UnfoldCode.w0c)) := by
    simp only [ConLecheX86.F2.Prove.F7.UnfoldCode.w0, ConLecheX86.Hand.Prove.F7.UwWalk.codeWalk, List.append_assoc]
  rw [e] at hk
  exact ⟨_, hk.append_right.append_left⟩

set_option maxHeartbeats 4000000 in
/-- The one walk (the walk lemma `UwWalk.walk_runs`): from `unfold_whnf_c__w2` every run reaches the walk's
end with the arguments stored, or the way back with the 1024 bytes a region again. -/
theorem r_walkH {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w0 k) (n nu : Nat) (hnu : 128 ≤ nu)
    (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) (post : MachineState → Prop)
    (s0 : MachineData) :
    (cutsH W K n nu x R ra t).Region post (.walk s0) := by
  obtain ⟨kw, hkw⟩ := walk_infix hk
  intro s hpre m hm
  obtain ⟨hpre0, ⟨hrsp, hrbx, h14, h15, hdf, -, hroomN, happ⟩, hrdx, hr9⟩ := hpre
  have hpre0' := hpre0
  obtain ⟨-, -, -, -, -, -, ⟨-, -, -, hrep, -, -, hlo, hneed⟩, ⟨hacc, -, harea⟩⟩ := hpre0'
  obtain ⟨hsA, -, -, -, -⟩ := hacc
  have hok := hrep.1
  have hB : RdOK x.B (4 * x.x.img.us.length) := RdOK.of_wr hsA.2.1
  have hneed' : x.lo.toNat + nu ≤ s0.regs.rsp.toBitVec.toNat := hneed
  have hslack : x.lo.toNat + 1048576 ≤ x.lim.toNat := hlo
  have hr0 := s0.regs.rsp.toBitVec.isLt
  have harea8 : s0.regs.rsp.toBitVec.toNat + 8 ≤ 2 ^ 64 := harea.2.1
  have h40N : (s0.regs.rsp.toBitVec - 40#64).toNat = s0.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hroomN2 := hroomN
  rw [h40N] at hroomN2
  have hwbN : (s0.regs.rsp.toBitVec - 40#64 - 1104#64).toNat = s0.regs.rsp.toBitVec.toNat - 1144 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine runs_trans (ConLecheX86.Hand.Prove.F7.UwWalk.walk_runs hkw (st := x.σ.store) (img := x.x.img) (B := x.B)
      (e := x.a.i) (F := WalkFrH W x R ra s0) (s := { s with dmem := m }) hok hB h15 hrdx happ hr9 ?_ ?_ hdf ?_) ?_
  · show WrOK s.regs.rsp.toBitVec 1024
    rw [hrsp]
    refine harea.2.2.within ?_
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · show s.regs.rsp.toBitVec.toNat + 1024 < 2 ^ 64
    rw [hrsp, hwbN]; omega
  · show m ⊨ X86WP.Heap.pointsToWords32 x.B x.x.img.us ∗ (memRegion s.regs.rsp.toBitVec 1024 ∗ WalkFrH W x R ra s0)
    rw [hrsp]; exact hm
  · intro st hst
    rcases hst with ⟨hpc, args, hargs, h1, h255, hnum, hfn, -, hr9', h15', hsp', hsv, hdf', hm'⟩ |
      ⟨hpc, h15', hsp', hsv, hdf', hm'⟩
    ·
      rw [hpc]
      refine Runs.done (Or.inr ⟨.wdone s0 st.data.regs.rdx.toBitVec.toNat args, rfl, ⟨⟨hpre0, ⟨?_, ?_, ?_, h15', ?_,
        Kept.intro, hroomN, happ⟩, rfl, ?_, hargs, h1, h255, hnum, hfn⟩, ?_⟩, ?_⟩)
      · rw [hsp']; exact hrsp
      · rw [hsv.1]; exact hrbx
      · rw [hsv.2.2.2.2.1]; exact h14
      · rw [hdf']; exact hdf
      · rw [hr9']; show s.regs.rsp.toBitVec + _ = _; rw [hrsp]
      · simp only [ConLecheX86.Hand.Prove.F7.UwWalk.WalkMem] at hm'
        show st.data.dmem ⊨ _
        rw [hrsp] at hm'; exact hm'
      · exact Nat.lt_succ_self _
    ·
      rw [hpc]
      refine Runs.done (Or.inr ⟨.wback s0, rfl, ⟨⟨hpre0, ⟨?_, ?_, ?_, h15', ?_, Kept.intro, hroomN, happ⟩⟩, ?_⟩, ?_⟩)
      · rw [hsp']; exact hrsp
      · rw [hsv.1]; exact hrbx
      · rw [hsv.2.2.2.2.1]; exact h14
      · rw [hdf']; exact hdf
      · show st.data.dmem ⊨ _
        have hm2 := hm'
        simp only at hm2
        rw [hrsp] at hm2; exact hm2
      · exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)

set_option maxHeartbeats 4000000 in
/-- The way back (block `w0b`, `unfold_whnf_c__w_back`): the 1104 bytes given back, `rdx = e`, `r12 = 0`, into
the inline walk at `unfold_whnf_c__sl_loop`. -/
theorem r_wbackH {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w0 k) (n nu : Nat) (hnu : 128 ≤ nu)
    (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) (post : MachineState → Prop)
    (s0 : MachineData) :
    (cutsH W K n nu x R ra t).Region post (.wback s0) := by
  xenter hk
  obtain ⟨hpre0, ⟨hrsp, hrbx, h14, h15, hdf, -, hroomN, ⟨f, a, hv⟩⟩⟩ := hpre
  have hpre0' := hpre0
  obtain ⟨-, -, -, -, -, -, ⟨-, -, ⟨-, -, hlive⟩, hrep, -, -, hlo, hneed⟩, -⟩ := hpre0'
  have he32 : x.a.i < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
  have hslack : x.lo.toNat + 1048576 ≤ x.lim.toNat := hlo
  have hlo1104 : x.lo.toNat + 1104 ≤ (s0.regs.rsp.toBitVec - 40#64).toNat := by omega
  have hr0 := s0.regs.rsp.toBitVec.isLt
  xrun hk
  xcut (.loop s0 x.a.i 0)
  · refine ⟨hpre0, ⟨?_, hrbx, h14, h15, hdf, Kept.intro⟩, ?_, by simp, rfl, rfl, ⟨f, a, hv⟩, by omega⟩
    · simp only [hrsp]; bv_omega
    · obtain ⟨-, -, -, -, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrbx]; omega
  · try simp only [sub40_1104] at hm
    exact SepProp.Satisfies.mono (walkMem_from W x R ra s0 hlo1104) hm
  all_goals (first | omega | (show x.a.i + 4 < x.a.i + 6; omega))

set_option maxHeartbeats 40000000 in
/-- The end of the one walk (block `w0n`, `unfold_whnf_c__w_done`): `r12 = m`, the name's word, the cached
value word (a hit is `const_val_at`'s answer, `CvHit.cvHit_model`), the λ tag, the fuel step, the frame shrunk to
`r13 = 80 + bufSz m`, then `jmp unfold_whnf_c__lbody` with `LBodyH` and `LBodyMem` at `σ1 = x.σ`, `x1 = x.x`,
`φ1 = x.φ`; a failed test goes back by `unfold_whnf_c__w_back`. -/
theorem r_wdoneH {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w0 k) (n nu : Nat) (hnu : 128 ≤ nu)
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W)
    (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (hU : ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.UnfoldableAt x.fe x.σ x.a)
    (post : MachineState → Prop)
    (hpostH : ∀ st, HeadEnd (KView.withEnv W) K n nu x R ra t st → post st)
    (s0 : MachineData) (hd : Nat) (args : List Handle) :
    (cutsH W K n nu x R ra t).Region post (.wdone s0 hd args) := by
  have wd_cut : ∀ {lo X : BitVec 64} {nn : Nat}, lo.toNat ≤ X.toNat → X.toNat + nn ≤ 2 ^ 64 →
      memRegion lo (X.toNat - lo.toNat) ∗ memRegion X nn = memRegion lo (X.toNat + nn - lo.toNat) := by
    intro lo X nn h1 h2
    have hs := memRegion_split lo (X.toNat - lo.toNat) nn (by omega)
    rw [show X.toNat - lo.toNat + nn = X.toNat + nn - lo.toNat by omega] at hs
    have e : lo + BitVec.ofNat 64 (X.toNat - lo.toNat) = X := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := X.isLt
      omega
    rw [e] at hs
    exact hs.symm
  have wd_pad : ∀ {lo A P : BitVec 64} {a p : Nat}, lo.toNat ≤ A.toNat → lo.toNat ≤ P.toNat →
      A.toNat + a = P.toNat + p → A.toNat + a ≤ 2 ^ 64 →
      memRegion lo (A.toNat - lo.toNat) ∗ memRegion A a = memRegion lo (P.toNat - lo.toNat) ∗ memRegion P p := by
    intro lo A P a p h1 h2 h3 h4
    rw [wd_cut h1 h4, wd_cut (nn := p) h2 (by omega), h3]
  have wd_back : ∀ {A : BitVec 64} {L : List Handle} {P F : SepProp}, 4 * L.length ≤ 1024 →
      P ∗ (memRegion A (1024 - 4 * L.length) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (A + BitVec.ofNat 64 (1024 - 4 * L.length))
          (L.map (BitVec.ofNat 32)) ∗ F)) ⊢
      P ∗ (memRegion A 1024 ∗ F) := by
    intro A L P F hL
    have hs := memRegion_split A (1024 - 4 * L.length) (4 * L.length) (by omega)
    rw [show 1024 - 4 * L.length + 4 * L.length = 1024 by omega] at hs
    rw [hs]
    have hw := ConLecheX86.F2.Prove.F7.UnfoldDef.words32_region (A + BitVec.ofNat 64 (1024 - 4 * L.length))
      (L.map (BitVec.ofNat 32)) (by rw [List.length_map]; omega)
    rw [List.length_map] at hw
    refine sepConj_mono_right ?_
    rw [sepConj_assoc]
    exact sepConj_mono_right (sepConj_mono_left hw)
  have hpost : ∀ st, (uwcC2 (KView.withEnv W) K n nu).Outcome 0 x R ra t st → post st :=
    fun st h => hpostH st (Or.inl (Or.inr (Or.inr (Or.inr h))))
  xenter hk
  have hpre0 := hpre.1
  obtain ⟨⟨hregs, hsp, hsaved, hdf0, hkept, hal, hargs, hacc⟩, ⟨hrsp, hrbx, h14c, h15c, hdfc, -, hroomN, happ⟩,
    hrdx, hr9, hargsA, hL1, hL255, hnum, hfn⟩ := hpre
  have hargsT : (uwcC2 (KView.withEnv W) K n nu).args x t.noMem := by
    have h := hargs
    simp only [uwcC2, rmC, uwcRegs, MachineData.noMem] at h ⊢
    rw [← hregs]; exact h
  have haccT : (uwcC2 (KView.withEnv W) K n nu).acc x t.noMem := by
    have h := hacc
    simp only [uwcC2, rmC, MachineData.noMem] at h ⊢
    rw [← hregs]; exact h
  have halT : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hregs]; exact hal
  have hrdxT : s0.regs.rdx = t.regs.rdx := by rw [hregs]
  obtain ⟨hbxT, hbpT, h12T, h13T, h14T, h15T⟩ := hsaved
  obtain ⟨h14, h15, ⟨hdi, hdx, hlive⟩, hrep, hφn, hφt, hlo, hneed⟩ := hargs
  obtain ⟨hacc, -, harea⟩ := hacc
  have hacc0 := hacc
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hneed' : x.lo.toNat + nu ≤ s0.regs.rsp.toBitVec.toNat := hneed
  have hslack : x.lo.toNat + 1048576 ≤ x.lim.toNat := hlo
  have hr0 := s0.regs.rsp.toBitVec.isLt
  have hlimN := x.lim.isLt
  have hloN := x.lo.isLt
  have hrsN : x.lim.toNat + 1144 ≤ s0.regs.rsp.toBitVec.toNat := by
    have h1 := hroomN
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h1
    omega
  have hL4 : 4 * args.length ≤ 1024 := by omega
  have hok := hrep.1
  obtain ⟨hdU, nm, lsu, cv, av, bv, hfnU, hvU, hfvU, hlU⟩ :=
    ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_facts hU
  have hhd : hd = hdU := by rw [hfn] at hfnU; exact Option.some.inj hfnU
  have hvhd : x.σ.store.viewE? hd = some (.const nm lsu) := by rw [hhd]; exact hvU
  have hfn' : Red.appFnS x.σ.store x.a.i = some hd := hfn
  obtain ⟨htag, hfl, h2h, hend, hw32⟩ := live_facts2 hok hvhd
  have hu8 : (Node.e (NodeE.const nm lsu)).units = 8 := by simp [Node.units, Node.small, Node.words]
  obtain ⟨hnd, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := viewE_const2 hok hvhd
  have hcv := fun (h0 : ConLecheX86.F2.Prove.Kept.cvalRead x.x.img.us hd ≠ 0) =>
    ConLecheX86.Hand.Prove.F7.CvHit.cvHit_model (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_withEnv hW)
      (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.e, x.lo, x.lim, ⟨hd⟩⟩ : KArgs (KView.withEnv W) ConLecheX86.Prove.F5c.CK)
      hrep hvhd h0
  have hvlt : (x.x.img.us.getD (hd + 7) 0#32).toNat < x.x.img.us.length := by
    by_cases h0 : ConLecheX86.F2.Prove.Kept.cvalRead x.x.img.us hd = 0
    · simp only [ConLecheX86.F2.Prove.Kept.cvalRead] at h0
      rw [h0]; omega
    · obtain ⟨-, hlv, -⟩ := hcv h0
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hlv
      obtain ⟨-, -, -, hendw, -⟩ := live_facts2 hok hw
      have := Node.units_pos (Node.e w)
      simp only [ConLecheX86.F2.Prove.Kept.cvalRead] at hendw
      omega
  obtain ⟨⟨rax, rbx, rcx, rdx, rsi, rdi, ⟨rspb⟩, rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    zmms, status, df, dmem⟩ := s
  simp only at hrsp hrbx h14c h15c hdfc hrdx hr9
  have e14 : r14 = s0.regs.r14 := UInt64.toBitVec_inj.mp (h14c.trans h14.symm)
  have e15 : r15 = s0.regs.r15 := UInt64.toBitVec_inj.mp (h15c.trans h15.symm)
  subst hrsp hdfc e14 e15
  have hB : RdOK s0.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [h15]; exact RdOK.of_wr hsA.2.1
  have hWr : WrOK s0.regs.r14.toBitVec 4096 := by rw [h14]; exact hsA.1
  have hrdx' : rdx.toBitVec.toNat = hd := hrdx
  have hdi' : rdx.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  have hnmv : x.x.img.us.getD (hd + 2) 0#32 = BitVec.ofNat 32 nm := by
    have h1 := ConLecheX86.Prove.Store.u64At_low x.x.img.us (hd + 2)
    rw [hpk] at h1
    apply BitVec.eq_of_toNat_eq
    rw [show (0#32 : BitVec 32) = 0 from rfl, ← h1, BitVec.toNat_ofNat]
    simp only [pack, BitVec.toNat_ofNat]
    omega
  have hrdi1 : (BitVec.setWidth 64 (x.x.img.us.getD (rdx.toBitVec.toNat + 2) 0#32)).toNat = nm := by
    rw [hrdx', hnmv, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn32,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn32 (by decide))]
  obtain ⟨vN, hvN⟩ := hnd
  have hnw5 := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvN
  have hb4 : (BitVec.setWidth 64 (x.x.img.us.getD (rdx.toBitVec.toNat + 2) 0#32)).toNat + 4 <
      x.x.img.us.length := by rw [hrdi1]; omega
  have hbpE : (BitVec.setWidth 64 (BitVec.setWidth 32 rdx.toBitVec)).toNat = hd :=
    ConLecheX86.Prove.F7.UnfoldDef.zext32 hrdx' hw32
  have hb7 : (BitVec.setWidth 64 (BitVec.setWidth 32 rdx.toBitVec)).toNat + 7 < x.x.img.us.length := by
    rw [hbpE]; omega
  have hvlt1 : (BitVec.setWidth 64 (x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 rdx.toBitVec)).toNat + 7)
      0#32)).toNat < x.x.img.us.length := by
    rw [hbpE, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hvlt
  have hvlt2 : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 rdx.toBitVec)).toNat + 7) 0#32)))).toNat <
      x.x.img.us.length := by
    rw [hbpE]
    simp only [BitVec.toNat_setWidth]
    have := (x.x.img.us.getD (hd + 7) 0#32).isLt
    rw [Nat.mod_eq_of_lt (by omega : (x.x.img.us.getD (hd + 7) 0#32).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (x.x.img.us.getD (hd + 7) 0#32).toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (x.x.img.us.getD (hd + 7) 0#32).toNat < 2 ^ 64)]
    exact hvlt
  simp only [WalkFrH, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
    ConLecheX86.Prove.F7.TowerCell, FrS]
  rw [← h14, ← h15]
  xrun hk
  ·
    xcut (.wback s0)
    · exact ⟨hpre0, ⟨by first | rfl | exact (sub40_1104 _).symm | bv_omega, hrbx, h14, h15, rfl, Kept.intro,
        hroomN, happ⟩⟩
    · try simp only [sub40_1104]
      refine SepProp.Satisfies.mono (wd_back (A := s0.regs.rsp.toBitVec - 1144#64)
        (L := args) (P := X86WP.Heap.pointsToWords32 x.B x.x.img.us) (F := WalkFrH W x R ra s0) hL4) ?_
      simp only [WalkFrH, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
        ConLecheX86.Prove.F7.TowerCell, FrS, sub40_1104]
      rw [← h14, ← h15]
      first
        | xsep hm
        | (rw [show s0.regs.rsp.toBitVec - 40#64 - 80#64 = s0.regs.rsp.toBitVec - 120#64 by bv_omega]; xsep hm)
        | (refine SepProp.Satisfies.mono ?_ hm; xentU)
    all_goals exact Nat.lt_succ_self _
  ·
    xcut (.wback s0)
    · exact ⟨hpre0, ⟨by first | rfl | exact (sub40_1104 _).symm | bv_omega, hrbx, h14, h15, rfl, Kept.intro,
        hroomN, happ⟩⟩
    · try simp only [sub40_1104]
      refine SepProp.Satisfies.mono (wd_back (A := s0.regs.rsp.toBitVec - 1144#64)
        (L := args) (P := X86WP.Heap.pointsToWords32 x.B x.x.img.us) (F := WalkFrH W x R ra s0) hL4) ?_
      simp only [WalkFrH, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
        ConLecheX86.Prove.F7.TowerCell, FrS, sub40_1104]
      rw [← h14, ← h15]
      first
        | xsep hm
        | (rw [show s0.regs.rsp.toBitVec - 40#64 - 80#64 = s0.regs.rsp.toBitVec - 120#64 by bv_omega]; xsep hm)
        | (refine SepProp.Satisfies.mono ?_ hm; xentU)
    all_goals exact Nat.lt_succ_self _
  ·
    xcut (.wback s0)
    · exact ⟨hpre0, ⟨by first | rfl | exact (sub40_1104 _).symm | bv_omega, hrbx, h14, h15, rfl, Kept.intro,
        hroomN, happ⟩⟩
    · try simp only [sub40_1104]
      refine SepProp.Satisfies.mono (wd_back (A := s0.regs.rsp.toBitVec - 1144#64)
        (L := args) (P := X86WP.Heap.pointsToWords32 x.B x.x.img.us) (F := WalkFrH W x R ra s0) hL4) ?_
      simp only [WalkFrH, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
        ConLecheX86.Prove.F7.TowerCell, FrS, sub40_1104]
      rw [← h14, ← h15]
      first
        | xsep hm
        | (rw [show s0.regs.rsp.toBitVec - 40#64 - 80#64 = s0.regs.rsp.toBitVec - 120#64 by bv_omega]; xsep hm)
        | (refine SepProp.Satisfies.mono ?_ hm; xentU)
    all_goals exact Nat.lt_succ_self _
  ·
    exact exit_end (fun m hm => hpost _ (rmC.out_end (KView.withEnv W)
      ConLecheX86.Prove.Exit.GiveUp.exhausted h14T h15T (by first | rfl | exact hdf0) hkept (end_any_h hm (by xent))))
  ·
    have hnz2 : (x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 rdx.toBitVec)).toNat + 7) 0#32 == 0#32) =
        false := by assumption
    have ht6 : BitVec.setWidth 8 (x.x.img.us.getD (BitVec.setWidth 64
        (x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 rdx.toBitVec)).toNat + 7) 0#32)).toNat 0#32) =
        6#8 := by assumption
    have hf1 : (BitVec.ofNat 64 x.φ).ult 2#64 = false := by assumption
    have h0 : ConLecheX86.F2.Prove.Kept.cvalRead x.x.img.us hd ≠ 0 := by
      intro hc
      rw [hbpE] at hnz2
      have hz : x.x.img.us.getD (hd + 7) 0#32 = 0#32 :=
        BitVec.eq_of_toNat_eq (by simpa [ConLecheX86.F2.Prove.Kept.cvalRead] using hc)
      rw [hz] at hnz2
      exact absurd hnz2 (by decide)
    obtain ⟨hres, hlv, -, hgeo, hext, hpads⟩ := hcv h0
    have hrbpN : (BitVec.setWidth 64
        (x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 rdx.toBitVec)).toNat + 7) 0#32)).toNat =
        ConLecheX86.F2.Prove.Kept.cvalRead x.x.img.us hd := by
      rw [hbpE, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
    obtain ⟨w, hvw⟩ := Option.isSome_iff_exists.mp hlv
    obtain ⟨htagv, -, -, -, -⟩ := live_facts2 hok hvw
    have hte : tagOf (Node.e w) = 6 := by
      have h4 := tag32u x.x.img.us (BitVec.setWidth 64
        (x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 rdx.toBitVec)).toNat + 7) 0#32)).toNat
      rw [hrbpN, htagv] at h4
      rw [hrbpN] at ht6
      rw [← h4, ht6]; rfl
    obtain ⟨ty, bb, rfl⟩ : ∃ ty bb, w = .lam ty bb := by
      cases w <;> simp [tagOf] at hte ⊢
    have hφ2 : 2 ≤ x.φ := by
      have h1 := hf1
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at h1
      omega
    have hfuel : BitVec.ofNat 64 x.φ - 2#64 = BitVec.ofNat 64 (x.φ - 2) := by
      apply BitVec.eq_of_toNat_eq
      have h1 := hf1
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at h1 ⊢
      omega
    have hB4 := bufSz_ge args.length
    have hBlt := bufSz_lt args.length
    have hbszle : bufSz args.length ≤ 1024 := by unfold bufSz; omega
    have hXv : s0.regs.rsp.toBitVec - 120#64 - r9.toBitVec = BitVec.ofNat 64 (4 * args.length) := by
      rw [hr9]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hr12N : ((s0.regs.rsp.toBitVec - 120#64 - r9.toBitVec) >>> 2).toNat = args.length := by
      simp only [hXv, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    have hr13 : (s0.regs.rsp.toBitVec - 120#64 - r9.toBitVec) >>> 2 * 4#64 + 95#64 &&& 18446744073709551600#64 =
        BitVec.ofNat 64 (80 + bufSz args.length) := bufSz_bv95 (by omega) hr12N
    have hr13N : ((s0.regs.rsp.toBitVec - 120#64 - r9.toBitVec) >>> 2 * 4#64 + 95#64 &&&
        18446744073709551600#64).toNat = 80 + bufSz args.length := by
      rw [hr13, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hrspN : (s0.regs.rsp.toBitVec - 1144#64 -
        (((s0.regs.rsp.toBitVec - 120#64 - r9.toBitVec) >>> 2 * 4#64 + 95#64 &&& 18446744073709551600#64) -
          1104#64)).toNat = s0.regs.rsp.toBitVec.toNat - 120 - bufSz args.length := by
      rw [hr13]
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hrspE : s0.regs.rsp.toBitVec - 1144#64 -
        (((s0.regs.rsp.toBitVec - 120#64 - r9.toBitVec) >>> 2 * 4#64 + 95#64 &&& 18446744073709551600#64) -
          1104#64) = t.regs.rsp.toBitVec - 40#64 - 80#64 - BitVec.ofNat 64 (bufSz args.length) := by
      apply BitVec.eq_of_toNat_eq
      rw [hrspN, ← hsp]
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hr9E : r9.toBitVec = t.regs.rsp.toBitVec - 40#64 - 80#64 - BitVec.ofNat 64 (4 * args.length) := by
      rw [hr9, ← hsp]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hlimB : x.lim.toNat ≤ (s0.regs.rsp.toBitVec - 1144#64 -
        (((s0.regs.rsp.toBitVec - 120#64 - r9.toBitVec) >>> 2 * 4#64 + 95#64 &&& 18446744073709551600#64) -
          1104#64)).toNat := by
      rw [hrspN]; omega
    have hsumB : (s0.regs.rsp.toBitVec - 1144#64 -
        (((s0.regs.rsp.toBitVec - 120#64 - r9.toBitVec) >>> 2 * 4#64 + 95#64 &&& 18446744073709551600#64) -
          1104#64)).toNat + 80 + bufSz args.length + 40 = t.regs.rsp.toBitVec.toNat := by
      rw [hrspN, ← hsp]; omega
    have hisA : (x.σ.store.viewE? x.a.i).isSome := by
      obtain ⟨f, a, hv⟩ := happ
      rw [hv]; rfl
    have hAN : (s0.regs.rsp.toBitVec - 1144#64).toNat = s0.regs.rsp.toBitVec.toNat - 1144 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hPN : (s0.regs.rsp.toBitVec - 40#64 - 80#64 - BitVec.ofNat 64 (bufSz args.length)).toNat =
        s0.regs.rsp.toBitVec.toNat - 120 - bufSz args.length := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hBfEq : s0.regs.rsp.toBitVec - 1144#64 + BitVec.ofNat 64 (1024 - 4 * args.length) =
        s0.regs.rsp.toBitVec - 40#64 - 80#64 - BitVec.ofNat 64 (4 * args.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have e1 : s0.regs.rsp.toBitVec - 40#64 + 40#64 = s0.regs.rsp.toBitVec := by bv_omega
    have e2 : s0.regs.rsp.toBitVec - 40#64 + 32#64 = s0.regs.rsp.toBitVec - 8#64 := by bv_omega
    have e3 : s0.regs.rsp.toBitVec - 40#64 + 24#64 = s0.regs.rsp.toBitVec - 16#64 := by bv_omega
    have e4 : s0.regs.rsp.toBitVec - 40#64 + 16#64 = s0.regs.rsp.toBitVec - 24#64 := by bv_omega
    have e5 : s0.regs.rsp.toBitVec - 40#64 + 8#64 = s0.regs.rsp.toBitVec - 32#64 := by bv_omega
    refine exit_end (fun m hm => hpostH _ (Or.inr ⟨rfl, x.σ, x.x, x.φ,
      ConLecheX86.F2.Prove.Kept.cvalRead x.x.img.us hd, args.length, ty, bb, args,
      ⟨rfl, Kept.intro, h14T, h15T, halT, hargsT, haccT, hrep, hgeo, hext, Nat.le_refl _, hpads,
        ⟨hd, nm, lsu, cv, av, bv, hfn', hvhd, hfvU, hlU, hres⟩, hL1, hnum, hisA, hlv, hvw, hφ2, hargsA, rfl,
        hrbx, hrbpN, hr12N, hr13N, hrspE, hr9E, hlimB, hsumB⟩, ?_⟩))
    refine SepProp.Satisfies.mono ?_ hm
    rw [hfuel]
    refine SepProp.entails_trans (Q := X86WP.Heap.pointsToWords32 x.B x.x.img.us ∗
      ((memRegion x.lo ((s0.regs.rsp.toBitVec - 1144#64).toNat - x.lo.toNat) ∗
          memRegion (s0.regs.rsp.toBitVec - 1144#64) (1024 - 4 * args.length)) ∗
        (ConLecheX86.Prove.Store.pointsToWords32
            (s0.regs.rsp.toBitVec - 1144#64 + BitVec.ofNat 64 (1024 - 4 * args.length))
            (args.map (BitVec.ofNat 32)) ∗
          (KRest (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim (x.φ - 2) x.e ∗ emp ∗
            memRegion (s0.regs.rsp.toBitVec - 40#64 - 80#64) 80 ∗
            (FrS s0.regs.rsp.toBitVec ra.toBitVec s0.regs.rbx.toBitVec s0.regs.rbp.toBitVec s0.regs.r12.toBitVec
              s0.regs.r13.toBitVec s0.regs.rdx.toBitVec ∗ R))))) ?_ ?_
    · simp only [KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
        ConLecheX86.Prove.F7.TowerCell, FrS]
      rw [← h14, ← h15]
      first
        | xent
        | (rw [show s0.regs.rsp.toBitVec - 40#64 - 80#64 = s0.regs.rsp.toBitVec - 120#64 by bv_omega]; xent)
        | xentU
    · rw [wd_pad (lo := x.lo) (A := s0.regs.rsp.toBitVec - 1144#64)
        (P := s0.regs.rsp.toBitVec - 40#64 - 80#64 - BitVec.ofNat 64 (bufSz args.length))
        (a := 1024 - 4 * args.length) (p := bufSz args.length - 4 * args.length)
        (by rw [hAN]; omega) (by rw [hPN]; omega) (by rw [hAN, hPN]; omega) (by rw [hAN]; omega)]
      simp only [LBodyMem, TailFr, FrS]
      rw [← hsp, ← hbxT, ← hbpT, ← h12T, ← h13T, ← hrdxT, e1, e2, e3, e4, e5, hBfEq]
      first
        | xent
        | exact X86WP.Heap.Entails.of_eq (by ac_rfl)
        | xentU

set_option maxHeartbeats 4000000 in
/-- The walk's loop (the region of `spine_len`'s loop cut, the count in `r12`). -/
theorem r_loopH {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w0 k) (n nu : Nat)
    (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) (post : MachineState → Prop)
    (s0 : MachineData) (cur j : Nat) :
    (cutsH W K n nu x R ra t).Region post (.loop s0 cur j) := by
  xenter hk
  obtain ⟨hpre0, hbody, hdx, hr12, hnum, hfn, ⟨f, a, hv⟩, hbd⟩ := hpre
  have hpre0' := hpre0
  obtain ⟨-, -, -, -, -, -, ⟨-, -, ⟨-, -, hlive⟩, hrep, -⟩, ⟨⟨hsA, -⟩, -, -⟩⟩ := hpre0'
  obtain ⟨hrsp, hrbx, h14, h15, hdf, -⟩ := hbody
  have hok := hrep.1
  have he32 : x.a.i < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [h15]; exact RdOK.of_wr hsA.2.1
  obtain ⟨-, ⟨hu1, hu2⟩, h1, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, ha, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, hflf, hf1, hf2, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  have hdx' : s.regs.rdx.toBitVec.toNat + 1 < x.x.img.us.length := by omega
  have hu1' : x.x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hu1
  simp only [WalkMemH, KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
    ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
  rw [← h14, ← h15]
  xrun hk
  have hfv : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hb1 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1 <
      x.x.img.us.length := by omega
  xrun hk
  ·
    have hb : (BitVec.setWidth 8 (x.x.img.us.getD
        (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) =
        false := by
      assumption
    rw [hfv] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb
    xcut (.one s0 j f)
    · refine ⟨hpre0, ⟨hrsp, hrbx, h14, h15, hdf, Kept.intro⟩, hfv, hr12, ?_, ?_, hlf, by omega⟩
      · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf hna]
      · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna]
    · simp only [WalkMemH, KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
        ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
      rw [← h14, ← h15]
      xsep hm
    all_goals (first | omega | (show 3 < cur + 4; omega))
  ·
    have hb : BitVec.setWidth 8 (x.x.img.us.getD
        (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
      assumption
    rw [hfv] at hb
    obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
    obtain ⟨hw1, -⟩ := hflf
    have hw1' : x.x.img.us.getD (f + 1) 0#32 = BitVec.ofNat 32 f' := hw1
    obtain ⟨hf', -, hlf', -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvf
    obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
    obtain ⟨htagf', -, -, hf'2, hf'32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf'
    have hf'v : (BitVec.setWidth 64 (x.x.img.us.getD
        ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
      rw [hfv, hw1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
    have hb2 : (BitVec.setWidth 64 (x.x.img.us.getD
        ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat <
        x.x.img.us.length := by omega
    xrun hk
    ·
      have hb' : BitVec.setWidth 8 (x.x.img.us.getD (BitVec.setWidth 64 (x.x.img.us.getD
          ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) = 5#8 := by
        assumption
      rw [hf'v] at hb'
      obtain ⟨f'', a'', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf' hb'
      xcut (.loop s0 f' (j + 1 + 1))
      · refine ⟨hpre0, ⟨hrsp, hrbx, h14, h15, hdf, Kept.intro⟩, hf'v, ?_, ?_, ?_, ⟨f'', a'', hvf'⟩, by omega⟩
        · show (s.regs.r12.toBitVec + 2#64).toNat = j + 1 + 1
          rw [BitVec.toNat_add, hr12, BitVec.toNat_ofNat]
          omega
        · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf,
            ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf']
        · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf']
      · simp only [WalkMemH, KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
          ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
        rw [← h14, ← h15]
        xsep hm
      all_goals (first | omega | (show f' + 4 < cur + 4; omega))
    ·
      have hb' : (BitVec.setWidth 8 (x.x.img.us.getD (BitVec.setWidth 64 (x.x.img.us.getD
          ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) == 5#8) = false := by
        assumption
      rw [hf'v] at hb'
      have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf' hb'
      xcut (.done s0 (j + 1 + 1) f')
      · refine ⟨hpre0, ⟨hrsp, hrbx, h14, h15, hdf, Kept.intro⟩, hf'v, ?_, ?_, ?_, hlf'⟩
        · show (s.regs.r12.toBitVec + 2#64).toNat = j + 1 + 1
          rw [BitVec.toNat_add, hr12, BitVec.toNat_ofNat]
          omega
        · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf,
            ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf', ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf' hna]
        · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf',
            ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf' hna]
      · simp only [WalkMemH, KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
          ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
        rw [← h14, ← h15]
        xsep hm
      all_goals (first | omega | (show 2 < cur + 4; omega))

set_option maxHeartbeats 1000000 in
/-- The walk's odd exit (block `w8o`): one more argument, then the walk's end. -/
theorem r_oneH {k8 : Nat} (hk8 : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w8 k8) (n nu : Nat)
    (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) (post : MachineState → Prop)
    (s0 : MachineData) (j hd : Nat) :
    (cutsH W K n nu x R ra t).Region post (.one s0 j hd) := by
  xenter hk8
  obtain ⟨hpre0, hbody, hdx, hr12, hnum, hfn, hlhd, hbd⟩ := hpre
  have hpre0' := hpre0
  obtain ⟨-, -, -, -, -, -, ⟨-, -, ⟨-, -, hlive⟩, hrep, -⟩, -⟩ := hpre0'
  have he32 : x.a.i < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
  obtain ⟨hrsp, hrbx, h14, h15, hdf, -⟩ := hbody
  xrun hk8
  xcut (.done s0 (j + 1) hd)
  · refine ⟨hpre0, ⟨hrsp, hrbx, h14, h15, hdf, Kept.intro⟩, hdx, ?_, hnum, hfn, hlhd⟩
    show (s.regs.r12.toBitVec + 1#64).toNat = j + 1
    rw [BitVec.toNat_add, hr12, BitVec.toNat_ofNat]
    omega
  · xsep hm
  all_goals (first | omega | (show 2 < 3; omega))

set_option maxHeartbeats 40000000 in
/-- The walk's end: the head is a constant (the contract's head fact `hU`, no tag test); the name's word of the
table read in place (`env_find`'s path (P)): on to `unfold_whnf_c__ef_k` (the word not 0) or `unfold_whnf_c__ef0`
(the call). -/
theorem r_doneH {k k8 : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w0 k)
    (hk8 : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w8 k8) (n nu : Nat) (hnu : 128 ≤ nu)
    (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (hU : ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.UnfoldableAt x.fe x.σ x.a)
    (post : MachineState → Prop)
    (hpostH : ∀ st, HeadEnd0 (KView.withEnv W) K n nu x R ra t st → post st)
    (s0 : MachineData) (kk hd : Nat) :
    (cutsH W K n nu x R ra t).Region post (.done s0 kk hd) := by
  have hpost : ∀ st, (uwcC2 (KView.withEnv W) K n nu).Outcome 0 x R ra t st → post st :=
    fun st h => hpostH st (Or.inr (Or.inr (Or.inr h)))
  xenter hk
  have hpre0 := hpre.1
  obtain ⟨⟨hregs, hsp, hsaved, hdf0, hkept, hal, hargs, hacc⟩, ⟨hrsp, hrbx, h14c, h15c, hdfc, -⟩, hrdx, hrax,
    hnum, hfn, -⟩ := hpre
  have hargsT : (uwcC2 (KView.withEnv W) K n nu).args x t.noMem := by
    have h := hargs
    simp only [uwcC2, rmC, uwcRegs, MachineData.noMem] at h ⊢
    rw [← hregs]; exact h
  have haccT : (uwcC2 (KView.withEnv W) K n nu).acc x t.noMem := by
    have h := hacc
    simp only [uwcC2, rmC, MachineData.noMem] at h ⊢
    rw [← hregs]; exact h
  have halT : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hregs]; exact hal
  have hrdxT : s0.regs.rdx = t.regs.rdx := by rw [hregs]
  obtain ⟨hbxT, hbpT, h12T, h13T, h14T, h15T⟩ := hsaved
  obtain ⟨h14, h15, ⟨hdi, hdx, hlive⟩, hrep, hφn, hφt, hlo, hneed⟩ := hargs
  obtain ⟨hacc, -, harea⟩ := hacc
  have hacc0 := hacc
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hneed' : x.lo.toNat + nu ≤ s0.regs.rsp.toBitVec.toNat := hneed
  have h40 : x.lo.toNat + 40 ≤ s0.regs.rsp.toBitVec.toNat := by omega
  have hfr : StackAt 40 s0.regs.rsp.toBitVec := harea.guard h40
  obtain ⟨hfrR, hfrW⟩ := hfr
  have h48 : x.lo.toNat + 48 ≤ s0.regs.rsp.toBitVec.toNat := by omega
  have hareaC : StackArea x.lo (s0.regs.rsp.toBitVec - 40#64 - 8#64) := by
    rw [ConLecheX86.Prove.F7.UnfoldDef.sub40_8 _ (by omega)]; exact harea.below (by omega)
  have hlo8C : x.lo.toNat + 8 ≤ (s0.regs.rsp.toBitVec - 40#64).toNat := by
    rw [ConLecheX86.Prove.F7.UnfoldDef.sub40_nat _ (by omega)]; omega
  have halC : (s0.regs.rsp.toBitVec - 40#64).toNat % 16 = 0 :=
    ConLecheX86.Prove.F7.UnfoldDef.sub40_al _ (by omega) hal
  obtain ⟨⟨rax, rbx, rcx, rdx, rsi, rdi, ⟨rspb⟩, rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    zmms, status, df, dmem⟩ := s
  simp only at hrsp hrbx h14c h15c hdfc hrdx hrax
  have e14 : r14 = s0.regs.r14 := UInt64.toBitVec_inj.mp (h14c.trans h14.symm)
  have e15 : r15 = s0.regs.r15 := UInt64.toBitVec_inj.mp (h15c.trans h15.symm)
  subst hrsp hdfc e14 e15
  simp only [WalkMemH]
  have hok := hrep.1
  obtain ⟨hdU, nm, lsu, -, -, -, hfnU, hvU, -, -⟩ := ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_facts hU
  have hhd : hd = hdU := by rw [hfn] at hfnU; exact Option.some.inj hfnU
  have hvhd : x.σ.store.viewE? hd = some (.const nm lsu) := by rw [hhd]; exact hvU
  obtain ⟨htag, hfl, h2h, hend, hw32⟩ := live_facts2 hok hvhd
  have hB : RdOK s0.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [h15]; exact RdOK.of_wr hsA.2.1
  have hrax' : r12.toBitVec.toNat = kk := hrax
  have hrdx' : rdx.toBitVec.toNat = hd := hrdx
  obtain ⟨hnd, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := viewE_const2 hok hvhd
  have hu4 : (Node.e (NodeE.const nm lsu)).units = 8 := by simp [Node.units, Node.small, Node.words]
  have hd3 : hd + 3 < x.x.img.us.length := by omega
  have hdi' : rdx.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  have hnmv : x.x.img.us.getD (hd + 2) 0#32 = BitVec.ofNat 32 nm := by
    have h1 := ConLecheX86.Prove.Store.u64At_low x.x.img.us (hd + 2)
    rw [hpk] at h1
    apply BitVec.eq_of_toNat_eq
    rw [show (0#32 : BitVec 32) = 0 from rfl, ← h1, BitVec.toNat_ofNat]
    simp only [pack, BitVec.toNat_ofNat]
    omega
  have hrdi1 : (BitVec.setWidth 64 (x.x.img.us.getD (rdx.toBitVec.toNat + 2) 0#32)).toNat = nm := by
    rw [hrdx', hnmv, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn32,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn32 (by decide))]
  obtain ⟨vN, hvN⟩ := hnd
  have hnw5 := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvN
  have hb4 : (BitVec.setWidth 64 (x.x.img.us.getD (rdx.toBitVec.toNat + 2) 0#32)).toNat + 4 <
      x.x.img.us.length := by rw [hrdi1]; omega
  have hbpE : (BitVec.setWidth 64 (BitVec.setWidth 32 rdx.toBitVec)).toNat = hd :=
    ConLecheX86.Prove.F7.UnfoldDef.zext32 hrdx' hw32
  simp only [KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
    ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
  rw [show (KView.withEnv W).envCells x.S x.B x.x.env = ConLecheX86.Prove.Env.EnvCells x.S x.x.env from rfl]
  simp only [ConLecheX86.Prove.Env.EnvCells]
  rw [← h14, ← h15]
  xrun hk
  ·
    xcut (.ef0 s0 kk hd nm lsu)
    · exact ⟨hpre0, ⟨by first | rfl | bv_omega, hrbx, h14, h15, rfl, Kept.intro⟩, hbpE, hrax', hrdi1, hnum, hfn, hvhd⟩
    · simp only [WalkMemH, KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
        ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
      rw [show (KView.withEnv W).envCells x.S x.B x.x.env = ConLecheX86.Prove.Env.EnvCells x.S x.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h14, ← h15]
      xsep hm
    all_goals omega
  ·
    xcut (.efk s0 kk hd nm lsu x.φ)
    · exact ⟨hpre0, ⟨by first | rfl | bv_omega, hrbx, h14, h15, rfl, Kept.intro⟩, hbpE, hrax', hnum, hfn, hvhd,
        Nat.le_refl _⟩
    · simp only [KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
        ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
      rw [show (KView.withEnv W).envCells x.S x.B x.x.env = ConLecheX86.Prove.Env.EnvCells x.S x.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h14, ← h15]
      xsep hm
    all_goals omega

set_option maxHeartbeats 40000000 in
/-- The name's word 0 (block `w8e`, `unfold_whnf_c__ef0`): `callq env_find`; nothing found: `unfold_whnf_c__none`;
found: back to `unfold_whnf_c__ef_k`. -/
theorem r_ef0H {k8 : Nat} (hk8 : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w8 k8) (n nu : Nat) (hnu : 128 ≤ nu)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (post : MachineState → Prop)
    (hpostH : ∀ st, HeadEnd0 (KView.withEnv W) K n nu x R ra t st → post st)
    (s0 : MachineData) (kk hd nm lsu : Nat) :
    (cutsH W K n nu x R ra t).Region post (.ef0 s0 kk hd nm lsu) := by
  have hpost : ∀ st, (uwcC2 (KView.withEnv W) K n nu).Outcome 0 x R ra t st → post st :=
    fun st h => hpostH st (Or.inr (Or.inr (Or.inr h)))
  xenter hk8
  have hpre0 := hpre.1
  obtain ⟨⟨hregs, hsp, hsaved, hdf0, hkept, hal, hargs, hacc⟩, ⟨hrsp, hrbx, h14c, h15c, hdfc, -⟩, hrbp, hrax',
    hrdi, hnum, hfn, hvhd⟩ := hpre
  have hargsT : (uwcC2 (KView.withEnv W) K n nu).args x t.noMem := by
    have h := hargs
    simp only [uwcC2, rmC, uwcRegs, MachineData.noMem] at h ⊢
    rw [← hregs]; exact h
  have haccT : (uwcC2 (KView.withEnv W) K n nu).acc x t.noMem := by
    have h := hacc
    simp only [uwcC2, rmC, MachineData.noMem] at h ⊢
    rw [← hregs]; exact h
  have halT : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hregs]; exact hal
  have hrdxT : s0.regs.rdx = t.regs.rdx := by rw [hregs]
  obtain ⟨hbxT, hbpT, h12T, h13T, h14T, h15T⟩ := hsaved
  obtain ⟨h14, h15, ⟨hdi, hdx, hlive⟩, hrep, hφn, hφt, hlo, hneed⟩ := hargs
  obtain ⟨hacc, -, harea⟩ := hacc
  have hacc0 := hacc
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hneed' : x.lo.toNat + nu ≤ s0.regs.rsp.toBitVec.toNat := hneed
  have h40 : x.lo.toNat + 40 ≤ s0.regs.rsp.toBitVec.toNat := by omega
  have hfr : StackAt 40 s0.regs.rsp.toBitVec := harea.guard h40
  obtain ⟨hfrR, hfrW⟩ := hfr
  have h48 : x.lo.toNat + 48 ≤ s0.regs.rsp.toBitVec.toNat := by omega
  have hareaC : StackArea x.lo (s0.regs.rsp.toBitVec - 40#64 - 8#64) := by
    rw [ConLecheX86.Prove.F7.UnfoldDef.sub40_8 _ (by omega)]; exact harea.below (by omega)
  have hlo8C : x.lo.toNat + 8 ≤ (s0.regs.rsp.toBitVec - 40#64).toNat := by
    rw [ConLecheX86.Prove.F7.UnfoldDef.sub40_nat _ (by omega)]; omega
  have halC : (s0.regs.rsp.toBitVec - 40#64).toNat % 16 = 0 :=
    ConLecheX86.Prove.F7.UnfoldDef.sub40_al _ (by omega) hal
  obtain ⟨⟨rax, rbx, rcx, rdx, rsi, rdi, ⟨rspb⟩, rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    zmms, status, df, dmem⟩ := s
  simp only at hrsp hrbx h14c h15c hdfc hrbp hrax' hrdi
  have e14 : r14 = s0.regs.r14 := UInt64.toBitVec_inj.mp (h14c.trans h14.symm)
  have e15 : r15 = s0.regs.r15 := UInt64.toBitVec_inj.mp (h15c.trans h15.symm)
  subst hrsp hdfc e14 e15
  simp only [WalkMemH]
  have hok := hrep.1
  obtain ⟨hnd, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := viewE_const2 hok hvhd
  xrun hk8
  refine ConLecheX86.F2.Prove.F7.wpS_callEnvFind W (by xtgt) hEF x x.x x.σ x.φ emp nm ?_ h14 h15 hrdi hnd hrep
    (by have hft : fuelTop = 4611686018427387904 := rfl; omega) hacc0 hareaC hlo8C halC rfl ?_ ?_
    (F := FrS s0.regs.rsp.toBitVec ra.toBitVec s0.regs.rbx.toBitVec s0.regs.rbp.toBitVec s0.regs.r12.toBitVec
      s0.regs.r13.toBitVec s0.regs.rdx.toBitVec ∗ R)
  · simp only [KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
      ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
    rw [← h14, ← h15]
    xent
  · intro s2 φ2 hφ2 hans hdi2 h92 h102 h112
    cases hfv : x.fe.findV x.σ.store nm with
    | none =>
      simp only [ConLecheX86.Prove.F7.FindAns, hfv] at hans
      obtain ⟨hrax0, hrdx0⟩ := hans
      refine ConLecheX86.Prove.F7.UnfoldDef.wpS_rax_rdx hrax0 hrdx0 ?_
      simp only [KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
        ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
      rw [← h14, ← h15]
      xrun hk8 stops ["unfold_whnf_c__none"]
      refine exit_runs (fun m hm => Runs.mono (none_runs_code (KView.withEnv W) K hk8 (by omega) x R ra t x.σ
        x.x φ2 ?_ ?_) (fun st h => Or.inl (hpost st h)))
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, halT, hargsT, haccT, hrep, KGeom.refl _, Store.Ext.refl _, hφ2, fun _ _ _ => rfl⟩,
          uwc_nodefn hfn hvhd (by intro cv a b hc; rw [hfv] at hc; cases hc)⟩
        · show s0.regs.rsp.toBitVec - 40#64 = t.regs.rsp.toBitVec - 40#64
          rw [hsp]
        · rfl
        · exact hkept
        · exact h14T
        · exact h15T
      · show m ⊨ TailMem (KView.withEnv W) x R ra t x.x φ2 (s0.regs.rsp.toBitVec - 40#64)
        have e1 : s0.regs.rsp.toBitVec - 40#64 + 40#64 = s0.regs.rsp.toBitVec := by bv_omega
        have e2 : s0.regs.rsp.toBitVec - 40#64 + 32#64 = s0.regs.rsp.toBitVec - 8#64 := by bv_omega
        have e3 : s0.regs.rsp.toBitVec - 40#64 + 24#64 = s0.regs.rsp.toBitVec - 16#64 := by bv_omega
        have e4 : s0.regs.rsp.toBitVec - 40#64 + 16#64 = s0.regs.rsp.toBitVec - 24#64 := by bv_omega
        have e5 : s0.regs.rsp.toBitVec - 40#64 + 8#64 = s0.regs.rsp.toBitVec - 32#64 := by bv_omega
        simp only [TailMem, TailFr, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell,
          ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
        rw [e1, e2, e3, e4, e5, ← hbxT, ← hbpT, ← h12T, ← h13T, ← hrdxT, ← h14, ← h15]
        refine Satisfies.mono ?_ hm
        xent
    | some c =>
      simp only [ConLecheX86.Prove.F7.FindAns, hfv] at hans
      have henv : ConLecheX86.F2.Prove.Env.EnvRep x.σ.store x.fe x.x.img x.x.env := hrep.2.2.1.rep
      have hne0 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero henv hans
      xrun hk8
      xcut (.efk s0 kk hd nm lsu φ2)
      · exact ⟨hpre0, ⟨by first | rfl | bv_omega, hrbx, h14, h15, rfl, Kept.intro⟩, hrbp, hrax', hnum, hfn, hvhd,
          hφ2⟩
      · first | exact hm | xsep hm
      all_goals omega
  · intro ra' a' s'' hg hm'
    exact Runs.done (Or.inl (hpost _ (rmC.out_end_of (KView.withEnv W) hg h14T h15T hkept
      (ConLecheX86.Prove.F7.UnfoldDef.any_drop hm' (by simp only [FrS]; xent)))))

set_option maxHeartbeats 40000000 in
/-- The found case of `env_find`'s path (block `w0k`, `unfold_whnf_c__ef_k`): the head is a definition whose level
counts agree (the contract's head fact `hU`, no kind or lps test); `const_val_at` behind the inline hit test, the ends
of the head. -/
theorem r_efkH {k k8 : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w0 k)
    (hk8 : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w8 k8) (n nu : Nat) (hnu : 128 ≤ nu)
    (hCV : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_val_at"))
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W)
    (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (hU : ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.UnfoldableAt x.fe x.σ x.a)
    (post : MachineState → Prop)
    (hl1 : Kraken.Labels.label! "unfold_whnf_c__buf" =
      Host.addrOf (k + ConLecheX86.F2.Prove.F7.UnfoldCode.w0.length))
    (hpostH : ∀ st, HeadEnd0 (KView.withEnv W) K n nu x R ra t st → post st)
    (s0 : MachineData) (kk hd nm lsu : Nat) (φ2 : Nat) :
    (cutsH W K n nu x R ra t).Region post (.efk s0 kk hd nm lsu φ2) := by
  have hpost : ∀ st, (uwcC2 (KView.withEnv W) K n nu).Outcome 0 x R ra t st → post st :=
    fun st h => hpostH st (Or.inr (Or.inr (Or.inr h)))
  have hpostT : ∀ st, AtTail (KView.withEnv W) K n nu x R ra t st → post st := fun st h => hpostH st (Or.inl h)
  have hl1' : Kraken.Labels.label! "unfold_whnf_c__buf" =
      Host.addrOf (k + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0e + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0w + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0n + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0o + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0b +
        List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0l + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0d +
        List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0k + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0c) := by
    rw [hl1]
    simp only [ConLecheX86.F2.Prove.F7.UnfoldCode.w0, List.length_append, Nat.add_assoc]
  have hk0k : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w0c
      (k + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0e + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0w + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0n + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0o + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0b + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0l + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0d + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0k) := by
    have h := hk
    simp only [ConLecheX86.F2.Prove.F7.UnfoldCode.w0] at h
    exact X86WP.Loop.infix_right_at h (by simp only [List.length_append, Nat.add_assoc])
  xenter hk
  obtain ⟨⟨hregs, hsp, hsaved, hdf0, hkept, hal, hargs, hacc⟩, ⟨hrsp, hrbx, h14c, h15c, hdfc, -⟩, hrbp, hrax',
    hnum, hfn, hvhd, hφ2⟩ := hpre
  have hargsT : (uwcC2 (KView.withEnv W) K n nu).args x t.noMem := by
    have h := hargs
    simp only [uwcC2, rmC, uwcRegs, MachineData.noMem] at h ⊢
    rw [← hregs]; exact h
  have haccT : (uwcC2 (KView.withEnv W) K n nu).acc x t.noMem := by
    have h := hacc
    simp only [uwcC2, rmC, MachineData.noMem] at h ⊢
    rw [← hregs]; exact h
  have halT : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hregs]; exact hal
  have hrdxT : s0.regs.rdx = t.regs.rdx := by rw [hregs]
  obtain ⟨hbxT, hbpT, h12T, h13T, h14T, h15T⟩ := hsaved
  obtain ⟨h14, h15, ⟨hdi, hdx, hlive⟩, hrep, hφn, hφt, hlo, hneed⟩ := hargs
  obtain ⟨hacc, -, harea⟩ := hacc
  have hacc0 := hacc
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hneed' : x.lo.toNat + nu ≤ s0.regs.rsp.toBitVec.toNat := hneed
  have h40 : x.lo.toNat + 40 ≤ s0.regs.rsp.toBitVec.toNat := by omega
  have hfr : StackAt 40 s0.regs.rsp.toBitVec := harea.guard h40
  obtain ⟨hfrR, hfrW⟩ := hfr
  have h48 : x.lo.toNat + 48 ≤ s0.regs.rsp.toBitVec.toNat := by omega
  have hareaC : StackArea x.lo (s0.regs.rsp.toBitVec - 40#64 - 8#64) := by
    rw [ConLecheX86.Prove.F7.UnfoldDef.sub40_8 _ (by omega)]; exact harea.below (by omega)
  have hlo8C : x.lo.toNat + 8 ≤ (s0.regs.rsp.toBitVec - 40#64).toNat := by
    rw [ConLecheX86.Prove.F7.UnfoldDef.sub40_nat _ (by omega)]; omega
  have halC : (s0.regs.rsp.toBitVec - 40#64).toNat % 16 = 0 :=
    ConLecheX86.Prove.F7.UnfoldDef.sub40_al _ (by omega) hal
  have hok := hrep.1
  obtain ⟨hdU, nmU, lsuU, cv, av, bv, hfnU, hvU, hfvU, hlU⟩ :=
    ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_facts hU
  have hhd : hd = hdU := by rw [hfn] at hfnU; exact Option.some.inj hfnU
  rw [← hhd, hvhd] at hvU
  have hcn : NodeE.const nm lsu = NodeE.const nmU lsuU := Option.some.inj hvU
  injection hcn with hnm hls
  have hfv : x.fe.findV x.σ.store nm = some (.defnInfo cv av bv) := by rw [hnm]; exact hfvU
  have hl : x.σ.store.lsLen? lsu = some cv.lps.length := by rw [hls]; exact hlU
  obtain ⟨⟨rax, rbx, rcx, rdx, rsi, rdi, ⟨rspb⟩, rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    zmms, status, df, dmem⟩ := s
  simp only at hrsp hrbx h14c h15c hdfc hrbp hrax'
  have e14 : r14 = s0.regs.r14 := UInt64.toBitVec_inj.mp (h14c.trans h14.symm)
  have e15 : r15 = s0.regs.r15 := UInt64.toBitVec_inj.mp (h15c.trans h15.symm)
  subst hrsp hdfc e14 e15
  obtain ⟨htag, hfl, h2h, hend, hw32⟩ := live_facts2 hok hvhd
  have hB : RdOK s0.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [h15]; exact RdOK.of_wr hsA.2.1
  have hWr : WrOK s0.regs.r14.toBitVec 4096 := by rw [h14]; exact hsA.1
  obtain ⟨hnd, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := viewE_const2 hok hvhd
  have hu4 : (Node.e (NodeE.const nm lsu)).units = 8 := by simp [Node.units, Node.small, Node.words]
  have hd3 : hd + 3 < x.x.img.us.length := by omega
  have hl0k : Kraken.Labels.label! "unfold_whnf_c__cv_k" = Host.addrOf (k + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0e + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0w + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0n + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0o + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0b + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0l + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0d + List.length ConLecheX86.F2.Prove.F7.UnfoldCode.w0k) :=
    label_head hk0k rfl
  xstep 1
  refine ConLecheX86.Hand.Prove.F7.CvSite.wpS_cvK_uwcRbp (KView.withEnv W) hk0k hl0k
    (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_withEnv hW) hCV
    (⟨x.S, x.B, x.fe, x.x, x.σ, φ2, x.e, x.lo, x.lim, ⟨hd⟩⟩ :
      KArgs (KView.withEnv W) ConLecheX86.Prove.F5c.CK) ?_ h14 h15
    ?_ hvhd hrep (Nat.le_trans hφ2 hφt) (Nat.le_trans hφ2 hφt) hlo ?_ hacc0
    hareaC halC rfl ?_ ?_
    (F := FrS s0.regs.rsp.toBitVec ra.toBitVec s0.regs.rbx.toBitVec s0.regs.rbp.toBitVec s0.regs.r12.toBitVec
      s0.regs.r13.toBitVec s0.regs.rdx.toBitVec ∗ R)
  · simp only [KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
      ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
    first | xent | (rw [← h14, ← h15]; xent)
  · exact hrbp
  · exact ConLecheX86.Prove.F7.UnfoldDef.need_sub40 hneed' (by omega) (by omega)
  · intro s3 v σ1 x1 φ1 hres1 hrax1 hrep1 hgeom1 hext1 hφ1 hext1_pk
    simp only [KAt, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
      ConLecheX86.Prove.F7.TowerCell, StoreCells2, FrS]
    rw [← h14, ← h15]
    have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hrax1.2
    have hnum1 : Red.numArgsS σ1.store x.a.i 0 = some kk :=
      ConLecheX86.Prove.F7.UnfoldDef.numArgsS_ext hext1 x.a.i hnum
    xstep
    ·
      rename_i hz
      have hk0 : kk = 0 := by
        have h0 := hrax'
        rw [hz] at h0
        simpa using h0.symm
      subst hk0
      refine exit_end (fun m hm => hpostT _ (atTailH_atTail (KView.withEnv W) K
        ⟨rfl, σ1, x1, φ1, v, ⟨?_, rfl, hkept, h14T, h15T, hrax1.1, halT, hargsT, haccT,
          hrep1, hgeom1, hext1, Nat.le_trans hφ1 hφ2, hext1_pk, hrax1.2,
          ⟨hd, nm, lsu, cv, av, bv, hfn, hvhd, hfv, hl, hres1⟩, hnum1⟩, ?_⟩))
      · show s0.regs.rsp.toBitVec - 40#64 = t.regs.rsp.toBitVec - 40#64
        rw [hsp]
      · show m ⊨ TailMem (KView.withEnv W) x R ra t x1 φ1 (s0.regs.rsp.toBitVec - 40#64)
        have e1 : s0.regs.rsp.toBitVec - 40#64 + 40#64 = s0.regs.rsp.toBitVec := by bv_omega
        have e2 : s0.regs.rsp.toBitVec - 40#64 + 32#64 = s0.regs.rsp.toBitVec - 8#64 := by bv_omega
        have e3 : s0.regs.rsp.toBitVec - 40#64 + 24#64 = s0.regs.rsp.toBitVec - 16#64 := by bv_omega
        have e4 : s0.regs.rsp.toBitVec - 40#64 + 16#64 = s0.regs.rsp.toBitVec - 24#64 := by bv_omega
        have e5 : s0.regs.rsp.toBitVec - 40#64 + 8#64 = s0.regs.rsp.toBitVec - 32#64 := by bv_omega
        simp only [TailMem, TailFr, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell,
          ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
        rw [e1, e2, e3, e4, e5, ← hbxT, ← hbpT, ← h12T, ← h13T, ← hrdxT, ← h14, ← h15]
        refine Satisfies.mono ?_ hm
        xent
    ·
      rename_i hnz
      have hacc1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeom1
      obtain ⟨w, hvw⟩ := Option.isSome_iff_exists.mp hrax1.2
      obtain ⟨htagv, hflv, h2hv, hendv, hw32v⟩ := live_facts2 hrep1.1 hvw
      have hupv := Node.units_pos (Node.e w)
      have hB1 : RdOK s0.regs.r15.toBitVec (4 * x1.img.us.length) := by
        rw [h15]; exact RdOK.of_wr hacc1.1.2.1
      have hbpv : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = v :=
        ConLecheX86.Prove.F7.UnfoldDef.zext32 hrax1.1 hv32
      have hbi : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat <
          x1.img.us.length := by omega
      have hax : x.a.i < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
      have hk1 : 1 ≤ kk := by
        rcases Nat.eq_zero_or_pos kk with h | h
        · exfalso
          have hz : r12.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrax', h]; rfl)
          rw [hz] at hnz
          exact absurd hnz (by decide)
        · exact h
      have hlv1 : LiveE σ1.store x.a.i := LiveE.ext hext1 hlive
      xstep
      ·
        rename_i ht6
        have hte : tagOf (Node.e w) = 6 := by
          have h4 := tag32u x1.img.us (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat
          rw [hbpv, htagv] at h4
          rw [hbpv] at ht6
          rw [← h4, ht6]; rfl
        obtain ⟨ty, bb, rfl⟩ : ∃ ty bb, w = .lam ty bb := by
          cases w <;> simp [tagOf] at hte ⊢
        refine exit_end (fun m hm => hpostH _ (Or.inr (Or.inr (Or.inl ⟨rfl, σ1, x1, φ1, v, kk, ty, bb,
          ⟨⟨?_, rfl, hkept, h14T, h15T, halT, hargsT, haccT, hrep1, hgeom1, hext1, Nat.le_trans hφ1 hφ2, hext1_pk⟩,
            ⟨hd, nm, lsu, cv, av, bv, hfn, hvhd, hfv, hl, hres1⟩,
            hrbx, hbpv, hrax', hk1, hnum1, hlv1, hrax1.2, hvw⟩,
          ?_⟩))))
        · show s0.regs.rsp.toBitVec - 40#64 = t.regs.rsp.toBitVec - 40#64
          rw [hsp]
        · show m ⊨ TailMem (KView.withEnv W) x R ra t x1 φ1 (s0.regs.rsp.toBitVec - 40#64)
          have e1 : s0.regs.rsp.toBitVec - 40#64 + 40#64 = s0.regs.rsp.toBitVec := by bv_omega
          have e2 : s0.regs.rsp.toBitVec - 40#64 + 32#64 = s0.regs.rsp.toBitVec - 8#64 := by bv_omega
          have e3 : s0.regs.rsp.toBitVec - 40#64 + 24#64 = s0.regs.rsp.toBitVec - 16#64 := by bv_omega
          have e4 : s0.regs.rsp.toBitVec - 40#64 + 16#64 = s0.regs.rsp.toBitVec - 24#64 := by bv_omega
          have e5 : s0.regs.rsp.toBitVec - 40#64 + 8#64 = s0.regs.rsp.toBitVec - 32#64 := by bv_omega
          simp only [TailMem, TailFr, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell,
            ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
          rw [e1, e2, e3, e4, e5, ← hbxT, ← hbpT, ← h12T, ← h13T, ← hrdxT, ← h14, ← h15]
          refine Satisfies.mono ?_ hm
          xent
      ·
        exact exit_end (fun m hm => hpost _ (rmC.out_end (KView.withEnv W)
          ConLecheX86.Prove.Exit.GiveUp.exhausted h14T h15T (by first | rfl | exact hdf0) hkept (end_any_h hm (by xent))))
      ·
        exact exit_end (fun m hm => hpost _ (rmC.out_end (KView.withEnv W)
          ConLecheX86.Prove.Exit.GiveUp.exhausted h14T h15T (by first | rfl | exact hdf0) hkept (end_any_h hm (by xent))))
      ·
        rename_i hn6 _ hlimc hroom
        refine nil_exit (l := "unfold_whnf_c__buf") hl1' ?_
        have hnl : ∀ ty bb, w ≠ .lam ty bb := by
          intro ty bb hc
          subst hc
          have h4 := tag32u x1.img.us (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat
          rw [hbpv, htagv] at h4
          have h4' : BitVec.setWidth 8 (x1.img.us.getD v 0#32) = 6#8 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth] at h4
            have hlt := (BitVec.setWidth 8 (x1.img.us.getD v 0#32)).isLt
            rw [BitVec.toNat_ofNat]
            simp only [tagOf] at h4
            omega
          rw [hbpv, h4'] at hn6
          exact absurd hn6 (by decide)
        have hkkt : kk ≤ x.a.i := by
          have := numArgsS_le2 (x.a.i + 1) (Nat.lt_succ_self _) hnum; omega
        have hkk32 : kk < 2 ^ 32 := Nat.lt_of_le_of_lt hkkt hax
        have hbsz : r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64 =
            BitVec.ofNat 64 (bufSz kk) := bufSz_bv (by omega) hrax'
        rw [hbsz] at hroom
        have hB4 := bufSz_ge kk
        have hBlt := bufSz_lt kk
        have hrl := s0.regs.rsp.toBitVec.isLt
        have hlimN := x.lim.isLt
        have hL : x.lim.toNat ≤ (s0.regs.rsp.toBitVec - 40#64).toNat := by
          have := hlimc
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at this
          exact this
        have hR : bufSz kk ≤ (s0.regs.rsp.toBitVec - 40#64).toNat - x.lim.toNat := by
          have h1 := hroom
          have h2 := hL
          generalize s0.regs.rsp.toBitVec - 40#64 = X at h1 h2 ⊢
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub,
            BitVec.toNat_ofNat] at h1
          have hXl := X.isLt
          omega
        have hcx : (r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64).toNat = bufSz kk := by
          rw [hbsz, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        refine exit_end (fun m hm => hpostH _ (Or.inr (Or.inl ⟨rfl, σ1, x1, φ1, v, kk,
          ⟨⟨?_, rfl, hkept, h14T, h15T, halT, hargsT, haccT, hrep1, hgeom1, hext1, Nat.le_trans hφ1 hφ2, hext1_pk⟩,
            ⟨hd, nm, lsu, cv, av, bv, hfn, hvhd, hfv, hl, hres1⟩,
            hrbx, hbpv, hrax', hk1, hnum1, hlv1, hrax1.2,
            ⟨w, hvw, hnl⟩, hcx, hL, hR⟩, ?_⟩)))
        · show s0.regs.rsp.toBitVec - 40#64 = t.regs.rsp.toBitVec - 40#64
          rw [hsp]
        · show m ⊨ TailMem (KView.withEnv W) x R ra t x1 φ1 (s0.regs.rsp.toBitVec - 40#64)
          have e1 : s0.regs.rsp.toBitVec - 40#64 + 40#64 = s0.regs.rsp.toBitVec := by bv_omega
          have e2 : s0.regs.rsp.toBitVec - 40#64 + 32#64 = s0.regs.rsp.toBitVec - 8#64 := by bv_omega
          have e3 : s0.regs.rsp.toBitVec - 40#64 + 24#64 = s0.regs.rsp.toBitVec - 16#64 := by bv_omega
          have e4 : s0.regs.rsp.toBitVec - 40#64 + 16#64 = s0.regs.rsp.toBitVec - 24#64 := by bv_omega
          have e5 : s0.regs.rsp.toBitVec - 40#64 + 8#64 = s0.regs.rsp.toBitVec - 32#64 := by bv_omega
          simp only [TailMem, TailFr, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell,
            ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
          rw [e1, e2, e3, e4, e5, ← hbxT, ← hbpT, ← h12T, ← h13T, ← hrdxT, ← h14, ← h15]
          refine Satisfies.mono ?_ hm
          xent
  · intro ra' a' s'' hg hm'
    exact Runs.done (Or.inl (hpost _ (rmC.out_end_of (KView.withEnv W) hg h14T h15T hkept
      (ConLecheX86.Prove.F7.UnfoldDef.any_drop hm' (by simp only [FrS]; xent)))))

def HeadRunsU (n nu : Nat) : Prop :=
  ∀ (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData),
    Kraken.X64.SysV.Call 0 (Satisfies ((uwcC2 (KView.withEnv W) K n nu).pre x t.noMem ∗ R)) ra t →
    (uwcC2 (KView.withEnv W) K n nu).args x t.noMem → (uwcC2 (KView.withEnv W) K n nu).acc x t.noMem →
    ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.UnfoldableAt x.fe x.σ x.a → StackOK 0 t →
    Runs (Kraken.Labels.label! "unfold_whnf_c") t (HeadEnd (KView.withEnv W) K n nu x R ra t)

theorem head_runs {k k8 : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w0 k)
    (hk8 : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w8 k8) (n nu : Nat) (hnu : 128 ≤ nu)
    (_hSL : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hCV : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_val_at"))
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W)
    (hl1 : Kraken.Labels.label! "unfold_whnf_c__buf" =
      Host.addrOf (k + ConLecheX86.F2.Prove.F7.UnfoldCode.w0.length)) :
    HeadRunsU W K n nu := by
  intro x R ra t hcall hargs hacc hU _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsH W K n nu x R ra t).runs_label
    (fun i => match i with
      | .entry => r_entryH W K hk n nu hnu x R ra t (HeadEnd (KView.withEnv W) K n nu x R ra t)
      | .loop s0 cur j => r_loopH W K hk n nu x R ra t (HeadEnd (KView.withEnv W) K n nu x R ra t) s0 cur j
      | .one s0 j hd => r_oneH W K hk8 n nu x R ra t (HeadEnd (KView.withEnv W) K n nu x R ra t) s0 j hd
      | .done s0 kk hd => r_doneH W K hk hk8 n nu hnu x R ra t hU (HeadEnd (KView.withEnv W) K n nu x R ra t)
          (fun st h => Or.inl h) s0 kk hd
      | .ef0 s0 kk hd nm lsu => r_ef0H W K hk8 n nu hnu hEF x R ra t (HeadEnd (KView.withEnv W) K n nu x R ra t)
          (fun st h => Or.inl h) s0 kk hd nm lsu
      | .efk s0 kk hd nm lsu φc => r_efkH W K hk hk8 n nu hnu hCV hW x R ra t hU
          (HeadEnd (KView.withEnv W) K n nu x R ra t) hl1 (fun st h => Or.inl h) s0 kk hd nm lsu φc
      | .walk s0 => r_walkH W K hk n nu hnu x R ra t (HeadEnd (KView.withEnv W) K n nu x R ra t) s0
      | .wdone s0 hd args => r_wdoneH W K hk n nu hnu hW x R ra t hU (HeadEnd (KView.withEnv W) K n nu x R ra t)
          (fun st h => h) s0 hd args
      | .wback s0 => r_wbackH W K hk n nu hnu x R ra t (HeadEnd (KView.withEnv W) K n nu x R ra t) s0) HCut.entry rfl
    ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Head

section Place

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem w0_place {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) :
    ∃ k0, XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w0 k0 ∧
      Kraken.Labels.label! "unfold_whnf_c__buf" =
        Host.addrOf (k0 + ConLecheX86.F2.Prove.F7.UnfoldCode.w0.length) := by
  rw [ConLecheX86.F2.Prove.F7.UnfoldCode.code_eq_text] at hk
  have h1 := hk.append_right
  simp only [ConLecheX86.F2.Prove.F7.UnfoldCode.codeUWC] at h1
  have h01 := h1.append_left.append_left.append_left.append_left.append_left.append_left.append_left
  refine ⟨_, h01.append_left, ?_⟩
  have h3 := Host.label_eq_addrOf_infix (i := 0) h01.append_right rfl
  simpa using h3

theorem head_runs_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) (n nu : Nat)
    (hnu : 128 ≤ nu)
    (hSL : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hCV : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_val_at"))
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W) :
    HeadRunsU W K n nu := by
  obtain ⟨k0, hk0, hl1⟩ := w0_place hk
  obtain ⟨k8, hk8⟩ := w8_infix hk
  exact head_runs W K hk0 hk8 n nu hnu hSL hEF hCV hW hl1

end Place

end ConLecheX86.F2.Prove.F7.UnfoldWhnf
