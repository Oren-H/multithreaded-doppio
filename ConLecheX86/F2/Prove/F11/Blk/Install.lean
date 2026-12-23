import ConLecheX86.F2.Prove.F11.Blk.InstallView
import ConLecheX86.F2.Prove.F11.Blk.InstallFlagsX
import ConLecheX86.F2.Prove.F11.TierCall
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.InstallLemmas
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.F11.Blk.Install

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk.IPfx
open_if_ns ConLecheX86.Prove.F11.Blk.IPfx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk

variable [XHost]

/-! ## The text -/

omit [XHost] in
theorem code_eq_text2 : ConLecheX86.Prove.F11.Blk.IPfx.code = ConLecheX86.Text.F2.fn.ib_install_prefix := by rfl

/-! ## Helpers -/

/-! ## ENV's two top cells -/

omit [XHost] in
theorem ipx_findH_none_of_mem {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : F2.Prove.Env.EnvRep st V img e) {c : CInfoH} (hc : c ∈ V.ovl) :
    V.base.findH st c.cv.name = none := by
  obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem (List.mem_reverse.mpr hc)
  have hrec := hr.ovl j c (by rw [List.getElem?_eq_getElem hj, hjc])
  have hn : j < e.n := by rw [← hr.ovl_len]; simpa using hj
  obtain ⟨-, hnw, v, hv⟩ := hr.fresh j hn
  have hname : ConLecheX86.Prove.Env.entName e j = c.cv.name := hrec.2.1
  rw [hname] at hnw hv
  have hd := ((hr.word c.cv.name v hv).1).mpr hnw
  unfold EnvT.findH
  rw [hd]

omit [XHost] in
/-- **What the view popped to 0 finds, the view finds**: the popped view looks up the prefix only, and no overlay
name is a prefix name (`ipx_findH_none_of_mem`), so the overlay never shadows such a find. -/
theorem ipx_pop0_find {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : F2.Prove.Env.EnvRep st V img e) {n : Handle} {c : CInfoH}
    (hf : (V.popOvlTo 0).findV st n = some c) : V.findV st n = some c := by
  have hb : (V.popOvlTo 0).findV st n = V.base.findH st n := by
    simp only [EnvV.findV, EnvV.popOvlTo, Nat.sub_zero, List.drop_length, List.find?_nil]
  rw [hb] at hf
  unfold EnvV.findV
  cases ho : V.ovl.find? (fun c => c.cv.name == n) with
  | some c' =>
    exfalso
    have hm : c' ∈ V.ovl := List.mem_of_find?_eq_some ho
    have hname : c'.cv.name = n := by simpa using List.find?_some ho
    have hz := ipx_findH_none_of_mem hr hm
    rw [hname, hf] at hz
    exact absurd hz (by simp)
  | none => exact hf

omit [XHost] in
/-- As `ipx_pop0_find`, for the projection tables (`findTableV` reads the prefix's tables, gated on `findV`). -/
theorem ipx_pop0_table {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : F2.Prove.Env.EnvRep st V img e) {T : Handle} {tb : ProjTableH}
    (ht : (V.popOvlTo 0).findTableV st T = some tb) : V.findTableV st T = some tb := by
  unfold EnvV.findTableV at ht ⊢
  split at ht
  · rename_i hs
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
    rw [ipx_pop0_find hr hc]
    simp only [Option.isSome_some, ↓reduceIte]
    exact ht
  · exact absurd ht (by simp)

omit [XHost] in
/-- **The lookup facts of the view popped to 0** (`ovlPopToICN`'s `wargs` at `ovl_pop_to(0)`), from the view's own. -/
theorem ipx_lookupOK_pop0 {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hE : EnvOKW V st img e) : ConLecheX86.Prove.F11.G2.LookupOK st (V.popOvlTo 0) where
  names := fun n c hf => hE.names n c (ipx_pop0_find hE.rep hf)
  types := fun n c hf => hE.types n c (ipx_pop0_find hE.rep hf)
  tctors := fun T tb ht => hE.tctors T tb (ipx_pop0_table hE.rep ht)
  lives := fun n c hf => hE.lives n c (ipx_pop0_find hE.rep hf)
  tbodies := fun T tb ht => hE.tbodies T tb (ipx_pop0_table hE.rep ht)
  decs := fun n c hf => hE.decs n c (ipx_pop0_find hE.rep hf)

/-! ## The cut table -/

/-- The loop's ghost: the image after `ovl_pop_to(0)` (`x1`, its fuel and room top), the count of CRECs made, ENV's
words and top after them. -/
structure G (W : ConLecheX86.F2.Prove.F7.KView) where
  x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)
  φ1 : Nat
  rt1 : BitVec 64
  j : Nat
  ws : List (BitVec 64)
  et : Nat

inductive Cut (W : ConLecheX86.F2.Prove.F7.KView) | entry | loop (g : G W)

/-- The ENV image after `g.j` makes. -/
def G.e {W : ConLecheX86.F2.Prove.F7.KView} (g : G W) : ConLecheX86.Prove.Env.EnvImg :=
  { (g.x1.env : ConLecheX86.Prove.Env.EnvImg) with ews := g.ws, et := g.et }

section Proof

variable (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false)
  (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) (nd : Nat)

/-- The ghost of the call to `env_install_block` at the loop's end. -/
abbrev yOf (a : IArgs (envTier W K I hI hN) IpA) (Bg : InstBridge W) (g : G W) :
    F2.Prove.Env.InstallBlock.VArgs :=
  ⟨a.σ.store, a.a.E, a.a.wk, g.x1.img, g.e, a.a.cs, (g.x1.env : ConLecheX86.Prove.Env.EnvImg).et, g.x1.hs,
    Bg.lit g.x1.kept⟩

abbrev σPop (a : IArgs (envTier W K I hI hN) IpA) : RState :=
  { a.σ with lgen := a.σ.lgen + (if a.fe.ovl.isEmpty then 0 else 1) }

/-- `ipStep`'s bump, read at the tier: it lands on `σPop`. -/
theorem pop_state (a : IArgs (envTier W K I hI hN) IpA) :
    Nat.repeat (@IndCtx.bumpGen RState (envTier W K I hI hN).I) (if a.fe.ovl.isEmpty then 0 else 1) a.σ =
      σPop W K I hI hN a := by
  unfold σPop
  split
  · rfl
  · exact (envTier W K I hI hN).bumpGen_eq a.σ

theorem pop_env_same {x x1 : KImg (envTier W K I hI hN).V} {V : EnvV} {L : List CInfoH} {st st1 : Store}
    {img img1 : StoreImg2}
    (hE : F2.Prove.Env.EnvRep st (EnvV.pushAll L V) img (x.env : ConLecheX86.Prove.Env.EnvImg))
    (hE1 : F2.Prove.Env.EnvRep st1 V img1 (x1.env : ConLecheX86.Prove.Env.EnvImg))
    (hG : IGeom (envTier W K I hI hN) x x1) :
    (x1.env : ConLecheX86.Prove.Env.EnvImg).off = (x.env : ConLecheX86.Prove.Env.EnvImg).off ∧
      (x1.env : ConLecheX86.Prove.Env.EnvImg).et = (x.env : ConLecheX86.Prove.Env.EnvImg).et := by
  have hg : ConLecheX86.Prove.Env.EnvGrow (x.env : ConLecheX86.Prove.Env.EnvImg)
      (x1.env : ConLecheX86.Prove.Env.EnvImg) := hG.2.2.2.2
  obtain ⟨-, -, -, hpre, hnx⟩ := hg
  have hl : (x.env : ConLecheX86.Prove.Env.EnvImg).off.length =
      (x1.env : ConLecheX86.Prove.Env.EnvImg).off.length := by
    rw [hE.off_len, hE1.off_len, ConLecheX86.Prove.F11.Blk.IPfx.ipfx_pushAll_base]
  refine ⟨(hpre.eq_of_length hl).symm, ?_⟩
  rw [hl] at hnx
  simpa using hnx

theorem ipfx_out_ret {a : IArgs (envTier W K I hI hN) IpA} {F : SepProp} {ra : Int64} {t st : MachineData}
    (v : EnvT) (σ' : RState) (x' : KImg (envTier W K I hI hN).V) (φ' : Nat) (rt' : BitVec 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ipStep (envTier W K I hI hN).I a.a a.fe a.σ = .ok (v, σ') ∧ (ipSig nd).res v σ' st.noMem ∧
      KRep (envTier W K I hI hN).V ((ipSig nd).view a.a a.fe v) x' σ' ∧ IGeom (envTier W K I hI hN) a.x x' ∧
      KAcc (envTier W K I hI hN).V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧
      IbRoomOK a.rb rt' a.rl)
    (hfire : ipFireOut W K I hI hN a x')
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((KCells (envTier W K I hI hN).V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
        (ipSig nd).xcells a.a ∗ (ipSig nd).out a.a v st.noMem a.rt rt' ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) :
    (installPrefixIC W K I hI hN nd).Outcome 0 a F ra t ⟨st, ra⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hres
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
    (Entails.sepExists_right φ' (Entails.sepExists_right rt'
      (SepProp.pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfire⟩)))))

/-- The give-ups of `installPrefixIC` are `ibC`'s (the same `ends`). -/
theorem ipfx_out_end_of {a : IArgs (envTier W K I hI hN) IpA} {F : SepProp} {ra : Int64} {t t' st : MachineData}
    {pc : Int64} (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (installPrefixIC W K I hI hN nd).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 hk, hm⟩

/-- The facts at the loop head after `g.j` makes. -/
def LoopRegs (a : IArgs (envTier W K I hI hN) IpA) (t s : MachineData) (g : G W) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧
    s.regs.rbx.toBitVec = a.a.dl ∧ s.regs.rbp.toBitVec.toNat = (g.x1.env : ConLecheX86.Prove.Env.EnvImg).et ∧
    s.regs.r12.toBitVec = a.a.dl + BitVec.ofNat 64 (8 + 64 * g.j) ∧
    s.regs.r13.toBitVec.toNat = a.a.cs.length - g.j ∧ g.j ≤ a.a.cs.length ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (installPrefixIC W K I hI hN nd).args a s0 ∧
      (installPrefixIC W K I hI hN nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) (EnvV.ofT a.a.E a.a.wk) g.x1 (σPop W K I hI hN a) ∧ IGeom (envTier W K I hI hN) a.x g.x1 ∧
    KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) a.S a.B g.x1 ∧ g.φ1 ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store (σPop W K I hI hN a).store a.x.img g.x1.img ∧ a.rt.toNat ≤ g.rt1.toNat ∧ IbRoomOK a.rb g.rt1 a.rl ∧
    g.ws.length = (g.x1.env : ConLecheX86.Prove.Env.EnvImg).ews.length ∧
    ConLecheX86.Prove.Env.AgreeBelow (g.x1.env : ConLecheX86.Prove.Env.EnvImg).ews g.ws
      (g.x1.env : ConLecheX86.Prove.Env.EnvImg).et ∧
    (g.x1.env : ConLecheX86.Prove.Env.EnvImg).et ≤ g.et ∧ g.et ≤ g.ws.length ∧
    ConLecheX86.Prove.Env.Block.BlockAt g.ws g.et (g.x1.env : ConLecheX86.Prove.Env.EnvImg).et (a.a.cs.take g.j) ∧
    ConLecheX86.Prove.Env.Block.blockTabs g.ws
        (ConLecheX86.Prove.Env.Block.chainOffs g.ws (g.x1.env : ConLecheX86.Prove.Env.EnvImg).et
          (a.a.cs.take g.j).length) (a.a.cs.take g.j) =
      (a.a.tbs.take g.j).filterMap id ∧
    (g.x1.env : ConLecheX86.Prove.Env.EnvImg).ews.length < 2 ^ 32 ∧
    BlockFire g.ws g.et (g.x1.env : ConLecheX86.Prove.Env.EnvImg).et (a.a.cs.take g.j).length a.σ.store

def cuts (a : IArgs (envTier W K I hI hN) IpA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut W) where
  lab | .entry => "ib_install_prefix" | .loop _ => "ib_install_prefix__make"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (installPrefixIC W K I hI hN nd).args a s ∧
        (installPrefixIC W K I hI hN nd).acc a s
    | .loop g => fun s => LoopRegs W K I hI hN nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((installPrefixIC W K I hI hN nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
        StoreCells2 a.B a.S g.x1.img ∗ W.T.cells a.S g.x1.tv ∗ ConLecheX86.Prove.Env.EnvCells a.S g.e ∗
        ConLecheX86.Prove.Store.pointsToWords32 (a.S + 8192#64) g.x1.hs ∗ W.keptCells a.S a.B g.x1.kept ∗
        KnotWords a.S a.lim g.φ1 false ∗ IbRoom a.S a.rb g.rt1 a.rl ∗
        ⌜g.rt1 = a.rt⌝ ∗ ROCells a.a.R ∗ a.a.b.cells ∗ (a.a.dl ↦₆₄* a.a.dws) ∗ WRCells a.a.W ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.cs.length - g.j

theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Blk.IPfx.code k) (nc : Nat) (hnc : 64 + nc ≤ nd)
    (hPT : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (envTier W K I hI hN) nc).Meets 0 (Kraken.Labels.label! "ovl_pop_to"))
    (a : IArgs (envTier W K I hI hN) IpA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K I hI hN nd a R ra t).Region ((installPrefixIC W K I hI hN nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdx, hDL, htop, hlive⟩, hrep, hφ, hlim, hneed, hroom⟩, hfe, hfresh⟩ := id hargs
  obtain ⟨hka, hra, ⟨hrr, hbacc, hdlr, hwr⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) h40
  simp only [installPrefixIC, ipSig]
  delta ibWC ibC MachineData.noMem
  dsimp only
  rw [← hsp, ConLecheX86.Prove.F11.Blk.IPfx.frame5 h40]
  xrun hk
  have hdl1 : 1 ≤ a.a.dws.length := by have := hDL.1; omega
  obtain ⟨d0, drest, hdws⟩ : ∃ d0 drest, a.a.dws = d0 :: drest := by
    cases h : a.a.dws with
    | nil => rw [h] at hdl1; simp at hdl1
    | cons d0 drest => exact ⟨d0, drest, rfl⟩
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
    have := harea.below (n := 48) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by bv_omega] at this
  refine F2.Prove.F11.wpS_callIW _ (F := ?F1) (by xtgt) hPT
    (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl, ⟨0⟩⟩ :
      IArgs (envTier W K I hI hN) ConLecheX86.Prove.F7.N1)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hw =>
    have hE : EnvOKW a.fe a.σ.store a.x.img a.x.env := hrep.2.2.1
    exact ipx_lookupOK_pop0 hE
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => rfl
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed =>
    show a.lo.toNat + nc + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea => exact harea'
  case hal =>
    show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    refine ipfx_out_end_of W K I hI hN nd (a := a) hg'
      (by rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1) (by rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2) hkept ?_
    iterate 6 apply any_absorb
    exact hm'
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    have hσ1 : σ1 = σPop W K I hI hN a := by
      have h' : (if 0 < a.fe.ovl.length then @bumpLGen RState (envTier W K I hI hN).I else pure ()) a.σ =
          .ok (v, σ1) := hM1
      rw [G2.ite_bumpLGen_eq_bumpLGenN] at h'
      have hn : (if 0 < a.fe.ovl.length then 1 else 0) = (if a.fe.ovl.isEmpty then 0 else 1) := by
        cases a.fe.ovl <;> simp
      rw [hn] at h'
      have h'' : (Except.ok ((), Nat.repeat (@IndCtx.bumpGen RState (envTier W K I hI hN).I)
          (if a.fe.ovl.isEmpty then 0 else 1) a.σ) : Except Stop (Unit × RState)) = Except.ok (v, σ1) := h'
      injection h'' with h3
      rw [← pop_state W K I hI hN a]
      exact (Prod.mk.inj h3).2.symm
    subst hσ1
    have hrep1' : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) (EnvV.ofT a.a.E a.a.wk) x1 (σPop W K I hI hN a) := by
      have e := pushAll_popOvlTo_zero a.a.cs a.a.E a.a.wk
      rw [← hfe] at e
      exact e ▸ hrep1
    delta IAt
    dsimp only
    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.F7.KView.withEnv]
    simp only [ConLecheX86.Prove.F11.Blk.IPfx.envCells_split, hdws, pointsToWords64_cons]
    have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hka.1.1
    have hS1256 : RdOK (s.regs.r14.toBitVec + 1256#64) 8 := (RdOK.of_wr hSw).sub 1256 8 (by decide)
    have hS1248 : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := (RdOK.of_wr hSw).sub 1248 8 (by decide)
    have hd0r : RdOK s.regs.rdx.toBitVec 8 := by
      rw [hdx]; exact fun j hj => hdlr j (by omega)
    rw [← h14, ← hdx]
    xrun hk
    obtain ⟨hbx, hbp, h12s, h13s, h14s, h15s⟩ := hsaved
    have hR1 := hrep1'.2.2.1.1
    have hetl := hR1.et_le
    have hgeo := hR1.eb_geom
    rename_i v0 hv0 _ _
    have hv8 : v = BitVec.ofNat 64 (8 * x1.env.et) := by
      rw [← hv, ← hv0, BitVec.add_comm, BitVec.add_sub_cancel]
    xcut (.loop ⟨x1, φ1, rt1, 0, x1.env.ews, x1.env.et⟩)
    · unfold LoopRegs
      refine ⟨?_, hdx, ?_, ?_, ?_, Nat.zero_le _, h14s, h15s, rfl, ?_, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, ?_,
        hrep1', hgeo1, hka1, hφ1, hext1_pk, hrt1, hroom1, rfl, fun _ _ => rfl, Nat.le_refl _, hetl,
        ⟨fun i c o hc _ => by simp at hc, fun i o ho => by simp [ConLecheX86.Prove.Env.Block.chainOffs] at ho,
          rfl, fun i c o hc _ => by simp at hc,
          fun i o ho => by simp [ConLecheX86.Prove.Env.Block.chainOffs] at ho⟩,
        rfl, ?_, blockFire_nil⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
        rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show (v >>> 3).toNat = x1.env.et
        rw [hv8, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        have : 8 * x1.env.et < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt this]; omega
      · show s.regs.rdx.toBitVec + 8#64 = a.a.dl + BitVec.ofNat 64 (8 + 64 * 0)
        rw [hdx]; try rfl
      · show d0.toNat = a.a.cs.length - 0
        have h0 := hDL.2.1
        rw [hdws] at h0
        exact h0
      · exact ⟨hkept.1, hkept.2.1, hkept.2.2.1, hkept.2.2.2⟩
      · rw [← h14s]; exact h14
      · rw [← h15s]; exact h15
      · rw [← hsp]; exact hal
      ·
        first | exact hR1.ews_cap | (have := hR1.ews_cap; simpa using this) | (have := hR1.ews_cap; omega)
    · have hge : ({ x1 := x1, φ1 := φ1, rt1 := rt1, j := 0, ws := x1.env.ews, et := x1.env.et } : G W).e =
          x1.env := rfl
      rw [hge]
      erw [ConLecheX86.Prove.F11.Blk.IPfx.envCells_split]
      rw [← hbx, ← hbp, ← h12s, ← h13s, hdws, pointsToWords64_cons]
      rw [← hv0, h14, hdx] at hm
      xsep hm
    · have h0 := hDL.2.1
      rw [hdws] at h0
      rw [Nat.sub_zero, ← h0]; exact d0.isLt

theorem r_loop {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Blk.IPfx.code k) (Bg : InstBridge W) (nc : Nat) (hnc : 64 + nc ≤ nd)
    (hCM1 : crecMakeEnvC.Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hEB : F2.Prove.Env.InstallBlock.blockC.Meets 16 (Kraken.Labels.label! "env_install_block"))
    (a : IArgs (envTier W K I hI hN) IpA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) :
    (cuts W K I hI hN nd a R ra t).Region ((installPrefixIC W K I hI hN nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨htsp, hrbx, hrbp, hr12, hr13, hj, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
    hrep1, hgeo1, hka1, hφ1, hφ1_pk, hrt1, hroom1, hwl, hagree, hj0et, hetl, hBA, hBT, hc32, hBF⟩ := hpre
  obtain ⟨⟨-, -, ⟨-, hDL, htop, hlive, htab, hrhs, _hfire⟩, hrep0, hφt, hlim, hneed, -⟩, hfe, hfresh⟩ :=
    id hargs
  obtain ⟨-, -, ⟨hrr, hbacc, hdlr, hwr⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  rw [hts] at hsr hsw
  have hR1 := hrep1.2.2.1.1
  have hcap := hR1.ews_cap
  have hebg := hR1.eb_geom
  xrun hk
  case h.hf.h.h =>
    rename_i hnz
    have hpos : 0 < s.regs.r13.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.r13.toBitVec.toNat with h | h
      · exfalso
        have h0 : s.regs.r13.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
        rw [h0] at hnz; exact absurd hnz (by decide)
      · exact h
    have hjl : g.j < a.a.cs.length := by omega
    have hjt : g.j < a.a.tbs.length := by rw [hDL.2.2.1]; exact hjl
    have hjf : g.j < a.a.fvs.length := by rw [hDL.2.2.2.2.1]; exact hjl
    have hdl8 : 1 + 8 * g.j + 8 ≤ a.a.dws.length := by rw [hDL.1]; omega
    have hdwl : (dlDesc a.a.dws g.j).length = 8 := by
      unfold dlDesc; rw [List.length_take, List.length_drop]; omega
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 48) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    rw [ConLecheX86.Prove.F11.Blk.IPfx.dl_split a.a.dl a.a.dws g.j hdl8]
    refine ConLecheX86.Prove.F11.Blk.IPfx.wpS_callP (F := ?F1) (by xtgt) hCM1
      (⟨a.S, g.e, a.a.dl + BitVec.ofNat 64 (8 + 64 * g.j), dlDesc a.a.dws g.j, a.a.cs[g.j], a.a.tbs[g.j],
        a.a.b, a.a.R, a.a.W, a.a.fvs[g.j]⟩ : CmE) a.lo ?hmem harea'
      (by show a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; omega)
      (by show s.regs.rsp.toBitVec.toNat % 16 = 0; omega) (by first | rfl | exact hdf)
      ?hargs ?hacc ?hret ?hend
    case hmem =>
      delta crecMakeEnvC CmE.src
      dsimp only
      xent
    case hargs =>
      refine ⟨?_, by show (BitVec.setWidth 32 (1#64)).toNat ≠ 0; decide, hr12, ⟨hDL.2.2.2.1 g.j hjl hjt, hDL.2.2.2.2.2 g.j hjl hjf⟩,
        ⟨hetl, ?_, ?_⟩, htop⟩
      · rw [F7.callEntry_r14]; rw [h14]; exact hS
      · show g.ws.length < 2 ^ 32; rw [hwl]; exact hc32
      · show 0 < g.x1.env.eb.toNat ∧ g.x1.env.eb.toNat + 8 * g.ws.length ≤ 2 ^ 64; rw [hwl]; exact hebg
    case hacc =>
      refine ⟨hka1.1.1, ?_, ?_, hbacc, hrr, hwr⟩
      · refine ConLecheX86.Prove.Env.EnvAcc.of_geom hka1.2.2.1 ⟨rfl, hwl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · show RdOK (a.a.dl + BitVec.ofNat 64 (8 + 64 * g.j)) (8 * (dlDesc a.a.dws g.j).length)
        rw [hdwl]; exact hdlr.sub _ _ (by omega)
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      refine ipfx_out_end_of W K I hI hN nd (a := a) hg'
        (by rw [F7.callEntry_r14]; exact h14) (by rw [F7.callEntry_r15]; exact h15) hkept ?_
      iterate 14 apply any_absorb
      exact hm'
    case hret =>
      intro s' _
      delta crecMakeEnvC
      dsimp only
      apply ConLecheX86.Prove.F11.Blk.IPfx.wpS_ex2_pure
      intro ews' sz hmade
      xrun hk
      have htk : a.a.cs.take (g.j + 1) = a.a.cs.take g.j ++ [a.a.cs[g.j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hjl]; rfl
      have htb : a.a.tbs.take (g.j + 1) = a.a.tbs.take g.j ++ [a.a.tbs[g.j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hjt]; rfl
      obtain ⟨hml, hmroom, hmag, _, _, _, _⟩ := id hmade
      xcut (.loop ⟨g.x1, g.φ1, g.rt1, g.j + 1, ews', g.et + sz⟩)
      · unfold LoopRegs
        refine ⟨htsp, hrbx, hrbp, ?_, ?_, ?_, h14, h15, by first | rfl | exact hdf,
          ⟨hkept.1, hkept.2.1, hkept.2.2.1, hkept.2.2.2⟩, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
          hrep1, hgeo1, hka1, hφ1, hφ1_pk, hrt1, hroom1, hml.trans hwl, ?_, ?_, ?_, ?_, ?_, hc32, ?_⟩
        · show s.regs.r12.toBitVec + 64#64 = a.a.dl + BitVec.ofNat 64 (8 + 64 * (g.j + 1))
          rw [hr12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · show (s.regs.r13.toBitVec - 1#64).toNat = a.a.cs.length - (g.j + 1)
          rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
          have := s.regs.r13.toBitVec.isLt
          omega
        · show g.j + 1 ≤ a.a.cs.length; omega
        · show ConLecheX86.Prove.Env.AgreeBelow g.x1.env.ews ews' g.x1.env.et
          exact fun i hi => (hmag i (by show i < g.et; omega)).trans (hagree i hi)
        · show g.x1.env.et ≤ g.et + sz; omega
        · show g.et + sz ≤ ews'.length; rw [hml]; exact hmroom
        · rw [htk]; exact (blockAt_step hBA hmade).1
        · have hBT' : ConLecheX86.Prove.Env.Block.blockTabs g.e.ews
              (ConLecheX86.Prove.Env.Block.chainOffs g.e.ews (g.x1.env : ConLecheX86.Prove.Env.EnvImg).et
                (a.a.cs.take g.j).length) (a.a.cs.take g.j) = (a.a.tbs.take g.j).filterMap id := hBT
          rw [htk, blockTabs_step hBA hmade, hBT']
          show _ = (a.a.tbs.take (g.j + 1)).filterMap id
          rw [htb, List.filterMap_append]
          congr 1
          try (cases a.a.tbs[g.j] <;> rfl)
        ·
          rw [htk, List.length_append, List.length_singleton]
          exact blockFire_step (e := g.e) hrep0.1.wf2 hBA hmade hBF (_hfire _ (List.getElem_mem hjf))
            (blockAt_step hBA hmade).2
      · simp only [G.e] at hm ⊢
        simp only [CmE.src] at hm
        rw [ConLecheX86.Prove.F11.Blk.IPfx.dl_split a.a.dl a.a.dws g.j hdl8]
        xsep hm
      · show a.a.cs.length - (g.j + 1) < a.a.cs.length - g.j; omega
  case ht.h =>
    rename_i hz
    have hz0 : s.regs.r13.toBitVec.toNat = 0 := by rw [hz]; rfl
    have htk : a.a.cs.take g.j = a.a.cs := List.take_of_length_le (by omega)
    have htb : a.a.tbs.take g.j = a.a.tbs := List.take_of_length_le (by rw [hDL.2.2.1]; omega)
    have hBA' := hBA
    rw [htk] at hBA'
    have hBT' := hBT
    rw [htk, htb] at hBT'
    have hdl1 : 1 ≤ a.a.dws.length := by have := hDL.1; omega
    obtain ⟨d0, drest, hdws⟩ : ∃ d0 drest, a.a.dws = d0 :: drest := by
      cases h : a.a.dws with
      | nil => rw [h] at hdl1; simp at hdl1
      | cons d0 drest => exact ⟨d0, drest, rfl⟩
    have hd0 : d0.toNat = a.a.cs.length := by have h0 := hDL.2.1; rw [hdws] at h0; exact h0
    have hrb : RdOK s.regs.rbx.toBitVec 8 := by rw [hrbx]; exact fun i hi => hdlr i (by omega)
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 48) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    rw [Bg.cells a.S a.B g.x1.kept, hdws, pointsToWords64_cons, ← hrbx]
    xrun hk
    refine ConLecheX86.Prove.F11.Blk.IPfx.wpS_callPd (F := ?F2) (by xtgt) hEB (yOf W K I hI hN a Bg g) a.lo ?hmem harea'
      (by show a.lo.toNat + 8 + 16 ≤ s.regs.rsp.toBitVec.toNat; omega)
      (by show s.regs.rsp.toBitVec.toNat % 16 = 0; omega) (by first | rfl | exact hdf)
      ?hargs ?hacc ?hret ?hend
    case hmem =>
      simp only [F2.Prove.Env.InstallBlock.blockC, F2.Prove.Env.InstallBlock.vcells,
        ConLecheX86.Prove.F11.Blk.IPfx.ce_r14, ConLecheX86.Prove.F11.Blk.IPfx.ce_r15, ConLecheX86.Prove.F11.Blk.IPfx.pw32_eq]
      rw [h14, h15, hS, hB]
      xent
    case hargs =>
      have hwk := Bg.h_wk _ _ _ hrep1.2.2.2.1
      refine ⟨?_, ?_, hrep1.1, envRep_frame_ews hR1 hwl hagree, hetl, hBA', hfresh.1, hwk.1, hwk.2.1, hwk.2.2,
        Bg.lit_ok _ _ _ (σPop W K I hI hN a) hrep1.2.2.2.2⟩
      · show s.regs.rbp.toBitVec.toNat = (g.x1.env : ConLecheX86.Prove.Env.EnvImg).et
        exact hrbp
      · show d0.toNat = a.a.cs.length
        exact hd0
    case hacc =>
      simp only [F2.Prove.Env.InstallBlock.blockC, ConLecheX86.Prove.F11.Blk.IPfx.ce_r14, ConLecheX86.Prove.F11.Blk.IPfx.ce_r15]
      rw [h14, h15, hS, hB]
      exact ⟨hka1.1, ConLecheX86.Prove.Env.EnvAcc.of_geom hka1.2.2.1 ⟨rfl, hwl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        hka1.2.2.2.1⟩
    case hend =>
      intro ra' a' s' hg' _
      exact (hg' : False).elim
    case hret =>
      intro s' hres
      obtain ⟨hres1, hres2, hres3⟩ := hres
      xrun hk
      xend
      have hBT2 : (yOf W K I hI hN a Bg g).E' =
          ConLecheX86.Prove.Env.Block.envAfter a.a.wk a.σ.store a.a.E a.a.cs (a.a.tbs.filterMap id) := by
        show ConLecheX86.Prove.Env.Block.envAfter a.a.wk a.σ.store a.a.E a.a.cs
          (ConLecheX86.Prove.Env.Block.blockTabs g.ws (ConLecheX86.Prove.Env.Block.chainOffs g.ws
            (g.x1.env : ConLecheX86.Prove.Env.EnvImg).et a.a.cs.length) a.a.cs) = _
        rw [hBT']
      rw [hBT2] at hres2
      have hnmO : ∀ o ∈ (yOf W K I hI hN a Bg g).offs, ∃ vn,
          a.σ.store.node? (ConLecheX86.Prove.Env.Block.nameAt g.ws o) = some (.n vn) := by
        intro o ho
        have ho' : o ∈ ConLecheX86.Prove.Env.Block.chainOffs g.ws (g.x1.env : ConLecheX86.Prove.Env.EnvImg).et
            a.a.cs.length := ho
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ho'
        obtain ⟨c, hc⟩ := ConLecheX86.Prove.Env.Block.br_get_some_of_len
          (ConLecheX86.Prove.Env.Block.chainOffs_length _ _ _) hi
        have hnc : ConLecheX86.Prove.Env.Block.nameAt g.ws o = c.cv.name := (hBA'.crec i c o hc hi).2.1
        rw [hnc]
        exact hfresh.1.names c (List.mem_of_getElem? hc)
      have hE0 : EnvOKW (EnvV.pushAll a.a.cs (EnvV.ofT a.a.E a.a.wk)) a.σ.store a.x.img a.x.env := by
        rw [← hfe]; exact hrep0.2.2.1
      obtain ⟨hT', hH', hK'⟩ := Bg.inst a.a.wk a.a.E a.a.cs (a.a.tbs.filterMap id) (σPop W K I hI hN a) g.x1.img g.x1.tv
        g.x1.hs g.x1.kept g.ws (yOf W K I hI hN a Bg g).offs (yOf W K I hI hN a Bg g).lr'
        (yOf W K I hI hN a Bg g).e' hrep1.2.1 hrep1.2.2.2.1 hrep1.2.2.2.2 hrep1.2.2.1.2 hnmO (declLt hR1)
        hrep0.1.wf2 hfresh.1
        (fun c hc =>
          let hfc := findV_pushAll_mem hfresh.1 hc
          decCI_isSome hrep0.1.wf2 (hE0.decs _ _ hfc) (hE0.types _ _ hfc) (hE0.names _ _ hfc)
            (hE0.lives _ _ hfc) (hrhs c hc))
        (tabs_decPT hrep0.1.wf2 hDL htab fun c hc => hE0.decs _ _ (findV_pushAll_mem hfresh.1 hc))
        hres1 hres2 hres3
      have hlen := nwFold_length g.ws g.x1.img.us (yOf W K I hI hN a Bg g).offs
      have hG : F2.Prove.F7.Geom g.x1.img (yOf W K I hI hN a Bg g).img' :=
        ⟨hlen, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hsame := F2.Prove.Env.Block.instAll_same2 a.a.wk a.a.cs (a.σ.store, a.a.E)
      have hExt : a.σ.store.Ext (ConLecheX86.Prove.Env.Block.instAll a.a.wk a.a.cs (a.σ.store, a.a.E)).1 :=
        ⟨fun h ent hh => by rw [hsame.1]; exact hh, Nat.le_of_eq hsame.2.2.1.symm, hsame.2.2.2.1⟩
      have hpk_x : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store
          (ConLecheX86.Prove.Env.Block.instAll a.a.wk a.a.cs (a.σ.store, a.a.E)).1 a.x.img
          (yOf W K I hI hN a Bg g).img' := by
        intro u hu hp
        have hp0 : a.σ.store.PadAt u := ConLecheX86.F2.Prove.F7.padAt_of_ext hExt hp
        show (ConLecheX86.F2.Prove.Env.Block.nwFold (g.e : ConLecheX86.Prove.Env.EnvImg).ews g.x1.img.us
          (yOf W K I hI hN a Bg g).offs).getD u 0 = _
        rw [ConLecheX86.F2.Prove.Env.Block.nwFold_other _ u _ _ (fun o ho he => by
          obtain ⟨vn, hvn⟩ := hnmO o ho
          have h2 : ConLecheX86.Prove.Env.Block.nameAt (g.e : ConLecheX86.Prove.Env.EnvImg).ews o % 2 = 0 :=
            name_even hrep0.1.wf2 hvn
          have h1 := hp.1
          omega)]
        exact hφ1_pk u hu hp0
      have h4 := env4_after (wk := a.a.wk) (Q := a.a.tbs.filterMap id) hfresh.1 (declLt hR1) hExt htab
        hE0.types hE0.tctors hE0.lives hE0.tbodies
      have hNm : NamesOK (ConLecheX86.Prove.Env.Block.instAll a.a.wk a.a.cs (a.σ.store, a.a.E)).1
          (EnvV.ofT (ConLecheX86.Prove.Env.Block.envAfter a.a.wk a.σ.store a.a.E a.a.cs (a.a.tbs.filterMap id))
            a.a.wk) := fun n c hf => by
        rw [findV_after (a.a.tbs.filterMap id) hfresh.1 (declLt hR1) n] at hf
        exact CNames.ext hExt (hE0.names n c hf)
      have h5 := env3_after (Q := a.a.tbs.filterMap id) hrep0.1.wf2 hfresh.1 (declLt hR1) hExt hE0 hrhs
        (tabs_decPT hrep0.1.wf2 hDL htab fun c hc => hE0.decs _ _ (findV_pushAll_mem hfresh.1 hc))
      have hE1 : EnvOKW (EnvV.ofT a.a.E a.a.wk) a.σ.store g.x1.img g.x1.env := hrep1.2.2.1
      have hpar : ∀ (c : Handle) (v : NodeN), a.σ.store.node? c = some (.n v) → c % 2 = 0 :=
        fun c v hv => name_even hrep0.1.wf2 hv
      have hoffs : ∀ o ∈ (yOf W K I hI hN a Bg g).offs,
          ConLecheX86.Prove.Env.Block.nameAt (g.e : ConLecheX86.Prove.Env.EnvImg).ews o % 2 = 0 := by
        intro o ho
        obtain ⟨vn, hvn⟩ := hnmO o ho
        exact name_even hrep0.1.wf2 hvn
      have hflags := ConLecheX86.F2.Prove.F11.Blk.IPfx.NameFlagsOK.of_nwFold hE1.flags hsame.1 (g.e : ConLecheX86.Prove.Env.EnvImg).ews
        (yOf W K I hI hN a Bg g).offs hpar hoffs
      have hdecls := ConLecheX86.F2.Prove.F11.Blk.IPfx.DeclWordOK.of_rep hres2
      have hflagsX := ConLecheX86.F2.Prove.F11.Blk.IPfx.NameFlagsX.of_nwFold (fe' := EnvV.ofT
        (ConLecheX86.Prove.Env.Block.envAfter a.a.wk a.σ.store a.a.E a.a.cs (a.a.tbs.filterMap id)) a.a.wk)
        hE1.flagsX hsame.1 rfl (g.e : ConLecheX86.Prove.Env.EnvImg).ews (yOf W K I hI hN a Bg g).offs hpar hoffs
      refine ipfx_out_ret W K I hI hN nd (a := a)
        (ConLecheX86.Prove.Env.Block.envAfter a.a.wk a.σ.store a.a.E a.a.cs (a.a.tbs.filterMap id))
        { σPop W K I hI hN a with store := (ConLecheX86.Prove.Env.Block.instAll a.a.wk a.a.cs (a.σ.store, a.a.E)).1 }
        ⟨(yOf W K I hI hN a Bg g).img', g.x1.tv, (yOf W K I hI hN a Bg g).e',
          Bg.upd g.x1.kept (yOf W K I hI hN a Bg g).lr', g.x1.hs⟩
        g.φ1 g.rt1 ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
        ⟨by rw [ipStep_run, pop_state W K I hI hN a] <;> rfl, trivial, ⟨hres1, hT', ⟨hres2, hNm, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, h5.1, hflags, h5.2.1,
          h5.2.2, hdecls, hflagsX, ConLecheX86.Prove.F7.OvlDec.ofT⟩, hH', hK'⟩,
          ⟨hgeo1.1.trans hG, hgeo1.2.1, hgeo1.2.2.1, W.keptGeom_trans hgeo1.2.2.2.1 (Bg.geom_upd _ _),
            ConLecheX86.Prove.Env.EnvGrow.trans hgeo1.2.2.2.2 (ConLecheX86.Prove.F11.Blk.IPfx.envGrow_prefix hwl hagree hj0et hBA')⟩,
          ⟨StoreAcc2.of_geom hka1.1 hlen ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hka1.2.1,
            ConLecheX86.Prove.Env.EnvAcc.of_geom hka1.2.2.1 ⟨rfl, hwl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            hka1.2.2.2.1, W.keptGeom_acc (Bg.geom_upd _ _) hka1.2.2.2.2⟩,
          hExt, hφ1, hpk_x, hrt1, hroom1⟩ ?_ ?_
      · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
        rw [htsp]; bv_omega
      ·
        obtain ⟨hoff, het⟩ := pop_env_same W K I hI hN hE0.rep hE1.rep hgeo1
        have hBF' := hBF
        rw [htk] at hBF'
        unfold ipFireOut
        refine ⟨?_, ?_⟩
        · show (g.x1.env : ConLecheX86.Prove.Env.EnvImg).off ++ ConLecheX86.Prove.Env.Block.chainOffs g.ws
              (g.x1.env : ConLecheX86.Prove.Env.EnvImg).et a.a.cs.length =
            (a.x.env : ConLecheX86.Prove.Env.EnvImg).off ++ ConLecheX86.Prove.Env.Block.chainOffs g.ws
              (a.x.env : ConLecheX86.Prove.Env.EnvImg).et a.a.cs.length
          rw [hoff, het]
        · intro i o ho
          have ho' : (ConLecheX86.Prove.Env.Block.chainOffs g.ws (g.x1.env : ConLecheX86.Prove.Env.EnvImg).et
              a.a.cs.length)[i]? = some o := by rw [het]; exact ho
          exact hBF' i o ho'
      · simp only [ipSig, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.F7.KView.withEnv, envTier]
        rw [Bg.cells a.S a.B (Bg.upd g.x1.kept (yOf W K I hI hN a Bg g).lr'), Bg.rest_upd a.S a.B g.x1.kept (yOf W K I hI hN a Bg g).lr',
          Bg.lit_upd g.x1.kept (yOf W K I hI hN a Bg g).lr', hdws,
          pointsToWords64_cons, htsp, ConLecheX86.Prove.F11.Blk.IPfx.frame5s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← htsp]; omega)]
        simp only [F2.Prove.Env.InstallBlock.blockC, F2.Prove.Env.InstallBlock.vcells, ConLecheX86.Prove.F11.Blk.IPfx.ce_r14,
          ConLecheX86.Prove.F11.Blk.IPfx.ce_r15, ConLecheX86.Prove.F11.Blk.IPfx.pw32_eq] at hm
        rw [h14, h15, hS, hB, hrbx] at hm
        xsep hm

/-- The text's blocks meet `installPrefixIC` (the cut regions joined). -/
theorem ipfx_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Blk.IPfx.code k) (Bg : InstBridge W) (nc : Nat) (hnc : 64 + nc ≤ nd)
    (hPT : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (envTier W K I hI hN) nc).Meets 0 (Kraken.Labels.label! "ovl_pop_to"))
    (hCM1 : crecMakeEnvC.Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hEB : F2.Prove.Env.InstallBlock.blockC.Meets 16 (Kraken.Labels.label! "env_install_block")) :
    (installPrefixIC W K I hI hN nd).Meets 0 (Kraken.Labels.label! "ib_install_prefix") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts W K I hI hN nd x R ra t).runs_label
    (fun | .entry => r_entry W K I hI hN nd hk nc hnc hPT x R ra t
         | .loop g => r_loop W K I hI hN nd hk Bg nc hnc hCM1 hEB x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Proof

theorem ib_install_prefix_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_install_prefix k)
    (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState) (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (Bg : InstBridge W) (nd nc : Nat) (hnc : 64 + nc ≤ nd)
    (hPT : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (envTier W K I hI hN) nc).Meets 0 (Kraken.Labels.label! "ovl_pop_to"))
    (hCM1 : crecMakeEnvC.Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hEB : F2.Prove.Env.InstallBlock.blockC.Meets 16 (Kraken.Labels.label! "env_install_block")) :
    (installPrefixIC W K I hI hN nd).Meets 0 (Kraken.Labels.label! "ib_install_prefix") :=
  ipfx_meets_code W K I hI hN nd (code_eq_text2 ▸ hk) Bg nc hnc hPT hCM1 hEB

end ConLecheX86.F2.Prove.F11.Blk.IPfx
