import ConLecheX86.Compose.BridgeF9
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Prove.Env.FactsOk
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Kept
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc EnvGeom tableOfK)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St St.rs fvW Outer DG GrowsW NewAtW IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.Prove.F1.Decl (DeclCells DeclAcc)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.Decl (Iface factsC StackCells)

namespace ConLecheX86.F2.Compose.Supply.CallsXFacts

/-! ## The two helpers of `BridgeF9`, at the env part both reps share -/

section
variable [XHost] {L2 : Lim2} (O : Outer L2)

theorem start_of_new_env {σ0 σ : St L2} {g0 g : DG O} (hg : GrowsW O σ0 g0 σ g)
    (r0 : EnvRep (St.rs σ0).store (EnvV.ofT σ0.env σ0.wk) g0.w.img g0.w.env) :
    ConLecheX86.Prove.Env.FactsOk.startOf g.w.env σ0.env.consts.size = g0.w.env.et := by
  have hl0 : g0.w.env.off.length = σ0.env.consts.size := r0.off_len
  have hn : NewAtW O g0 g := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold ConLecheX86.Prove.Env.FactsOk.startOf
  rw [← hl0]; exact hn

theorem tabs0_of_reps_env {σ0 σ : St L2} {g0 g : DG O} (hg : GrowsW O σ0 g0 σ g)
    (r0 : EnvRep (St.rs σ0).store (EnvV.ofT σ0.env σ0.wk) g0.w.img g0.w.env) :
    σ0.env.tables.toList =
      (List.range σ0.env.consts.size).filterMap
        (tableOfK (EnvV.ofT σ.env σ0.wk) g.w.env.ews g.w.env.off) := by
  obtain ⟨_, hpfx, _, _, _, _, hews0, hoff, _⟩ := hg
  have hews : ∀ j, j < g0.w.env.et → g.w.env.ews.getD j 0 = g0.w.env.ews.getD j 0 := hews0
  have hl0 : g0.w.env.off.length = σ0.env.consts.size := r0.off_len
  have ht : σ0.env.tables.toList =
      (List.range σ0.env.consts.size).filterMap
        (tableOfK (EnvV.ofT σ0.env σ0.wk) g0.w.env.ews g0.w.env.off) := r0.tables
  rw [ht]
  apply ConLecheX86.Compose.BridgeF9.filterMap_congr'
  intro k hk
  rw [List.mem_range] at hk
  have hc : σ.env.consts[k]? = σ0.env.consts[k]? := by
    have := ConLecheX86.Compose.BridgeF9.pfx_get hpfx (k := k) (by simpa using hk)
    simpa using this
  have ho : g.w.env.off[k]? = g0.w.env.off[k]? :=
    ConLecheX86.Compose.BridgeF9.pfx_get hoff (by omega)
  unfold tableOfK
  simp only [EnvV.ofT]
  rw [hc, ho]
  cases hcs : σ0.env.consts[k]? with
  | none => rfl
  | some c =>
    cases hos : g0.w.env.off[k]? with
    | none => rfl
    | some o =>
      have hcr : ConLecheX86.Prove.Env.CRecOK g0.w.env.ews g0.w.env.et o c :=
        r0.crec k c o (by simpa [EnvV.ofT] using hcs) hos
      have h6 := hcr.1
      have hk' : ConLecheX86.Prove.Env.kindOf g.w.env.ews o
          = ConLecheX86.Prove.Env.kindOf g0.w.env.ews o := by
        unfold ConLecheX86.Prove.Env.kindOf; rw [hews _ (by omega)]
      have h5' : ConLecheX86.Prove.Env.c5Of g.w.env.ews o
          = ConLecheX86.Prove.Env.c5Of g0.w.env.ews o := by
        unfold ConLecheX86.Prove.Env.c5Of; rw [hews _ (by omega)]
      simp only [hk', h5']
      split
      · rename_i hif
        have hin := r0.tables_in k c o (by simpa [EnvV.ofT] using hcs) hos hif.1 hif.2
        congr 1
        exact (ConLecheX86.Compose.BridgeF9.tableAt_congr fun j hj => hews j (by omega)).symm
      · rfl

end

/-! ## The memory of a call of `decl_step`'s form, over the map -/

section
variable [XHost] {L2 : Lim2} (O : Outer L2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
  {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

def ghostM (y : ConLecheX86.Prove.F9.Decl.FArgs (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)) :
    ConLecheX86.F2.Prove.Env.FactsOk.Args :=
  ⟨y.S, y.B, (St.rs y.σ).store, (y.σ0 : St L2).env, (y.σ : St L2).env, (y.σ0 : St L2).wk,
    (y.g : DG O).w.img, (y.g : DG O).w.env, (y.g : DG O).w.hs⟩

/-- Everything of the call's cells that `env_facts_ok` does not read but the pure part, over the map. -/
def frameRM (y : ConLecheX86.Prove.F9.Decl.FArgs (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L))
    (t : MachineData) : SepProp :=
  DeclCells y.S y.d ∗ ConLecheX86.F2.Prove.View.wT.cells y.S (y.g : DG O).w.tv ∗
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M y.S y.B (y.g : DG O).w.kept ∗
    ((y.S + 56#64) ↦₆₄ (y.g : DG O).lim) ∗ ConLecheX86.Prove.F7.FuelCell y.S (y.g : DG O).phi ∗
    ConLecheX86.Prove.F7.TowerCell y.S false ∗ O.cells y.S y.B y.σ (y.g : DG O).o ∗
    StackCells y.lo t

/-- The frame: the pure part over the map and the rest. -/
def frameM (y : ConLecheX86.Prove.F9.Decl.FArgs (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L))
    (t : MachineData) : SepProp :=
  ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g⌝ ∗ frameRM O M L y t

theorem pre_eqM (y : ConLecheX86.Prove.F9.Decl.FArgs (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L))
    (t : MachineData) :
    (factsC (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).pre y t
      = (ConLecheX86.F2.Prove.Env.FactsOk.Mem (ghostM O M L y) ∗ frameM O M L y t) := by
  show (DeclCells y.S y.d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M y.S y.B y.σ y.g) ∗
      StackCells y.lo t = _
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole O M y.S y.B y.σ y.g]
  simp only [ConLecheX86.F2.Prove.View.WholeM.WholeCells, ConLecheX86.F2.Prove.View.wEnvCells,
    ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW, ConLecheX86.F2.Prove.Env.FactsOk.Mem, ghostM, frameM,
    frameRM, ConLecheX86.Compose.BridgeF9.words32_eq, ConLecheX86.Prove.F7.KnotWords,
    ConLecheX86.Prove.F7.LimitCell]
  ac_rfl

/-- The pure part of the call's memory, over the map. -/
theorem pure_of_satM
    (y : ConLecheX86.Prove.F9.Decl.FArgs (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L))
    (t : MachineData) {R : SepProp} {m : Mem 64}
    (hm : m ⊨ (factsC (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).pre y t ∗ R) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g := by
  rw [pre_eqM, frameM, sepConj_left_comm] at hm
  exact ConLecheX86.Compose.BridgeF9.sat_pure_of hm

end

/-! ## The bridge over the map -/

theorem factsC_of_factsOkCM [XHost] {L2 : Lim2} (O : Outer L2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {e : Int64}
    (h : ConLecheX86.F2.Prove.Env.FactsOk.factsOkC.Meets 0 e)
    (hdec : ∀ (σ : St L2) (g : DG O),
      ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w (St.rs σ) →
        (σ.env.decode (St.rs σ).store).isSome)
    (hwk : ∀ (σ : St L2) (g : DG O),
      ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w (St.rs σ) →
        WkOK (St.rs σ).store σ.wk) :
    (factsC (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).Meets 0 e := by
  refine Contract.Meets.refine h ?_
  intro y t m R hargs hacc hm
  have hpw : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g :=
    pure_of_satM O M L y t.noMem hm
  obtain ⟨hrep, hwacc, _hphi, hhs, -⟩ := hpw
  obtain ⟨h14, h15, hrdi, _hkind, hgr, _hlo, _hroom, hinv⟩ := hargs
  have hinv' : ConLecheX86.F2.Prove.F9.IfaceWholeM.InvW O M y.σ0 y.g0 := hinv
  obtain ⟨⟨hAcc, _hdacc⟩, _hstk⟩ := hacc
  have hgr' : GrowsW O y.σ0 y.g0 y.σ y.g := hgr
  obtain ⟨_hext, hpfx, hwkeq, _hpins, hgeom, _⟩ := hgr'
  have hrep' : ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW y.σ) (y.g : DG O).w (St.rs y.σ) := hrep
  obtain ⟨himg, _htv, henv, hhok, _hkept⟩ := hrep'
  refine ⟨ghostM O M L y, frameM O M L y t.noMem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [pre_eqM]; exact entails_refl _
  ·
    refine ⟨h14, h15, ?_, ?_⟩
    · show t.regs.rdi.toBitVec = (y.g : DG O).w.env.eb +
        BitVec.ofNat 64 (8 * ConLecheX86.Prove.Env.FactsOk.startOf (y.g : DG O).w.env
          (y.σ0 : St L2).env.consts.size)
      rw [hrdi, start_of_new_env O hgr (hinv'.1.2.2.1.rep), hgeom.1]
      rfl
    · refine ⟨himg, ?_, ?_, tabs0_of_reps_env O hgr (hinv'.1.2.2.1.rep),
        hdec y.σ y.g hrep, ?_, ?_, ?_⟩
      · have hr := henv.rep
        show EnvRep (St.rs y.σ).store (EnvV.ofT (y.σ : St L2).env (y.σ0 : St L2).wk) (y.g : DG O).w.img
          (y.g : DG O).w.env
        rw [← hwkeq]; exact hr
      · show (y.σ0 : St L2).env.consts.size ≤ (y.σ : St L2).env.consts.size
        have := hpfx.length_le
        simpa using this
      · show WkOK (St.rs y.σ).store (y.σ0 : St L2).wk
        rw [← hwkeq]; exact hwk y.σ y.g hrep
      · intro k
        show ((y.g : DG O).w.hs.getD k.idx 0#32).toNat = (y.σ0 : St L2).wk.get k
        rw [← hwkeq]; exact (hhok.wk k).2
      · show 45 ≤ (y.g : DG O).w.hs.length
        have := (hhok.wk .boolFalseName).1
        exact this
  ·
    obtain ⟨hsa, _, hea, _⟩ := hwacc hAcc
    refine ⟨hsa, hea, ?_⟩
    show RdOK (y.S + 8192#64) (4 * (y.g : DG O).w.hs.length)
    exact RdOK.of_wr (hAcc.1.sub 8192 _ hhs)
  ·
    intro s
    show ConLecheX86.F2.Prove.Env.FactsOk.Mem (ghostM O M L y) ∗ frameM O M L y t.noMem ⊢
      (factsC (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).pre y t.noMem
    rw [pre_eqM]; exact entails_refl _
  ·
    intro s hres hne
    show Kept.factsOkH (St.rs y.σ).store (y.σ0 : St L2).env (y.σ : St L2).env (y.σ0 : St L2).wk = true
    have hres' : s.regs.rax.toBitVec.toNat =
      (Kept.factsOkH (St.rs y.σ).store (y.σ0 : St L2).env (y.σ : St L2).env
        (y.σ0 : St L2).wk).toNat := hres
    cases hb : Kept.factsOkH (St.rs y.σ).store (y.σ0 : St L2).env (y.σ : St L2).env (y.σ0 : St L2).wk with
    | true => rfl
    | false =>
      exfalso; apply hne
      rw [hb] at hres'
      have h0 : s.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hres')
      rw [h0]; rfl
  ·
    intro _ _ he
    exact he.elim

/-! ## The row's deliverable -/

section
variable [XHost]

theorem factsM_at_text (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2)
    {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.env_facts_ok k) :
    (factsC (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).Meets 0
      (Kraken.Labels.label! "env_facts_ok") :=
  factsC_of_factsOkCM O M L (ConLecheX86.F2.Prove.Env.FactsOk.env_facts_ok_meets hk)
    (fun _ _ h => h.2.2.1.envDec) (fun _ _ h => h.2.2.2.1.wkOK)

variable {code ro : Program}

theorem facts_at_call [HostOf code ro]
    (hfacts : ConLecheX86.Text.F2.fn.env_facts_ok <:+: code) (a : CallArgs) :
    (factsC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0 (Kraken.Labels.label! "env_facts_ok") := by
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro) hfacts
  rw [ConLecheX86.F2.Compose.ValueM.IM_eq a]
  exact factsM_at_text (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M _ _ hk

end

end ConLecheX86.F2.Compose.Supply.CallsXFacts

/-! ## Axioms, read on this commit -/
